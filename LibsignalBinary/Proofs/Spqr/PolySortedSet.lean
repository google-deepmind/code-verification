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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `SortedSet<Pt>` Pure Bounds, `ptListLeBytes` Slices, Bisection & Insert (`PolySortedSet`)

Pure `SortedSetPtWf` cardinality & allocator cost bounds, `PolyDecoder.addChunk` totality & `PolyDecoderWf`
preservation, `ptListLeBytes` slice/shift helpers, `CCMP` stepping (`0x6c`), midpoint binary search (`0x104..0x128`),
and interior shift-and-insert (`0x15c..0x180`) for `LibsignalBinary.Proofs.Spqr.PolyAddChunk`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolySortedSet

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow CalleeSavedPreserved emp ptsTo ptsToU16 ptsToU64
  ptsToUninit regsOwn Reaches sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim bupd_intro
  ptsToUninit_add ptsTo_append ptsTo_nil)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt SortedSetPt PolyDecoder Chunk u16FromBeBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn ptListLeBytes ptListLeBytes_length SortedSetPtOwn SortedSetSliceOwn
  reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderAddChunkAtom SpqrPolyExtDeps SortedSetPtWf PolyDecoderWf
  hwBisectLoop SortedSetPtWf.push rev16_le16_eq_u16FromBeBytes ptListLeBytes_append ptListLeBytes_cons ptListLeBytes_nil)

attribute [local simp] memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30

/-! ## 1. `SortedSetPtWf` Cardinality Bound (`≤ 65536`) & `RawVec<Pt>` Cost Bounds -/

private theorem pairwise_lt_length_le (xs : List Nat) (lo hi : Nat)
    (hpw : xs.Pairwise (· < ·)) (hlo : ∀ x ∈ xs, lo ≤ x) (hhi : ∀ x ∈ xs, x < hi) : xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw; have ha_lo : lo ≤ a := hlo a List.mem_cons_self; have ha_hi : a < hi := hhi a List.mem_cons_self
    have htl := ih (a + 1) hpw.2 (fun x hx => hpw.1 x hx) (fun x hx => hhi x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]; omega

theorem SortedSetPtWf.length_le_65536 {s : SortedSetPt} (hwf : SortedSetPtWf s) : s.vec.length ≤ 65536 := by
  unfold SortedSetPtWf at hwf
  have hle := pairwise_lt_length_le (s.vec.map fun p => p.x.value.toNat) 0 65536 (List.pairwise_map.mpr hwf)
    (fun _ _ => Nat.zero_le _) (fun x hx => by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact p.x.value.isLt)
  simpa using hle

@[expose] def addChunkBucketPhysCost : Nat := 1081344
@[expose] def addChunkBucketSlotsCost : Nat := 36

theorem fresh_pt_cost_le :
    (4 * 4 : Nat) ≤ MAX_MALLOC_REQ ∧ mallocPhysCost 16 ≤ addChunkBucketPhysCost ∧ mallocSlotsCost 16 ≤ addChunkBucketSlotsCost := by decide

theorem grow_pt_cost_le {cap : Nat} (hcap : cap ≤ 65536) :
    let newReq := 4 * rawVecGrowOneCap cap
    newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ addChunkBucketPhysCost ∧ reallocSlotsCost newReq ≤ addChunkBucketSlotsCost := by
  dsimp only; have hcap_max : rawVecGrowOneCap cap ≤ 131072 := Nat.max_le.mpr ⟨by omega, by omega⟩
  set newReq := 4 * rawVecGrowOneCap cap; have hreq_le : newReq ≤ 524288 := by omega
  refine ⟨by dsimp [MAX_MALLOC_REQ]; omega, ?_, ?_⟩
  · unfold reallocPhysCost mallocPhysCost addChunkBucketPhysCost
    by_cases hlt : newReq < MMAP_THRESHOLD
    · simp only [hlt, ↓reduceIte]; exact Nat.min_le_left _ _
    · simp only [hlt, ↓reduceIte]; have hthr : MMAP_THRESHOLD = 131052 := rfl
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  · unfold reallocSlotsCost mallocSlotsCost addChunkBucketSlotsCost; by_cases hlt : newReq < MMAP_THRESHOLD <;> simp [hlt]

/-! ## 2. Pure Totality & `PolyDecoderWf` Preservation for `PolyDecoder.addChunk` -/

@[expose] def polyAddChunkStepVal (chunk : Chunk) (i : Nat) (self : PolyDecoder) : PolyDecoder :=
  let totalIdx := chunk.index.toNat * 16 + i; let poly := totalIdx % 16; let polyIdx := totalIdx / 16
  let x := GF16.new (BitVec.ofNat 16 polyIdx)
  let y1 := chunk.data.get ⟨(i * 2) % 32, Nat.mod_lt _ (by decide)⟩
  let y2 := chunk.data.get ⟨(i * 2 + 1) % 32, Nat.mod_lt _ (by decide)⟩
  let y := GF16.new ((y1.zeroExtend 16 <<< 8) + y2.zeroExtend 16)
  let polyPts := self.pts.getD poly SortedSetPt.new; let nec := self.necessaryPoints i
  if polyIdx < nec || polyPts.len < nec then
    let (polyPts', _, _) := polyPts.push { x := x, y := y }
    { self with pts := self.pts.set poly polyPts' }
  else self

@[expose] def polyAddChunkLoopVal (chunk : Chunk) : Nat → Nat → PolyDecoder → PolyDecoder
  | _, 0, self => self
  | i, rem + 1, self => polyAddChunkLoopVal chunk (i + 1) rem (polyAddChunkStepVal chunk i self)

@[expose] def polyAddChunkVal (dec : PolyDecoder) (chunk : Chunk) : PolyDecoder := polyAddChunkLoopVal chunk 0 16 dec

@[expose] def addChunkBucketVal (ptsNeeded : Nat) (chunk : Chunk) (i : Nat) (curSet : SortedSetPt) : SortedSetPt :=
  let nec := if i < ptsNeeded % 16 then ptsNeeded / 16 + 1 else ptsNeeded / 16
  let b0 := chunk.data.toList.getD (2 * i) 0#8; let b1 := chunk.data.toList.getD (2 * i + 1) 0#8
  let pt : Pt := { x := GF16.new chunk.index, y := GF16.new (u16FromBeBytes b0 b1) }
  if chunk.index.toNat < nec || curSet.vec.length < nec then (curSet.push pt).1 else curSet

theorem polyAddChunkStepVal_pts_length (chunk : Chunk) (i : Nat) (self : PolyDecoder) :
    (polyAddChunkStepVal chunk i self).pts.length = self.pts.length := by unfold polyAddChunkStepVal; dsimp only; split <;> simp

theorem polyAddChunkLoopVal_eq_ok (chunk : Chunk) (rem i : Nat) (self : PolyDecoder) (hlen : self.pts.length = 16) :
    PolyDecoder.addChunkLoop chunk i rem self = .ok (polyAddChunkLoopVal chunk i rem self) := by
  induction rem generalizing i self with
  | zero => rfl
  | succ rem ih =>
    unfold PolyDecoder.addChunkLoop polyAddChunkLoopVal polyAddChunkStepVal; dsimp only
    set poly := (chunk.index.toNat * 16 + i) % 16
    have hpoly_lt : poly < self.pts.length := by rw [hlen]; exact Nat.mod_lt _ (by decide)
    have hget : self.pts[poly]? = some (self.pts.getD poly SortedSetPt.new) := by rw [List.getD, List.getElem?_eq_getElem hpoly_lt]; rfl
    rw [hget]; dsimp only [Bind.bind, Except.bind]; apply ih (i + 1); split <;> simp [hlen]

theorem addChunk_eq_ok (dec : PolyDecoder) (chunk : Chunk) (hlen : dec.pts.length = 16) :
    PolyDecoder.addChunk dec chunk = .ok (polyAddChunkVal dec chunk) := polyAddChunkLoopVal_eq_ok chunk 16 0 dec hlen

theorem polyAddChunkStepVal_wf (chunk : Chunk) (i : Nat) {self : PolyDecoder} (hwf : PolyDecoderWf self) :
    PolyDecoderWf (polyAddChunkStepVal chunk i self) := by
  unfold polyAddChunkStepVal; dsimp only; split
  · intro s hs; simp only at hs; rcases List.mem_or_eq_of_mem_set hs with hmem | rfl
    · exact hwf s hmem
    · set poly := (chunk.index.toNat * 16 + i) % 16
      by_cases hlt : poly < self.pts.length
      · have hgetD : self.pts.getD poly SortedSetPt.new = self.pts[poly]'hlt := by simp [List.getD, List.getElem?_eq_getElem hlt]
        rw [hgetD]; exact SortedSetPtWf.push (hwf _ (List.getElem_mem hlt)) _
      · have hgetD : self.pts.getD poly SortedSetPt.new = SortedSetPt.new := by rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl
        rw [hgetD]; exact SortedSetPtWf.push (by simp [SortedSetPtWf, SortedSetPt.new]) _
  · exact hwf

theorem polyAddChunkLoopVal_wf (chunk : Chunk) (rem i : Nat) {self : PolyDecoder} (hwf : PolyDecoderWf self) :
    PolyDecoderWf (polyAddChunkLoopVal chunk i rem self) := by
  induction rem generalizing i self with | zero => exact hwf | succ rem ih => unfold polyAddChunkLoopVal; exact ih (i + 1) (polyAddChunkStepVal_wf chunk i hwf)

theorem polyAddChunkVal_wf {dec : PolyDecoder} (chunk : Chunk) (hwf : PolyDecoderWf dec) : PolyDecoderWf (polyAddChunkVal dec chunk) :=
  polyAddChunkLoopVal_wf chunk 16 0 hwf

theorem polyAddChunkVal_fields (dec : PolyDecoder) (chunk : Chunk) (h16 : dec.pts.length = 16) :
    (polyAddChunkVal dec chunk).pts.length = 16 ∧
    (polyAddChunkVal dec chunk).ptsNeeded = dec.ptsNeeded ∧
    (polyAddChunkVal dec chunk).isComplete = dec.isComplete := by
  have hloop (k : Nat) (s : PolyDecoder) :
      (polyAddChunkLoopVal chunk k (16 - k) s).pts.length = s.pts.length ∧
      (polyAddChunkLoopVal chunk k (16 - k) s).ptsNeeded = s.ptsNeeded ∧
      (polyAddChunkLoopVal chunk k (16 - k) s).isComplete = s.isComplete := by
    generalize hr : 16 - k = r; clear hr
    induction r generalizing k s with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ r' ihr =>
      unfold polyAddChunkLoopVal
      have hstep : (polyAddChunkStepVal chunk k s).pts.length = s.pts.length ∧
          (polyAddChunkStepVal chunk k s).ptsNeeded = s.ptsNeeded ∧
          (polyAddChunkStepVal chunk k s).isComplete = s.isComplete := by unfold polyAddChunkStepVal; dsimp only; split <;> simp
      obtain ⟨h1, h2, h3⟩ := ihr (k + 1) (polyAddChunkStepVal chunk k s)
      exact ⟨h1.trans hstep.1, h2.trans hstep.2.1, h3.trans hstep.2.2⟩
  obtain ⟨h1, h2, h3⟩ := hloop 0 dec; exact ⟨h1.trans h16, h2, h3⟩

private theorem u16FromBeBytes_eq_shift_add_local (b0 b1 : BitVec 8) :
    u16FromBeBytes b0 b1 = (b0.zeroExtend 16 <<< 8) + b1.zeroExtend 16 := by
  unfold u16FromBeBytes; symm; apply BitVec.add_eq_or_of_and_eq_zero; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge b1 i (by omega)]

theorem polyAddChunkStepVal_split (chunk : Chunk) (i : Nat) (hi16 : i < 16) (ptsNeeded : Nat) (isComplete : Bool)
    (donePts : List SortedSetPt) (curSet : SortedSetPt) (remPts : List SortedSetPt) (hdone : donePts.length = i) :
    polyAddChunkStepVal chunk i { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ (curSet :: remPts) } =
      { ptsNeeded := ptsNeeded, isComplete := isComplete, pts := donePts ++ (addChunkBucketVal ptsNeeded chunk i curSet :: remPts) } := by
  unfold polyAddChunkStepVal addChunkBucketVal PolyDecoder.necessaryPoints
  have hmod : (chunk.index.toNat * 16 + i) % 16 = i := by omega
  have hdiv : (chunk.index.toNat * 16 + i) / 16 = chunk.index.toNat := by omega
  have hidx : BitVec.ofNat 16 ((chunk.index.toNat * 16 + i) / 16) = chunk.index := by rw [hdiv]; simp
  have hgetD_pts : (donePts ++ (curSet :: remPts)).getD i SortedSetPt.new = curSet := by subst hdone; simp [List.getD]
  have hset_pts : ∀ s', (donePts ++ (curSet :: remPts)).set i s' = donePts ++ (s' :: remPts) := by
    intro s'; subst hdone; rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  have hm0 : (i * 2) % 32 = 2 * i := by omega
  have hm1 : (i * 2 + 1) % 32 = 2 * i + 1 := by omega
  have hvec_len : chunk.data.toList.length = 32 := chunk.data.toList_length
  have hy1 : chunk.data.get ⟨(i * 2) % 32, Nat.mod_lt _ (by decide)⟩ = chunk.data.toList.getD (2 * i) 0#8 := by
    have hlt0 : 2 * i < chunk.data.toList.length := by omega
    rw [List.getD, List.getElem?_eq_getElem hlt0, Option.getD_some]; simp [List.Vector.get_eq_get_toList, hm0]
  have hy2 : chunk.data.get ⟨(i * 2 + 1) % 32, Nat.mod_lt _ (by decide)⟩ = chunk.data.toList.getD (2 * i + 1) 0#8 := by
    have hlt1 : 2 * i + 1 < chunk.data.toList.length := by omega
    rw [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some]; simp [List.Vector.get_eq_get_toList, hm1]
  dsimp only; rw [hmod, hidx, hgetD_pts, hy1, hy2, ← u16FromBeBytes_eq_shift_add_local, hdiv]; simp only [SortedSetPt.len]
  by_cases hlt_rem : i < ptsNeeded % 16 <;> (simp only [hlt_rem, ↓reduceIte]; split <;> [rw [hset_pts]; rfl])

/-! ## 3. Slice, Byte-Pair, Arithmetic, SIMD, & `CCMP` Stepping Helpers -/

theorem ptListLeBytes_snoc (xs : List Pt) (p : Pt) :
    ptListLeBytes (xs ++ [p]) = ptListLeBytes xs ++ (leBytes16 p.x.value ++ leBytes16 p.y.value) := by
  rw [ptListLeBytes_append, ptListLeBytes_cons, ptListLeBytes_nil, List.append_nil]

theorem ptListLeBytes_getElem (xs : List Pt) (k : Nat) (hk : k < xs.length) :
    ptListLeBytes xs = ptListLeBytes (xs.take k) ++ (leBytes16 (xs[k]'hk).x.value ++ leBytes16 (xs[k]'hk).y.value) ++ ptListLeBytes (xs.drop (k + 1)) := by
  have hsplit : xs = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by conv_lhs => rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  (conv_lhs => rw [hsplit]); rw [ptListLeBytes_append, ptListLeBytes_cons, ← List.append_assoc]

theorem ptListLeBytes_set (xs : List Pt) (k : Nat) (hk : k < xs.length) (p : Pt) :
    ptListLeBytes (xs.set k p) = ptListLeBytes (xs.take k) ++ (leBytes16 p.x.value ++ leBytes16 p.y.value) ++ ptListLeBytes (xs.drop (k + 1)) := by
  have hset_eq : xs.set k p = xs.take k ++ (p :: xs.drop (k + 1)) := by
    (conv_lhs => rw [← List.take_append_drop k xs])
    rw [List.set_append_right _ _ (by simp [Nat.le_of_lt hk]), List.length_take_of_le (Nat.le_of_lt hk), Nat.sub_self, List.drop_eq_getElem_cons hk, List.set_cons_zero]
  rw [hset_eq, ptListLeBytes_append, ptListLeBytes_cons, ← List.append_assoc]

theorem ptListLeBytes_insert (xs : List Pt) (ins : Nat) (p : Pt) :
    ptListLeBytes (xs.take ins ++ (p :: xs.drop ins)) = ptListLeBytes (xs.take ins) ++ (leBytes16 p.x.value ++ leBytes16 p.y.value) ++ ptListLeBytes (xs.drop ins) := by
  rw [ptListLeBytes_append, ptListLeBytes_cons, ← List.append_assoc]

theorem writeSlice_memmove_shift (xs : List Pt) (ins : Nat) (hins : ins < xs.length) (extra4 : List (BitVec 8)) (hex4 : extra4.length = 4) :
    ∃ mid4 : List (BitVec 8), mid4.length = 4 ∧
      AtomSep.Pure.writeSlice (ptListLeBytes xs ++ extra4) ((ins + 1) * 4)
        (AtomSep.Pure.readSlice (ptListLeBytes xs ++ extra4) (ins * 4) ((xs.length - ins) * 4)) =
      ptListLeBytes (xs.take ins) ++ mid4 ++ ptListLeBytes (xs.drop ins) := by
  have hbytes : ptListLeBytes xs = ptListLeBytes (xs.take ins) ++ ptListLeBytes (xs.drop ins) := by
    conv_lhs => rw [← List.take_append_drop ins xs, ptListLeBytes_append]
  set pre := ptListLeBytes (xs.take ins); set suf := ptListLeBytes (xs.drop ins)
  have hpre_len : pre.length = ins * 4 := by simp [pre, ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins)]
  have hsuf_len : suf.length = (xs.length - ins) * 4 := by simp [suf, ptListLeBytes_length]
  have hsuf_ge4 : 4 ≤ suf.length := by omega
  refine ⟨suf.take 4, by simp [List.length_take_of_le hsuf_ge4], ?_⟩
  rw [hbytes, List.append_assoc]; unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  have hread : ((pre ++ (suf ++ extra4)).drop (ins * 4)).take ((xs.length - ins) * 4) = suf := by rw [← hpre_len, List.drop_left, ← hsuf_len, List.take_left]
  have htake : (pre ++ (suf ++ extra4)).take ((ins + 1) * 4) = pre ++ suf.take 4 := by
    rw [show (ins + 1) * 4 = pre.length + 4 by omega, List.take_append, List.take_of_length_le (Nat.le_add_right pre.length 4),
      show pre.length + 4 - pre.length = 4 by omega, List.take_append_of_le_length hsuf_ge4]
  have hdrop : (pre ++ (suf ++ extra4)).drop ((ins + 1) * 4 + suf.length) = [] := by apply List.drop_eq_nil_of_le; simp [hpre_len, hsuf_len, hex4]; omega
  rw [hread, htake, hdrop, List.append_nil, List.append_assoc]

theorem entails_bupd {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q := Entails.trans h (bupd_intro Q)

structure SimdCalleeSaved (pre post : MachineRegs) : Prop where cs : CalleeSavedPreserved pre { pre with simd := post.simd }
theorem simdCalleeSaved_eq {a b : MachineRegs}
    (h8 : b.simd.v8 = a.simd.v8 := by rfl) (h9 : b.simd.v9 = a.simd.v9 := by rfl) (h10 : b.simd.v10 = a.simd.v10 := by rfl) (h11 : b.simd.v11 = a.simd.v11 := by rfl)
    (h12 : b.simd.v12 = a.simd.v12 := by rfl) (h13 : b.simd.v13 = a.simd.v13 := by rfl) (h14 : b.simd.v14 = a.simd.v14 := by rfl) (h15 : b.simd.v15 = a.simd.v15 := by rfl) :
    SimdCalleeSaved a b := ⟨by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩; all_goals simp only [h8, h9, h10, h11, h12, h13, h14, h15]⟩
theorem simdCalleeSaved_trans {a b c : MachineRegs} (h1 : SimdCalleeSaved a b) (h2 : SimdCalleeSaved b c) : SimdCalleeSaved a c :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2.cs.d8_eq.trans h1.cs.d8_eq, h2.cs.d9_eq.trans h1.cs.d9_eq,
    h2.cs.d10_eq.trans h1.cs.d10_eq, h2.cs.d11_eq.trans h1.cs.d11_eq, h2.cs.d12_eq.trans h1.cs.d12_eq, h2.cs.d13_eq.trans h1.cs.d13_eq,
    h2.cs.d14_eq.trans h1.cs.d14_eq, h2.cs.d15_eq.trans h1.cs.d15_eq⟩⟩
theorem simdCalleeSaved_of_cs {a b b' c : MachineRegs} (h1 : SimdCalleeSaved a b) (h2 : CalleeSavedPreserved b' c)
    (hb : SimdCalleeSaved b b' := by exact simdCalleeSaved_eq) : SimdCalleeSaved a c :=
  simdCalleeSaved_trans h1 (simdCalleeSaved_trans hb ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    h2.d8_eq, h2.d9_eq, h2.d10_eq, h2.d11_eq, h2.d12_eq, h2.d13_eq, h2.d14_eq, h2.d15_eq⟩⟩)

theorem readSlice_leBytes64_pair (a b : BitVec 64) : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl
theorem ldp_pair_fst (a b : BitVec 64) : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by rw [readSlice_leBytes64_pair]; simp
theorem ldp_pair_snd (a b : BitVec 64) : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by rw [readSlice_leBytes64_pair]; simp

theorem add_ofNat_bound {ptr : BitVec 64} {n1 n2 : Nat} (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) : (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2; have := (ptr + BitVec.ofNat 64 n1).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ptr.toNat + n1 < 2 ^ 64)]; omega
theorem bv_add_ofNat_add (ptr : BitVec 64) (a b : Nat) : ptr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ptr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem sortedSetSliceOwn_append (block : BitVec 64 → Nat → SepProp) (xs ys : List SortedSetPt) (p : BitVec 64) :
    SortedSetSliceOwn block p .full (xs ++ ys) = (SortedSetSliceOwn block p .full xs ∗ SortedSetSliceOwn block (p + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  induction xs generalizing p with
  | nil => simp [SortedSetSliceOwn]
  | cons x xs ih => simp only [List.cons_append, SortedSetSliceOwn, List.length_cons]; rw [ih (p + 24#64), bv_add_ofNat_add, show 24 + xs.length * 24 = (xs.length + 1) * 24 by omega, sepConj_assoc]

theorem leBytes16_append_bytes (b0 b1 : BitVec 8) : leBytes16 (b1 ++ b0) = [b0, b1] := by
  unfold leBytes16; simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append])
  · simp [hi]
  · simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega]

theorem chunk_pair_split (chunkPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (i : Nat) (hi : i < 16)
    (hlen : bs.length = 32) (hbnd : chunkPtr.toNat + 0x22 ≤ 2 ^ 64) :
    ptsTo chunkPtr dq bs = (ptsTo chunkPtr dq (bs.take (2 * i)) ∗
      ptsToU16 (chunkPtr + BitVec.ofNat 64 (2 * i)) dq (bs.getD (2 * i + 1) 0#8 ++ bs.getD (2 * i) 0#8) ∗
      ptsTo (chunkPtr + BitVec.ofNat 64 (2 * i + 2)) dq (bs.drop (2 * i + 2))) := by
  have h0 : 2 * i < bs.length := by omega
  have h1 : 2 * i + 1 < bs.length := by omega
  have hsplit : bs = bs.take (2 * i) ++ [bs[2 * i]'h0, bs[2 * i + 1]'h1] ++ bs.drop (2 * i + 2) := by
    (conv_lhs => rw [← List.take_append_drop (2 * i) bs, List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]); simp [List.append_assoc]
  rw [show bs.getD (2 * i) 0#8 = bs[2 * i]'h0 by simp [List.getD, List.getElem?_eq_getElem h0],
    show bs.getD (2 * i + 1) 0#8 = bs[2 * i + 1]'h1 by simp [List.getD, List.getElem?_eq_getElem h1]]
  (conv_lhs => rw [hsplit])
  have htake_len : (bs.take (2 * i)).length = 2 * i := List.length_take_of_le (by omega)
  have hdrop_len : (bs.drop (2 * i + 2)).length = 32 - (2 * i + 2) := by simp [hlen]
  rw [List.append_assoc, ptsTo_append (by simp [htake_len]; omega), htake_len,
    ptsTo_append (by have := add_ofNat_bound (ptr := chunkPtr) (n1 := 2 * i) (n2 := 32 - 2 * i) (by omega); simp [hdrop_len]; omega)]
  unfold ptsToU16; rw [leBytes16_append_bytes]; simp only [List.length_cons, List.length_nil, bv_add_ofNat_add]

theorem rev16_y_eq (b0 b1 : BitVec 8) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.rev16_64 (BitVec.zeroExtend 64 (b1 ++ b0))))) = u16FromBeBytes b0 b1 := by
  have htr (v : BitVec 64) : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 v)) = v.truncate 16 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hz : BitVec.zeroExtend 64 (b1 ++ b0) = 0#48 ++ b1 ++ b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
    by_cases h8 : k < 8
    · simp [h8]
    · by_cases h16 : k < 16
      · simp [h8, show k - 8 < 8 ↔ k < 16 by omega, h16]
      · simp [h8, show k - 8 < 8 ↔ k < 16 by omega, h16, BitVec.getLsbD_of_ge b1 (k - 8) (by omega)]
  rw [htr, hz, rev16_le16_eq_u16FromBeBytes]

theorem pack_sortedSetPtOwn {block : BitVec 64 → Nat → SepProp} {slotPtr bufPtr : BitVec 64} {cap : Nat} {vec : List Pt}
    (hslot24 : slotPtr.toNat + 24 ≤ 2 ^ 64) (hle : vec.length ≤ cap) (hc63 : cap < 2 ^ 63) (hc4_63 : cap * 4 < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hal2 : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64) (hc_pos : 1 ≤ cap) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 vec.length) ∗
      ptsTo bufPtr .full (ptListLeBytes vec) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (vec.length * 4)) ((cap - vec.length) * 4) ∗ block bufPtr (cap * 4)) ⊢
    SortedSetPtOwn block slotPtr .full { vec := vec } := by
  unfold SortedSetPtOwn SpqrFlatVecOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hp_len := ptListLeBytes_length vec
  simp only [show (ptListLeBytes vec).length / 4 = vec.length by rw [hp_len]; omega, show cap ≠ 0 by omega, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hslot24, hp_len, hle, hc63, hc4_63, hne, hal2, hbnd⟩ (by sep_cancel)

theorem write_pt_bytes (p : BitVec 64) (pt : Pt) :
    (ptsTo p .full (leBytes16 pt.x.value) ∗ ptsTo (p + 2#64) .full (leBytes16 pt.y.value)) = ptsTo p .full (leBytes16 pt.x.value ++ leBytes16 pt.y.value) := by
  rw [ptsTo_append (by simp [Arm64.leBytes16])]; rfl

theorem pt_focus_getElem (bufPtr : BitVec 64) (vec : List Pt) (b : Nat) (hb : b < vec.length)
    (hbnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ptsTo bufPtr .full (ptListLeBytes vec) =
      (ptsTo bufPtr .full (ptListLeBytes (vec.take b)) ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4)) .full (vec[b]'hb).x.value ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 (b * 4 + 2)) .full (vec[b]'hb).y.value ∗
        ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (vec.drop (b + 1)))) := by
  have hpre : (ptListLeBytes (vec.take b)).length = b * 4 := by rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hb)]
  have hsuf : (ptListLeBytes (vec.drop (b + 1))).length = (vec.length - (b + 1)) * 4 := by simp [ptListLeBytes_length]
  (conv_lhs => rw [ptListLeBytes_getElem vec b hb])
  rw [List.append_assoc, ptsTo_append (by simp [hpre, hsuf]; omega), hpre,
    ptsTo_append (by simp [hsuf]; omega), ptsTo_append (by simp [Arm64.leBytes16])]
  unfold ptsToU16; simp only [Arm64.leBytes16, List.length_cons, List.length_nil, List.length_append,
    bv_add_ofNat_add, show b * 4 + 4 = (b + 1) * 4 by omega, sepConj_assoc]

theorem pt_join_set (bufPtr : BitVec 64) (vec : List Pt) (b : Nat) (hb : b < vec.length) (pt : Pt)
    (hbnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    (ptsTo bufPtr .full (ptListLeBytes (vec.take b)) ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 (b * 4)) .full (leBytes16 pt.x.value) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (b * 4 + 2)) .full (leBytes16 pt.y.value)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 ((b + 1) * 4)) .full (ptListLeBytes (vec.drop (b + 1)))) =
      ptsTo bufPtr .full (ptListLeBytes (vec.set b pt)) := by
  have hpre : (ptListLeBytes (vec.take b)).length = b * 4 := by rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hb)]
  have hsuf : (ptListLeBytes (vec.drop (b + 1))).length = (vec.length - (b + 1)) * 4 := by simp [ptListLeBytes_length]
  symm; rw [ptListLeBytes_set vec b hb pt, List.append_assoc,
    ptsTo_append (by simp [hpre, hsuf, Arm64.leBytes16]; omega), hpre,
    ptsTo_append (by simp [hsuf, Arm64.leBytes16]; omega), ← write_pt_bytes]
  simp only [Arm64.leBytes16, List.length_cons, List.length_nil, List.length_append, bv_add_ofNat_add,
    show b * 4 + 4 = (b + 1) * 4 by omega, sepConj_assoc]

theorem pt_focus_last (bufPtr : BitVec 64) (vec : List Pt) (hpos : 1 ≤ vec.length)
    (hbnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ptsTo bufPtr .full (ptListLeBytes vec) =
      (ptsTo bufPtr .full (ptListLeBytes (vec.take (vec.length - 1))) ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 ((vec.length - 1) * 4)) .full (vec[vec.length - 1]'(by omega)).x.value ∗
        ptsToU16 (bufPtr + BitVec.ofNat 64 ((vec.length - 1) * 4) + 2#64) .full (vec[vec.length - 1]'(by omega)).y.value) := by
  have hpre : (ptListLeBytes (vec.take (vec.length - 1))).length = (vec.length - 1) * 4 := by
    rw [ptListLeBytes_length, List.length_take_of_le (by omega)]
  (conv_lhs => rw [ptListLeBytes_getElem vec (vec.length - 1) (by omega)])
  rw [show vec.drop (vec.length - 1 + 1) = [] by apply List.drop_eq_nil_of_le; omega,
    ptListLeBytes_nil, List.append_nil, ptsTo_append (by simp [hpre]; omega), hpre, ptsTo_append (by simp [Arm64.leBytes16])]
  unfold ptsToU16; simp [Arm64.leBytes16]

theorem pt_join_snoc (bufPtr : BitVec 64) (xs : List Pt) (pt : Pt) (hbnd : bufPtr.toNat + (xs.length + 1) * 4 ≤ 2 ^ 64) :
    (ptsTo bufPtr .full (ptListLeBytes xs) ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 (xs.length * 4)) .full (leBytes16 pt.x.value) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (xs.length * 4 + 2)) .full (leBytes16 pt.y.value))) =
      ptsTo bufPtr .full (ptListLeBytes (xs ++ [pt])) := by
  have hlen := ptListLeBytes_length xs
  symm; rw [ptListLeBytes_snoc, ptsTo_append (by simp [hlen, Arm64.leBytes16]; omega), hlen, ← write_pt_bytes, bv_add_ofNat_add]

theorem reaches_materialize_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A rest : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (A ∗ ptsTo addr .full bs ∗ rest) post) : Reaches onExit pc (A ∗ ptsToUninit addr n ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ ptsToUninit addr n ∗ rest) ⊢ (ptsToUninit addr n ∗ (A ∗ rest)))
    (Reaches.materialize_uninit addr n fun bs hbs => Reaches.mono_pre (by sep_perm : (ptsTo addr .full bs ∗ (A ∗ rest)) ⊢ (A ∗ ptsTo addr .full bs ∗ rest)) (hk bs hbs))

theorem reaches_pull_pure_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A B C D rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ rest) ⊢ (⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ rest))) (Reaches.pure_left hk)

theorem reaches_pull_exists_pure_mid4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α : Type} {A B C : SepProp}
    {P : α → Prop} {D : α → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, P x → Reaches onExit pc (A ∗ B ∗ C ∗ D x ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x : α, ⌜P x⌝ ∗ D x) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ (∃ₛ x : α, ⌜P x⌝ ∗ D x) ∗ rest) ⊢ (∃ₛ x : α, ⌜P x⌝ ∗ D x) ∗ (A ∗ B ∗ C ∗ rest)) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro x; rw [sepConj_assoc]
  exact Reaches.pure_left fun hp => Reaches.mono_pre (by sep_perm : (D x ∗ (A ∗ B ∗ C ∗ rest)) ⊢ (A ∗ B ∗ C ∗ D x ∗ rest)) (hk x hp)

theorem truncate32_zeroExtend64_u16 (u : BitVec 16) : BitVec.truncate 32 (u.zeroExtend 64) = u.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]

theorem zeroExtend32_u16_eq_iff (u v : BitVec 16) : u.zeroExtend 32 = v.zeroExtend 32 ↔ u = v := by
  refine ⟨fun h => BitVec.eq_of_toNat_eq ?_, fun h => h ▸ rfl⟩
  have ht := congrArg BitVec.toNat h
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.isLt (by decide)
  have hv : v.toNat < 2 ^ 32 := Nat.lt_trans v.isLt (by decide)
  rwa [BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at ht

theorem zeroExtend32_u16_lt_eq (u v : BitVec 16) : decide (u.zeroExtend 32 < v.zeroExtend 32) = decide (u.toNat < v.toNat) := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.isLt (by decide)
  have hv : v.toNat < 2 ^ 32 := Nat.lt_trans v.isLt (by decide)
  apply decide_eq_decide.mpr
  rw [BitVec.lt_def, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

theorem last_pt_addr_eq (bufPtr : BitVec 64) {len : Nat} (hlen1 : 1 ≤ len) :
    bufPtr + BitVec.ofNat 64 (len * 4) + 0xfffffffffffffffc#64 = bufPtr + BitVec.ofNat 64 ((len - 1) * 4) ∧
    bufPtr + BitVec.ofNat 64 (len * 4) + 0xfffffffffffffffe#64 = bufPtr + BitVec.ofNat 64 ((len - 1) * 4) + 2#64 := by
  have h1 : BitVec.ofNat 64 (len * 4) + 0xfffffffffffffffc#64 = BitVec.ofNat 64 ((len - 1) * 4) := by
    rw [show (len * 4 : Nat) = (len - 1) * 4 + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]; simp
  have h2 : BitVec.ofNat 64 (len * 4) + 0xfffffffffffffffe#64 = BitVec.ofNat 64 ((len - 1) * 4) + 2#64 := by
    rw [show (len * 4 : Nat) = (len - 1) * 4 + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  exact ⟨by rw [BitVec.add_assoc, h1], by rw [BitVec.add_assoc, BitVec.add_assoc, h2]⟩

theorem ord_cmp_w10_eq (a b : BitVec 16) :
    let ps := AtomSep.subPState (a.zeroExtend 32) (b.zeroExtend 32)
    let cset := if Arm64.ConditionHolds .HI ps then 1#64 else 0#64
    let csinv := BitVec.zeroExtend 64 (if Arm64.ConditionHolds .CS ps then BitVec.truncate 32 cset else ~~~0#32)
    (csinv &&& 0xff#64) = (if a.toNat = b.toNat then 0#64 else if b.toNat < a.toNat then 1#64 else 0xff#64) := by
  dsimp only
  have ha : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  simp only [AtomSep.conditionHolds_HI_subPState, AtomSep.conditionHolds_CS_subPState, BitVec.lt_def, BitVec.le_def,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rcases Nat.lt_trichotomy a.toNat b.toNat with hlt | heq | hgt
  · simp [show a.toNat ≠ b.toNat by omega, show ¬ (b.toNat < a.toNat) by omega, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [heq]
  · simp [hgt, show a.toNat ≠ b.toNat by omega, Nat.le_of_lt hgt]

theorem skip_cond_eq {nec len : Nat} {idx : BitVec 16} (hnec64 : nec < 2 ^ 64) (hlen64 : len < 2 ^ 64) :
    let ps1 := AtomSep.subPState (BitVec.ofNat 64 nec) (idx.zeroExtend 64)
    let ps2 := if Arm64.ConditionHolds .LS ps1 then AtomSep.subPState (BitVec.ofNat 64 len) (BitVec.ofNat 64 nec)
      else { n := false, z := false, c := false, v := false }
    Arm64.ConditionHolds .CS ps2 = decide (idx.toNat ≥ nec ∧ len ≥ nec) := by
  dsimp only; have hidx64 : idx.toNat < 2 ^ 64 := Nat.lt_trans idx.isLt (by decide)
  simp only [AtomSep.conditionHolds_LS_subPState, BitVec.le_def, BitVec.toNat_ofNat,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hnec64, Nat.mod_eq_of_lt hidx64]
  by_cases hle : nec ≤ idx.toNat
  · simp only [hle, decide_true, ↓reduceIte, AtomSep.conditionHolds_CS_subPState,
      BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnec64, Nat.mod_eq_of_lt hlen64]
    by_cases hlen_ge : nec ≤ len <;> simp [hlen_ge]
  · have : Arm64.ConditionHolds .CS { n := false, z := false, c := false, v := false } = false := rfl
    simp [hle, this]

/-- Steps `0x6c: fa499380 ccmp x28, x9, #0x0, ls` inside `polyDecoderAddChunkAtom`. -/
theorem step_atom_ccmp_6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl)
    (hcont : Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x70)
      (ctx ∗ regsOwn { rb with
        pstate := if Arm64.ConditionHolds .LS rb.pstate then
          AtomSep.subPState rb.x28 rb.x9 else { n := false, z := false, c := false, v := false } } ∗ R) post) :
    Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x6c) (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x6c
  let word := Arm64.word32OfBytesLE polyDecoderAddChunkAtom.bytes 0x6c
  let ps' : PState := if Arm64.ConditionHolds .LS rb.pstate then
    AtomSep.subPState rb.x28 rb.x9 else { n := false, z := false, c := false, v := false }
  have hw := Entails.trans hcode
    (AtomSep.ObjLink.codeAtomLoaded_word_noReloc (off := 0x6c) (by atom_decide) (by atom_decide) (by atom_decide) (by atom_decide))
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (AtomSep.sepConj_elim_left ctx _) (Entails.trans hw (AtomSep.sepConj_elim_left _ _))
  have hcode_at : ctx ⊢ AtomSep.codeAt pc (Arm64.leBytes32 word) := Entails.trans hw (AtomSep.sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign => ?_
  have hw_eq : word = 0xfa499380#32 := by dsimp [word]; atom_decide
  have hdec : Arm64.decode 0xfa499380#32 = some (.condCompareReg .W64 true (.gpr 28#5) (.gpr 9#5) 0#4 .LS) := by decide
  rw [hw_eq] at hcode_at
  have hpre : (ctx ∗ regsOwn rb ∗ R) = ((AtomSep.codeAt pc (Arm64.leBytes32 0xfa499380#32) ∗ regsOwn rb) ∗ (ctx ∗ R)) := by
    (conv_lhs => rw [AtomSep.extract_pers_eq hcode_at]); simp only [sepConj_assoc]; rw [AtomSep.sepConj_left_comm ctx (regsOwn rb)]
  have hstep : AtomSep.ReachesAt onExit pc (pc + 4#64)
      (AtomSep.codeAt pc (Arm64.leBytes32 0xfa499380#32) ∗ regsOwn rb) (regsOwn (rb.setPState ps')) := by
    refine Reaches.step_pure_instr halign hdec fun s hrun hpc hrb => ?_
    have heq : execInstPure (.condCompareReg .W64 true (.gpr 28#5) (.gpr 9#5) 0#4 .LS) s =
        ((rb.setPState ps').applyToState s).setPC (pc + 4#64) := by
      (conv_lhs => rw [← AtomSep.MachineRegs.applyToState_ofState s, hrb])
      dsimp only [execInstPure, execCondCompare]
      change (if Arm64.ConditionHolds .LS rb.pstate then
          let (_, optPs) := Arm64.evalAddSub .W64 .SUBS rb.x28 rb.x9 none
          let s1 := match optPs with | some ps => (rb.applyToState s).setPState ps | none => rb.applyToState s
          s1.advancePC
        else ((rb.applyToState s).setPState (PState.ofBits4 0#4)).advancePC) = _
      have hp0 : PState.ofBits4 0#4 = { n := false, z := false, c := false, v := false } := by decide
      rw [← AtomSep.evalAddSubNoCarry_eq, hp0]; dsimp only [AtomSep.evalAddSubNoCarry, ps']
      by_cases hls : Arm64.ConditionHolds .LS rb.pstate <;>
        simp only [hls, Bool.false_eq_true, ↓reduceIte, ← AtomSep.MachineRegs.applyToState_setPState,
          AtomSep.MachineRegs.advancePC_applyToState _ s hpc]
    generalize hrb' : rb.setPState ps' = rb' at heq ⊢
    dsimp only; rw [heq]; simp [hrun]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hpre]; refine AtomSep.ReachesAt.to_reaches (AtomSep.ReachesAt.frame (ctx ∗ R) hstep) ?_
  rw [AtomSep.sepConj_left_comm (regsOwn (rb.setPState ps')) ctx R,
    show pc + 4#64 = pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x70 by dsimp [pc]; rw [BitVec.add_assoc]; rfl]
  exact hcont

/-! ## 4. Hardware Midpoint Binary Search (`0x104..0x128`) & Interior Insert (`0x15c..0x180`) -/

theorem add_chunk_bisect_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (vec : List Pt) (targetX : BitVec 16)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl)
    (hvec65536 : vec.length ≤ 65536) (hbuf_bnd : bufPtr.toNat + vec.length * 4 ≤ 2 ^ 64) :
    ∀ (size base : Nat) (rb_cur : MachineRegs),
      1 < size → base + size ≤ vec.length → rb_cur.x8 = bufPtr → rb_cur.x9 = BitVec.ofNat 64 base →
      rb_cur.x10 = BitVec.ofNat 64 size → rb_cur.x24 = targetX.zeroExtend 64 →
      (∀ rb_done : MachineRegs, CalleeSavedPreserved rb_cur rb_done → rb_done.x8 = bufPtr →
        rb_done.x9 = BitVec.ofNat 64 (hwBisectLoop vec targetX base size) → rb_done.x14 = rb_cur.x14 →
        Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x128)
          (ctx ∗ regsOwn rb_done ∗ ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x104)
        (ctx ∗ regsOwn rb_cur ∗ ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR) postGoal := by
  intro size; induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base rb_cur h1 hbnd hx8 hx9 hx10 hx24 hdone
    set half := size / 2; set mid := base + half; set size' := size - half
    have hhalf_pos : 1 ≤ half := by omega
    have hsz'_pos : 1 ≤ size' := by omega
    have hsz'_lt : size' < size := by omega
    have hmid_lt : mid < vec.length := by omega
    have hpre_len : (ptListLeBytes (vec.take mid)).length = mid * 4 := by rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hmid_lt)]
    have hsuf_len : (ptListLeBytes (vec.drop (mid + 1))).length = (vec.length - (mid + 1)) * 4 := by rw [ptListLeBytes_length, List.length_drop]
    have hsplit_pts : ptsTo bufPtr .full (ptListLeBytes vec) =
        (ptsTo bufPtr .full (ptListLeBytes (vec.take mid)) ∗ ptsToU16 (bufPtr + BitVec.ofNat 64 (mid * 4)) .full (vec[mid]'hmid_lt).x.value ∗
          ptsToU16 (bufPtr + BitVec.ofNat 64 (mid * 4 + 2)) .full (vec[mid]'hmid_lt).y.value ∗
          ptsTo (bufPtr + BitVec.ofNat 64 ((mid + 1) * 4)) .full (ptListLeBytes (vec.drop (mid + 1)))) := by
      rw [ptListLeBytes_getElem vec mid hmid_lt]
      have h1_app := ptsTo_append (addr := bufPtr) (dq := .full)
        (bs1 := ptListLeBytes (vec.take mid) ++ (leBytes16 (vec[mid]'hmid_lt).x.value ++ leBytes16 (vec[mid]'hmid_lt).y.value))
        (bs2 := ptListLeBytes (vec.drop (mid + 1))) (by simp [hpre_len, hsuf_len]; omega)
      have h2_app := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := ptListLeBytes (vec.take mid))
        (bs2 := leBytes16 (vec[mid]'hmid_lt).x.value ++ leBytes16 (vec[mid]'hmid_lt).y.value) (by simp [hpre_len]; omega)
      have h3_app := ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (mid * 4)) (dq := .full)
        (bs1 := leBytes16 (vec[mid]'hmid_lt).x.value) (bs2 := leBytes16 (vec[mid]'hmid_lt).y.value) (by simp [Arm64.leBytes16])
      have hlen_pre4 : (ptListLeBytes (vec.take mid) ++ (leBytes16 (vec[mid]'hmid_lt).x.value ++ leBytes16 (vec[mid]'hmid_lt).y.value)).length = (mid + 1) * 4 := by
        simp [hpre_len]; omega
      rw [h1_app, hlen_pre4, h2_app, hpre_len, h3_app]
      simp only [ptsToU16, show BitVec.ofNat 64 (leBytes16 _).length = 2#64 from rfl, bv_add_ofNat_add, sepConj_assoc]
    have hlsr : (BitVec.ofNat 64 size) >>> 1 = BitVec.ofNat 64 half := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : size < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : half < 2 ^ 64)]
    have hadd_mid : BitVec.ofNat 64 half + BitVec.ofNat 64 base = BitVec.ofNat 64 mid := by rw [← BitVec.ofNat_add, show half + base = mid by omega]
    have hsub_sz : BitVec.ofNat 64 size - BitVec.ofNat 64 half = BitVec.ofNat 64 size' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlsl4 : (BitVec.ofNat 64 mid) <<< 2 = BitVec.ofNat 64 (mid * 4) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64), Nat.shiftLeft_eq, show mid * 2 ^ 2 = mid * 4 by omega, Nat.mod_eq_of_lt (by omega : mid * 4 < 2 ^ 64)]
    rw [hsplit_pts]
    have hrb_norm : rb_cur = { rb_cur with x8 := bufPtr, x9 := BitVec.ofNat 64 base, x10 := BitVec.ofNat 64 size, x24 := targetX.zeroExtend 64 } := by
      cases rb_cur; simp at hx8 hx9 hx10 hx24; subst hx8 hx9 hx10 hx24; rfl
    rw [hrb_norm]; sym_steps
    simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, decide_true, Bool.true_and, ↓reduceIte, hlsr, hadd_mid, hsub_sz, hlsl4]
    sym_steps
    have hbisect_step : hwBisectLoop vec targetX base size =
        hwBisectLoop vec targetX (if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid) size' := by
      (conv_lhs => unfold hwBisectLoop)
      have hgetD_mid : vec.getD (base + size / 2) default = vec[mid]'hmid_lt := by change vec.getD mid default = _; simp [List.getD, List.getElem?_eq_getElem hmid_lt]
      simp only [h1, ↓reduceDIte]; rw [hgetD_mid]
    set base' := if targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat then base else mid
    have hx9_eq : (if decide (targetX.zeroExtend 32 < (vec[mid]'hmid_lt).x.value.zeroExtend 32) = true then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) = BitVec.ofNat 64 base' := by
      rw [zeroExtend32_u16_lt_eq]; dsimp only [base']; by_cases hgt : targetX.toNat < (vec[mid]'hmid_lt).x.value.toNat <;> simp [hgt]
    have hbnd' : base' + size' ≤ vec.length := by dsimp only [base']; split <;> omega
    sym_branch hbr_hi
    · refine reaches_perm_from_2nd (Q_rest := ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR) ?_ (by rw [hsplit_pts]; sep_perm)
      have hsz'_gt1 : 1 < size' := by
        have hlt_bv : 1#64 < BitVec.ofNat 64 size' := by simpa using hbr_hi
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : size' < 2 ^ 64)] at hlt_bv; omega
      refine ih size' hsz'_lt base' _ hsz'_gt1 hbnd' rfl hx9_eq rfl rfl fun rb_done hcs_done hx8_done hx9_done hx14_done => ?_
      rw [← hbisect_step] at hx9_done; clear hrb_norm
      rcases hcs_done with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp_e, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      exact hdone rb_done ⟨h19, h20, h21, h22, h23, h24.trans hx24.symm, h25, h26, h27, h28, h29, hsp_e, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        hx8_done hx9_done hx14_done
    · refine reaches_perm_from_2nd (Q_rest := ptsTo bufPtr .full (ptListLeBytes vec) ∗ frameR) ?_ (by rw [hsplit_pts]; sep_perm)
      have hsz'_eq1 : size' = 1 := by
        have hnlt : ¬ (1#64 < BitVec.ofNat 64 size') := by simpa using hbr_hi
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : size' < 2 ^ 64)] at hnlt; omega
      have hbisect_end : hwBisectLoop vec targetX base size = base' := by rw [hbisect_step, hsz'_eq1]; unfold hwBisectLoop; simp
      clear hrb_norm
      exact hdone _ ⟨rfl, rfl, rfl, rfl, rfl, hx24.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (hbisect_end ▸ hx9_eq) rfl

set_option maxHeartbeats 400000 in
/-- Parametric `AllocIface` interior shift-and-insert block (`0x15c..0x180`) via `memmoveInBufSpec`. -/
theorem add_chunk_insert_15c_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (slotPtr bufPtr : BitVec 64)
    (vec : List Pt) (pt : Pt) (cap ins remP remS tgtP tgtS stackCap : Nat)
    (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hven168 : pl.veneerAt polyDecoderAddChunkAtom.id 0x168 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hslot24 : slotPtr.toNat + 24 ≤ 2 ^ 64) (hvec65536 : vec.length ≤ 65536) (hins_lt : ins < vec.length)
    (hcap_gt : vec.length < cap) (hc63 : cap < 2 ^ 63) (hc4_63 : cap * 4 < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hal2 : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64)
    (hp_le : tgtP ≤ remP) (hs_le : tgtS ≤ remS) (hx8 : rb_cur.x8 = BitVec.ofNat 64 (vec.length - ins))
    (hx21 : rb_cur.x21 = slotPtr) (hx22 : rb_cur.x22 = bufPtr + BitVec.ofNat 64 (ins * 4))
    (hx24 : rb_cur.x24 = pt.x.value.zeroExtend 64) (hx27 : rb_cur.x27.truncate 16 = pt.y.value)
    (hx28 : rb_cur.x28 = BitVec.ofNat 64 vec.length) (hsp_align : rb_cur.sp.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ rb_done : MachineRegs, rb_done.x14 = 1#64 → rb_done.x19 = rb_cur.x19 → rb_done.x20 = rb_cur.x20 →
      rb_done.x23 = rb_cur.x23 → rb_done.x24 = pt.x.value.zeroExtend 64 → rb_done.x25 = rb_cur.x25 →
      rb_done.x29 = rb_cur.x29 → rb_done.sp = rb_cur.sp → SimdCalleeSaved rb rb_done →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x40)
        (ctx ∗ regsOwn rb_done ∗ StackBelow rb_cur.sp stackCap ∗
          SortedSetPtOwn A.Block slotPtr .full { vec := vec.take ins ++ (pt :: vec.drop ins) } ∗ A.Heap tgtP tgtS ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x15c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp stackCap ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 vec.length) ∗
        ptsTo bufPtr .full (ptListLeBytes vec) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (vec.length * 4)) ((cap - vec.length) * 4) ∗
        A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR) postGoal := by
  rw [show (cap - vec.length) * 4 = 4 + (cap - (vec.length + 1)) * 4 by omega,
    ptsToUninit_add (by omega), bv_add_ofNat_add, show vec.length * 4 + 4 = (vec.length + 1) * 4 by omega]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (vec.length * 4)) 4 ∗
    (regsOwn rb_cur ∗ StackBelow rb_cur.sp stackCap ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 vec.length) ∗
      ptsTo bufPtr .full (ptListLeBytes vec) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 ((vec.length + 1) * 4)) ((cap - (vec.length + 1)) * 4) ∗
      A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR)) ?_
  refine reaches_materialize_2nd (bufPtr + BitVec.ofNat 64 (vec.length * 4)) 4 fun extra4 hex4 => ?_
  have hjoin_extra : (ptsTo bufPtr .full (ptListLeBytes vec) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (vec.length * 4)) .full extra4) =
      ptsTo bufPtr .full (ptListLeBytes vec ++ extra4) := by rw [ptsTo_append (by rw [ptListLeBytes_length, hex4]; omega), ptListLeBytes_length]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp stackCap ∗
    (ptsTo bufPtr .full (ptListLeBytes vec) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (vec.length * 4)) .full extra4) ∗
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 vec.length) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 ((vec.length + 1) * 4)) ((cap - (vec.length + 1)) * 4) ∗
      A.Block bufPtr (cap * 4) ∗ A.Heap remP remS ∗ frameR)) ?_
  rw [hjoin_extra]
  have hrb_norm : rb_cur = { rb_cur with
      x8 := BitVec.ofNat 64 (vec.length - ins), x21 := slotPtr, x22 := bufPtr + BitVec.ofNat 64 (ins * 4),
      x24 := pt.x.value.zeroExtend 64, x28 := BitVec.ofNat 64 vec.length } := by
    cases rb_cur; simp at hx8 hx21 hx22 hx24 hx28; subst hx8 hx21 hx22 hx24 hx28; rfl
  rw [hrb_norm]; have _hv168 := hven168; sym_steps
  have hlsl2 : (BitVec.ofNat 64 (vec.length - ins)) <<< 2 = BitVec.ofNat 64 ((vec.length - ins) * 4) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : vec.length - ins < 2 ^ 64), Nat.shiftLeft_eq,
      show (vec.length - ins) * 2 ^ 2 = (vec.length - ins) * 4 by omega, Nat.mod_eq_of_lt (by omega : (vec.length - ins) * 4 < 2 ^ 64)]
  have hto_lsl : (BitVec.ofNat 64 ((vec.length - ins) * 4)).toNat = (vec.length - ins) * 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (vec.length - ins) * 4 < 2 ^ 64)]
  simp only [show ins * 4 + 4 = (ins + 1) * 4 by omega,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, decide_true, hlsl2]
  have hmm_pure : bufPtr + BitVec.ofNat 64 ((ins + 1) * 4) = bufPtr + BitVec.ofNat 64 ((ins + 1) * 4) ∧
      bufPtr + BitVec.ofNat 64 (ins * 4) = bufPtr + BitVec.ofNat 64 (ins * 4) ∧
      (ins + 1) * 4 + (BitVec.ofNat 64 ((vec.length - ins) * 4)).toNat ≤ (ptListLeBytes vec).length + extra4.length ∧
      ins * 4 + (BitVec.ofNat 64 ((vec.length - ins) * 4)).toNat ≤ (ptListLeBytes vec).length + extra4.length ∧
      (BitVec.ofNat 64 ((vec.length - ins) * 4)).toNat < 2 ^ 63 ∧ bufPtr.toNat + ((ptListLeBytes vec).length + extra4.length) ≤ 2 ^ 64 ∧
      (ins + 1) * 4 + (BitVec.ofNat 64 ((vec.length - ins) * 4)).toNat ≤ (ptListLeBytes vec ++ extra4).length ∧
      ins * 4 + (BitVec.ofNat 64 ((vec.length - ins) * 4)).toNat ≤ (ptListLeBytes vec ++ extra4).length ∧
      bufPtr.toNat + (ptListLeBytes vec ++ extra4).length ≤ 2 ^ 64 := by
    rw [hto_lsl, List.length_append, ptListLeBytes_length, hex4]
    exact ⟨rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hmm := hmemmove bufPtr (ptListLeBytes vec ++ extra4) ((ins + 1) * 4) (ins * 4)
  sym_call hmm; have hsimd1 := simdCalleeSaved_of_cs hsimd ‹CalleeSavedPreserved _ _›
  refine reaches_pull_pure_5th fun _ => ?_
  obtain ⟨mid4, hmid4_len, hshift⟩ := writeSlice_memmove_shift vec ins hins_lt extra4 hex4
  rw [hto_lsl, hshift]
  have hpre_len : (ptListLeBytes (vec.take ins)).length = ins * 4 := by rw [ptListLeBytes_length, List.length_take_of_le (Nat.le_of_lt hins_lt)]
  have hsuf_len : (ptListLeBytes (vec.drop ins)).length = (vec.length - ins) * 4 := by simp [ptListLeBytes_length]
  rcases mid4 with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | _⟩⟩⟩⟩ <;> try (simp at hmid4_len)
  have hsplit3 : ptsTo bufPtr .full (ptListLeBytes (vec.take ins) ++ [m0, m1, m2, m3] ++ ptListLeBytes (vec.drop ins)) =
      (ptsTo bufPtr .full (ptListLeBytes (vec.take ins)) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full [m0, m1] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4 + 2)) .full [m2, m3] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (vec.drop ins))) := by
    rw [List.append_assoc, ptsTo_append (by simp [hpre_len, hsuf_len]; omega), hpre_len,
      ptsTo_append (by simp [hsuf_len]; omega), show ([m0, m1, m2, m3] : List (BitVec 8)) = [m0, m1] ++ [m2, m3] from rfl,
      ptsTo_append (by simp), show ([m0, m1] : List (BitVec 8)).length = 2 from rfl,
      show ([m0, m1] ++ [m2, m3] : List (BitVec 8)).length = 4 from rfl]
    simp only [bv_add_ofNat_add, show ins * 4 + 4 = (ins + 1) * 4 by omega, sepConj_assoc]
  rw [hsplit3]; sym_steps to 0x40
  clear hrb_norm
  simp only [show BitVec.truncate 16 (pt.x.value.zeroExtend 64) = pt.x.value by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]]
  rw [show BitVec.truncate 16 _ = pt.y.value from hx27, ← @BitVec.ofNat_add 64 vec.length 1]
  have hjoin_ins : (ptsTo bufPtr .full (ptListLeBytes (vec.take ins)) ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (leBytes16 pt.x.value) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4 + 2)) .full (leBytes16 pt.y.value)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (vec.drop ins))) =
      ptsTo bufPtr .full (ptListLeBytes (vec.take ins ++ (pt :: vec.drop ins))) := by
    symm
    rw [ptListLeBytes_insert, List.append_assoc,
      ptsTo_append (by simp [hpre_len, hsuf_len, Arm64.leBytes16]; omega), hpre_len,
      ptsTo_append (by simp [hsuf_len, Arm64.leBytes16]; omega), ← write_pt_bytes]
    simp only [Arm64.leBytes16, List.length_cons, List.length_nil, List.length_append,
      bv_add_ofNat_add, show ins * 4 + 4 = (ins + 1) * 4 by omega, sepConj_assoc]
  have hins_len : (vec.take ins ++ (pt :: vec.drop ins)).length = vec.length + 1 := by
    rw [List.length_append, List.length_cons, List.length_take_of_le (Nat.le_of_lt hins_lt), List.length_drop]; omega
  refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd1 simdCalleeSaved_eq)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufPtr .full (ptListLeBytes (vec.take ins)) ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4)) .full (leBytes16 pt.x.value) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (ins * 4 + 2)) .full (leBytes16 pt.y.value)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 ((ins + 1) * 4)) .full (ptListLeBytes (vec.drop ins))) ∗
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (vec.length + 1)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 ((vec.length + 1) * 4)) ((cap - (vec.length + 1)) * 4) ∗ A.Block bufPtr (cap * 4)) ∗
    A.Heap remP remS ∗ StackBelow rb_cur.sp stackCap ∗ frameR) ?_
  rw [hjoin_ins, ← hins_len, ← sepConj_assoc]
  sep_rw [pack_sortedSetPtOwn (block := A.Block) (cap := cap) (vec := vec.take ins ++ (pt :: vec.drop ins))
    hslot24 (by rw [hins_len]; omega) hc63 hc4_63 hne hal2 hbnd (by omega)]
  sep_rw [A.Heap_mono hp_le hs_le]; sep_cancel

/-- Executes the interior shift-and-insert block (`0x15c..0x180`) via `memmoveInBufSpec` and jumps to `0x40`. -/
theorem add_chunk_insert_15c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (slotPtr bufPtr : BitVec 64)
    (vec : List Pt) (pt : Pt) (cap ins remP remS tgtP tgtS stackCap allocSN deallocSN reallocSN : Nat)
    (frameR : SepProp) (rb rb_cur : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hven168 : pl.veneerAt polyDecoderAddChunkAtom.id 0x168 = none)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderAddChunkAtom pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hslot24 : slotPtr.toNat + 24 ≤ 2 ^ 64) (hvec65536 : vec.length ≤ 65536) (hins_lt : ins < vec.length)
    (hcap_gt : vec.length < cap) (hc63 : cap < 2 ^ 63) (hc4_63 : cap * 4 < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hal2 : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + cap * 4 ≤ 2 ^ 64)
    (hp_le : tgtP ≤ remP) (hs_le : tgtS ≤ remS) (hx8 : rb_cur.x8 = BitVec.ofNat 64 (vec.length - ins))
    (hx21 : rb_cur.x21 = slotPtr) (hx22 : rb_cur.x22 = bufPtr + BitVec.ofNat 64 (ins * 4))
    (hx24 : rb_cur.x24 = pt.x.value.zeroExtend 64) (hx27 : rb_cur.x27.truncate 16 = pt.y.value)
    (hx28 : rb_cur.x28 = BitVec.ofNat 64 vec.length) (hsp_align : rb_cur.sp.toNat % 16 = 0) (hsimd : SimdCalleeSaved rb rb_cur)
    (hk : ∀ rb_done : MachineRegs, rb_done.x14 = 1#64 → rb_done.x19 = rb_cur.x19 → rb_done.x20 = rb_cur.x20 →
      rb_done.x23 = rb_cur.x23 → rb_done.x24 = pt.x.value.zeroExtend 64 → rb_done.x25 = rb_cur.x25 →
      rb_done.x29 = rb_cur.x29 → rb_done.sp = rb_cur.sp → SimdCalleeSaved rb rb_done →
      Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x40)
        (ctx ∗ regsOwn rb_done ∗ StackBelow rb_cur.sp stackCap ∗
          SortedSetPtOwn m.Block slotPtr .full { vec := vec.take ins ++ (pt :: vec.drop ins) } ∗ m.Heap tgtP tgtS ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderAddChunkAtom.id + BitVec.ofNat 64 0x15c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow rb_cur.sp stackCap ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 vec.length) ∗
        ptsTo bufPtr .full (ptListLeBytes vec) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (vec.length * 4)) ((cap - vec.length) * 4) ∗
        m.Block bufPtr (cap * 4) ∗ m.Heap remP remS ∗ frameR) postGoal :=
  add_chunk_insert_15c_unified hdeps.toAllocIface slotPtr bufPtr vec pt cap ins remP remS tgtP tgtS stackCap
    frameR rb rb_cur postGoal hven168 hcode hdeps.memmove_ok hslot24 hvec65536 hins_lt hcap_gt hc63 hc4_63
    hne hal2 hbnd hp_le hs_le hx8 hx21 hx22 hx24 hx27 hx28 hsp_align hsimd hk

end LibsignalBinary.Proofs.Spqr.PolySortedSet
