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
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Pure, Slice, & Stack-Slot Bridge (`PolyNextChunkBridge`)

Shared pure cardinality/cost bounds, byte-emission lemmas, `PolyOwn`/`PointOwn` unpacking helpers,
and `PathBSlots` stack-frame partitioning for **Export 17** (`polyEncoderNextChunkAtom`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge

open Arm64
open Arm64.Obj (pageSize)
open Arm64.Process (ProcessOutcome pageAlignUp)
open Carbon (
  SepProp Dfrac Entails MachineRegs
  emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn Reaches
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  sepConj_emp sepConj_assoc sepConj_mono
  sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_sepConj
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length
  PolyOwn PointOwn PolySliceOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal polyComputeAtPhysNeed polyComputeAtSlotsCost
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  fromCompletePointsVal_length pointsToPolysVal
  pointAtVal chunkAtLoopVal pointInterpPhysNeed pointInterpSlotsNeed nextChunkPhysCost
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add ptsTo_u64_pair pointSliceOwn_focus polySliceOwn_focus pack8h
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall (interpListPhys interpListSlots)

/-! ## 1. Pure `GF(2^16)` Cardinality / Heap Ceiling & Byte-Emission Helpers -/

/-- `GF(2^16)` complete-point interpolation bound (`pt.value.length ≤ 65536`), automatically implied
whenever `physAvail ≤ MAX_MALLOC_REQ` (`20 GiB`, covering the `1 GiB` CLI heap) because
`pointInterpPhysNeed n > 25 GiB` for all `n ≥ 65537`. -/
@[expose] def PolyEncoderNextChunkBound (enc : PolyEncoder) (physAvail : Nat) : Prop :=
  (match enc.s with | .points pts => ∀ pt ∈ pts, pt.value.length ≤ 65536 | .polys _ => True) ∨
  physAvail ≤ MAX_MALLOC_REQ

theorem polyEncoderNextChunkBound_of_phys (enc : PolyEncoder) {physAvail : Nat}
    (h : physAvail ≤ MAX_MALLOC_REQ) : PolyEncoderNextChunkBound enc physAvail := Or.inr h

theorem polyEncoderNextChunkBound_of_pts {enc : PolyEncoder} (physAvail : Nat)
    (h : match enc.s with | .points pts => ∀ pt ∈ pts, pt.value.length ≤ 65536 | .polys _ => True) :
    PolyEncoderNextChunkBound enc physAvail := Or.inl h

private theorem list_mem_sum_ge {α : Type} (f : α → Nat) {x : α} {xs : List α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons _ ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem; · omega
    · have := ih hmem; omega

theorem pts_le_65536_of_bound {pts : List Point} {idx : BitVec 32} {physAvail : Nat}
    (hcost : nextChunkPhysCost { idx := idx, s := .points pts } ≤ physAvail)
    (hbnd : PolyEncoderNextChunkBound { idx := idx, s := .points pts } physAvail) :
    ∀ pt ∈ pts, pt.value.length ≤ 65536 := by
  rcases hbnd with hpts | hpa; · exact hpts
  intro pt hmem; by_contra hgt
  have hn : 65537 ≤ pt.value.length := by omega
  have hmem_sum := list_mem_sum_ge
    (fun q : Point => pointInterpPhysNeed q.value.length +
      polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed q.value.length) hmem
  have h2n_ge : ¬ (2 * pt.value.length < MMAP_THRESHOLD) := by dsimp [MMAP_THRESHOLD]; omega
  have hm1 : 2 * pt.value.length ≤ mallocPhysCost (2 * pt.value.length) := by
    unfold mallocPhysCost; simp only [h2n_ge, ↓reduceIte]; unfold Arm64.Process.pageAlignUp pageSize; omega
  have h2n1_ge : ¬ (2 * (pt.value.length + 1) < MMAP_THRESHOLD) := by dsimp [MMAP_THRESHOLD]; omega
  have hm2 : 2 * pt.value.length ≤ mallocPhysCost (2 * (pt.value.length + 1)) := by
    unfold mallocPhysCost; simp only [h2n1_ge, ↓reduceIte]; unfold Arm64.Process.pageAlignUp pageSize; omega
  have hquad : 6 * 65537 * 65537 ≤ pointInterpPhysNeed pt.value.length := by
    unfold pointInterpPhysNeed
    have hmul := Nat.mul_le_mul_left pt.value.length
      (show 6 * pt.value.length ≤ mallocPhysCost (2 * (pt.value.length + 1)) +
        2 * mallocPhysCost (2 * pt.value.length) by omega)
    have hbase := Nat.mul_le_mul hn (show 6 * 65537 ≤ 6 * pt.value.length by omega)
    omega
  dsimp only [nextChunkPhysCost] at hcost; dsimp only [MAX_MALLOC_REQ] at hpa; omega

/-- Remaining `Poly::compute_at` physical heap ceiling across `ps`. -/
@[expose] def evalListPhys (ps : List Poly) : Nat :=
  (ps.map fun p => polyComputeAtPhysNeed p.coefficients.length).sum

/-- Remaining `Poly::compute_at` VA-slot ceiling across `ps`. -/
@[expose] def evalListSlots (ps : List Poly) : Nat :=
  (ps.map fun p => polyComputeAtSlotsCost p.coefficients.length).sum

theorem evalListPhys_drop {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    evalListPhys (ps.drop i) =
      polyComputeAtPhysNeed ps[i].coefficients.length + evalListPhys (ps.drop (i + 1)) := by
  unfold evalListPhys; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem evalListSlots_drop {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    evalListSlots (ps.drop i) =
      polyComputeAtSlotsCost ps[i].coefficients.length + evalListSlots (ps.drop (i + 1)) := by
  unfold evalListSlots; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

private theorem sum_map_add_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α,
      (xs.map f).sum + (xs.map g).sum ≤ (xs.map fun x => f x + polyComputeAtPhysNeed 0 + g x).sum ∧
      (xs.map f).sum + (xs.map g).sum ≤ (xs.map fun x => f x + polyComputeAtSlotsCost 0 + g x).sum
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | _ :: xs => by
    rcases sum_map_add_le f g xs with ⟨h1, h2⟩
    simp only [List.map_cons, List.sum_cons]; exact ⟨by omega, by omega⟩

private theorem map_drop_sum_le {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    ((xs.drop i).map f).sum ≤ (xs.map f).sum := by
  conv_rhs => rw [← List.take_append_drop i xs]
  rw [List.map_append, List.sum_append]; omega

theorem points_conv_phys_le (pts : List Point) (i : Nat) :
    interpListPhys pts + evalListPhys ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt =>
        pointInterpPhysNeed pt.value.length +
        polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed pt.value.length).sum := by
  have hev : evalListPhys ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt => polyComputeAtPhysNeed pt.value.length).sum := by
    refine Nat.le_trans (map_drop_sum_le _ (pointsToPolysVal pts) i) ?_
    unfold pointsToPolysVal
    simp only [List.map_map, Function.comp_def, fromCompletePointsVal_length]; exact Nat.le_refl _
  have hsum := (sum_map_add_le (fun pt : Point => pointInterpPhysNeed pt.value.length)
    (fun pt : Point => polyComputeAtPhysNeed pt.value.length) pts).1
  unfold interpListPhys; omega

theorem points_conv_slots_le (pts : List Point) (i : Nat) :
    interpListSlots pts + evalListSlots ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt =>
        pointInterpSlotsNeed pt.value.length +
        polyComputeAtSlotsCost 0 + polyComputeAtSlotsCost pt.value.length).sum := by
  have hev : evalListSlots ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt => polyComputeAtSlotsCost pt.value.length).sum := by
    refine Nat.le_trans (map_drop_sum_le _ (pointsToPolysVal pts) i) ?_
    unfold pointsToPolysVal
    simp only [List.map_map, Function.comp_def, fromCompletePointsVal_length]; exact Nat.le_refl _
  have hsum := (sum_map_add_le (fun pt : Point => pointInterpSlotsNeed pt.value.length)
    (fun pt : Point => polyComputeAtSlotsCost pt.value.length) pts).2
  unfold interpListSlots; omega

theorem chunkAtLoopVal_step (idx16 : BitVec 16) {i rem : Nat} (hi : i < 16) (self : PolyEncoder) :
    chunkAtLoopVal idx16 i (rem + 1) self =
      let (self1, p) := pointAtVal self i idx16.toNat
      let (self2, tail) := chunkAtLoopVal idx16 (i + 1) rem self1
      (self2, (p.value >>> 8).setWidth 8 ::ᵥ p.value.setWidth 8 ::ᵥ tail) := by
  dsimp only [chunkAtLoopVal]
  rw [show (idx16.toNat * 16 + i) % 16 = i by omega, show (idx16.toNat * 16 + i) / 16 = idx16.toNat by omega]

theorem pointAtVal_polys (encIdx : BitVec 32) {polys : List Poly} (hlen : polys.length = 16)
    {i : Nat} (hi : i < 16) (idx16 : BitVec 16) :
    pointAtVal { idx := encIdx, s := .polys polys } i idx16.toNat =
      ({ idx := encIdx, s := .polys polys }, polyComputeAtVal (polys[i]'(by omega)) (GF16.new idx16)) := by
  unfold pointAtVal
  have hp : polys[i]? = some (polys[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  simp [List.getD_eq_getElem?_getD, hp, BitVec.ofNat_toNat]

theorem pointAtVal_points_lt (encIdx : BitVec 32) {pts : List Point} (hlen : pts.length = 16)
    {i : Nat} (hi : i < 16) (idx16 : BitVec 16) (hlt : idx16.toNat < (pts[i]'(by omega)).value.length) :
    pointAtVal { idx := encIdx, s := .points pts } i idx16.toNat =
      ({ idx := encIdx, s := .points pts }, (pts[i]'(by omega)).value[idx16.toNat]'hlt) := by
  unfold pointAtVal
  have hp : pts[i]? = some (pts[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  simp [List.getD_eq_getElem?_getD, hp, hlt]

theorem pointAtVal_points_ge (encIdx : BitVec 32) {pts : List Point} (hlen : pts.length = 16)
    {i : Nat} (hi : i < 16) (idx16 : BitVec 16) (hge : ¬ idx16.toNat < (pts[i]'(by omega)).value.length) :
    pointAtVal { idx := encIdx, s := .points pts } i idx16.toNat =
      ({ idx := encIdx, s := .polys (pointsToPolysVal pts) },
       polyComputeAtVal ((pointsToPolysVal pts)[i]'(by unfold pointsToPolysVal; rw [List.length_map, hlen]; omega))
         (GF16.new idx16)) := by
  unfold pointAtVal
  have hp : pts[i]? = some (pts[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hpl : (pointsToPolysVal pts)[i]? =
      some ((pointsToPolysVal pts)[i]'(by unfold pointsToPolysVal; rw [List.length_map, hlen]; omega)) :=
    List.getElem?_eq_getElem (by unfold pointsToPolysVal; rw [List.length_map, hlen]; omega)
  simp [List.getD_eq_getElem?_getD, hp, hge, hpl, BitVec.ofNat_toNat]

theorem chunkAtLoopVal_polys_fst (idx16 : BitVec 16) (encIdx : BitVec 32) {polys : List Poly}
    (hlen : polys.length = 16) : ∀ (rem i : Nat), i + rem = 16 →
      (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .polys polys }).1 = { idx := encIdx, s := .polys polys }
  | 0, _, _ => rfl
  | rem + 1, i, _ => by
    rw [chunkAtLoopVal_step idx16 (by omega), pointAtVal_polys encIdx hlen (by omega) idx16]
    exact chunkAtLoopVal_polys_fst idx16 encIdx hlen rem (i + 1) (by omega)

private theorem x0_lsb_of_trunc16 {x0 : BitVec 64} {v : BitVec 16} (hx : x0.truncate 16 = v)
    {j : Nat} (hj : j < 16) : x0.getLsbD j = v.getLsbD j := by
  have := congrArg (fun w => w.getLsbD j) hx
  simpa [BitVec.truncate_eq_setWidth, hj] using this

theorem x0_elem_of_trunc16 {x0 : BitVec 64} {v : BitVec 16} (hx : x0.truncate 16 = v)
    (j : Nat) (hj16 : j < 16 := by decide) (hj64 : j < 64 := by decide) : x0[j]'hj64 = v[j]'hj16 := by
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]; exact x0_lsb_of_trunc16 hx hj16

theorem zext64_trunc16 (idx16 : BitVec 16) :
    (BitVec.zeroExtend 64 idx16).truncate 16 = idx16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

theorem ptsTo_byte_eq (addr : BitVec 64) (b : BitVec 8) :
    ∀ {raw : BitVec 8}, (∀ k < 8, raw.getLsbD k = b.getLsbD k) →
      ptsTo addr .full [raw] = ptsTo addr .full [b] := by
  intro raw h; congr 2; exact BitVec.eq_of_getLsbD_eq fun k hk => h k hk

theorem emit_hi_orr_lsr8 {x0 : BitVec 64} {v : BitVec 16} (hx0 : x0.truncate 16 = v) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x0))) >>> 8))) = (v >>> 8).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> · simp; exact x0_elem_of_trunc16 hx0 _

theorem emit_lo_orr {x0 : BitVec 64} {v : BitVec 16} (hx0 : x0.truncate 16 = v) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 x0)))) = v.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> · simp; exact x0_elem_of_trunc16 hx0 _

theorem reaches_with_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (rb_cur : MachineRegs) → rb_cur = rb → Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := hk rb rfl

theorem reaches_rw_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre pre' : SepProp} {post : BitVec 64 → SepProp} (heq : pre = pre')
    (hk : Reaches onExit pc pre' post) : Reaches onExit pc pre post :=
  Reaches.mono_pre (Entails.of_eq heq) hk

theorem zext_w26_trunc16 (idx16 : BitVec 16) :
    (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 idx16).truncate 32)).truncate 16 = idx16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]

theorem zext16_lsl1_eq (idx16 : BitVec 16) :
    (BitVec.zeroExtend 64 idx16) <<< 1 = BitVec.ofNat 64 (2 * idx16.toNat) := by
  apply BitVec.eq_of_toNat_eq; have := idx16.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem ne32_even {i : Nat} (hi : i < 16) (h : BitVec.ofNat 64 (2 * i) = 32#64) : False := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change 2 * i = 32 at ht; omega

theorem ne32_odd {i : Nat} (hi : i < 16) (h : BitVec.ofNat 64 (2 * i) + 1#64 = 32#64) : False := by
  have ht := congrArg BitVec.toNat h
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change 2 * i + 1 = 32 at ht; omega

/-! ## 2. Slice Unpacking, Stack-Slot Partitioning, & `.rodata` Helpers -/

theorem reaches_pull_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (Reaches.pure_left hk)

theorem ptsToU32_split_u16 (addr : BitVec 64) (w : BitVec 32) :
    ptsToU32 addr .full w =
      (ptsToU16 addr .full (w.setWidth 16) ∗ ptsToU16 (addr + 2#64) .full ((w >>> 16).setWidth 16)) := by
  unfold ptsToU32 ptsToU16
  have hle : leBytes32 w = leBytes16 (w.setWidth 16) ++ leBytes16 ((w >>> 16).setWidth 16) := by
    unfold leBytes32 leBytes16
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> {
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp }
  rw [hle, ptsTo_append (by change 2 + 2 ≤ 2 ^ 64; decide)]; rfl

theorem ptsToU64_eq_u32_pad0 (addr : BitVec 64) (tag : BitVec 32) (w : BitVec 64)
    (hle : leBytes64 w = leBytes32 tag ++ leBytes32 0#32 := by decide) :
    ptsToU64 addr .full w = (ptsToU32 addr .full tag ∗ ptsTo (addr + 4#64) .full (leBytes32 0#32)) := by
  unfold ptsToU64 ptsToU32; rw [hle, ptsTo_append (by change 4 + 4 ≤ 2 ^ 64; decide)]; rfl

theorem out_buf_split_step {outVecPtr : BitVec 64} {i rem' : Nat}
    (_hbnd : outVecPtr.toNat + 32 ≤ 2 ^ 64) (hsum : i + (rem' + 1) = 16) :
    ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) =
      (ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
       ptsToUninit (outVecPtr + (BitVec.ofNat 64 (2 * i) + 1#64)) 1 ∗
       ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * (i + 1))) (2 * rem')) := by
  have ha1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := (BitVec.ofNat_add (2 * i) 1).symm
  rw [ha1, show 2 * (rem' + 1) = 1 + (1 + 2 * rem') by omega,
      ptsToUninit_add (by omega), bv_add_ofNat_add outVecPtr (2 * i) 1,
      ptsToUninit_add (by omega), bv_add_ofNat_add outVecPtr (2 * i + 1) 1,
      show 2 * i + 1 + 1 = 2 * (i + 1) by omega]

theorem out_buf_join_step {outVecPtr : BitVec 64} {prefixBs : List (BitVec 8)} {i : Nat}
    (_hbnd : outVecPtr.toNat + 32 ≤ 2 ^ 64) (hi : i < 16) (hlen : prefixBs.length = 2 * i) (b0 b1 : BitVec 8) :
    (ptsTo outVecPtr .full prefixBs ∗ ptsTo (outVecPtr + BitVec.ofNat 64 (2 * i)) .full [b0] ∗
     ptsTo (outVecPtr + (BitVec.ofNat 64 (2 * i) + 1#64)) .full [b1]) =
    ptsTo outVecPtr .full (prefixBs ++ [b0, b1]) := by
  have ha1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := (BitVec.ofNat_add (2 * i) 1).symm
  have h12 : (ptsTo (outVecPtr + BitVec.ofNat 64 (2 * i)) .full [b0] ∗
      ptsTo (outVecPtr + BitVec.ofNat 64 (2 * i + 1)) .full [b1]) =
      ptsTo (outVecPtr + BitVec.ofNat 64 (2 * i)) .full [b0, b1] := by
    rw [← bv_add_ofNat_add outVecPtr (2 * i) 1]
    exact (ptsTo_append (addr := outVecPtr + BitVec.ofNat 64 (2 * i)) (bs1 := [b0]) (bs2 := [b1])
      (by change 1 + 1 ≤ 2 ^ 64; decide)).symm
  rw [ha1, h12, ← hlen]
  exact (ptsTo_append (addr := outVecPtr) (bs1 := prefixBs) (bs2 := [b0, b1]) (by simp; omega)).symm

@[expose] def PolyUnpacked (hdrPtr : BitVec 64) (p : Poly) (cap : Nat) (bufPtr : BitVec 64)
    (bufRest : SepProp) : SepProp :=
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsTo (hdrPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 p.coefficients.length)) ∗
  ptsTo bufPtr .full (gf16ListLeBytes p.coefficients) ∗ bufRest

@[expose] def PointUnpacked (hdrPtr : BitVec 64) (pt : Point) (cap : Nat) (bufPtr : BitVec 64)
    (bufRest : SepProp) : SepProp :=
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 pt.value.length) ∗
  ptsTo bufPtr .full (gf16ListLeBytes pt.value) ∗ bufRest

theorem polySliceOwn_repack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (polys : List Poly) {i : Nat} (hi : i < polys.length) :
    (PolyOwn m.Block (base + BitVec.ofNat 64 (24 * i)) .full polys[i] ∗
     PolySliceOwn m.Block base .full (polys.take i) ∗
     PolySliceOwn m.Block (base + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ⊢
    PolySliceOwn m.Block base .full polys := by
  rw [polySliceOwn_focus m.Block base .full polys hi]; sep_perm

theorem pointSliceOwn_repack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (pts : List Point) {i : Nat} (hi : i < pts.length) :
    (PointOwn m.Block (base + BitVec.ofNat 64 (24 * i)) .full pts[i] ∗
     PointSliceOwn m.Block base .full (pts.take i) ∗
     PointSliceOwn m.Block (base + BitVec.ofNat 64 (24 * (i + 1))) .full (pts.drop (i + 1))) ⊢
    PointSliceOwn m.Block base .full pts := by
  rw [pointSliceOwn_focus m.Block base .full pts hi]; sep_perm

theorem polyOwn_expose {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (p : Poly) :
    PolyOwn m.Block hdrPtr .full p ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (bufRest : SepProp),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 2 * p.coefficients.length ≤ 2 ^ 64 ∧
          (PolyUnpacked hdrPtr p cap bufPtr bufRest ⊢ PolyOwn m.Block hdrPtr .full p)⌝ ∗
        PolyUnpacked hdrPtr p cap bufPtr bufRest := by
  have hlen_eq : (gf16ListLeBytes p.coefficients).length / 2 = p.coefficients.length := by
    rw [gf16ListLeBytes_length]; omega
  conv_lhs => unfold PolyOwn SpqrFlatVecOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  have hpair :
      (ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 p.coefficients.length)) =
      ptsTo (hdrPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 p.coefficients.length)) := by
    have ha : hdrPtr + 16#64 = (hdrPtr + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha, ← ptsTo_u64_pair]
  conv_lhs => dsimp only; rw [hlen_eq]
  apply pure_sepConj_elim_left; rintro ⟨hhdr, helem, hle, hc63, hc2_63, hne, hal2, hbuf⟩
  by_cases hc0 : cap = 0
  · subst hc0
    have hp_nil : p.coefficients = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hbs_nil : gf16ListLeBytes p.coefficients = [] := by simp [hp_nil]
    have hbnd0 : bufPtr.toNat + 2 * p.coefficients.length ≤ 2 ^ 64 := by
      rw [hp_nil]; simp; exact Nat.le_of_lt bufPtr.isLt
    have hrep : PolyUnpacked hdrPtr p 0 bufPtr emp ⊢ PolyOwn m.Block hdrPtr .full p := by
      unfold PolyOwn SpqrFlatVecOwn PolyUnpacked
      refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      dsimp only; rw [hlen_eq]
      refine pure_sepConj_intro_left ⟨hhdr, helem, hle, hc63, hc2_63, hne, hal2, hbuf⟩ ?_
      rw [← hpair, hbs_nil, ptsTo_nil]; simp only [↓reduceIte]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨hhdr, hbnd0, hrep⟩ ?_
    dsimp only [PolyUnpacked]; simp only [↓reduceIte, ← hpair, hbs_nil, ptsTo_nil]; sep_cancel
  · let bufRest : SepProp :=
      ptsToUninit (bufPtr + BitVec.ofNat 64 (p.coefficients.length * 2))
        ((cap - p.coefficients.length) * 2) ∗ m.Block bufPtr (cap * 2)
    have hrep : PolyUnpacked hdrPtr p cap bufPtr bufRest ⊢ PolyOwn m.Block hdrPtr .full p := by
      unfold PolyOwn SpqrFlatVecOwn PolyUnpacked
      refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      dsimp only [bufRest]; rw [hlen_eq]
      refine pure_sepConj_intro_left ⟨hhdr, helem, hle, hc63, hc2_63, hne, hal2, hbuf⟩ ?_
      rw [← hpair]; simp only [hc0, ↓reduceIte]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ bufRest)
    refine pure_sepConj_intro_left ⟨hhdr, by omega, hrep⟩ ?_
    dsimp only [PolyUnpacked, bufRest]; simp only [hc0, ↓reduceIte, ← hpair]; sep_cancel

theorem pointOwn_expose {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (pt : Point) :
    PointOwn m.Block hdrPtr .full pt ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (bufRest : SepProp),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 2 * pt.value.length ≤ 2 ^ 64 ∧
          (PointUnpacked hdrPtr pt cap bufPtr bufRest ⊢ PointOwn m.Block hdrPtr .full pt)⌝ ∗
        PointUnpacked hdrPtr pt cap bufPtr bufRest := by
  have hconv : PointOwn m.Block hdrPtr .full pt = PolyOwn m.Block hdrPtr .full { coefficients := pt.value } := rfl
  have hunp : ∀ cap bufPtr bufRest,
      PolyUnpacked hdrPtr { coefficients := pt.value } cap bufPtr bufRest =
      PointUnpacked hdrPtr pt cap bufPtr bufRest := fun cap bufPtr bufRest => by
    unfold PolyUnpacked PointUnpacked
    have ha : hdrPtr + 16#64 = (hdrPtr + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha, ptsTo_u64_pair]; simp only [sepConj_assoc]
  rw [hconv]
  refine Entails.trans (polyOwn_expose m hdrPtr { coefficients := pt.value }) ?_
  apply sepExists_elim; intro cap; refine Entails.trans ?_ (sepExists_intro _ cap)
  apply sepExists_elim; intro bufPtr; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  apply sepExists_elim; intro bufRest; refine Entails.trans ?_ (sepExists_intro _ bufRest)
  dsimp only; rw [hunp cap bufPtr bufRest]; exact Entails.rfl

@[expose] def PathBSlots (sp' : BitVec 64) (bs90 : List (BitVec 8)) : SepProp :=
  ptsToUninit sp' 12 ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
  ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
  ptsToUninit (sp' + 0x40#64) 8 ∗ ptsToUninit (sp' + 0x48#64) 24 ∗
  ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
  ptsToUninit (sp' + 0x70#64) 16 ∗ ptsToUninit (sp' + 0x80#64) 8 ∗ ptsTo (sp' + 0x90#64) .full bs90 ∗
  ptsToUninit (sp' + 0xc0#64) 8 ∗ ptsToUninit (sp' + 0x110#64) 8 ∗ ptsToUninit (sp' + 0x118#64) 8 ∗
  ptsToUninit (sp' + 0x120#64) 48 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗ ptsToUninit (sp' + 0x1c0#64) 8 ∗
  ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 384 ∗
  ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x508#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
  ptsToUninit (sp' + 0x518#64) 24

@[expose] def uninitChunks (sp' : BitVec 64) : Nat → List Nat → SepProp
  | _, [] => emp
  | off, sz :: rest => ptsToUninit (sp' + BitVec.ofNat 64 off) sz ∗ uninitChunks sp' (off + sz) rest

theorem ptsToUninit_eq_uninitChunks (sp' : BitVec 64) :
    ∀ (off : Nat) (szs : List Nat), off + szs.sum ≤ 0x5b0 →
      ptsToUninit (sp' + BitVec.ofNat 64 off) szs.sum = uninitChunks sp' off szs
  | _, [], _ => by simp [uninitChunks, ptsToUninit_zero]
  | off, sz :: rest, hb => by
    rw [List.sum_cons] at hb ⊢; dsimp only [uninitChunks]
    rw [ptsToUninit_add (by omega), bv_add_ofNat_add, ptsToUninit_eq_uninitChunks sp' (off + sz) rest (by omega)]

theorem pathBSlots_reclaim (sp' selfPtr idxW : BitVec 64) {bs90 : List (BitVec 8)}
    (hbs90 : bs90.length = 48) (q_d0 q_d1 q_f0 q_f1 : BitVec 128) :
    (PathBSlots sp' bs90 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
     ptsToU64 (sp' + 0xc8#64) .full idxW ∗ ptsTo (sp' + 0xd0#64) .full (leBytes128 q_d0 ++ leBytes128 q_d1) ∗
     ptsTo (sp' + 0xf0#64) .full (leBytes128 q_f0 ++ leBytes128 q_f1)) ⊢
    |==> (ptsToUninit sp' 0x1c8 ∗ ptsToUninit (sp' + 0x1e0#64) 0x350) := by
  have hd30 : ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ⊢
      |==> ptsToUninit (sp' + 0x30#64) 16 := ptsTo_uninit_of_full _ _
  have hd60 : ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ⊢
      |==> ptsToUninit (sp' + 0x60#64) 16 := ptsTo_uninit_of_full _ _
  have hd88 : ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ⊢ |==> ptsToUninit (sp' + 0x88#64) 8 :=
    ptsTo_uninit_of_full _ _
  have hd90 : ptsTo (sp' + 0x90#64) .full bs90 ⊢ |==> ptsToUninit (sp' + 0x90#64) 48 := by
    rw [← hbs90]; exact ptsTo_uninit_of_full _ _
  have hdc8 : ptsToU64 (sp' + 0xc8#64) .full idxW ⊢ |==> ptsToUninit (sp' + 0xc8#64) 8 := ptsTo_uninit_of_full _ _
  have hdd0 : ptsTo (sp' + 0xd0#64) .full (leBytes128 q_d0 ++ leBytes128 q_d1) ⊢ |==> ptsToUninit (sp' + 0xd0#64) 32 :=
    ptsTo_uninit_of_full _ _
  have hdf0 : ptsTo (sp' + 0xf0#64) .full (leBytes128 q_f0 ++ leBytes128 q_f1) ⊢ |==> ptsToUninit (sp' + 0xf0#64) 32 :=
    ptsTo_uninit_of_full _ _
  have step2 {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') :=
    Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
  let uninitRest : SepProp :=
    ptsToUninit sp' 12 ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToUninit (sp' + 0x40#64) 8 ∗ ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToUninit (sp' + 0x70#64) 16 ∗
    ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗ ptsToUninit (sp' + 0x110#64) 8 ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x120#64) 48 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗
    ptsToUninit (sp' + 0x1c0#64) 8 ∗ ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x370#64) 384 ∗ ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x508#64) 8 ∗
    ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x518#64) 24
  refine Entails.trans (by dsimp only [PathBSlots, uninitRest]; sep_perm :
    _ ⊢ (ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
      (ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
      (ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗ (ptsTo (sp' + 0x90#64) .full bs90 ∗
        (ptsToU64 (sp' + 0xc8#64) .full idxW ∗
          (ptsTo (sp' + 0xd0#64) .full (leBytes128 q_d0 ++ leBytes128 q_d1) ∗
           ptsTo (sp' + 0xf0#64) .full (leBytes128 q_f0 ++ leBytes128 q_f1))))))) ∗ uninitRest) ?_
  refine Entails.trans (step2 (step2 hd30 (step2 hd60 (step2 hd88 (step2 hd90 (step2 hdc8 (step2 hdd0 hdf0))))))
    (bupd_intro uninitRest)) ?_
  apply bupd_mono
  have hlo : ptsToUninit sp' 0x1c8 =
      uninitChunks sp' 0 [12, 4, 24, 8, 16, 8, 24, 16, 16, 8, 8, 48, 8, 8, 32, 32, 8, 8, 48, 112, 8] := by
    simpa using ptsToUninit_eq_uninitChunks sp' 0
      [12, 4, 24, 8, 16, 8, 24, 16, 16, 8, 8, 48, 8, 8, 32, 32, 8, 8, 48, 112, 8] (by decide)
  have hhi : ptsToUninit (sp' + 0x1e0#64) 0x350 =
      uninitChunks sp' 0x1e0 [384, 16, 384, 24, 8, 8, 24] := by
    simpa using ptsToUninit_eq_uninitChunks sp' 0x1e0 [384, 16, 384, 24, 8, 8, 24] (by decide)
  rw [hlo, hhi]; dsimp only [uninitRest, uninitChunks]
  simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp]; sep_perm


end LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge
