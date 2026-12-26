/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Polynomial Drop-Glue Placement & Slot Reclamation Helpers (`LibsignalBinary.Proofs.Spqr.PolyDropBase`)

Shared placement predicates, persistent `.text` bundle, deallocation-ready slot/slice invariants,
and header reclamation helpers for `PolyDrop16` and `PolyDrop`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDropBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  bupd_intro bupd_mono bupd_frame_r bupd_frame_l bupd_sepConj
  ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Poly Point SortedSetPt)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlDeallocNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  gf16ListLeBytes ptListLeBytes
  PolyOwn PointOwn SortedSetPtOwn
  PolySliceOwn PointSliceOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGluePolyEncoderAtom
  dropGlueSortedSet16Atom dropGlueProtoPolyEncoderAtom
  reclaim_flatVec_buf_gen reclaim_byteVec_buf_gen
)

/-! ## 1. Placement & Persistent Code Bundle -/

/-- Veneer-absence invariants for the four polynomial drop-glue code atoms. -/
structure SpqrDropPlacement (pl : LinkPlacement) : Prop where
  ven_poly16 : ∀ off ∈ [0x24, 0x3c, 0x54, 0x6c, 0x84, 0x9c, 0xb4, 0xcc,
      0xe4, 0xfc, 0x114, 0x12c, 0x144, 0x15c, 0x174, 0x194],
    pl.veneerAt dropGluePoly16Atom.id off = none := by decide
  ven_poly_enc : pl.veneerAt dropGluePolyEncoderAtom.id 0x04 = none := by decide
  ven_sorted16 : ∀ off ∈ [0x24, 0x3c, 0x54, 0x6c, 0x84, 0x9c, 0xb4, 0xcc,
      0xe4, 0xfc, 0x114, 0x12c, 0x144, 0x15c, 0x174, 0x194],
    pl.veneerAt dropGlueSortedSet16Atom.id off = none := by decide
  ven_proto_enc : ∀ off ∈ [0x40, 0x60, 0x90, 0xbc],
    pl.veneerAt dropGlueProtoPolyEncoderAtom.id off = none := by decide

/-- Persistent `.text` bundle for the four polynomial drop glues. -/
@[expose] def SpqrDropCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded dropGluePoly16Atom pl ∗
  CodeAtomLoaded dropGluePolyEncoderAtom pl ∗
  CodeAtomLoaded dropGlueSortedSet16Atom pl ∗
  CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl

instance instSepPersistentSpqrDropCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrDropCodeCtx pl) := by
  unfold SpqrDropCodeCtx
  infer_instance

/-! ## 2. Deallocation-Ready Slot & Slice Helpers -/

/-- Contiguous slice of `SpqrFlatVecOwn` (`24` B stride), unifying `PolySliceOwn`, `PointSliceOwn`,
and `SortedSetSliceOwn`. -/
@[expose] def FlatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (basePtr : BitVec 64) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | bs :: rest =>
    SpqrFlatVecOwn block elemSize elemAlign basePtr .full bs ∗
    FlatVecSliceOwn block elemSize elemAlign (basePtr + 24#64) rest

theorem polySliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys =
      FlatVecSliceOwn block 2 2 basePtr (polys.map fun p => gf16ListLeBytes p.coefficients) := by
  induction polys generalizing basePtr with
  | nil => rfl
  | cons p ps ih =>
    simp only [PolySliceOwn, List.map_cons, FlatVecSliceOwn, PolyOwn, ih (basePtr + 24#64)]

theorem pointSliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts =
      FlatVecSliceOwn block 2 2 basePtr (pts.map fun p => gf16ListLeBytes p.value) := by
  induction pts generalizing basePtr with
  | nil => rfl
  | cons p ps ih =>
    simp only [PointSliceOwn, List.map_cons, FlatVecSliceOwn, PointOwn, ih (basePtr + 24#64)]

theorem sortedSetSliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (sets : List SortedSetPt) :
    SortedSetSliceOwn block basePtr .full sets =
      FlatVecSliceOwn block 4 2 basePtr (sets.map fun s => ptListLeBytes s.vec) := by
  induction sets generalizing basePtr with
  | nil => rfl
  | cons s ss ih =>
    simp only [SortedSetSliceOwn, List.map_cons, FlatVecSliceOwn, SortedSetPtOwn, ih (basePtr + 24#64)]

/-- Single 24-byte `Vec` header whose heap buffer has already been reclaimed to `ptsToUninit`. -/
def DropSlotReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
    ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full lenWord ∗
    (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize))

/-- `n` contiguous `DropSlotReady` headers starting at `basePtr` (`24` B stride). -/
def DropSliceReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => DropSlotReady block elemSize basePtr ∗ DropSliceReady block elemSize (basePtr + 24#64) n

/-- Lift a `MallocngIface` `__rust_dealloc` contract to refund-free `unifiedRdlDeallocNoRefundSpec`. -/
theorem dealloc_noRefund_of_mallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) {deallocSN : Nat}
    (hdealloc : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec m.Heap m.Block ptr req phys slots deallocSN) :=
  fun ptr req phys slots =>
    AbiCallOk.conseq
      (spec := freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)
      (Nat.le_refl _) (fun _ => Entails.rfl)
      (fun _ _ => m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
      (hdealloc ptr req phys slots)

theorem flatVecOwn_to_dropSlotReady_gen (block : BitVec 64 → Nat → SepProp)
    {elemSize elemAlign : Nat} {hdrPtr : BitVec 64} {bs : List (BitVec 8)} :
    SpqrFlatVecOwn block elemSize elemAlign hdrPtr .full bs ⊢
      |==> DropSlotReady block elemSize hdrPtr := by
  unfold SpqrFlatVecOwn DropSlotReady
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left
  rintro ⟨hhdr, helem, hle, hcap63, hreq63, hne, _, _⟩
  by_cases hcap0 : cap = 0
  · subst hcap0
    simp only [↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (bs.length / elemSize)))
    simp only [↓reduceIte]
    exact pure_sepConj_intro_left ⟨hhdr, hcap63, hreq63, hne⟩ Entails.rfl
  · simp only [hcap0, ↓reduceIte]
    have hrec := reclaim_flatVec_buf_gen (bufPtr := bufPtr) block helem hle hreq63
    have hframe3 :
        ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (bs.length / elemSize))) ∗
          (ptsTo bufPtr .full bs ∗
            (ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length / elemSize * elemSize))
              ((cap - bs.length / elemSize) * elemSize) ∗
              block bufPtr (cap * elemSize)))) ⊢
        |==> ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (bs.length / elemSize))) ∗
          (ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize))) :=
      Entails.trans (sepConj_mono_right _ hrec) (bupd_frame_l _ _)
    refine Entails.trans (by sep_perm) (Entails.trans hframe3 (bupd_mono ?_))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (bs.length / elemSize)))
    simp only [hcap0, ↓reduceIte]
    refine pure_sepConj_intro_left ⟨hhdr, hcap63, hreq63, hne⟩ ?_
    sep_perm

theorem flatVecOwn_to_dropSlotReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {elemSize elemAlign : Nat} {hdrPtr : BitVec 64}
    {bs : List (BitVec 8)} :
    SpqrFlatVecOwn m.Block elemSize elemAlign hdrPtr .full bs ⊢
      |==> DropSlotReady m.Block elemSize hdrPtr :=
  flatVecOwn_to_dropSlotReady_gen m.Block

theorem flatVecSliceOwn_to_dropSliceReady_gen (block : BitVec 64 → Nat → SepProp)
    {elemSize elemAlign : Nat} :
    ∀ (basePtr : BitVec 64) (bss : List (List (BitVec 8))),
      FlatVecSliceOwn block elemSize elemAlign basePtr bss ⊢
        |==> DropSliceReady block elemSize basePtr bss.length
  | _, [] => by
    simp only [FlatVecSliceOwn, List.length_nil, DropSliceReady]
    exact bupd_intro _
  | basePtr, _ :: rest => by
    simp only [FlatVecSliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans
      (sepConj_mono_left _ (flatVecOwn_to_dropSlotReady_gen block))
      (Entails.trans
        (sepConj_mono_right _ (flatVecSliceOwn_to_dropSliceReady_gen block (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem flatVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {elemSize elemAlign : Nat} :
    ∀ (basePtr : BitVec 64) (bss : List (List (BitVec 8))),
      FlatVecSliceOwn m.Block elemSize elemAlign basePtr bss ⊢
        |==> DropSliceReady m.Block elemSize basePtr bss.length :=
  flatVecSliceOwn_to_dropSliceReady_gen m.Block

theorem byteVecOwn_to_dropSlotReady_gen (block : BitVec 64 → Nat → SepProp)
    {hdrPtr : BitVec 64} {bs : List (BitVec 8)} :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      |==> DropSlotReady block 1 hdrPtr := by
  unfold SpqrByteVecOwn DropSlotReady
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left
  rintro ⟨hhdr, hle, hcap63, hne, _⟩
  by_cases hcap0 : cap = 0
  · subst hcap0
    simp only [↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
    simp only [↓reduceIte, Nat.zero_mul]
    exact pure_sepConj_intro_left ⟨hhdr, hcap63, hcap63, hne⟩ Entails.rfl
  · simp only [hcap0, ↓reduceIte]
    have hrec := reclaim_byteVec_buf_gen (bufPtr := bufPtr) block hle hcap63
    have hframe3 :
        ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
          (ptsTo bufPtr .full bs ∗
            (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              block bufPtr cap))) ⊢
        |==> ((ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
          (ptsToUninit bufPtr cap ∗ block bufPtr cap)) :=
      Entails.trans (sepConj_mono_right _ hrec) (bupd_frame_l _ _)
    refine Entails.trans (by sep_perm) (Entails.trans hframe3 (bupd_mono ?_))
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
    simp only [hcap0, ↓reduceIte, Nat.mul_one]
    refine pure_sepConj_intro_left ⟨hhdr, hcap63, hcap63, hne⟩ ?_
    sep_perm

theorem byteVecOwn_to_dropSlotReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {hdrPtr : BitVec 64} {bs : List (BitVec 8)} :
    SpqrByteVecOwn m.Block hdrPtr .full bs ⊢
      |==> DropSlotReady m.Block 1 hdrPtr :=
  byteVecOwn_to_dropSlotReady_gen m.Block

theorem byteVecSliceOwn_to_dropSliceReady_gen (block : BitVec 64 → Nat → SepProp) :
    ∀ (basePtr : BitVec 64) (vecs : List (List (BitVec 8))),
      SpqrByteVecSliceOwn block basePtr .full vecs ⊢
        |==> DropSliceReady block 1 basePtr vecs.length
  | _, [] => by
    simp only [SpqrByteVecSliceOwn, List.length_nil, DropSliceReady]
    exact bupd_intro _
  | basePtr, _ :: rest => by
    simp only [SpqrByteVecSliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans
      (sepConj_mono_left _ (byteVecOwn_to_dropSlotReady_gen block))
      (Entails.trans
        (sepConj_mono_right _ (byteVecSliceOwn_to_dropSliceReady_gen block (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem byteVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    ∀ (basePtr : BitVec 64) (vecs : List (List (BitVec 8))),
      SpqrByteVecSliceOwn m.Block basePtr .full vecs ⊢
        |==> DropSliceReady m.Block 1 basePtr vecs.length :=
  byteVecSliceOwn_to_dropSliceReady_gen m.Block

/-! ## 3. Header Reclamation & Register/Shift Helpers -/

theorem hdr24_to_uninit (ptr w0 w1 w2 : BitVec 64) (_hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2) ⊢
      |==> ptsToUninit ptr 24 := by
  have hu0 : ptsToU64 ptr .full w0 ⊢ |==> ptsToUninit ptr 8 :=
    ptsTo_uninit_of_full ptr (leBytes64 w0)
  have hu1 : ptsToU64 (ptr + 8#64) .full w1 ⊢ |==> ptsToUninit (ptr + 8#64) 8 :=
    ptsTo_uninit_of_full (ptr + 8#64) (leBytes64 w1)
  have hu2 : ptsToU64 (ptr + 16#64) .full w2 ⊢ |==> ptsToUninit (ptr + 16#64) 8 :=
    ptsTo_uninit_of_full (ptr + 16#64) (leBytes64 w2)
  have h012 :
      (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2) ⊢
        |==> (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 16#64) 8) :=
    Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu1)
        (Entails.trans (sepConj_mono_right _ hu2) (bupd_sepConj _ _)))) (bupd_sepConj _ _))
  refine Entails.trans h012 (bupd_mono ?_)
  have ha16 : ptr + 16#64 = (ptr + 8#64) + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
  have ha8 : ptr + 8#64 = ptr + BitVec.ofNat 64 8 := rfl
  rw [ha16, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
    ha8, ← ptsToUninit_add (by decide : 8 + (8 + 8) ≤ 2 ^ 64)]
  exact Entails.rfl

theorem reclaim_slot_into_prefix (basePtr slotPtr w0 w1 w2 : BitVec 64)
    (off : Nat) (R : SepProp)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off)
    (hbnd : basePtr.toNat + (off + 24) ≤ 2 ^ 64) :
    (ptsToUninit basePtr off ∗
      (ptsToU64 slotPtr .full w0 ∗ ptsToU64 (slotPtr + 8#64) .full w1 ∗
        ptsToU64 (slotPtr + 16#64) .full w2) ∗ R) ⊢
      |==> (ptsToUninit basePtr (off + 24) ∗ R) := by
  have hslot_bnd : slotPtr.toNat + 24 ≤ 2 ^ 64 := by
    subst hslot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 :
      (ptsToUninit basePtr off ∗
        (ptsToU64 slotPtr .full w0 ∗ ptsToU64 (slotPtr + 8#64) .full w1 ∗
          ptsToU64 (slotPtr + 16#64) .full w2) ∗ R) ⊢
      |==> (ptsToUninit basePtr off ∗ ptsToUninit slotPtr 24 ∗ R) :=
    Entails.trans
      (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (hdr24_to_uninit slotPtr w0 w1 w2 hslot_bnd))
        (bupd_frame_r _ R)))
      (bupd_frame_l _ _)
  refine Entails.trans h1 (bupd_mono ?_)
  subst hslot
  rw [← sepConj_assoc, ← ptsToUninit_add (by omega : off + 24 ≤ 2 ^ 64)]
  exact Entails.rfl

theorem merge_slot_uninit (basePtr slotPtr w0 w1 w2 : BitVec 64)
    (off nextOff : Nat)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off)
    (hnext : off + 24 = nextOff)
    (hbnd : basePtr.toNat + nextOff ≤ 2 ^ 64) :
    (ptsToUninit basePtr off ∗
      ptsToU64 slotPtr .full w0 ∗ ptsToU64 (slotPtr + 8#64) .full w1 ∗
      ptsToU64 (slotPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit basePtr nextOff := by
  subst hnext
  have h := reclaim_slot_into_prefix basePtr slotPtr w0 w1 w2 off emp hslot hbnd
  refine Entails.trans (by sep_perm) (Entails.trans h (bupd_mono ?_))
  sep_perm

theorem reaches_bupd_after {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc Q post) (hbupd : P ⊢ |==> Q) :
    Reaches onExit pc P post :=
  Reaches.bupd_left hbupd hreach

theorem join_slot_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_frame rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hcs : CalleeSavedPreserved rb_frame rb_cur)
    (hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit pc (ctx ∗ regsOwn rb_next ∗ Q_rest) post)
    (hbupd : P_rest ⊢ |==> Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_cur ∗ Q_rest) ?_ (hnext rb_cur hcs)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest : SepProp} (Q_rest : SepProp)
    {post : BitVec 64 → SepProp}
    (hbupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_cur ∗ Q_rest) ?_ hreach
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem dropSliceReady_zero (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (basePtr : BitVec 64) :
    DropSliceReady block elemSize basePtr 0 = emp := by
  unfold DropSliceReady
  rfl

theorem unpack_dropSlotReady {onExit : ProcessOutcome → Prop} {pc slotPtr : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {A R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      slotPtr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → cap * elemSize < 2 ^ 63 → bufPtr ≠ 0#64 →
      Reaches onExit pc
        (A ∗ (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full lenWord) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) ∗
          R) post) :
    Reaches onExit pc (A ∗ DropSlotReady block elemSize slotPtr ∗ R) post := by
  have hfront : (A ∗ DropSlotReady block elemSize slotPtr ∗ R) =
      (DropSlotReady block elemSize slotPtr ∗ (A ∗ R)) := by sep_perm
  rw [hfront]
  unfold DropSlotReady
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun bufPtr => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun lenWord => ?_
  have hpure :
      ((⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
        ptsToU64 (slotPtr + 16#64) .full lenWord ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize))) ∗
        (A ∗ R)) =
      (⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        (A ∗ (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full lenWord) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) ∗
          R)) := by sep_perm
  rw [hpure]
  exact Reaches.pure_left fun ⟨h24, hc, hr, hne⟩ => hk cap bufPtr lenWord h24 hc hr hne

theorem unpack_dropSlotReady5 {onExit : ProcessOutcome → Prop} {pc slotPtr : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {elemSize rem : Nat}
    {A1 A2 A3 A4 R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      slotPtr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → cap * elemSize < 2 ^ 63 → bufPtr ≠ 0#64 →
      Reaches onExit pc
        (A1 ∗ A2 ∗ A3 ∗ A4 ∗
          ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full lenWord ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) ∗
          DropSliceReady block elemSize (slotPtr + 24#64) rem ∗
          R) post) :
    Reaches onExit pc
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ DropSliceReady block elemSize slotPtr (rem + 1) ∗ R) post := by
  unfold DropSliceReady
  have hperm :
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗
        (DropSlotReady block elemSize slotPtr ∗ DropSliceReady block elemSize (slotPtr + 24#64) rem) ∗ R) =
      ((A1 ∗ A2 ∗ A3 ∗ A4) ∗ DropSlotReady block elemSize slotPtr ∗
        (DropSliceReady block elemSize (slotPtr + 24#64) rem ∗ R)) := by
    sep_perm
  rw [hperm]
  refine unpack_dropSlotReady fun cap bufPtr lenWord h24 hc hr hne => ?_
  refine Reaches.mono_pre (by sep_perm) (hk cap bufPtr lenWord h24 hc hr hne)

theorem pair_u32_pad4_to_uninit8 (ptr : BitVec 64) (w : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) (_hbnd : ptr.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) ⊢ |==> ptsToUninit ptr 8 := by
  have hu0 : ptsToU32 ptr .full w ⊢ |==> ptsToUninit ptr 4 :=
    ptsTo_uninit_of_full ptr (leBytes32 w)
  have hu1 : ptsTo (ptr + 4#64) .full pad ⊢ |==> ptsToUninit (ptr + 4#64) 4 := by
    simpa [hpad] using ptsTo_uninit_of_full (ptr + 4#64) pad
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ hu1) (bupd_sepConj _ _)))
    (bupd_mono ?_)
  have ha4 : ptr + 4#64 = ptr + BitVec.ofNat 64 4 := rfl
  rw [ha4, ← ptsToUninit_add (by decide : 4 + 4 ≤ 2 ^ 64)]
  exact Entails.rfl

theorem proto_hdr56_to_uninit (pbPtr c1 b1 l1 c2 b2 l2 : BitVec 64)
    (idx : BitVec 32) (pad : List (BitVec 8))
    (hpad : pad.length = 4) (hbnd : pbPtr.toNat + 0x38 ≤ 2 ^ 64) :
    ((ptsToU64 pbPtr .full c1 ∗ ptsToU64 (pbPtr + 8#64) .full b1 ∗
        ptsToU64 (pbPtr + 16#64) .full l1) ∗
      (ptsToU64 (pbPtr + 0x18#64) .full c2 ∗ ptsToU64 (pbPtr + 0x20#64) .full b2 ∗
        ptsToU64 (pbPtr + 0x28#64) .full l2) ∗
      (ptsToU32 (pbPtr + 0x30#64) .full idx ∗ ptsTo (pbPtr + 0x34#64) .full pad)) ⊢
      |==> ptsToUninit pbPtr 0x38 := by
  have hbnd1 : pbPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hbnd2 : (pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hbnd3 : (pbPtr + 0x30#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x30#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hu1 := hdr24_to_uninit pbPtr c1 b1 l1 hbnd1
  have hu2 := hdr24_to_uninit (pbPtr + 0x18#64) c2 b2 l2 hbnd2
  have ha20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha20, ha28] at hu2
  have hu3 := pair_u32_pad4_to_uninit8 (pbPtr + 0x30#64) idx pad hpad hbnd3
  have ha34 : (pbPtr + 0x30#64) + 4#64 = pbPtr + 0x34#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha34] at hu3
  have h123 := Entails.trans (sepConj_mono_left _ hu1)
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu2)
      (Entails.trans (sepConj_mono_right _ hu3) (bupd_sepConj _ _)))) (bupd_sepConj _ _))
  refine Entails.trans h123 (bupd_mono ?_)
  have ha30 : pbPtr + 0x30#64 = (pbPtr + 0x18#64) + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc]; rfl
  have ha18 : pbPtr + 0x18#64 = pbPtr + BitVec.ofNat 64 24 := rfl
  rw [ha30, ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64),
    ha18, ← ptsToUninit_add (by decide : 24 + (24 + 8) ≤ 2 ^ 64)]
  exact Entails.rfl

theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht
    exact ht
  · rintro rfl; rfl

theorem callee_saved_regs_eq {rb rb' : MachineRegs} (h : CalleeSavedPreserved rb rb') :
    { rb' with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
               x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } = rb' := by
  cases rb'; cases h; simp_all

theorem cs_trans {a b c : MachineRegs}
    (h1 : CalleeSavedPreserved a b) (h2 : CalleeSavedPreserved b c) :
    CalleeSavedPreserved a c := by
  cases h1; cases h2; constructor <;> simp_all

theorem lsl1_cap_toNat {cap : Nat} (hreq : cap * 2 < 2 ^ 63) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then
      BitVec.ofNat 64 cap >>> 63
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then
      (BitVec.ofNat 64 cap).sshiftRight 63
     else
      (BitVec.ofNat 64 cap <<< 1) &&& 0xfffffffffffffffe#64).toNat = cap * 2 := by
  change ((BitVec.ofNat 64 cap <<< 1) &&& 0xfffffffffffffffe#64).toNat = cap * 2
  have hand : ∀ x : BitVec 64, ((x <<< 1) &&& 0xfffffffffffffffe#64) = (x <<< 1) := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hm : (0xfffffffffffffffe#64).getLsbD k = true := by
        have hall : ∀ i : Fin 64, i.val ≠ 0 → (0xfffffffffffffffe#64).getLsbD i.val = true := by decide
        exact hall ⟨k, hk⟩ hk0
      rw [hm, Bool.and_true]
  rw [hand, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap * 2 ^ 1 < 2 ^ 64)]
  omega

theorem lsl2_cap_toNat {cap : Nat} (hreq : cap * 4 < 2 ^ 63) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then
      BitVec.ofNat 64 cap >>> 62
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then
      (BitVec.ofNat 64 cap).sshiftRight 62
     else
      (BitVec.ofNat 64 cap <<< 2) &&& 0xfffffffffffffffc#64).toNat = cap * 4 := by
  change ((BitVec.ofNat 64 cap <<< 2) &&& 0xfffffffffffffffc#64).toNat = cap * 4
  have hand : ∀ x : BitVec 64, ((x <<< 2) &&& 0xfffffffffffffffc#64) = (x <<< 2) := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hk2 : k = 0 ∨ k = 1
    · rcases hk2 with rfl | rfl <;> rfl
    · have hm : (0xfffffffffffffffc#64).getLsbD k = true := by
        have hall : ∀ i : Fin 64, ¬ (i.val = 0 ∨ i.val = 1) →
            (0xfffffffffffffffc#64).getLsbD i.val = true := by decide
        exact hall ⟨k, hk⟩ hk2
      rw [hm, Bool.and_true]
  rw [hand, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap * 2 ^ 2 < 2 ^ 64)]
  omega

theorem mul24_cap_toNat {cap : Nat} (hreq : cap * 24 < 2 ^ 63) :
    (let x8_3 := BitVec.ofNat 64 cap +
        (if (ShiftType.LSL == ShiftType.LSL) = true then BitVec.ofNat 64 cap <<< 1
         else if (ShiftType.LSL == ShiftType.LSR) = true then BitVec.ofNat 64 cap >>> 1
         else if (ShiftType.LSL == ShiftType.ASR) = true then (BitVec.ofNat 64 cap).sshiftRight 1
         else (BitVec.ofNat 64 cap).rotateRight 1)
     if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then
       x8_3 >>> 61
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then
       x8_3.sshiftRight 61
     else
       (x8_3 <<< 3) &&& 0xfffffffffffffff8#64).toNat = cap * 24 := by
  change (((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) &&&
    0xfffffffffffffff8#64).toNat = cap * 24
  have hand : ∀ x : BitVec 64, ((x <<< 3) &&& 0xfffffffffffffff8#64) = (x <<< 3) := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hk3 : k = 0 ∨ k = 1 ∨ k = 2
    · rcases hk3 with rfl | rfl | rfl <;> rfl
    · have hm : (0xfffffffffffffff8#64).getLsbD k = true := by
        have hall : ∀ i : Fin 64, ¬ (i.val = 0 ∨ i.val = 1 ∨ i.val = 2) →
            (0xfffffffffffffff8#64).getLsbD i.val = true := by decide
        exact hall ⟨k, hk⟩ hk3
      rw [hm, Bool.and_true]
  rw [hand, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap + cap * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (cap + cap * 2 ^ 1) * 2 ^ 3 < 2 ^ 64)]
  omega

end LibsignalBinary.Proofs.Spqr.PolyDropBase
