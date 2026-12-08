/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows30
import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows34
import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows36
import VerifiedLibraries.RustStd
import ProofLib.VDec.IR.Tactics

set_option autoImplicit false

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` VDec Basis Dispatch & Precomputed Tables (`PolyNextChunkVDecTables`)

Proves `B52..B79`, `B83..B97`, `B100..B103` of `spqrPolyNextChunkIR`:
- Dispatches on `n = ys.length`:
  - `n = 0`: `B52 → B62 → B79 → B98`.
  - `n ∈ {1, 3, 5, 30, 34, 36}`: builds `completeBasisPolys (enumeratePts 0 ys)` and allocates the
    `2 * n`-byte accumulator buffer, converging at `B104`.
  - `n ∉ {0, 1, 3, 5, 30, 34, 36}`: dispatches to general Lagrange basis construction `B80`.
-/

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  emp_sepConj sepConj_emp
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  pure_sepConj_intro_left sepExists_intro pers_dup
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.Pure (
  leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_extract_slice)
open VDec.IR (IRReaches Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly PolyEncoder constPolysToPolys)
open CryptoVerification.SpqrV1.Poly.NextChunk (cp30Polys cp34Polys cp36Polys)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (cp1Polys cp3Polys cp5Polys
  completeBasisPolys enumeratePts_length pointInterpPhysNeed pointInterpSlotsNeed)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (pnIR pnCallees pnRetPost pnTailPost
  pnCallees_alloc pnCallees_noAlloc
  pnCallees_symAddr_24 pnCallees_symAddr_25 pnCallees_symAddr_26 pnCallees_symAddr_27
  SimdRegsOk simdRegsOk_fmov
  bv_add_ofNat_add ptsTo_u64_pair polySliceOwn_append)
open LibsignalBinary.Generated.Spqr (
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom)

abbrev atom191 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom
abbrev atom192 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom
abbrev atom193 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
abbrev atom194 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom

/-! ## 1. Budget Splits, Spatial Helpers, & RODATA Table Lemmas -/

@[expose] def basisMaxPhysCost (n : Nat) : Nat :=
  mallocPhysCost (4 * n) + mallocPhysCost (24 * n) + mallocPhysCost (2 * n) +
    n * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n))

@[expose] def basisMaxSlotsCost (n : Nat) : Nat :=
  mallocSlotsCost (4 * n) + mallocSlotsCost (24 * n) + mallocSlotsCost (2 * n) +
    n * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n))

@[expose] def lagrangeSumPhysCost (n : Nat) : Nat := n * mallocPhysCost (2 * n)
@[expose] def lagrangeSumSlotsCost (n : Nat) : Nat := n * mallocSlotsCost (2 * n)

theorem pointInterpPhysNeed_split (n : Nat) :
    mallocPhysCost (4 * n) + basisMaxPhysCost n + lagrangeSumPhysCost n =
      pointInterpPhysNeed n := by
  unfold basisMaxPhysCost lagrangeSumPhysCost pointInterpPhysNeed
  have h : n * (mallocPhysCost (2 * (n + 1)) + 2 * mallocPhysCost (2 * n)) =
      n * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) + n * mallocPhysCost (2 * n) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

theorem pointInterpSlotsNeed_split (n : Nat) :
    mallocSlotsCost (4 * n) + basisMaxSlotsCost n + lagrangeSumSlotsCost n =
      pointInterpSlotsNeed n := by
  unfold basisMaxSlotsCost lagrangeSumSlotsCost pointInterpSlotsNeed
  have h : n * (mallocSlotsCost (2 * (n + 1)) + 2 * mallocSlotsCost (2 * n)) =
      n * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) + n * mallocSlotsCost (2 * n) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

theorem ptsTo_weaken_uninit (ptr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo ptr .full bs ⊢ |==> ptsToUninit ptr n :=
  h ▸ ptsTo_uninit_of_full ptr bs

theorem ptsToU64_weaken_uninit (ptr v : BitVec 64) :
    ptsToU64 ptr .full v ⊢ |==> ptsToUninit ptr 8 :=
  ptsTo_weaken_uninit ptr (leBytes64 v) 8 (length_leBytes64 v)

theorem ptsToU64_3_weaken_uninit (base v0 v1 v2 : BitVec 64) :
    (ptsToU64 base .full v0 ∗ ptsToU64 (base + 8#64) .full v1 ∗ ptsToU64 (base + 16#64) .full v2) ⊢
      |==> ptsToUninit base 24 := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = 16#64 from rfl]
  refine Entails.trans (sepConj_mono (ptsToU64_weaken_uninit _ _)
    (Entails.trans (sepConj_mono (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _))
      (bupd_sepConj _ _))) (bupd_sepConj _ _)

theorem polyOwn_of_exact (block : BitVec 64 → Nat → SepProp) (slotPtr bufPtr : BitVec 64)
    (p : Poly) (n : Nat) (hlen : p.coefficients.length = n) (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hslot : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hal2 : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + 2 * n ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
     ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo bufPtr .full (gf16ListLeBytes p.coefficients) ∗
     block bufPtr (2 * n)) ⊢
      PolyOwn block slotPtr .full p := by
  unfold PolyOwn SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  dsimp only
  rw [gf16ListLeBytes_length, hlen, show n * 2 / 2 = n by omega,
      show n - n = 0 by omega, Nat.zero_mul, ptsToUninit_zero, Nat.mul_comm n 2]
  exact pure_sepConj_intro_left
    ⟨hslot, rfl, Nat.le_refl n, by omega, by omega, hne, hal2, by omega⟩
    (by simp only [show n ≠ 0 by omega, ↓reduceIte, emp_sepConj]; sep_cancel)

private theorem polySliceOwn_take_succ {block : BitVec 64 → Nat → SepProp} {base : BitVec 64}
    {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    (PolySliceOwn block base .full (ps.take i) ∗
     PolyOwn block (base + BitVec.ofNat 64 (24 * i)) .full (ps[i]'hi)) ⊢
      PolySliceOwn block base .full (ps.take (i + 1)) := by
  rw [List.take_succ_eq_append_getElem hi, polySliceOwn_append, List.length_take_of_le (by omega),
      show 24 * i = i * 24 by omega]
  simp only [PolySliceOwn]
  sep_perm

private theorem flatten_row_slice {α : Type} (f : α → List (BitVec 8)) (rowSz : Nat)
    (xs : List α) (hsz : ∀ x ∈ xs, (f x).length = rowSz) :
    ∀ {i : Nat} (hi : i < xs.length),
      ((xs.map f).flatten.drop (rowSz * i)).take rowSz = f (xs[i]'hi) := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    have hfx : (f x).length = rowSz := hsz x (by simp)
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.map_cons, List.flatten_cons,
        List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ i' =>
      simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ,
        show rowSz * (i' + 1) = rowSz + rowSz * i' by rw [Nat.mul_succ, Nat.add_comm]]
      rw [← List.drop_drop, List.drop_append_of_le_length (by omega), ← hfx, List.drop_length, List.nil_append, hfx]
      exact ih (fun y hy => hsz y (by simp [hy])) (by simp at hi; omega)

private theorem ro191_u64 (pl : LinkPlacement) (off : Nat) (w : BitVec 64)
    (hsub : off + 8 ≤ atom191.size := by decide)
    (hbs : (atom191.bytes.drop off).take 8 = leBytes64 w := by decide) :
    RODataAtomLoaded atom191 pl ⊢ ptsToU64 (pl.atomAddr atom191.id + BitVec.ofNat 64 off) .discarded w := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom191) (pl := pl) (off := off) (len := 8) hsub rfl rfl
  rw [hbs] at hex; exact hex

private theorem ro_slice_u128 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (hsub : off + 16 ≤ atom.size) (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      ptsToU128 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (word128OfBytesLE atom.bytes off) := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := off) (len := 16) hsub hrel hlen
  rw [← leBytes128_word128OfBytesLE (by rw [hlen]; exact hsub)] at hex
  exact hex

private theorem ro_slice_pair128 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (hsub : off + 32 ≤ atom.size) (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      (ptsToU128 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (word128OfBytesLE atom.bytes off) ∗
       ptsToU128 (pl.atomAddr atom.id + BitVec.ofNat 64 off + 16#64) .discarded
         (word128OfBytesLE atom.bytes (off + 16))) := by
  have h1 := ro_slice_u128 pl off (by omega) hrel hlen
  have h2 := ro_slice_u128 pl (off + 16) (by omega) hrel hlen
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 (off + 16) =
        pl.atomAddr atom.id + BitVec.ofNat 64 off + 16#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h2
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h1 h2)

private theorem ro_slice_u32 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (hsub : off + 4 ≤ atom.size) (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      ptsToU32 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (word32OfBytesLE atom.bytes off) := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := off) (len := 4) hsub hrel hlen
  rw [← leBytes32_word32OfBytesLE (by rw [hlen]; exact hsub)] at hex
  exact hex

private theorem ro_slice_u64 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (hsub : off + 8 ≤ atom.size) (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (word64OfBytesLE atom.bytes off) := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := off) (len := 8) hsub hrel hlen
  rw [← leBytes64_word64OfBytesLE (by rw [hlen]; exact hsub)] at hex
  exact hex

set_option maxRecDepth 16384 in
private theorem atom192_len : atom192.bytes.length = atom192.size := rfl
set_option maxRecDepth 16384 in
private theorem atom193_len : atom193.bytes.length = atom193.size := rfl
set_option maxRecDepth 16384 in
private theorem atom194_len : atom194.bytes.length = atom194.size := rfl

private theorem cp30_lens : ∀ p ∈ constPolysToPolys cp30Polys, p.coefficients.length = 30 := by decide
private theorem cp34_lens : ∀ p ∈ constPolysToPolys cp34Polys, p.coefficients.length = 34 := by decide
private theorem cp36_lens : ∀ p ∈ constPolysToPolys cp36Polys, p.coefficients.length = 36 := by decide

set_option maxRecDepth 16384 in
private theorem atom192_eq_cp30 :
    atom192.bytes = ((constPolysToPolys cp30Polys).map (fun p => gf16ListLeBytes p.coefficients)).flatten := rfl
set_option maxRecDepth 16384 in
private theorem atom193_eq_cp34 :
    atom193.bytes = ((constPolysToPolys cp34Polys).map (fun p => gf16ListLeBytes p.coefficients)).flatten := rfl
set_option maxRecDepth 16384 in
private theorem atom194_eq_cp36 :
    atom194.bytes = ((constPolysToPolys cp36Polys).map (fun p => gf16ListLeBytes p.coefficients)).flatten := rfl

private theorem sep_drop (P : SepProp) : P ⊢ emp :=
  (sepConj_emp P).symm ▸ sepConj_elim_right P emp

private theorem basisMaxPhys_ge (n : Nat) :
    mallocPhysCost (24 * n) + (n + 1) * mallocPhysCost (2 * n) ≤ basisMaxPhysCost n := by
  unfold basisMaxPhysCost; rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

private theorem basisMaxSlots_ge (n : Nat) :
    mallocSlotsCost (24 * n) + (n + 1) * mallocSlotsCost (2 * n) ≤ basisMaxSlotsCost n := by
  unfold basisMaxSlotsCost; rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

private theorem row30_bytes {i : Nat} (hi : i < (constPolysToPolys cp30Polys).length) :
    let off := 60 * i
    (leBytes128 (word128OfBytesLE atom192.bytes off) ++
     leBytes128 (word128OfBytesLE atom192.bytes (off + 16))) ++
    ((leBytes128 (word128OfBytesLE atom192.bytes (off + 32))).take 12 ++
     leBytes128 (word128OfBytesLE atom192.bytes (off + 44))) =
      gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi).coefficients := by
  have hi30 : i < 30 := hi
  have hlen : atom192.bytes.length = 1800 := atom192_len
  have hw0 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i) (by rw [hlen]; omega)).symm
  have hw1 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i + 16) (by rw [hlen]; omega)).symm
  have hw2 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i + 32) (by rw [hlen]; omega)).symm
  have hw3 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i + 44) (by rw [hlen]; omega)).symm
  dsimp only
  rw [← hw0, ← hw1, ← hw2, ← hw3, List.take_take, show min 12 16 = 12 by rfl]
  rw [show 60 * i + 44 = (60 * i + 32) + 12 by omega]
  simp only [← List.drop_drop, ← List.take_add]
  rw [atom192_eq_cp30]
  exact flatten_row_slice (fun p => gf16ListLeBytes p.coefficients) 60 _
    (fun p hp => by rw [gf16ListLeBytes_length, cp30_lens p hp]) hi

private theorem row34_bytes {i : Nat} (hi : i < (constPolysToPolys cp34Polys).length) :
    let off := 68 * i
    (leBytes128 (word128OfBytesLE atom193.bytes off) ++
     leBytes128 (word128OfBytesLE atom193.bytes (off + 16))) ++
    ((leBytes128 (word128OfBytesLE atom193.bytes (off + 32)) ++
      leBytes128 (word128OfBytesLE atom193.bytes (off + 48))) ++
     leBytes32 (word32OfBytesLE atom193.bytes (off + 64))) =
      gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi).coefficients := by
  have hi34 : i < 34 := hi
  have hlen : atom193.bytes.length = 2312 := atom193_len
  have hw0 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i) (by rw [hlen]; omega)).symm
  have hw1 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i + 16) (by rw [hlen]; omega)).symm
  have hw2 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i + 32) (by rw [hlen]; omega)).symm
  have hw3 := (leBytes128_word128OfBytesLE (xs := atom193.bytes) (off := 68 * i + 48) (by rw [hlen]; omega)).symm
  have hw4 := (leBytes32_word32OfBytesLE (xs := atom193.bytes) (off := 68 * i + 64) (by rw [hlen]; omega)).symm
  dsimp only
  rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4]
  rw [show 68 * i + 48 = (68 * i + 32) + 16 by omega,
      show 68 * i + 64 = (68 * i + 32) + 32 by omega]
  simp only [← List.drop_drop, ← List.take_add]
  rw [atom193_eq_cp34]
  exact flatten_row_slice (fun p => gf16ListLeBytes p.coefficients) 68 _
    (fun p hp => by rw [gf16ListLeBytes_length, cp34_lens p hp]) hi

private theorem row36_bytes {i : Nat} (hi : i < (constPolysToPolys cp36Polys).length) :
    let off := 72 * i
    (leBytes128 (word128OfBytesLE atom194.bytes off) ++
     leBytes128 (word128OfBytesLE atom194.bytes (off + 16))) ++
    ((leBytes128 (word128OfBytesLE atom194.bytes (off + 32)) ++
      leBytes128 (word128OfBytesLE atom194.bytes (off + 48))) ++
     leBytes64 (word64OfBytesLE atom194.bytes (off + 64))) =
      gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi).coefficients := by
  have hi36 : i < 36 := hi
  have hlen : atom194.bytes.length = 2592 := atom194_len
  have hw0 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i) (by rw [hlen]; omega)).symm
  have hw1 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i + 16) (by rw [hlen]; omega)).symm
  have hw2 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i + 32) (by rw [hlen]; omega)).symm
  have hw3 := (leBytes128_word128OfBytesLE (xs := atom194.bytes) (off := 72 * i + 48) (by rw [hlen]; omega)).symm
  have hw4 := (leBytes64_word64OfBytesLE (xs := atom194.bytes) (off := 72 * i + 64) (by rw [hlen]; omega)).symm
  dsimp only
  rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4]
  rw [show 72 * i + 48 = (72 * i + 32) + 16 by omega,
      show 72 * i + 64 = (72 * i + 32) + 32 by omega]
  simp only [← List.drop_drop, ← List.take_add]
  rw [atom194_eq_cp36]
  exact flatten_row_slice (fun p => gf16ListLeBytes p.coefficients) 72 _
    (fun p hp => by rw [gf16ListLeBytes_length, cp36_lens p hp]) hi

/-- Unified `B104` continuation type after basis construction + sum-buffer allocation (`n ≥ 1`). -/
abbrev BasisDoneCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : Nat → BitVec 64) (post : SepProp)
    (j : Nat) (ys : List GF16) (ptPtr : BitVec 64) (pa sa : Nat) (R : SepProp) : Prop :=
  ∀ (basisPtr sumPtr : BitVec 64) (v8' v9' v10' : BitVec 128),
    SimdRegsOk v8' v9' v10' →
    basisPtr ≠ 0#64 → basisPtr.toNat % 8 = 0 → basisPtr.toNat + 24 * ys.length ≤ 2 ^ 64 →
    sumPtr ≠ 0#64 → sumPtr.toNat % 2 = 0 → sumPtr.toNat + 2 * ys.length ≤ 2 ^ 64 →
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 104
      [.i64 (BitVec.ofNat 64 ys.length), .i64 (BitVec.ofNat 64 ys.length),
       .i64 sumPtr, .i64 ptPtr, .i64 basisPtr, .i64 24#64,
       .v128 v8', .v128 v9', .v128 v10']
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       PolySliceOwn m.Block basisPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Block basisPtr (24 * ys.length) ∗
       ptsToUninit sumPtr (2 * ys.length) ∗ m.Block sumPtr (2 * ys.length) ∗
       m.Heap (pa - basisMaxPhysCost ys.length) (sa - basisMaxSlotsCost ys.length) ∗ R)
      (pnTailPost post)

/-! ## 2. Shared Sum-Buffer Allocation (`B103 → B104`) & Basis Table Cases -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : Nat → BitVec 64) (post : SepProp)

private theorem ir_alloc_sum_103 (j : Nat) (ys : List GF16) (ptPtr basisPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pCur sCur pa sa : Nat) (R : SepProp)
    (hn1 : 1 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hp_le : mallocPhysCost (2 * ys.length) ≤ pCur)
    (hs_le : mallocSlotsCost (2 * ys.length) ≤ sCur)
    (hp_fin : pa - basisMaxPhysCost ys.length ≤ pCur - mallocPhysCost (2 * ys.length))
    (hs_fin : sa - basisMaxSlotsCost ys.length ≤ sCur - mallocSlotsCost (2 * ys.length))
    (hsimd : SimdRegsOk v8 v9 v10)
    (hb_ne : basisPtr ≠ 0#64) (hb_al : basisPtr.toNat % 8 = 0)
    (hb_bnd : basisPtr.toNat + 24 * ys.length ≤ 2 ^ 64)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa R) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 103
      [.i64 (BitVec.ofNat 64 ys.length), .i64 (BitVec.ofNat 64 ys.length),
       .i64 ptPtr, .i64 basisPtr, .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       PolySliceOwn m.Block basisPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Block basisPtr (24 * ys.length) ∗ m.Heap pCur sCur ∗ R)
      (pnTailPost post) := by
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  have h2n : (BitVec.ofNat 64 ys.length <<< 1).toNat = 2 * ys.length := by simp; omega
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pCur sCur) with sumPtr
  · ir_pure_left ⟨hs_ne, hs_al, hs_bnd⟩
    ir_steps
    ir_branch_bv hbr
    · exfalso; simp only [beq_iff_eq] at hbr; exact hs_ne hbr
    rw [h2n] at hs_bnd ⊢
    refine VDec.IR.IRReaches.conseq ?_ (hk104 basisPtr sumPtr _ _ _
      (simdRegsOk_fmov hsimd _ _ _) hb_ne hb_al hb_bnd hs_ne (by omega) hs_bnd.2)
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono hp_fin hs_fin)) |>.trans (by sep_perm)
  · exact ⟨by rw [h2n]; omega, by rw [h2n]; simp [MAX_MALLOC_REQ]; omega, by simp,
      by rw [h2n]; simp; omega, by rw [h2n]; exact hp_le, by rw [h2n]; exact hs_le⟩

private theorem ir_tables_n1_100 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn1 : ys.length = 1) (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa R) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 100
      [.i64 1#64, .i64 ptPtr, .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full 1#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  have hp_c : mallocPhysCost 24 + 2 * mallocPhysCost 2 ≤ pa := by
    rw [hn1] at hpa; have := basisMaxPhys_ge 1; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hs_c : mallocSlotsCost 24 + 2 * mallocSlotsCost 2 ≤ sa := by
    rw [hn1] at hsa; have := basisMaxSlots_ge 1; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩
    ir_steps
    ir_branch_bv hbr100
    · exfalso; simp only [beq_iff_eq] at hbr100; exact hb_ne hbr100
    ir_enter; ir_steps
    ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    ir_steps
    ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)) with r0
    · ir_pure_left ⟨hr0_ne, hr0_al, hr0_bnd⟩
      ir_steps
      ir_branch_bv hbr101
      · exfalso; simp only [beq_iff_eq] at hbr101; exact hr0_ne hbr101
      ir_enter
      rw [show (BitVec.zeroExtend 64 2#32).toNat = 2 from rfl,
          show (BitVec.zeroExtend 64 24#32).toNat = 24 from rfl]
      have hb_sp : ptsToUninit basisPtr 24 =
          (ptsToUninit basisPtr 16 ∗ ptsToUninit (basisPtr + 16#64) 8) :=
        ptsToUninit_add (m := 16) (n := 8) (by decide)
      ir_sep_rw [hb_sp]
      ir_steps
      have hcb : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp1Polys := by
        simp [completeBasisPolys, enumeratePts_length, hn1]
      have hown : (ptsToU64 basisPtr .full 1#64 ∗ ptsToU64 (basisPtr + 8#64) .full r0 ∗
          ptsToU64 (basisPtr + 16#64) .full 1#64 ∗ ptsToU16 r0 .full 1#16 ∗ m.Block r0 2) ⊢
          PolySliceOwn m.Block basisPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) := by
        rw [hcb]; simp only [constPolysToPolys, cp1Polys, List.map, PolySliceOwn]
        refine Entails.trans ?_ (sepConj_mono_left _ (polyOwn_of_exact m.Block basisPtr r0 ⟨[⟨1#16⟩]⟩ 1
          rfl (by omega) (by omega) (by simpa using hb_bnd.2) hr0_ne (by omega) (by simpa using hr0_bnd.2)))
        simp [gf16ListLeBytes, ptsToU16]; sep_perm
      rw [show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 ys.length by simp [hn1],
          show (1#64 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn1]]
      refine VDec.IR.IRReaches.conseq ?_ (ir_alloc_sum_103 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post j ys ptPtr basisPtr _ _ _
        (pa - mallocPhysCost 24 - mallocPhysCost 2) (sa - mallocSlotsCost 24 - mallocSlotsCost 2)
        pa sa R (by omega) (by omega) (by rw [hn1]; simp only [Nat.reduceMul]; omega) (by rw [hn1]; simp only [Nat.reduceMul]; omega)
        (by rw [hn1]; have := basisMaxPhys_ge 1; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (by rw [hn1]; have := basisMaxSlots_ge 1; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (simdRegsOk_fmov hsimd _ _ _)
        hb_ne (by omega) (by rw [hn1]; simpa using hb_bnd.2) hk104)
      simp only [hn1]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ hown) |>.trans (by sep_perm)
    · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩

private theorem ir_tables_n3_65 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn3 : ys.length = 3) (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa R) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 65
      [.i64 3#64, .i64 ptPtr, .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full 3#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  have hp_c : mallocPhysCost 72 + 4 * mallocPhysCost 6 ≤ pa := by
    rw [hn3] at hpa; have := basisMaxPhys_ge 3; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hs_c : mallocSlotsCost 72 + 4 * mallocSlotsCost 6 ≤ sa := by
    rw [hn3] at hsa; have := basisMaxSlots_ge 3; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hb_split : ∀ p : BitVec 64, ptsToUninit p 72 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 8) := by
    intro p
    rw [show (72 : Nat) = 16 + (8 + (16 + (8 + (16 + 8)))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hr_split : ∀ p : BitVec 64, ptsToUninit p 6 = (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 2) :=
    fun p => ptsToUninit_add (m := 4) (n := 2) (by decide)
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩; ir_steps
    ir_branch_bv hbr65; · exfalso; simp only [beq_iff_eq] at hbr65; exact hb_ne hbr65
    ir_enter; ir_steps
    ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    ir_steps
    ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) with r0
    · ir_pure_left ⟨hr0_ne, hr0_al, hr0_bnd⟩; ir_steps
      ir_branch_bv hbr66; · exfalso; simp only [beq_iff_eq] at hbr66; exact hr0_ne hbr66
      ir_enter; ir_sep_rw [hb_split basisPtr, hr_split r0]; ir_steps
      ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      ir_steps
      ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        (pa - mallocPhysCost 72 - mallocPhysCost 6) (sa - mallocSlotsCost 72 - mallocSlotsCost 6)) with r1
      · ir_pure_left ⟨hr1_ne, hr1_al, hr1_bnd⟩; ir_steps
        ir_branch_bv hbr67; · exfalso; simp only [beq_iff_eq] at hbr67; exact hr1_ne hbr67
        ir_enter; ir_sep_rw [hr_split r1]; ir_steps
        ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        ir_steps
        ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          (pa - mallocPhysCost 72 - mallocPhysCost 6 - mallocPhysCost 6)
          (sa - mallocSlotsCost 72 - mallocSlotsCost 6 - mallocSlotsCost 6)) with r2
        · ir_pure_left ⟨hr2_ne, hr2_al, hr2_bnd⟩; ir_steps
          ir_branch_bv hbr68; · exfalso; simp only [beq_iff_eq] at hbr68; exact hr2_ne hbr68
          ir_enter; ir_sep_rw [hr_split r2]; ir_steps
          ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
          ir_steps
          ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
            (pa - mallocPhysCost 72 - mallocPhysCost 6 - mallocPhysCost 6 - mallocPhysCost 6)
            (sa - mallocSlotsCost 72 - mallocSlotsCost 6 - mallocSlotsCost 6 - mallocSlotsCost 6)) with sumPtr
          · ir_pure_left ⟨hs_ne, hs_al, hs_bnd⟩; ir_steps
            ir_branch_bv hbr69; swap
            · exfalso; simp only [bne_eq_false_iff_eq] at hbr69; exact hs_ne hbr69
            have hcb : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp3Polys := by
              simp [completeBasisPolys, enumeratePts_length, hn3]
            have hrow : ∀ (p : BitVec 64) (w : BitVec 32) (h : BitVec 16) (a b c : BitVec 16),
                leBytes32 w ++ leBytes16 h = gf16ListLeBytes [⟨a⟩, ⟨b⟩, ⟨c⟩] →
                (ptsToU32 p .full w ∗ ptsToU16 (p + 4#64) .full h) =
                  ptsTo p .full (gf16ListLeBytes [⟨a⟩, ⟨b⟩, ⟨c⟩]) := by
              intro p w h a b c heq
              rw [← heq, ptsTo_append (by simp), length_leBytes32]; rfl
            have hown :
                (ptsToU64 basisPtr .full 3#64 ∗ ptsToU64 (basisPtr + 8#64) .full r0 ∗ ptsToU64 (basisPtr + 16#64) .full 3#64 ∗
                 ptsToU32 r0 .full 0x88040001#32 ∗ ptsToU16 (r0 + 4#64) .full 0x8805#16 ∗ m.Block r0 6 ∗
                 ptsToU64 (basisPtr + 24#64) .full 3#64 ∗ ptsToU64 (basisPtr + 24#64 + 8#64) .full r1 ∗ ptsToU64 (basisPtr + 40#64) .full 3#64 ∗
                 ptsToU32 r1 .full 0xf0070000#32 ∗ ptsToU16 (r1 + 4#64) .full 0xf006#16 ∗ m.Block r1 6 ∗
                 ptsToU64 (basisPtr + 48#64) .full 3#64 ∗ ptsToU64 (basisPtr + 48#64 + 8#64) .full r2 ∗ ptsToU64 (basisPtr + 64#64) .full 3#64 ∗
                 ptsToU32 r2 .full 0x78030000#32 ∗ ptsToU16 (r2 + 4#64) .full 0x7803#16 ∗ m.Block r2 6) ⊢
                PolySliceOwn m.Block basisPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) := by
              rw [hcb]; simp only [constPolysToPolys, cp3Polys, List.map, PolySliceOwn]
              have hr0_eq := hrow r0 0x88040001#32 0x8805#16 0x0001#16 0x8804#16 0x8805#16 (by decide)
              have hr1_eq := hrow r1 0xf0070000#32 0xf006#16 0x0000#16 0xf007#16 0xf006#16 (by decide)
              have hr2_eq := hrow r2 0x78030000#32 0x7803#16 0x0000#16 0x7803#16 0x7803#16 (by decide)
              have hb72 : basisPtr.toNat + 72 ≤ 2 ^ 64 := by simpa using hb_bnd.2
              have ho0 := polyOwn_of_exact m.Block basisPtr r0 ⟨[⟨0x0001#16⟩, ⟨0x8804#16⟩, ⟨0x8805#16⟩]⟩ 3
                rfl (by omega) (by omega) (by omega) hr0_ne (by omega) (by simpa using hr0_bnd.2)
              have ho1 := polyOwn_of_exact m.Block (basisPtr + 24#64) r1 ⟨[⟨0x0000#16⟩, ⟨0xf007#16⟩, ⟨0xf006#16⟩]⟩ 3
                rfl (by omega) (by omega) (by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
                hr1_ne (by omega) (by simpa using hr1_bnd.2)
              have ho2 := polyOwn_of_exact m.Block (basisPtr + 48#64) r2 ⟨[⟨0x0000#16⟩, ⟨0x7803#16⟩, ⟨0x7803#16⟩]⟩ 3
                rfl (by omega) (by omega) (by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
                hr2_ne (by omega) (by simpa using hr2_bnd.2)
              have ha40 : basisPtr + 24#64 + 16#64 = basisPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
              have ha64 : basisPtr + 48#64 + 16#64 = basisPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
              have ha48 : basisPtr + 24#64 + 24#64 = basisPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha48]
              refine Entails.trans ?_ (sepConj_mono ho0 (sepConj_mono ho1 (sepConj_mono_left _ ho2)))
              rw [← hr0_eq, ← hr1_eq, ← hr2_eq, ha40, ha64]
              sep_perm
            rw [show BitVec.zeroExtend 64 3#32 = BitVec.ofNat 64 ys.length by simp [hn3],
                show (3#64 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn3]]
            refine VDec.IR.IRReaches.conseq ?_ (hk104 basisPtr sumPtr _ _ _
              (simdRegsOk_fmov hsimd _ _ _)
              hb_ne (by omega) (by rw [hn3]; simpa using hb_bnd.2)
              hs_ne (by omega) (by rw [hn3]; simpa using hs_bnd.2))
            have hm : m.Heap (pa - mallocPhysCost 72 - mallocPhysCost 6 - mallocPhysCost 6 - mallocPhysCost 6 - mallocPhysCost 6)
                (sa - mallocSlotsCost 72 - mallocSlotsCost 6 - mallocSlotsCost 6 - mallocSlotsCost 6 - mallocSlotsCost 6) ⊢
                m.Heap (pa - basisMaxPhysCost 3) (sa - basisMaxSlotsCost 3) :=
              m.Heap_mono (by have := basisMaxPhys_ge 3; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega) (by have := basisMaxSlots_ge 3; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega)
            simp only [hn3] at hown ⊢
            rw [show (BitVec.ofNat 64 3 <<< 1).toNat = 6 from rfl,
                show (BitVec.zeroExtend 64 6#32).toNat = 6 from rfl,
                show (BitVec.zeroExtend 64 72#32).toNat = 72 from rfl,
                show (1#32 &&& 65535#32 ||| 2281963520#32 : BitVec 32) = 0x88040001#32 from rfl,
                show BitVec.truncate 16 34821#32 = 0x8805#16 from rfl,
                show BitVec.truncate 16 61446#32 = 0xf006#16 from rfl,
                show BitVec.truncate 16 30723#32 = 0x7803#16 from rfl]
            exact Entails.trans (by sep_perm) (sepConj_mono hown (sepConj_mono hm Entails.rfl)) |>.trans (by sep_perm)
          · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
        · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
      · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
    · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩

private theorem ir_tables_n5_83 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn5 : ys.length = 5) (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa (RODataAtomLoaded atom191 pl ∗ R)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 83
      [.i64 5#64, .i64 ptPtr, .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full 5#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗ RODataAtomLoaded atom191 pl ∗ R)
      (pnTailPost post) := by
  have hp_c : mallocPhysCost 120 + 6 * mallocPhysCost 10 ≤ pa := by
    rw [hn5] at hpa; have := basisMaxPhys_ge 5; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hs_c : mallocSlotsCost 120 + 6 * mallocSlotsCost 10 ≤ sa := by
    rw [hn5] at hsa; have := basisMaxSlots_ge 5; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hb_split : ∀ p : BitVec 64, ptsToUninit p 120 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 8 ∗
       ptsToUninit (p + 72#64) 16 ∗ ptsToUninit (p + 88#64) 8 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 8) := by
    intro p
    rw [show (120 : Nat) = 16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + 8)))))))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hr_split : ∀ p : BitVec 64, ptsToUninit p 10 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2) :=
    fun p => ptsToUninit_add (m := 8) (n := 2) (by decide)
  have hsym26 := pnCallees_symAddr_26 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
  have hro_all : RODataAtomLoaded atom191 pl ⊢
      (RODataAtomLoaded atom191 pl ∗
       ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26) .discarded 0x78039605b4050001#64 ∗
       ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 + 10#64) .discarded 0x7803c00750030000#64 ∗
       ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 + 20#64) .discarded 0x78031400f0060000#64 ∗
       ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 + 30#64) .discarded 0x7803f0069b680000#64) := by
    have h0 : RODataAtomLoaded atom191 pl ⊢ ptsToU64 (pl.atomAddr atom191.id) .discarded 0x78039605b4050001#64 := by
      simpa using ro191_u64 pl 0 0x78039605b4050001#64
    have h1 := ro191_u64 pl 10 0x7803c00750030000#64
    have h2 := ro191_u64 pl 20 0x78031400f0060000#64
    have h3 := ro191_u64 pl 30 0x7803f0069b680000#64
    rw [← hsym26] at h0 h1 h2 h3
    refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
    refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h0 ?_)
    refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h1 ?_)
    exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h2 h3)
  ir_sep_rw [hro_all]
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩; ir_steps
    ir_branch_bv hbr83; · exfalso; simp only [beq_iff_eq] at hbr83; exact hb_ne hbr83
    ir_enter; ir_steps
    ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    ir_steps
    ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (pa - mallocPhysCost 120) (sa - mallocSlotsCost 120)) with r0
    · ir_pure_left ⟨hr0_ne, hr0_al, hr0_bnd⟩; ir_steps
      ir_branch_bv hbr84; · exfalso; simp only [beq_iff_eq] at hbr84; exact hr0_ne hbr84
      ir_enter; ir_sep_rw [hb_split basisPtr, hr_split r0]; ir_steps
      ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      ir_steps
      ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        (pa - mallocPhysCost 120 - mallocPhysCost 10) (sa - mallocSlotsCost 120 - mallocSlotsCost 10)) with r1
      · ir_pure_left ⟨hr1_ne, hr1_al, hr1_bnd⟩; ir_steps
        ir_branch_bv hbr85; · exfalso; simp only [beq_iff_eq] at hbr85; exact hr1_ne hbr85
        ir_enter; ir_sep_rw [hr_split r1]; ir_steps
        ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
        ir_steps
        ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          (pa - mallocPhysCost 120 - mallocPhysCost 10 - mallocPhysCost 10)
          (sa - mallocSlotsCost 120 - mallocSlotsCost 10 - mallocSlotsCost 10)) with r2
        · ir_pure_left ⟨hr2_ne, hr2_al, hr2_bnd⟩; ir_steps
          ir_branch_bv hbr86; · exfalso; simp only [beq_iff_eq] at hbr86; exact hr2_ne hbr86
          ir_enter; ir_sep_rw [hr_split r2]; ir_steps
          ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
          ir_steps
          ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
            (pa - mallocPhysCost 120 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10)
            (sa - mallocSlotsCost 120 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10)) with r3
          · ir_pure_left ⟨hr3_ne, hr3_al, hr3_bnd⟩; ir_steps
            ir_branch_bv hbr87; · exfalso; simp only [beq_iff_eq] at hbr87; exact hr3_ne hbr87
            ir_enter; ir_sep_rw [hr_split r3]; ir_steps
            ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
            ir_steps
            ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
              (pa - mallocPhysCost 120 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10)
              (sa - mallocSlotsCost 120 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10)) with r4
            · ir_pure_left ⟨hr4_ne, hr4_al, hr4_bnd⟩; ir_steps
              ir_branch_bv hbr88; · exfalso; simp only [beq_iff_eq] at hbr88; exact hr4_ne hbr88
              ir_enter; ir_sep_rw [hr_split r4]; ir_steps
              ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
              ir_steps
              ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
                (pa - mallocPhysCost 120 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10)
                (sa - mallocSlotsCost 120 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10)) with sumPtr
              · ir_pure_left ⟨hs_ne, hs_al, hs_bnd⟩; ir_steps
                ir_branch_bv hbr89; swap
                · exfalso; simp only [bne_eq_false_iff_eq] at hbr89; exact hs_ne hbr89
                have hcb : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp5Polys := by
                  simp [completeBasisPolys, enumeratePts_length, hn5]
                have hrow : ∀ (p : BitVec 64) (w : BitVec 64) (h : BitVec 16) (cs : List GF16),
                    leBytes64 w ++ leBytes16 h = gf16ListLeBytes cs →
                    (ptsToU64 p .full w ∗ ptsToU16 (p + 8#64) .full h) = ptsTo p .full (gf16ListLeBytes cs) := by
                  intro p w h cs heq; rw [← heq, ptsTo_append (by simp), length_leBytes64]; rfl
                have hslot_bnd : ∀ k < 5, (basisPtr + BitVec.ofNat 64 (24 * k)).toNat + 24 ≤ 2 ^ 64 := by
                  intro k hk; have h120 : basisPtr.toNat + 120 ≤ 2 ^ 64 := by simpa using hb_bnd.2
                  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                have hown :
                    (ptsToU64 basisPtr .full 5#64 ∗ ptsToU64 (basisPtr + 8#64) .full r0 ∗ ptsToU64 (basisPtr + 16#64) .full 5#64 ∗
                     ptsToU64 r0 .full 0x78039605b4050001#64 ∗ ptsToU16 (r0 + 8#64) .full 0x5a02#16 ∗ m.Block r0 10 ∗
                     ptsToU64 (basisPtr + 24#64) .full 5#64 ∗ ptsToU64 (basisPtr + 24#64 + 8#64) .full r1 ∗ ptsToU64 (basisPtr + 40#64) .full 5#64 ∗
                     ptsToU64 r1 .full 0x7803c00750030000#64 ∗ ptsToU16 (r1 + 8#64) .full 0xe806#16 ∗ m.Block r1 10 ∗
                     ptsToU64 (basisPtr + 48#64) .full 5#64 ∗ ptsToU64 (basisPtr + 48#64 + 8#64) .full r2 ∗ ptsToU64 (basisPtr + 64#64) .full 5#64 ∗
                     ptsToU64 r2 .full 0x78031400f0060000#64 ∗ ptsToU16 (r2 + 8#64) .full 0x9c05#16 ∗ m.Block r2 10 ∗
                     ptsToU64 (basisPtr + 72#64) .full 5#64 ∗ ptsToU64 (basisPtr + 72#64 + 8#64) .full r3 ∗ ptsToU64 (basisPtr + 88#64) .full 5#64 ∗
                     ptsToU64 r3 .full 0x7803f0069b680000#64 ∗ ptsToU16 (r3 + 8#64) .full 0x136d#16 ∗ m.Block r3 10 ∗
                     ptsToU64 (basisPtr + 96#64) .full 5#64 ∗ ptsToU64 (basisPtr + 96#64 + 8#64) .full r4 ∗ ptsToU64 (basisPtr + 112#64) .full 5#64 ∗
                     ptsToU64 r4 .full ((0x8f680000#64 &&& 0xffff0000ffffffff#64) ||| 0xb20400000000#64) ∗
                     ptsToU16 (r4 + 8#64) .full 0x3d6c#16 ∗ m.Block r4 10) ⊢
                    PolySliceOwn m.Block basisPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) := by
                  rw [hcb]; simp only [constPolysToPolys, cp5Polys, List.map, PolySliceOwn]
                  have hr0_eq := hrow r0 0x78039605b4050001#64 0x5a02#16 [⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩] (by decide)
                  have hr1_eq := hrow r1 0x7803c00750030000#64 0xe806#16 [⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩] (by decide)
                  have hr2_eq := hrow r2 0x78031400f0060000#64 0x9c05#16 [⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0x1400#16⟩, ⟨0x7803#16⟩, ⟨0x9c05#16⟩] (by decide)
                  have hr3_eq := hrow r3 0x7803f0069b680000#64 0x136d#16 [⟨0x0000#16⟩, ⟨0x9b68#16⟩, ⟨0xf006#16⟩, ⟨0x7803#16⟩, ⟨0x136d#16⟩] (by decide)
                  have hr4_eq := hrow r4 ((0x8f680000#64 &&& 0xffff0000ffffffff#64) ||| 0xb20400000000#64) 0x3d6c#16
                    [⟨0x0000#16⟩, ⟨0x8f68#16⟩, ⟨0xb204#16⟩, ⟨0x0000#16⟩, ⟨0x3d6c#16⟩] (by decide)
                  have ho0 := polyOwn_of_exact m.Block basisPtr r0 ⟨[⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩]⟩ 5 rfl (by omega) (by omega) (by simpa using hslot_bnd 0 (by omega)) hr0_ne (by omega) (by simpa using hr0_bnd.2)
                  have ho1 := polyOwn_of_exact m.Block (basisPtr + 24#64) r1 ⟨[⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩]⟩ 5 rfl (by omega) (by omega) (by simpa using hslot_bnd 1 (by omega)) hr1_ne (by omega) (by simpa using hr1_bnd.2)
                  have ho2 := polyOwn_of_exact m.Block (basisPtr + 48#64) r2 ⟨[⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0x1400#16⟩, ⟨0x7803#16⟩, ⟨0x9c05#16⟩]⟩ 5 rfl (by omega) (by omega) (by simpa using hslot_bnd 2 (by omega)) hr2_ne (by omega) (by simpa using hr2_bnd.2)
                  have ho3 := polyOwn_of_exact m.Block (basisPtr + 72#64) r3 ⟨[⟨0x0000#16⟩, ⟨0x9b68#16⟩, ⟨0xf006#16⟩, ⟨0x7803#16⟩, ⟨0x136d#16⟩]⟩ 5 rfl (by omega) (by omega) (by simpa using hslot_bnd 3 (by omega)) hr3_ne (by omega) (by simpa using hr3_bnd.2)
                  have ho4 := polyOwn_of_exact m.Block (basisPtr + 96#64) r4 ⟨[⟨0x0000#16⟩, ⟨0x8f68#16⟩, ⟨0xb204#16⟩, ⟨0x0000#16⟩, ⟨0x3d6c#16⟩]⟩ 5 rfl (by omega) (by omega) (by simpa using hslot_bnd 4 (by omega)) hr4_ne (by omega) (by simpa using hr4_bnd.2)
                  have ha2 : basisPtr + 24#64 + 24#64 = basisPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
                  have ha3 : basisPtr + 48#64 + 24#64 = basisPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
                  have ha4 : basisPtr + 72#64 + 24#64 = basisPtr + 96#64 := by rw [BitVec.add_assoc]; rfl
                  rw [ha2, ha3, ha4]
                  refine Entails.trans ?_ (sepConj_mono ho0 (sepConj_mono ho1
                    (sepConj_mono ho2 (sepConj_mono ho3 (sepConj_mono_left _ ho4)))))
                  rw [← hr0_eq, ← hr1_eq, ← hr2_eq, ← hr3_eq, ← hr4_eq]
                  have ha40 : basisPtr + 24#64 + 16#64 = basisPtr + 40#64 := by rw [BitVec.add_assoc]; rfl
                  have ha64 : basisPtr + 48#64 + 16#64 = basisPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
                  have ha88 : basisPtr + 72#64 + 16#64 = basisPtr + 88#64 := by rw [BitVec.add_assoc]; rfl
                  have ha112 : basisPtr + 96#64 + 16#64 = basisPtr + 112#64 := by rw [BitVec.add_assoc]; rfl
                  rw [ha40, ha64, ha88, ha112]; sep_perm
                rw [show BitVec.zeroExtend 64 5#32 = BitVec.ofNat 64 ys.length by simp [hn5],
                    show (5#64 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn5]]
                refine VDec.IR.IRReaches.conseq ?_ (hk104 basisPtr sumPtr _ _ _
                  (simdRegsOk_fmov hsimd _ _ _)
                  hb_ne (by omega) (by rw [hn5]; simpa using hb_bnd.2)
                  hs_ne (by omega) (by rw [hn5]; simpa using hs_bnd.2))
                have hm : m.Heap (pa - mallocPhysCost 120 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10 - mallocPhysCost 10)
                    (sa - mallocSlotsCost 120 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10 - mallocSlotsCost 10) ⊢
                    m.Heap (pa - basisMaxPhysCost 5) (sa - basisMaxSlotsCost 5) :=
                  m.Heap_mono (by have := basisMaxPhys_ge 5; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega) (by have := basisMaxSlots_ge 5; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega)
                have hdrop := sep_drop (ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26) .discarded 0x78039605b4050001#64 ∗
                    ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 + 10#64) .discarded 0x7803c00750030000#64 ∗
                    ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 + 20#64) .discarded 0x78031400f0060000#64 ∗
                    ptsToU64 ((pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 + 30#64) .discarded 0x7803f0069b680000#64)
                simp only [hn5] at hown ⊢
                rw [show (BitVec.ofNat 64 5 <<< 1).toNat = 10 from rfl,
                    show (BitVec.zeroExtend 64 10#32).toNat = 10 from rfl,
                    show (BitVec.zeroExtend 64 120#32).toNat = 120 from rfl,
                    show BitVec.truncate 16 0x5a02#32 = 0x5a02#16 from rfl,
                    show BitVec.truncate 16 0xe806#32 = 0xe806#16 from rfl,
                    show BitVec.truncate 16 0x9c05#32 = 0x9c05#16 from rfl,
                    show BitVec.truncate 16 0x136d#32 = 0x136d#16 from rfl,
                    show BitVec.truncate 16 0x3d6c#32 = 0x3d6c#16 from rfl]
                exact Entails.trans (by sep_perm)
                  (sepConj_mono hown (sepConj_mono hm
                    (sepConj_mono hdrop Entails.rfl))) |>.trans (by sep_perm)
              · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
            · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
          · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
        · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
      · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
    · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩

private theorem ir_tables_n30_56 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn30 : ys.length = 30) (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa (RODataAtomLoaded atom192 pl ∗ R)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 56
      [.i64 30#64, .i64 ptPtr, .i64 24#64, .i64 0x7ffffffffffffffe#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full 30#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗ RODataAtomLoaded atom192 pl ∗ R)
      (pnTailPost post) := by
  have hp_c : mallocPhysCost 720 + 31 * mallocPhysCost 60 ≤ pa := by
    rw [hn30] at hpa; have := basisMaxPhys_ge 30; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hs_c : mallocSlotsCost 720 + 31 * mallocSlotsCost 60 ≤ sa := by
    rw [hn30] at hsa; have := basisMaxSlots_ge 30; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hun24 : ptsToUninit (ab 0 + 868#64) 24 =
      (ptsToUninit (ab 0 + 868#64) 8 ∗ ptsToUninit (ab 0 + 876#64) 8 ∗ ptsToUninit (ab 0 + 884#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩; ir_steps
    ir_branch_bv hbr56; · exfalso; simp only [beq_iff_eq] at hbr56; exact hb_ne hbr56
    ir_enter; ir_sep_rw [hun24]; ir_steps
    suffices hloop : ∀ (rem i pCur sCur : Nat) (v8c v9c v10c : BitVec 128),
        1 ≤ rem → i + rem = 30 →
        (rem + 1) * mallocPhysCost 60 ≤ pCur → (rem + 1) * mallocSlotsCost 60 ≤ sCur →
        pa - basisMaxPhysCost 30 ≤ pCur - (rem + 1) * mallocPhysCost 60 →
        sa - basisMaxSlotsCost 30 ≤ sCur - (rem + 1) * mallocSlotsCost 60 →
        SimdRegsOk v8c v9c v10c →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 59
          [.i64 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i)),
           .i64 (BitVec.ofNat 64 (i + 1)), .i64 basisPtr, .i64 (BitVec.ofNat 64 (24 * i)),
           .i64 30#64, .i64 ptPtr, .i64 24#64, .i64 0x7ffffffffffffffe#64,
           .v128 v8c, .v128 v9c, .v128 v10c]
          (ptsToU64 (ab 0 + 180#64) .full 30#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 868#64) .full 30#64 ∗ ptsToU64 (ab 0 + 876#64) .full basisPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 i) ∗
           PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp30Polys).take i) ∗
           ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
           m.Block basisPtr 720 ∗ m.Heap pCur sCur ∗ RODataAtomLoaded atom192 pl ∗ R)
          (pnTailPost post) by
      have hsym24 := pnCallees_symAddr_24 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      rw [hsym24, show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 (0 + 1) from rfl,
          show (0#64 : BitVec 64) = BitVec.ofNat 64 (24 * 0) from rfl,
          show pl.atomAddr atom192.id = pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * 0) by simp]
      refine VDec.IR.IRReaches.conseq ?_ (hloop 30 0 (pa - mallocPhysCost 720) (sa - mallocSlotsCost 720) _ _ _
        (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
        (by have := basisMaxPhys_ge 30; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (by have := basisMaxSlots_ge 30; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (simdRegsOk_fmov hsimd _ _ _))
      rw [show (BitVec.zeroExtend 64 720#32).toNat = 720 from rfl]
      simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn]; sep_perm
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro i pCur sCur v8c v9c v10c _ hsum hp_r hs_r hp_f hs_f hsimd_c
      simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
      have hi30 : i < (constPolysToPolys cp30Polys).length := by change i < 30; omega
      ir_enter
      ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      ir_steps
      ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pCur sCur) with rowPtr
      · ir_pure_left ⟨hr_ne, hr_al, hr_bnd⟩; ir_steps
        ir_branch_bv hbr59; · exfalso; simp only [beq_iff_eq] at hbr59; exact hr_ne hbr59
        ir_enter
        have hro_row : RODataAtomLoaded atom192 pl ⊢
            (RODataAtomLoaded atom192 pl ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i)) .discarded (word128OfBytesLE atom192.bytes (60 * i)) ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 16#64) .discarded (word128OfBytesLE atom192.bytes (60 * i + 16)) ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 32#64) .discarded (word128OfBytesLE atom192.bytes (60 * i + 32)) ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 44#64) .discarded (word128OfBytesLE atom192.bytes (60 * i + 44))) := by
          have h01 := ro_slice_pair128 (atom := atom192) pl (60 * i) (by show 60 * i + 32 ≤ 1800; omega) rfl atom192_len
          have h2 := ro_slice_u128 (atom := atom192) pl (60 * i + 32) (by show 60 * i + 32 + 16 ≤ 1800; omega) rfl atom192_len
          have h3 := ro_slice_u128 (atom := atom192) pl (60 * i + 44) (by show 60 * i + 44 + 16 ≤ 1800; omega) rfl atom192_len
          rw [show pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i + 32) = pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 32#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h2
          rw [show pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i + 44) = pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 44#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h3
          refine Entails.trans (Entails.of_eq (pers_dup _)) (Entails.trans (sepConj_mono Entails.rfl
            (Entails.trans (Entails.of_eq (pers_dup _))
              (sepConj_mono h01 (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h2 h3))))) (by sep_perm))
        have hrow_un : ptsToUninit rowPtr 60 =
            (ptsToUninit rowPtr 32 ∗ ptsToUninit (rowPtr + 32#64) 16 ∗ ptsToUninit (rowPtr + 48#64) 12) := by
          rw [show (60 : Nat) = 32 + (16 + 12) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc]; rfl
        ir_sep_rw [hro_row, hrow_un]
        ir_steps
        ir_branch_bv hbr60; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr60
          have hsub : BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
          rw [hsub] at hbr60
          have := congrArg BitVec.toNat hbr60; simp at this; omega
        ir_enter
        have hsl_un : ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
            (ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
             ptsToUninit ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) 8 ∗
             ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
          have h24 : ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) + 8#64 =
              basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
            rw [BitVec.add_assoc, show (16#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
          rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega), h24]
        ir_sep_rw [hsl_un]
        ir_steps
        have hjoin_row :
            (ptsTo rowPtr .full (leBytes128 (word128OfBytesLE atom192.bytes (60 * i))) ∗
             ptsTo (rowPtr + 16#64) .full (leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 16))) ∗
             ptsTo (rowPtr + 32#64) .full ((leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 32))).take 12) ∗
             ptsTo (rowPtr + 44#64) .full (leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 44)))) =
            ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi30).coefficients) := by
          conv_rhs =>
            rw [← row30_bytes hi30, ptsTo_append (by simp),
                List.length_append, length_leBytes128, length_leBytes128,
                ptsTo_append (by simp), length_leBytes128]
          rw [sepConj_assoc]
          congr 2
          rw [ptsTo_append (by simp), List.length_take_of_le (by rw [length_leBytes128]; omega),
              BitVec.add_assoc]; rfl
        have hslot_bnd : (basisPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
          have h720 : basisPtr.toNat + 720 ≤ 2 ^ 64 := by simpa using hb_bnd.2
          rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hstep_own :
            (PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp30Polys).take i) ∗
             ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i)) .full 30#64 ∗
             ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full rowPtr ∗
             ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full 30#64 ∗
             ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi30).coefficients) ∗
             m.Block rowPtr 60) ⊢
            PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp30Polys).take (i + 1)) := by
          refine Entails.trans ?_ (polySliceOwn_take_succ hi30)
          refine Entails.trans ?_ (sepConj_mono_right _ (polyOwn_of_exact m.Block
            (basisPtr + BitVec.ofNat 64 (24 * i)) rowPtr ((constPolysToPolys cp30Polys)[i]'hi30) 30
            (cp30_lens _ (List.getElem_mem hi30)) (by omega) (by omega) hslot_bnd hr_ne (by omega)
            (by simpa using hr_bnd.2)))
          sep_perm
        have hdrop_ro := sep_drop
            (RODataAtomLoaded atom192 pl ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i)) .discarded (word128OfBytesLE atom192.bytes (60 * i)) ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 16#64) .discarded (word128OfBytesLE atom192.bytes (60 * i + 16)) ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 32#64) .discarded (word128OfBytesLE atom192.bytes (60 * i + 32)) ∗
             ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) + 44#64) .discarded (word128OfBytesLE atom192.bytes (60 * i + 44)))
        cases rem' with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add] at hp_r hs_r hp_f hs_f
          ir_branch_bv hbr58; swap
          · exfalso; simp only [beq_eq_false_iff_ne] at hbr58
            exact hbr58 (by rw [← BitVec.ofNat_add, show i + 1 + 1 = 31 by omega])
          ir_enter; ir_steps
          ir_branch_bv hbr97; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr97; exact (by decide : (30#64 : BitVec 64) ≠ 0#64) hbr97
          have htake30 : (constPolysToPolys cp30Polys).take (i + 1) = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
            rw [show i + 1 = 30 by omega, List.take_of_length_le (by rfl)]
            simp [completeBasisPolys, enumeratePts_length, hn30]
          rw [show (30#64 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn30],
            show (OfNat.ofNat 30 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn30]]
          refine VDec.IR.IRReaches.bupd ?_ (ir_alloc_sum_103 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post j ys ptPtr basisPtr _ _ _
            (pCur - mallocPhysCost 60) (sCur - mallocSlotsCost 60) pa sa
            (RODataAtomLoaded atom192 pl ∗ R) (by omega) (by omega)
            (by rw [hn30]; simp only [Nat.reduceMul]; omega) (by rw [hn30]; simp only [Nat.reduceMul]; omega)
            (by rw [hn30]; simp only [Nat.reduceMul]; omega) (by rw [hn30]; simp only [Nat.reduceMul]; omega)
            (simdRegsOk_fmov hsimd_c _ _ _) hb_ne (by omega) (by rw [hn30]; simpa using hb_bnd.2) hk104)
          simp only [hn30]
          rw [← htake30]
          have h24un := ptsToU64_3_weaken_uninit (ab 0 + 868#64) 30#64 basisPtr (BitVec.ofNat 64 (i + 1))
          have ha876 : ab 0 + 868#64 + 8#64 = ab 0 + 876#64 := by rw [BitVec.add_assoc]; rfl
          have ha884 : ab 0 + 868#64 + 16#64 = ab 0 + 884#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha876, ha884] at h24un
          rw [← hjoin_row] at hstep_own
          rw [show 24 * 0 = 0 by rfl, ptsToUninit_zero]
          simp only [show (BitVec.zeroExtend 64 30#32) = 30#64 by decide,
            show (BitVec.zeroExtend 64 60#32).toNat = 60 by decide,
            show (24 * 30 : Nat) = 720 by decide]
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono h24un (sepConj_mono hstep_own (sepConj_mono hdrop_ro Entails.rfl)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
        | succ rem'' =>
          simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
          ir_branch_bv hbr58
          · exfalso; simp only [beq_iff_eq] at hbr58
            rw [← BitVec.ofNat_add] at hbr58
            have := congrArg BitVec.toNat hbr58; simp at this; omega
          have hro_next : (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i)) + 60#64 =
              pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * (i + 1)) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 60 * i + 60 = 60 * (i + 1) by omega]
          have hi_next : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 1 + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          have ho_next : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
            rw [← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
          rw [hro_next, hi_next, ho_next]
          refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1) (pCur - mallocPhysCost 60) (sCur - mallocSlotsCost 60)
            _ _ _ (by omega) (by omega) (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (simdRegsOk_fmov hsimd_c _ _ _))
          rw [← hjoin_row] at hstep_own
          simp only [show (BitVec.zeroExtend 64 30#32) = 30#64 by decide,
            show (BitVec.zeroExtend 64 60#32).toNat = 60 by decide]
          exact Entails.trans (by sep_perm)
            (sepConj_mono hstep_own (sepConj_mono hdrop_ro Entails.rfl)) |>.trans (by sep_perm)
      · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩

private theorem ir_tables_n34_91 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn34 : ys.length = 34) (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa (RODataAtomLoaded atom193 pl ∗ R)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 91
      [.i64 34#64, .i64 ptPtr, .i64 24#64, .i64 0x7ffffffffffffffe#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full 34#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗ RODataAtomLoaded atom193 pl ∗ R)
      (pnTailPost post) := by
  have hp_c : mallocPhysCost 816 + 35 * mallocPhysCost 68 ≤ pa := by
    rw [hn34] at hpa; have := basisMaxPhys_ge 34; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hs_c : mallocSlotsCost 816 + 35 * mallocSlotsCost 68 ≤ sa := by
    rw [hn34] at hsa; have := basisMaxSlots_ge 34; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hun24 : ptsToUninit (ab 0 + 868#64) 24 =
      (ptsToUninit (ab 0 + 868#64) 8 ∗ ptsToUninit (ab 0 + 876#64) 8 ∗ ptsToUninit (ab 0 + 884#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩; ir_steps
    ir_branch_bv hbr91; · exfalso; simp only [beq_iff_eq] at hbr91; exact hb_ne hbr91
    ir_enter; ir_sep_rw [hun24]; ir_steps
    suffices hloop : ∀ (rem i pCur sCur : Nat) (v8c v9c v10c : BitVec 128),
        1 ≤ rem → i + rem = 34 →
        (rem + 1) * mallocPhysCost 68 ≤ pCur → (rem + 1) * mallocSlotsCost 68 ≤ sCur →
        pa - basisMaxPhysCost 34 ≤ pCur - (rem + 1) * mallocPhysCost 68 →
        sa - basisMaxSlotsCost 34 ≤ sCur - (rem + 1) * mallocSlotsCost 68 →
        SimdRegsOk v8c v9c v10c →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 94
          [.i64 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i)),
           .i64 (BitVec.ofNat 64 (i + 1)), .i64 basisPtr, .i64 (BitVec.ofNat 64 (24 * i)),
           .i64 34#64, .i64 ptPtr, .i64 24#64, .i64 0x7ffffffffffffffe#64,
           .v128 v8c, .v128 v9c, .v128 v10c]
          (ptsToU64 (ab 0 + 180#64) .full 34#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 868#64) .full 34#64 ∗ ptsToU64 (ab 0 + 876#64) .full basisPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 i) ∗
           PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp34Polys).take i) ∗
           ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
           m.Block basisPtr 816 ∗ m.Heap pCur sCur ∗ RODataAtomLoaded atom193 pl ∗ R)
          (pnTailPost post) by
      have hsym27 := pnCallees_symAddr_27 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      rw [hsym27, show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 (0 + 1) from rfl,
          show (0#64 : BitVec 64) = BitVec.ofNat 64 (24 * 0) from rfl,
          show pl.atomAddr atom193.id = pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * 0) by simp]
      refine VDec.IR.IRReaches.conseq ?_ (hloop 34 0 (pa - mallocPhysCost 816) (sa - mallocSlotsCost 816) _ _ _
        (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
        (by have := basisMaxPhys_ge 34; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (by have := basisMaxSlots_ge 34; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (simdRegsOk_fmov hsimd _ _ _))
      rw [show (BitVec.zeroExtend 64 816#32).toNat = 816 from rfl]
      simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn]; sep_perm
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro i pCur sCur v8c v9c v10c _ hsum hp_r hs_r hp_f hs_f hsimd_c
      simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
      have hi34 : i < (constPolysToPolys cp34Polys).length := by change i < 34; omega
      ir_enter; ir_steps
      ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      ir_steps
      ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pCur sCur) with rowPtr
      · ir_pure_left ⟨hr_ne, hr_al, hr_bnd⟩; ir_steps
        ir_branch_bv hbr94; · exfalso; simp only [beq_iff_eq] at hbr94; exact hr_ne hbr94
        ir_enter
        have hro_row : RODataAtomLoaded atom193 pl ⊢
            (RODataAtomLoaded atom193 pl ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i)) .discarded (word128OfBytesLE atom193.bytes (68 * i)) ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 16#64) .discarded (word128OfBytesLE atom193.bytes (68 * i + 16)) ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 32#64) .discarded (word128OfBytesLE atom193.bytes (68 * i + 32)) ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 32#64 + 16#64) .discarded (word128OfBytesLE atom193.bytes (68 * i + 48)) ∗
             ptsToU32 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 64#64) .discarded (word32OfBytesLE atom193.bytes (68 * i + 64))) := by
          have h01 := ro_slice_pair128 (atom := atom193) pl (68 * i) (by show 68 * i + 32 ≤ 2312; omega) rfl atom193_len
          have h23 := ro_slice_pair128 (atom := atom193) pl (68 * i + 32) (by show 68 * i + 32 + 32 ≤ 2312; omega) rfl atom193_len
          have h4 := ro_slice_u32 (atom := atom193) pl (68 * i + 64) (by show 68 * i + 64 + 4 ≤ 2312; omega) rfl atom193_len
          rw [show pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i + 32) = pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 32#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
              show 68 * i + 32 + 16 = 68 * i + 48 by omega] at h23
          rw [show pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i + 64) = pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 64#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h4
          refine Entails.trans (Entails.of_eq (pers_dup _)) (Entails.trans (sepConj_mono Entails.rfl
            (Entails.trans (Entails.of_eq (pers_dup _))
              (sepConj_mono h01 (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h23 h4))))) (by sep_perm))
        have hrow_un : ptsToUninit rowPtr 68 =
            (ptsToUninit rowPtr 32 ∗ ptsToUninit (rowPtr + 32#64) 32 ∗ ptsToUninit (rowPtr + 64#64) 4) := by
          rw [show (68 : Nat) = 32 + (32 + 4) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc]; rfl
        ir_sep_rw [hro_row, hrow_un]
        ir_steps
        ir_branch_bv hbr95; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr95
          have hsub : BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
          rw [hsub] at hbr95
          have := congrArg BitVec.toNat hbr95; simp at this; omega
        ir_enter
        have hsl_un : ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
            (ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
             ptsToUninit ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) 8 ∗
             ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
          have h24 : ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) + 8#64 =
              basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
            rw [BitVec.add_assoc, show (16#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
          rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega), h24]
        ir_sep_rw [hsl_un]
        ir_steps
        have hjoin_row :
            (ptsTo rowPtr .full (leBytes128 (word128OfBytesLE atom193.bytes (68 * i))) ∗
             ptsTo (rowPtr + 16#64) .full (leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 16))) ∗
             ptsTo (rowPtr + 32#64) .full (leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 32))) ∗
             ptsTo (rowPtr + 32#64 + 16#64) .full (leBytes128 (word128OfBytesLE atom193.bytes (68 * i + 48))) ∗
             ptsToU32 (rowPtr + 64#64) .full (word32OfBytesLE atom193.bytes (68 * i + 64))) =
            ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi34).coefficients) := by
          unfold ptsToU32
          conv_rhs =>
            rw [← row34_bytes hi34, ptsTo_append (by simp),
                List.length_append, length_leBytes128, length_leBytes128,
                ptsTo_append (by simp), length_leBytes128]
          rw [sepConj_assoc]
          congr 2
          conv_rhs =>
            rw [ptsTo_append (by simp), List.length_append, length_leBytes128, length_leBytes128,
                ptsTo_append (by simp), length_leBytes128]
          rw [sepConj_assoc]
          simp only [show (BitVec.ofNat 64 (16 + 16)) = 32#64 from rfl,
            show rowPtr + 32#64 + 32#64 = rowPtr + 64#64 by rw [BitVec.add_assoc]; rfl]
        have hslot_bnd : (basisPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
          have h816 : basisPtr.toNat + 816 ≤ 2 ^ 64 := by simpa using hb_bnd.2
          rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hstep_own :
            (PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp34Polys).take i) ∗
             ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i)) .full 34#64 ∗
             ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full rowPtr ∗
             ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full 34#64 ∗
             ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp34Polys)[i]'hi34).coefficients) ∗
             m.Block rowPtr 68) ⊢
            PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp34Polys).take (i + 1)) := by
          refine Entails.trans ?_ (polySliceOwn_take_succ hi34)
          refine Entails.trans ?_ (sepConj_mono_right _ (polyOwn_of_exact m.Block
            (basisPtr + BitVec.ofNat 64 (24 * i)) rowPtr ((constPolysToPolys cp34Polys)[i]'hi34) 34
            (cp34_lens _ (List.getElem_mem hi34)) (by omega) (by omega) hslot_bnd hr_ne (by omega)
            (by simpa using hr_bnd.2)))
          sep_perm
        have hdrop_ro := sep_drop
            (RODataAtomLoaded atom193 pl ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i)) .discarded (word128OfBytesLE atom193.bytes (68 * i)) ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 16#64) .discarded (word128OfBytesLE atom193.bytes (68 * i + 16)) ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 32#64) .discarded (word128OfBytesLE atom193.bytes (68 * i + 32)) ∗
             ptsToU128 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 32#64 + 16#64) .discarded (word128OfBytesLE atom193.bytes (68 * i + 48)) ∗
             ptsToU32 (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i) + 64#64) .discarded (word32OfBytesLE atom193.bytes (68 * i + 64)))
        cases rem' with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add] at hp_r hs_r hp_f hs_f
          ir_branch_bv hbr93; swap
          · exfalso; simp only [beq_eq_false_iff_ne] at hbr93
            exact hbr93 (by rw [← BitVec.ofNat_add, show i + 1 + 1 = 35 by omega])
          ir_enter; ir_steps
          ir_branch_bv hbr97; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr97; exact (by decide : (34#64 : BitVec 64) ≠ 0#64) hbr97
          have htake34 : (constPolysToPolys cp34Polys).take (i + 1) = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
            rw [show i + 1 = 34 by omega, List.take_of_length_le (by rfl)]
            simp [completeBasisPolys, enumeratePts_length, hn34]
          rw [show (34#64 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn34],
            show (OfNat.ofNat 34 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn34]]
          refine VDec.IR.IRReaches.bupd ?_ (ir_alloc_sum_103 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post j ys ptPtr basisPtr _ _ _
            (pCur - mallocPhysCost 68) (sCur - mallocSlotsCost 68) pa sa
            (RODataAtomLoaded atom193 pl ∗ R) (by omega) (by omega)
            (by rw [hn34]; simp only [Nat.reduceMul]; omega) (by rw [hn34]; simp only [Nat.reduceMul]; omega)
            (by rw [hn34]; simp only [Nat.reduceMul]; omega) (by rw [hn34]; simp only [Nat.reduceMul]; omega)
            (simdRegsOk_fmov hsimd_c _ _ _) hb_ne (by omega) (by rw [hn34]; simpa using hb_bnd.2) hk104)
          simp only [hn34]
          rw [← htake34]
          have h24un := ptsToU64_3_weaken_uninit (ab 0 + 868#64) 34#64 basisPtr (BitVec.ofNat 64 (i + 1))
          have ha876 : ab 0 + 868#64 + 8#64 = ab 0 + 876#64 := by rw [BitVec.add_assoc]; rfl
          have ha884 : ab 0 + 868#64 + 16#64 = ab 0 + 884#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha876, ha884] at h24un
          rw [← hjoin_row] at hstep_own
          rw [show 24 * 0 = 0 by rfl, ptsToUninit_zero]
          simp only [show (BitVec.zeroExtend 64 34#32) = 34#64 by decide,
            show (BitVec.zeroExtend 64 68#32).toNat = 68 by decide,
            show (24 * 34 : Nat) = 816 by decide]
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono h24un (sepConj_mono hstep_own (sepConj_mono hdrop_ro Entails.rfl)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
        | succ rem'' =>
          simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
          ir_branch_bv hbr93
          · exfalso; simp only [beq_iff_eq] at hbr93
            rw [← BitVec.ofNat_add] at hbr93
            have := congrArg BitVec.toNat hbr93; simp at this; omega
          have hro_next : (pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * i)) + 68#64 =
              pl.atomAddr atom193.id + BitVec.ofNat 64 (68 * (i + 1)) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 68 * i + 68 = 68 * (i + 1) by omega]
          have hi_next : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 1 + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          have ho_next : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
            rw [← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
          rw [hro_next, hi_next, ho_next]
          refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1) (pCur - mallocPhysCost 68) (sCur - mallocSlotsCost 68)
            _ _ _ (by omega) (by omega) (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (simdRegsOk_fmov hsimd_c _ _ _))
          rw [← hjoin_row] at hstep_own
          simp only [show (BitVec.zeroExtend 64 34#32) = 34#64 by decide,
            show (BitVec.zeroExtend 64 68#32).toNat = 68 by decide]
          exact Entails.trans (by sep_perm)
            (sepConj_mono hstep_own (sepConj_mono hdrop_ro Entails.rfl)) |>.trans (by sep_perm)
      · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩

private theorem ir_tables_n36_73 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn36 : ys.length = 36) (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa (RODataAtomLoaded atom194 pl ∗ R)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 73
      [.i64 36#64, .i64 ptPtr, .i64 24#64, .i64 0x7ffffffffffffffe#64, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 180#64) .full 36#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗ RODataAtomLoaded atom194 pl ∗ R)
      (pnTailPost post) := by
  have hp_c : mallocPhysCost 864 + 37 * mallocPhysCost 72 ≤ pa := by
    rw [hn36] at hpa; have := basisMaxPhys_ge 36; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hs_c : mallocSlotsCost 864 + 37 * mallocSlotsCost 72 ≤ sa := by
    rw [hn36] at hsa; have := basisMaxSlots_ge 36; simp only [Nat.reduceMul, Nat.reduceAdd] at this; omega
  have hun24 : ptsToUninit (ab 0 + 868#64) 24 =
      (ptsToUninit (ab 0 + 868#64) 8 ∗ ptsToUninit (ab 0 + 876#64) 8 ∗ ptsToUninit (ab 0 + 884#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  ir_enter
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa) with basisPtr
  · ir_pure_left ⟨hb_ne, hb_al, hb_bnd⟩; ir_steps
    ir_branch_bv hbr73; · exfalso; simp only [beq_iff_eq] at hbr73; exact hb_ne hbr73
    ir_enter; ir_sep_rw [hun24]; ir_steps
    suffices hloop : ∀ (rem i pCur sCur : Nat) (v8c v9c v10c : BitVec 128),
        1 ≤ rem → i + rem = 36 →
        (rem + 1) * mallocPhysCost 72 ≤ pCur → (rem + 1) * mallocSlotsCost 72 ≤ sCur →
        pa - basisMaxPhysCost 36 ≤ pCur - (rem + 1) * mallocPhysCost 72 →
        sa - basisMaxSlotsCost 36 ≤ sCur - (rem + 1) * mallocSlotsCost 72 →
        SimdRegsOk v8c v9c v10c →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 76
          [.i64 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i)),
           .i64 (BitVec.ofNat 64 (i + 1)), .i64 basisPtr, .i64 (BitVec.ofNat 64 (24 * i)),
           .i64 36#64, .i64 ptPtr, .i64 24#64, .i64 0x7ffffffffffffffe#64,
           .v128 v8c, .v128 v9c, .v128 v10c]
          (ptsToU64 (ab 0 + 180#64) .full 36#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 868#64) .full 36#64 ∗ ptsToU64 (ab 0 + 876#64) .full basisPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 i) ∗
           PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp36Polys).take i) ∗
           ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
           m.Block basisPtr 864 ∗ m.Heap pCur sCur ∗ RODataAtomLoaded atom194 pl ∗ R)
          (pnTailPost post) by
      have hsym25 := pnCallees_symAddr_25 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      rw [hsym25, show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 (0 + 1) from rfl,
          show (0#64 : BitVec 64) = BitVec.ofNat 64 (24 * 0) from rfl,
          show pl.atomAddr atom194.id = pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * 0) by simp]
      refine VDec.IR.IRReaches.conseq ?_ (hloop 36 0 (pa - mallocPhysCost 864) (sa - mallocSlotsCost 864) _ _ _
        (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
        (by have := basisMaxPhys_ge 36; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (by have := basisMaxSlots_ge 36; simp only [Nat.reduceMul, Nat.reduceAdd] at this ⊢; omega)
        (simdRegsOk_fmov hsimd _ _ _))
      rw [show (BitVec.zeroExtend 64 864#32).toNat = 864 from rfl]
      simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn]; sep_perm
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro i pCur sCur v8c v9c v10c _ hsum hp_r hs_r hp_f hs_f hsimd_c
      simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
      have hi36 : i < (constPolysToPolys cp36Polys).length := by change i < 36; omega
      ir_enter; ir_steps
      ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      ir_steps
      ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pCur sCur) with rowPtr
      · ir_pure_left ⟨hr_ne, hr_al, hr_bnd⟩; ir_steps
        ir_branch_bv hbr76; · exfalso; simp only [beq_iff_eq] at hbr76; exact hr_ne hbr76
        ir_enter
        have hro_row : RODataAtomLoaded atom194 pl ⊢
            (RODataAtomLoaded atom194 pl ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i)) .discarded (word128OfBytesLE atom194.bytes (72 * i)) ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 16#64) .discarded (word128OfBytesLE atom194.bytes (72 * i + 16)) ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 32#64) .discarded (word128OfBytesLE atom194.bytes (72 * i + 32)) ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 32#64 + 16#64) .discarded (word128OfBytesLE atom194.bytes (72 * i + 48)) ∗
             ptsToU64 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 64#64) .discarded (word64OfBytesLE atom194.bytes (72 * i + 64))) := by
          have h01 := ro_slice_pair128 (atom := atom194) pl (72 * i) (by show 72 * i + 32 ≤ 2592; omega) rfl atom194_len
          have h23 := ro_slice_pair128 (atom := atom194) pl (72 * i + 32) (by show 72 * i + 32 + 32 ≤ 2592; omega) rfl atom194_len
          have h4 := ro_slice_u64 (atom := atom194) pl (72 * i + 64) (by show 72 * i + 64 + 8 ≤ 2592; omega) rfl atom194_len
          rw [show pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i + 32) = pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 32#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
              show 72 * i + 32 + 16 = 72 * i + 48 by omega] at h23
          rw [show pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i + 64) = pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 64#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h4
          refine Entails.trans (Entails.of_eq (pers_dup _)) (Entails.trans (sepConj_mono Entails.rfl
            (Entails.trans (Entails.of_eq (pers_dup _))
              (sepConj_mono h01 (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono h23 h4))))) (by sep_perm))
        have hrow_un : ptsToUninit rowPtr 72 =
            (ptsToUninit rowPtr 32 ∗ ptsToUninit (rowPtr + 32#64) 32 ∗ ptsToUninit (rowPtr + 64#64) 8) := by
          rw [show (72 : Nat) = 32 + (32 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc]; rfl
        ir_sep_rw [hro_row, hrow_un]
        ir_steps
        ir_branch_bv hbr77; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr77
          have hsub : BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
          rw [hsub] at hbr77
          have := congrArg BitVec.toNat hbr77; simp at this; omega
        ir_enter
        have hsl_un : ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
            (ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
             ptsToUninit ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) 8 ∗
             ptsToUninit (basisPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
          have h24 : ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) + 8#64 =
              basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
            rw [BitVec.add_assoc, show (16#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
          rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega), h24]
        ir_sep_rw [hsl_un]
        ir_steps
        have hjoin_row :
            (ptsTo rowPtr .full (leBytes128 (word128OfBytesLE atom194.bytes (72 * i))) ∗
             ptsTo (rowPtr + 16#64) .full (leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 16))) ∗
             ptsTo (rowPtr + 32#64) .full (leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 32))) ∗
             ptsTo (rowPtr + 32#64 + 16#64) .full (leBytes128 (word128OfBytesLE atom194.bytes (72 * i + 48))) ∗
             ptsToU64 (rowPtr + 64#64) .full (word64OfBytesLE atom194.bytes (72 * i + 64))) =
            ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi36).coefficients) := by
          unfold ptsToU64
          conv_rhs =>
            rw [← row36_bytes hi36, ptsTo_append (by simp),
                List.length_append, length_leBytes128, length_leBytes128,
                ptsTo_append (by simp), length_leBytes128]
          rw [sepConj_assoc]
          congr 2
          conv_rhs =>
            rw [ptsTo_append (by simp), List.length_append, length_leBytes128, length_leBytes128,
                ptsTo_append (by simp), length_leBytes128]
          rw [sepConj_assoc]
          simp only [show (BitVec.ofNat 64 (16 + 16)) = 32#64 from rfl,
            show rowPtr + 32#64 + 32#64 = rowPtr + 64#64 by rw [BitVec.add_assoc]; rfl]
        have hslot_bnd : (basisPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
          have h864 : basisPtr.toNat + 864 ≤ 2 ^ 64 := by simpa using hb_bnd.2
          rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hstep_own :
            (PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp36Polys).take i) ∗
             ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i)) .full 36#64 ∗
             ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 8#64) .full rowPtr ∗
             ptsToU64 ((basisPtr + BitVec.ofNat 64 (24 * i)) + 16#64) .full 36#64 ∗
             ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp36Polys)[i]'hi36).coefficients) ∗
             m.Block rowPtr 72) ⊢
            PolySliceOwn m.Block basisPtr .full ((constPolysToPolys cp36Polys).take (i + 1)) := by
          refine Entails.trans ?_ (polySliceOwn_take_succ hi36)
          refine Entails.trans ?_ (sepConj_mono_right _ (polyOwn_of_exact m.Block
            (basisPtr + BitVec.ofNat 64 (24 * i)) rowPtr ((constPolysToPolys cp36Polys)[i]'hi36) 36
            (cp36_lens _ (List.getElem_mem hi36)) (by omega) (by omega) hslot_bnd hr_ne (by omega)
            (by simpa using hr_bnd.2)))
          sep_perm
        have hdrop_ro := sep_drop
            (RODataAtomLoaded atom194 pl ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i)) .discarded (word128OfBytesLE atom194.bytes (72 * i)) ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 16#64) .discarded (word128OfBytesLE atom194.bytes (72 * i + 16)) ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 32#64) .discarded (word128OfBytesLE atom194.bytes (72 * i + 32)) ∗
             ptsToU128 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 32#64 + 16#64) .discarded (word128OfBytesLE atom194.bytes (72 * i + 48)) ∗
             ptsToU64 (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i) + 64#64) .discarded (word64OfBytesLE atom194.bytes (72 * i + 64)))
        cases rem' with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add] at hp_r hs_r hp_f hs_f
          ir_branch_bv hbr75; swap
          · exfalso; simp only [beq_eq_false_iff_ne] at hbr75
            exact hbr75 (by rw [← BitVec.ofNat_add, show i + 1 + 1 = 37 by omega])
          ir_enter; ir_steps
          ir_branch_bv hbr97; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr97; exact (by decide : (36#64 : BitVec 64) ≠ 0#64) hbr97
          have htake36 : (constPolysToPolys cp36Polys).take (i + 1) = completeBasisPolys (PolyEncoder.enumeratePts 0 ys) := by
            rw [show i + 1 = 36 by omega, List.take_of_length_le (by rfl)]
            simp [completeBasisPolys, enumeratePts_length, hn36]
          rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn36],
            show (OfNat.ofNat 36 : BitVec 64) = BitVec.ofNat 64 ys.length by simp [hn36]]
          refine VDec.IR.IRReaches.bupd ?_ (ir_alloc_sum_103 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post j ys ptPtr basisPtr _ _ _
            (pCur - mallocPhysCost 72) (sCur - mallocSlotsCost 72) pa sa
            (RODataAtomLoaded atom194 pl ∗ R) (by omega) (by omega)
            (by rw [hn36]; simp only [Nat.reduceMul]; omega) (by rw [hn36]; simp only [Nat.reduceMul]; omega)
            (by rw [hn36]; simp only [Nat.reduceMul]; omega) (by rw [hn36]; simp only [Nat.reduceMul]; omega)
            (simdRegsOk_fmov hsimd_c _ _ _) hb_ne (by omega) (by rw [hn36]; simpa using hb_bnd.2) hk104)
          simp only [hn36]
          rw [← htake36]
          have h24un := ptsToU64_3_weaken_uninit (ab 0 + 868#64) 36#64 basisPtr (BitVec.ofNat 64 (i + 1))
          have ha876 : ab 0 + 868#64 + 8#64 = ab 0 + 876#64 := by rw [BitVec.add_assoc]; rfl
          have ha884 : ab 0 + 868#64 + 16#64 = ab 0 + 884#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha876, ha884] at h24un
          rw [← hjoin_row] at hstep_own
          rw [show 24 * 0 = 0 by rfl, ptsToUninit_zero]
          simp only [show (BitVec.zeroExtend 64 36#32) = 36#64 by decide,
            show (BitVec.zeroExtend 64 72#32).toNat = 72 by decide,
            show (24 * 36 : Nat) = 864 by decide]
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono h24un (sepConj_mono hstep_own (sepConj_mono hdrop_ro Entails.rfl)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
        | succ rem'' =>
          simp only [Nat.add_mul, Nat.one_mul] at hp_r hs_r hp_f hs_f
          ir_branch_bv hbr75
          · exfalso; simp only [beq_iff_eq] at hbr75
            rw [← BitVec.ofNat_add] at hbr75
            have := congrArg BitVec.toNat hbr75; simp at this; omega
          have hro_next : (pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * i)) + 72#64 =
              pl.atomAddr atom194.id + BitVec.ofNat 64 (72 * (i + 1)) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 72 * i + 72 = 72 * (i + 1) by omega]
          have hi_next : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 1 + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          have ho_next : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
            rw [← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
          rw [hro_next, hi_next, ho_next]
          refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1) (pCur - mallocPhysCost 72) (sCur - mallocSlotsCost 72)
            _ _ _ (by omega) (by omega) (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (simdRegsOk_fmov hsimd_c _ _ _))
          rw [← hjoin_row] at hstep_own
          simp only [show (BitVec.zeroExtend 64 36#32) = 36#64 by decide,
            show (BitVec.zeroExtend 64 72#32).toNat = 72 by decide]
          exact Entails.trans (by sep_perm)
            (sepConj_mono hstep_own (sepConj_mono hdrop_ro Entails.rfl)) |>.trans (by sep_perm)
      · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩
  · exact ⟨by simp, by simp [MAX_MALLOC_REQ], by simp, by simp, by simp; omega, by simp; omega⟩

/-! ## 3. Master Basis Dispatch (`B52 → B98 / B104 / B80`) -/

theorem ir_tables_dispatch_52 (j : Nat) (ys : List GF16) (ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hn65536 : ys.length ≤ 65536)
    (hpa : basisMaxPhysCost ys.length ≤ pa) (hsa : basisMaxSlotsCost ys.length ≤ sa)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk98 : ys.length = 0 →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 98
        [.i64 0#64, .i64 8#64, .i64 24#64, .i64 ptPtr, .i64 0x7ffffffffffffffe#64,
         .v128 0x80008000800080008000800080008#128, .v128 v9, .v128 v10, .v128 v8]
        (ptsToU64 (ab 0 + 180#64) .full 0#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗
         RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
         RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
        (pnTailPost post))
    (hk104 : BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R))
    (hk80 : 2 ≤ ys.length → ys.length ≠ 3 → ys.length ≠ 5 →
        ys.length ≠ 30 → ys.length ≠ 34 → ys.length ≠ 36 →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 80
        [.i64 (BitVec.ofNat 64 (4 * ys.length)), .i64 ptPtr, .i64 0x7ffffffffffffffe#64,
         .i64 24#64, .v128 v8, .v128 v9, .v128 v10]
        (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗
         RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
         RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 52
      [.i64 (BitVec.ofNat 64 ys.length), .i64 (BitVec.ofNat 64 j),
       .i64 (BitVec.ofNat 64 (4 * ys.length)), .i64 24#64, .i64 ptPtr,
       .i64 0x7ffffffffffffffe#64, .v128 v8,
       .v128 0x80008000800080008000800080008#128, .v128 v9, .v128 v10]
      (ptsToUninit (ab 0 + 180#64) 8 ∗ ptsToUninit (ab 0 + 60#64) 8 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ m.Heap pa sa ∗
       RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
      (pnTailPost post) := by
  ir_enter; ir_steps
  by_cases hle4 : ys.length ≤ 4
  · ir_branch_bv hbr52; swap
    · exfalso; simp only [BitVec.sle_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at hbr52; omega
    ir_enter
    by_cases hn0 : ys.length = 0
    · ir_branch_bv hbr62; swap
      · exfalso; simp only [beq_eq_false_iff_ne] at hbr62; exact hbr62 (by simp [hn0])
      ir_enter; simp only [hn0] at hk98 ⊢
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hk98 trivial)
    · ir_branch_bv hbr62
      · exfalso; simp only [beq_iff_eq] at hbr62
        have := congrArg BitVec.toNat hbr62; simp at this; omega
      ir_enter
      by_cases hn1 : ys.length = 1
      · ir_branch_bv hbr63; swap
        · exfalso; simp only [beq_eq_false_iff_ne] at hbr63; exact hbr63 (by simp [hn1])
        have h := ir_tables_n1_100 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j ys ptPtr v8 v9 v10 pa sa
          (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
           RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
          hn1 hpa hsa hsimd hk104
        simp only [hn1] at h ⊢
        exact VDec.IR.IRReaches.conseq (by sep_perm) h
      · ir_branch_bv hbr63
        · exfalso; simp only [beq_iff_eq] at hbr63
          have := congrArg BitVec.toNat hbr63; simp at this; omega
        ir_enter
        by_cases hn3 : ys.length = 3
        · ir_branch_bv hbr64
          · exfalso; simp only [bne_iff_ne] at hbr64; exact hbr64 (by simp [hn3])
          have h := ir_tables_n3_65 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post j ys ptPtr v8 v9 v10 pa sa
            (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
             RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
            hn3 hpa hsa hsimd hk104
          simp only [hn3] at h ⊢
          exact VDec.IR.IRReaches.conseq (by sep_perm) h
        · ir_branch_bv hbr64; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr64
            have := congrArg BitVec.toNat hbr64; simp at this; omega
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hk80 (by omega) hn3 (by omega) (by omega) (by omega) (by omega))
  · ir_branch_bv hbr52
    · exfalso; simp only [BitVec.sle_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at hbr52; omega
    ir_enter
    by_cases hgt33 : 33 < ys.length
    · ir_branch_bv hbr53; swap
      · exfalso; simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at hbr53; omega
      ir_enter
      by_cases hn34 : ys.length = 34
      · ir_branch_bv hbr71; swap
        · exfalso; simp only [beq_eq_false_iff_ne] at hbr71; exact hbr71 (by simp [hn34])
        have h := ir_tables_n34_91 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j ys ptPtr v8 v9 v10 pa sa
          (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
          hn34 hpa hsa hsimd
          (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
            VDec.IR.IRReaches.conseq (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3))
        simp only [hn34] at h ⊢
        exact VDec.IR.IRReaches.conseq (by sep_perm) h
      · ir_branch_bv hbr71
        · exfalso; simp only [beq_iff_eq] at hbr71
          have := congrArg BitVec.toNat hbr71; simp at this; omega
        ir_enter
        by_cases hn36 : ys.length = 36
        · ir_branch_bv hbr72
          · exfalso; simp only [bne_iff_ne] at hbr72; exact hbr72 (by simp [hn36])
          have h := ir_tables_n36_73 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post j ys ptPtr v8 v9 v10 pa sa
            (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗ RODataAtomLoaded atom193 pl ∗ R)
            hn36 hpa hsa hsimd
            (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
              VDec.IR.IRReaches.conseq (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3))
          simp only [hn36] at h ⊢
          exact VDec.IR.IRReaches.conseq (by sep_perm) h
        · ir_branch_bv hbr72; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr72
            have := congrArg BitVec.toNat hbr72; simp at this; omega
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hk80 (by omega) (by omega) (by omega) (by omega) hn34 hn36)
    · ir_branch_bv hbr53
      · exfalso; simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at hbr53; omega
      ir_enter
      by_cases hn5 : ys.length = 5
      · ir_branch_bv hbr54; swap
        · exfalso; simp only [beq_eq_false_iff_ne] at hbr54; exact hbr54 (by simp [hn5])
        have h := ir_tables_n5_83 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post j ys ptPtr v8 v9 v10 pa sa
          (RODataAtomLoaded atom192 pl ∗ RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
          hn5 hpa hsa hsimd
          (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
            VDec.IR.IRReaches.conseq (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3))
        simp only [hn5] at h ⊢
        exact VDec.IR.IRReaches.conseq (by sep_perm) h
      · ir_branch_bv hbr54
        · exfalso; simp only [beq_iff_eq] at hbr54
          have := congrArg BitVec.toNat hbr54; simp at this; omega
        ir_enter
        by_cases hn30 : ys.length = 30
        · ir_branch_bv hbr55
          · exfalso; simp only [bne_iff_ne] at hbr55; exact hbr55 (by simp [hn30])
          have h := ir_tables_n30_56 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post j ys ptPtr v8 v9 v10 pa sa
            (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)
            hn30 hpa hsa hsimd
            (fun b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3 =>
              VDec.IR.IRReaches.conseq (by sep_perm) (hk104 b s v8' v9' v10' hs' hb1 hb2 hb3 hs1 hs2 hs3))
          simp only [hn30] at h ⊢
          exact VDec.IR.IRReaches.conseq (by sep_perm) h
        · ir_branch_bv hbr55; swap
          · exfalso; simp only [bne_eq_false_iff_eq] at hbr55
            have := congrArg BitVec.toNat hbr55; simp at this; omega
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hk80 (by omega) (by omega) hn5 hn30 (by omega) (by omega))

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables
