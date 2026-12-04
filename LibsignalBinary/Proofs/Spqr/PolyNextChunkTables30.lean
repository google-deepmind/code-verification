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
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows30 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` `.rodata` Basis Table `N = 30` (`PolyNextChunkTables30`)

Shared `.rodata` slice extractors, shared `0x0a5c .. 0x0ae8` epilogue (`exit_a5c_to_ae8`), and
the `N = 30` precomputed `.rodata` basis loop (`0x05ac .. 0x0668`, `atom192`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pers_dup bupd_intro bupd_mono bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open Carbon.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly PolyEncoder constPolysToPolys)
open CryptoVerification.SpqrV1.Poly.NextChunk (cp30Polys)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  completeBasisPolys enumeratePts_length SpqrPolyNextChunkPlacement d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add polySliceOwn_append ptsTo_u64_pair
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  basisMaxPhysCost basisMaxSlotsCost polyOwn_of_exact LagrangeSumGoal
  reaches_bupd_from_2nd reaches_pull_alloc4 alloc_outbuf_ad0
  X29SimdPres reaches_x29SimdPres pure_alloc_const
)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom)

private abbrev atom192 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom

/-! ## 1. Shared `.rodata` Slice Helpers & `0x0a5c .. 0x0ae8` Epilogue -/

theorem polySliceOwn_take_succ (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (ps : List Poly) {i : Nat} (hi : i < ps.length) :
    (PolySliceOwn block base .full (ps.take i) ∗
     PolyOwn block (base + BitVec.ofNat 64 (24 * i)) .full ps[i]) =
    PolySliceOwn block base .full (ps.take (i + 1)) := by
  have htake : ps.take (i + 1) = ps.take i ++ [ps[i]] := List.take_succ_eq_append_getElem hi
  rw [htake, polySliceOwn_append, List.length_take_of_le (Nat.le_of_lt hi)]
  dsimp only [PolySliceOwn]
  rw [sepConj_emp]

theorem ro_pair128 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (w0 w1 : BitVec 128)
    (hsub : off + 32 ≤ atom.size)
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size)
    (hbs : (atom.bytes.drop off).take 32 = leBytes128 w0 ++ leBytes128 w1) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded (leBytes128 w0 ++ leBytes128 w1) := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
    (off := off) (len := 32) hsub hnorel hlen
  rwa [hbs] at hex

theorem ro_u128 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (w : BitVec 128)
    (hsub : off + 16 ≤ atom.size)
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size)
    (hbs : (atom.bytes.drop off).take 16 = leBytes128 w) :
    RODataAtomLoaded atom pl ⊢
      ptsToU128 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded w := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
    (off := off) (len := 16) hsub hnorel hlen
  rwa [hbs] at hex

theorem ro_u32 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (w : BitVec 32)
    (hsub : off + 4 ≤ atom.size)
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size)
    (hbs : (atom.bytes.drop off).take 4 = leBytes32 w) :
    RODataAtomLoaded atom pl ⊢
      ptsToU32 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded w := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
    (off := off) (len := 4) hsub hnorel hlen
  rwa [hbs] at hex

theorem ro_u64 {atom : ObjDataAtom} (pl : LinkPlacement)
    (off : Nat) (w : BitVec 64)
    (hsub : off + 8 ≤ atom.size)
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size)
    (hbs : (atom.bytes.drop off).take 8 = leBytes64 w) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded w := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl)
    (off := off) (len := 8) hsub hnorel hlen
  rwa [hbs] at hex

theorem flatten_row_slice {α : Type} (f : α → List (BitVec 8)) (rowSz : Nat)
    (xs : List α) (hsz : ∀ x ∈ xs, (f x).length = rowSz)
    {i : Nat} (hi : i < xs.length) :
    (((xs.map f).flatten).drop (rowSz * i)).take rowSz = f xs[i] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    have hx : (f x).length = rowSz := hsz x List.mem_cons_self
    cases i with
    | zero =>
      simp only [List.map_cons, List.flatten_cons, Nat.mul_zero, List.drop_zero,
        List.getElem_cons_zero]
      rw [List.take_append_of_le_length (Nat.le_of_eq hx.symm),
          List.take_of_length_le (Nat.le_of_eq hx)]
    | succ j =>
      simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ]
      have hmul : rowSz * (j + 1) = (f x).length + rowSz * j := by
        rw [hx, Nat.mul_succ, Nat.add_comm]
      rw [hmul, ← List.drop_drop, List.drop_left]
      exact ih (fun y hy => hsz y (List.mem_cons_of_mem x hy)) (by simpa using hi)

section Table30
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)

/-- Shared epilogue at `0x0a5c .. 0x0ad0 -> alloc_outbuf_ad0` for `N ∈ {30, 34, 36}`. -/
theorem exit_a5c_to_ae8
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr : BitVec 64) (ys : List GF16)
    (j physCur slotsCur physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ ys.length) (hn_max : ys.length ≤ 65536)
    (hsp_align : sp'.toNat % 16 = 0)
    (hp_ne : polysPtr ≠ 0#64) (hp_al8 : polysPtr.toNat % 8 = 0)
    (hp_bnd : polysPtr.toNat + 24 * ys.length ≤ 2 ^ 64)
    (hphys_cur : mallocPhysCost (2 * ys.length) ≤ physCur)
    (hslots_cur : mallocSlotsCost (2 * ys.length) ≤ slotsCur)
    (hphys_rem : physAt584 - basisMaxPhysCost ys.length ≤ physCur - mallocPhysCost (2 * ys.length))
    (hslots_rem : slotsAt584 - basisMaxSlotsCost ys.length ≤ slotsCur - mallocSlotsCost (2 * ys.length))
    (hsp_c : rb.sp = sp') (hx24 : rb.x24 = BitVec.ofNat 64 ys.length)
    (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hpres : X29SimdPres rb0 rb)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xa5c)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
       ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       PolySliceOwn m.Block polysPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Block polysPtr (24 * ys.length) ∗
       m.Heap physCur slotsCur ∗
       frameR) postGoal := by
  let n := ys.length
  have hrb : rb = { rb with
      sp := sp', x24 := BitVec.ofNat 64 n, x27 := 24#64, x28 := ptVecPtr } := by
    cases rb; dsimp only at hsp_c hx24 hx27 hx28; subst hsp_c hx24 hx27 hx28; rfl
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  sym_steps
  sym_branch hbr_nz
  · have h370_reclaim :
        (ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n)) ⊢
        |==> ptsToUninit (sp' + 0x370#64) 24 := by
      dsimp only [ptsToU64]
      refine Entails.trans
        (sepConj_mono (ptsTo_uninit_of_full _ _)
          (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))) ?_
      refine Entails.trans (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _))
        (bupd_mono ?_)
      change (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToUninit (sp' + 0x378#64) 8 ∗
              ptsToUninit (sp' + 0x380#64) 8) ⊢ _
      rw [← bv_add_ofNat_add sp' 0x378 8, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
          ← bv_add_ofNat_add sp' 0x370 8, ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
      exact Entails.rfl
    let rest_ad0 : SepProp :=
      StackBelow sp' allocSN ∗
      ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
      ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
      ptsToUninit (sp' + 0x360#64) 16 ∗
      ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
      PolySliceOwn m.Block polysPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
      m.Block polysPtr (24 * ys.length) ∗
      m.Heap physCur slotsCur ∗ frameR
    refine reaches_bupd_from_2nd
      (alloc_outbuf_ad0 m hpl hcode hdeps sp' ptVecPtr polysPtr ys j
        physCur slotsCur physAt584 slotsAt584 rb0 _ frameR postGoal
        hn1 hn_max hsp_align hp_ne hp_al8 hp_bnd
        hphys_cur hslots_cur hphys_rem hslots_rem
        rfl hpres.x29 rfl rfl rfl rfl rfl hpres.d9 hpres.d10 hpres.d11 hk_sum) ?_
    refine Entails.trans (by dsimp only [rest_ad0]; sep_perm : _ ⊢
      (ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
       ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n)) ∗ rest_ad0) ?_
    exact Entails.trans (sepConj_mono_left _ h370_reclaim)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [rest_ad0]; sep_perm)))
  · exfalso
    have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      dsimp only [n] at hn1 hn_max ⊢
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ys.length < 2 ^ 64)] at ht
      change ys.length = 0 at ht; omega
    simp [hne] at hbr_nz

/-! ## 2. `N = 30` (`0x05ac .. 0x0668 -> 0x0a5c`) -/

set_option maxRecDepth 16384 in
private theorem atom192_len : atom192.bytes.length = atom192.size := rfl

private theorem cp30_lens :
    ∀ p ∈ constPolysToPolys cp30Polys, p.coefficients.length = 30 := by decide

set_option maxRecDepth 16384 in
private theorem atom192_eq_cp30 :
    atom192.bytes =
      ((constPolysToPolys cp30Polys).map (fun p => gf16ListLeBytes p.coefficients)).flatten := rfl

private theorem row30_facts {i : Nat} (hi : i < 30) :
    let off := 60 * i
    let w0 := word128OfBytesLE atom192.bytes off
    let w1 := word128OfBytesLE atom192.bytes (off + 16)
    let w2 := word128OfBytesLE atom192.bytes (off + 32)
    let w3 := word128OfBytesLE atom192.bytes (off + 44)
    have hi' : i < (constPolysToPolys cp30Polys).length := by
      show i < 30; exact hi
    let p := (constPolysToPolys cp30Polys)[i]'hi'
    (atom192.bytes.drop off).take 32 = leBytes128 w0 ++ leBytes128 w1 ∧
    (atom192.bytes.drop (off + 32)).take 16 = leBytes128 w2 ∧
    (atom192.bytes.drop (off + 44)).take 16 = leBytes128 w3 ∧
    (leBytes128 w0 ++ leBytes128 w1) ++ ((leBytes128 w2).take 12 ++ leBytes128 w3) =
      gf16ListLeBytes p.coefficients ∧
    p.coefficients.length = 30 := by
  have hi' : i < (constPolysToPolys cp30Polys).length := hi
  have hp_len : ((constPolysToPolys cp30Polys)[i]'hi').coefficients.length = 30 :=
    cp30_lens _ (List.getElem_mem hi')
  have hlen1800 : atom192.bytes.length = 1800 := atom192_len
  have hw0 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i)
    (by rw [hlen1800]; omega)).symm
  have hw1 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i + 16)
    (by rw [hlen1800]; omega)).symm
  have hw2 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i + 32)
    (by rw [hlen1800]; omega)).symm
  have hw3 := (leBytes128_word128OfBytesLE (xs := atom192.bytes) (off := 60 * i + 44)
    (by rw [hlen1800]; omega)).symm
  have hb01 : (atom192.bytes.drop (60 * i)).take 32 =
      leBytes128 (word128OfBytesLE atom192.bytes (60 * i)) ++
      leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 16)) := by
    rw [← hw0, ← hw1, ← List.drop_drop, ← List.take_add]
  have hrow60 : (atom192.bytes.drop (60 * i)).take 60 =
      gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi').coefficients := by
    rw [atom192_eq_cp30]
    exact flatten_row_slice (fun p => gf16ListLeBytes p.coefficients) 60
      (constPolysToPolys cp30Polys)
      (fun q hq => by rw [gf16ListLeBytes_length, cp30_lens q hq]) hi'
  have hcat :
      (leBytes128 (word128OfBytesLE atom192.bytes (60 * i)) ++
       leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 16))) ++
      ((leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 32))).take 12 ++
       leBytes128 (word128OfBytesLE atom192.bytes (60 * i + 44))) =
      gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi').coefficients := by
    rw [← hb01, ← hw2, ← hw3, List.take_take, show min 12 16 = 12 by decide,
        show 60 * i + 44 = (60 * i + 32) + 12 by omega]
    simp only [← List.drop_drop, ← List.take_add]
    exact hrow60
  exact ⟨hb01, hw2, hw3, hcat, hp_len⟩

set_option maxHeartbeats 400000 in
private theorem basis_loop_30
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro192 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr : BitVec 64) (rb0 : MachineRegs)
    (postGoal : BitVec 64 → SepProp)
    (hsp_align : sp'.toNat % 16 = 0)
    (hp_bnd : polysPtr.toNat + 720 ≤ 2 ^ 64) :
    ∀ (rem i pCur sCur : Nat) (frameR : SepProp) (rb : MachineRegs),
      1 ≤ rem → i + rem = 30 →
      rem * mallocPhysCost 60 ≤ pCur →
      rem * mallocSlotsCost 60 ≤ sCur →
      rb.sp = sp' →
      rb.x19 = polysPtr →
      rb.x20 = BitVec.ofNat 64 (24 * i) →
      rb.x21 = pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i) →
      rb.x22 = BitVec.ofNat 64 (i + 1) →
      rb.x24 = 30#64 → rb.x27 = 24#64 → rb.x28 = ptVecPtr →
      X29SimdPres rb0 rb →
      (∀ rb_out : MachineRegs,
        rb_out.sp = sp' → rb_out.x24 = 30#64 → rb_out.x27 = 24#64 → rb_out.x28 = ptVecPtr →
        X29SimdPres rb0 rb_out →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xa5c)
          (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
           ptsToU64 (sp' + 0x370#64) .full 30#64 ∗
           ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
           ptsToU64 (sp' + 0x380#64) .full 30#64 ∗
           PolySliceOwn m.Block polysPtr .full (constPolysToPolys cp30Polys) ∗
           m.Heap (pCur - rem * mallocPhysCost 60) (sCur - rem * mallocSlotsCost 60) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x610)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0x370#64) .full 30#64 ∗
         ptsToU64 (sp' + 0x378#64) .full polysPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 i) ∗
         PolySliceOwn m.Block polysPtr .full ((constPolysToPolys cp30Polys).take i) ∗
         ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
         m.Heap pCur sCur ∗
         frameR) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i pCur sCur frameR rb _ hsum hp_cur hs_cur hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28 hpres hk
    have hi30 : i < 30 := by omega
    have hp60 : mallocPhysCost 60 ≤ pCur := by rw [Nat.succ_mul] at hp_cur; omega
    have hs60 : mallocSlotsCost 60 ≤ sCur := by rw [Nat.succ_mul] at hs_cur; omega
    have hrb : rb = { rb with
        sp := sp', x19 := polysPtr, x20 := BitVec.ofNat 64 (24 * i),
        x21 := pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i),
        x22 := BitVec.ofNat 64 (i + 1), x24 := 30#64, x27 := 24#64, x28 := ptVecPtr } := by
      cases rb
      dsimp only at hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28
      subst hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28; rfl
    rw [hrb]; clear hrb hsp hx19 hx20 hx21 hx22 hx24 hx27 hx28
    have _v1 := hpl.ven_next_chunk 0x610 (by decide)
    have _v2 := hpl.ven_next_chunk 0x61c (by decide)
    sym_call hdeps.shim_ok
    refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
    clear ‹CalleeSavedPreserved _ _›
    sym_steps
    have _hp := pure_alloc_const 60 2 pCur sCur (by decide) hp60 hs60
    have hall := hdeps.alloc_ok pCur sCur
    sym_call hall
    refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
    clear ‹CalleeSavedPreserved _ _›
    refine reaches_pull_alloc4 fun rowPtr hrow_eq ⟨hrow_ne, _hal16, _, hrow_bnd_raw⟩ => ?_
    rw [hrow_eq] at *; clear hrow_eq
    have _hsz : (BitVec.zeroExtend 64 (BitVec.truncate 32 60#64)).toNat = 60 := rfl
    try rw [_hsz] at hrow_bnd_raw
    try rw [_hsz]
    clear _hsz
    have hrow_bnd : rowPtr.toNat + 60 ≤ 2 ^ 64 := (by omega); clear hrow_bnd_raw
    sym_branch hbr_oom
    · exfalso; simp at hbr_oom; exact hrow_ne hbr_oom
    · rcases row30_facts hi30 with ⟨hb01, hb2, hb3, hrow_cat, hplen30⟩
      let w0 := word128OfBytesLE atom192.bytes (60 * i)
      let w1 := word128OfBytesLE atom192.bytes (60 * i + 16)
      let w2 := word128OfBytesLE atom192.bytes (60 * i + 32)
      let w3 := word128OfBytesLE atom192.bytes (60 * i + 44)
      have hd01 := Entails.trans hro192 (ro_pair128 pl (60 * i) w0 w1 (by change 60 * i + 32 ≤ 1800; omega) rfl atom192_len hb01)
      have hd2 := Entails.trans hro192 (ro_u128 pl (60 * i + 32) w2 (by change 60 * i + 32 + 16 ≤ 1800; omega) rfl atom192_len hb2)
      have hd3 := Entails.trans hro192 (ro_u128 pl (60 * i + 44) w3 (by change 60 * i + 44 + 16 ≤ 1800; omega) rfl atom192_len hb3)
      let roSlice :=
        ptsTo (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i)) .discarded (leBytes128 w0 ++ leBytes128 w1) ∗
        ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i + 32)) .discarded w2 ∗
        ptsToU128 (pl.atomAddr atom192.id + BitVec.ofNat 64 (60 * i + 44)) .discarded w3
      have hdup : ctx ⊢ ctx ∗ roSlice := by
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ ?_)
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hd01 ?_)
        exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hd2 hd3)
      refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
      rw [sepConj_assoc]
      have hrow_split : ptsToUninit rowPtr 60 =
          (ptsToUninit rowPtr 32 ∗ ptsToUninit (rowPtr + 0x20#64) 16 ∗ ptsToUninit (rowPtr + 0x30#64) 12) := by
        rw [show (60 : Nat) = 32 + (16 + 12) from rfl,
            ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            bv_add_ofNat_add rowPtr 0x20 16]
      rw [hrow_split]
      dsimp only [roSlice]
      sym_steps to 0x648
      have hw2_split : ptsTo (rowPtr + 0x20#64) .full (leBytes128 w2) =
          (ptsTo (rowPtr + 0x20#64) .full ((leBytes128 w2).take 12) ∗
           ptsTo (rowPtr + 0x2c#64) .full ((leBytes128 w2).drop 12)) := by
        have ht : ((leBytes128 w2).take 12).length = 12 := by simp
        have hd : ((leBytes128 w2).drop 12).length = 4 := by simp
        have happ := ptsTo_append (addr := rowPtr + 0x20#64) (dq := .full)
          (bs1 := (leBytes128 w2).take 12) (bs2 := (leBytes128 w2).drop 12)
          (by rw [ht, hd]; decide)
        conv_lhs => rw [← List.take_append_drop 12 (leBytes128 w2)]
        rw [happ, ht, bv_add_ofNat_add rowPtr 0x20 12]
      have hoverlap :
          (ptsTo (rowPtr + 0x2c#64) .full ((leBytes128 w2).drop 12) ∗ ptsToUninit (rowPtr + 0x30#64) 12) ⊢
          |==> ptsToUninit (rowPtr + 0x2c#64) 16 := by
        refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have hd : ((leBytes128 w2).drop 12).length = 4 := by simp
        rw [hd, ← bv_add_ofNat_add rowPtr 0x2c 4, ← ptsToUninit_add (by decide : 4 + 12 ≤ 2 ^ 64)]
        exact Entails.rfl
      rw [hw2_split]
      refine Reaches.bupd_left (by sep_rw [hoverlap]; sep_frame; try exact bupd_intro _) ?_
      sym_steps
      sym_branch hbr_grow
      · have hpolys_split :
            ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) =
            (ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i)) 16 ∗
             ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * i + 16)) 8 ∗
             ptsToUninit (polysPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem')) := by
          rw [show 24 * (rem' + 1) = 16 + (8 + 24 * rem') by omega,
              ptsToUninit_add (by omega), ptsToUninit_add (by omega),
              bv_add_ofNat_add, bv_add_ofNat_add,
              show 24 * i + 16 + 8 = 24 * (i + 1) by omega]
        rw [hpolys_split]
        sym_steps
        have hi_len : i < (constPolysToPolys cp30Polys).length := hi30
        have hrow_merge :
            (ptsTo rowPtr .full (leBytes128 w0 ++ leBytes128 w1) ∗
             ptsTo (rowPtr + 0x20#64) .full ((leBytes128 w2).take 12) ∗
             ptsTo (rowPtr + 0x2c#64) .full (leBytes128 w3)) =
            ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi_len).coefficients) := by
          have hl01 : (leBytes128 w0 ++ leBytes128 w1).length = 32 := by simp
          have hl2 : ((leBytes128 w2).take 12).length = 12 := by simp
          have hl3 : (leBytes128 w3).length = 16 := by simp
          have happ1 := ptsTo_append (addr := rowPtr + 0x20#64) (dq := .full)
            (bs1 := (leBytes128 w2).take 12) (bs2 := leBytes128 w3) (by rw [hl2, hl3]; decide)
          have happ0 := ptsTo_append (addr := rowPtr) (dq := .full)
            (bs1 := leBytes128 w0 ++ leBytes128 w1)
            (bs2 := (leBytes128 w2).take 12 ++ leBytes128 w3)
            (by rw [hl01, List.length_append, hl2, hl3]; decide)
          rw [hl2] at happ1; rw [hl01] at happ0
          rw [← bv_add_ofNat_add rowPtr 0x20 12, ← happ1, ← happ0, hrow_cat]
        have hslot_bnd : (polysPtr + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ 2 ^ 64 := by
          have h24i : (BitVec.ofNat 64 (24 * i)).toNat = 24 * i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, h24i, Nat.mod_eq_of_lt (by omega)]; omega
        have hpoly_i :
            (ptsTo (polysPtr + BitVec.ofNat 64 (24 * i)) .full (leBytes64 30#64 ++ leBytes64 rowPtr) ∗
             ptsTo (polysPtr + BitVec.ofNat 64 (24 * i + 16)) .full (leBytes64 30#64) ∗
             ptsTo rowPtr .full (gf16ListLeBytes ((constPolysToPolys cp30Polys)[i]'hi_len).coefficients) ∗
             m.Block rowPtr 60) ⊢
            PolyOwn m.Block (polysPtr + BitVec.ofNat 64 (24 * i)) .full
              ((constPolysToPolys cp30Polys)[i]'hi_len) := by
          rw [ptsTo_u64_pair, sepConj_assoc, ← bv_add_ofNat_add polysPtr (24 * i) 16]
          exact polyOwn_of_exact m.Block _ rowPtr _ 30 hplen30 (by decide) (by decide)
            hslot_bnd hrow_ne (by omega) hrow_bnd
        have hadd_i2 : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 2) :=
          (@BitVec.ofNat_add 64 (i + 1) 1).symm
        sym_branch hbr_done
        · rcases rem' with _ | rem2
          · have hi29 : i = 29 := by omega
            subst hi29
            refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl hpres2.congr) ?_
            have htake30 : (constPolysToPolys cp30Polys).take 30 = constPolysToPolys cp30Polys :=
              List.take_of_length_le (by decide)
            have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
            simp only [Nat.mul_zero, ptsToUninit_zero, hu64]
            sep_rw [hrow_merge]; sep_rw [hpoly_i]
            sep_rw [polySliceOwn_take_succ m.Block polysPtr (constPolysToPolys cp30Polys) hi_len]
            rw [htake30, Nat.one_mul, Nat.one_mul]
            refine Entails.trans ?_ (sepConj_elim_right roSlice _); dsimp only [roSlice]; sep_perm
          · exfalso
            rw [hadd_i2] at hbr_done
            have hne31 : BitVec.ofNat 64 (i + 2) ≠ 31#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
              change i + 2 = 31 at ht; omega
            simp [hne31] at hbr_done
        · rcases rem' with _ | rem2
          · exfalso
            have hi29 : i = 29 := by omega
            subst hi29; simp at hbr_done
          · refine reaches_perm_from_2nd
              (ih (i + 1) (pCur - mallocPhysCost 60) (sCur - mallocSlotsCost 60) frameR _
                (by omega) (by omega)
                (by rw [Nat.succ_mul] at hp_cur; omega)
                (by rw [Nat.succ_mul] at hs_cur; omega)
                rfl rfl
                (by rw [← BitVec.ofNat_add]; rfl)
                rfl
                hadd_i2 rfl rfl rfl hpres2.congr
                (fun rb_out hsp_o hx24_o hx27_o hx28_o hpres_o => ?_)) ?_
            · refine reaches_perm_from_2nd (hk rb_out hsp_o hx24_o hx27_o hx28_o hpres_o) ?_
              rw [Nat.sub_sub, Nat.add_comm (mallocPhysCost 60), ← Nat.succ_mul,
                  Nat.sub_sub, Nat.add_comm (mallocSlotsCost 60), ← Nat.succ_mul]
              exact Entails.rfl
            · have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
              simp only [hu64]
              sep_rw [hrow_merge]; sep_rw [hpoly_i]
              sep_rw [polySliceOwn_take_succ m.Block polysPtr (constPolysToPolys cp30Polys) hi_len]
              refine Entails.trans ?_ (sepConj_elim_right roSlice _); dsimp only [roSlice]; sep_perm
      · exfalso
        have hsub1 : BitVec.ofNat 64 (i + 1) - 1#64 = BitVec.ofNat 64 i := by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        rw [hsub1] at hbr_grow
        have hne30 : BitVec.ofNat 64 i ≠ 30#64 := by
          intro heq; have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change i = 30 at ht; omega
        simp [hne30] at hbr_grow

/-- `N = 30` basis path (`0x05ac .. 0x0668 -> 0x0a5c -> 0x0ae8`). -/
theorem basis_case_n30
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro192 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn30 : ys.length = 30) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x5ac)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗
       frameR) postGoal := by
  have hcostP : mallocPhysCost 720 + 30 * mallocPhysCost 60 + mallocPhysCost 60 ≤ basisMaxPhysCost ys.length := by
    rw [hn30]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 720 + 30 * mallocSlotsCost 60 + mallocSlotsCost 60 ≤ basisMaxSlotsCost ys.length := by
    rw [hn30]; dsimp [basisMaxSlotsCost]; omega
  have h370_split : ptsToUninit (sp' + 0x370#64) 24 =
      (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToUninit (sp' + 0x378#64) 8 ∗ ptsToUninit (sp' + 0x380#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        bv_add_ofNat_add sp' 0x370 8, bv_add_ofNat_add sp' 0x378 8]
  rw [h370_split]
  have hrb : rb = { rb with sp := sp', x24 := 30#64, x27 := 24#64, x28 := ptVecPtr } := by
    rw [hn30] at hx24; clear hv9 hv10 hd11 hx29; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  have hpres0 : X29SimdPres rb0 { rb with sp := sp', x24 := 30#64, x27 := 24#64, x28 := ptVecPtr } :=
    ⟨hx29, hv9, hv10, hd11⟩
  have _v1 := hpl.ven_next_chunk 0x5ac (by decide)
  have _v2 := hpl.ven_next_chunk 0x5b8 (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres0 ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  have _hp := pure_alloc_const 720 8 physAt584 slotsAt584 (by decide) (by omega) (by omega)
  have hall := hdeps.alloc_ok physAt584 slotsAt584
  sym_call hall
  refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun polysPtr hp_eq ⟨hp_ne, hp_al16, _, hp_bnd_raw⟩ => ?_
  rw [hp_eq] at *; clear hp_eq
  have _hsz : (BitVec.zeroExtend 64 (BitVec.truncate 32 720#64)).toNat = 720 := rfl
  try rw [_hsz] at hp_bnd_raw
  try rw [_hsz]
  clear _hsz
  have hp_bnd : polysPtr.toNat + 720 ≤ 2 ^ 64 := (by omega); clear hp_bnd_raw
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hp_ne hbr_oom
  · sym_steps to 0x610
    have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
    have hbasis30 : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp30Polys := by
      unfold completeBasisPolys; rw [enumeratePts_length, hn30]; rfl
    let loopFrame : SepProp :=
      m.Block polysPtr 720 ∗
      ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
      ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
      ptsToUninit (sp' + 0x360#64) 16 ∗
      ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
      frameR
    refine reaches_perm_from_2nd
      (basis_loop_30 m hpl hcode hro192 hdeps sp' ptVecPtr polysPtr rb0 postGoal hsp_align hp_bnd
        30 0 (physAt584 - mallocPhysCost 720) (slotsAt584 - mallocSlotsCost 720) loopFrame _
        (by decide) rfl (by omega) (by omega)
        rfl rfl rfl (by dsimp only; rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm) rfl rfl rfl rfl hpres2.congr
        (fun rb_out hsp_o hx24_o hx27_o hx28_o hpres_o => ?_))
      (by simp only [hu64, List.take_zero, PolySliceOwn, Nat.mul_zero, Nat.reduceMul,
            Carbon.emp_sepConj, BitVec.add_zero,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 30#64) = 30#64 from rfl]
          dsimp only [loopFrame]; sep_perm)
    refine reaches_perm_from_2nd
      (exit_a5c_to_ae8 m hpl hcode hdeps sp' ptVecPtr polysPtr ys j
        (physAt584 - mallocPhysCost 720 - 30 * mallocPhysCost 60)
        (slotsAt584 - mallocSlotsCost 720 - 30 * mallocSlotsCost 60)
        physAt584 slotsAt584 rb0 rb_out frameR postGoal
        (by omega) (by omega) hsp_align hp_ne (by omega) (by rw [hn30]; exact hp_bnd)
        (by rw [hn30] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn30] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn30] at *; simp only [Nat.reduceMul] at *; omega)
        (by rw [hn30] at *; simp only [Nat.reduceMul] at *; omega)
        hsp_o (by rw [hn30]; exact hx24_o) hx27_o hx28_o hpres_o hk_sum)
      (by dsimp only [loopFrame]; rw [hbasis30, hn30]; simp only [Nat.reduceMul]; sep_perm)

end Table30

end LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30
