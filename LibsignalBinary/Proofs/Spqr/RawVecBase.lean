/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics

/-!
# SPQR v1.6.0 `RawVecInner::{finish_grow, do_reserve_and_handle}` (`LibsignalBinary.Proofs.Spqr.RawVecBase`)

Proves `0-sorry` `AbiCallOk` contracts for the `spqr` crate's shared `RawVecInner` allocation helpers
by COMDAT-twin reduction to `VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool`:
1. `RawVecInner::finish_grow` (`spqrFinishGrowAtom`) — fresh and realloc growth;
2. `RawVecInner::do_reserve_and_handle` (`spqrDoReserveAtom`) — fresh and realloc growth.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.RawVecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit Reaches
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono sepConj_assoc ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  rustAllocPoolSpec rustReallocPoolSpec
  finishGrowFreshSpec finishGrowReallocSpec
  finishGrowFreshPoolSpec finishGrowReallocPoolSpec
  doReserveFreshSpec doReserveGrowSpec
  doReserveFreshPoolSpec doReserveGrowPoolSpec
  finish_grow_fresh_pool_atom_ok finish_grow_realloc_pool_atom_ok
  do_reserve_fresh_pool_atom_ok do_reserve_grow_pool_atom_ok
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_ge_double
  rawVecGrowCapGen_pos
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlReallocSpec
)
open LibsignalBinary.Generated.Spqr (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtom
)

abbrev spqrFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom
abbrev spqrDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtom

/-! ## 1. Shared Arithmetic & Separation-Logic Helpers -/

theorem max_malloc_req_lt_pow64 : MAX_MALLOC_REQ < 2 ^ 64 := by
  dsimp [MAX_MALLOC_REQ]; omega

private theorem max_malloc_req_le_pow62 : MAX_MALLOC_REQ ≤ 2 ^ 62 := by decide +kernel

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub, h8]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

theorem out_pair_eq (sp newPtr reqBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full reqBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 reqBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq]

theorem bupd_post_ptr {ctx : SepProp} {selfPtr newPtr capBv : BitVec 64}
    {newReq : Nat} {tail : BitVec 64 → SepProp}
    (h : (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr)) :
    (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) newPtr))

theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

/-! ## 2. COMDAT-Twin Placement Reduction to `VerifiedLibraries.RustStd` -/

private abbrev stdFinishGrowAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
private abbrev stdDoReserveAtom :=
  VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom

private def spqrTwinIdMap (id : AtomSep.ObjLink.AtomId) : AtomSep.ObjLink.AtomId :=
  if id == stdFinishGrowAtom.id then spqrFinishGrowAtom.id
  else if id == stdDoReserveAtom.id then spqrDoReserveAtom.id
  else id

private abbrev twinPl (pl : LinkPlacement) : LinkPlacement :=
  AtomSep.ObjLink.pullPlacement0 pl spqrTwinIdMap id

private theorem twinPl_addr_fg (pl : LinkPlacement) :
    (twinPl pl).atomAddr stdFinishGrowAtom.id = pl.atomAddr spqrFinishGrowAtom.id := by
  simp [twinPl, spqrTwinIdMap]

private theorem twinPl_addr_dr (pl : LinkPlacement) :
    (twinPl pl).atomAddr stdDoReserveAtom.id = pl.atomAddr spqrDoReserveAtom.id := by
  have hne : (stdDoReserveAtom.id == stdFinishGrowAtom.id) = false := by decide +kernel
  simp [twinPl, spqrTwinIdMap, hne]

private theorem twinPl_ven_fg (pl : LinkPlacement) (off : Nat) :
    (twinPl pl).veneerAt stdFinishGrowAtom.id off = pl.veneerAt spqrFinishGrowAtom.id off := by
  simp [twinPl, spqrTwinIdMap]

private theorem twinPl_ven_dr (pl : LinkPlacement) (off : Nat) :
    (twinPl pl).veneerAt stdDoReserveAtom.id off = pl.veneerAt spqrDoReserveAtom.id off := by
  have hne : (stdDoReserveAtom.id == stdFinishGrowAtom.id) = false := by decide +kernel
  simp [twinPl, spqrTwinIdMap, hne]

private theorem fg_twin_loaded (pl : LinkPlacement) :
    CodeAtomLoaded spqrFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) := by
  rw [AtomSep.ObjLink.CodeAtomLoaded.retag0_eq (canon := stdFinishGrowAtom) (idMap := spqrTwinIdMap) (symMap := id)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact Entails.rfl

private theorem dr_twin_loaded (pl : LinkPlacement) :
    CodeAtomLoaded spqrDoReserveAtom pl ⊢ CodeAtomLoaded stdDoReserveAtom (twinPl pl) := by
  rw [AtomSep.ObjLink.CodeAtomLoaded.retag0_eq (canon := stdDoReserveAtom) (idMap := spqrTwinIdMap) (symMap := id)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact Entails.rfl

private theorem abiConseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {spec spec' : AbiSpec} (hok : AbiCallOk onExit entry ctx spec)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb')
    (hneed : spec.stackNeed ≤ spec'.stackNeed := by exact Nat.le_refl _) :
    AbiCallOk onExit entry ctx spec' :=
  AbiCallOk.conseq hneed hpre hpost hok

private theorem halloc_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {allocPhys allocSlots : Nat → Nat}
    {physAvail slotsAvail allocStackNeed : Nat}
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit ((twinPl pl).symAddr rustAllocSym) ctx
      (rustAllocPoolSpec (heap physAvail slotsAvail)
        (fun req => heap (physAvail - allocPhys req) (slotsAvail - allocSlots req))
        block (fun req _ => req ≤ maxReq ∧ allocPhys req ≤ physAvail ∧ allocSlots req ≤ slotsAvail)
        allocStackNeed) :=
  abiConseq halloc
    (fun _ => pure_sepConj_elim_left fun ⟨h1, _, ha16, har, hm, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h1, hm, ha16, har, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

private theorem hrealloc_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq : Nat} {reallocPhys reallocSlots freeRefund : Nat → Nat}
    {oldPtr : BitVec 64} {bs : List (BitVec 8)}
    {physAvail slotsAvail reallocStackNeed : Nat}
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    ∀ oldReq : Nat, AbiCallOk onExit ((twinPl pl).symAddr rustReallocSym) ctx
      (rustReallocPoolSpec (heap physAvail slotsAvail)
        (fun newReq => heap (physAvail - reallocPhys newReq + freeRefund oldReq)
          (slotsAvail - reallocSlots newReq))
        block oldPtr bs oldReq
        (fun newReq _ => newReq ≤ maxReq ∧ reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail)
        reallocStackNeed) := fun oldReq =>
  abiConseq (hrealloc oldReq)
    (fun _ => pure_sepConj_elim_left fun ⟨hx0, _, hnz, ha16, han, hbs, h1old, hole, _, hm, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨hx0, hnz, ha16, han, hbs, hole, Nat.le_trans h1old hole, hm, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

/-! ## 3. `RawVecInner::finish_grow` (`spqrFinishGrowAtom`) -/

/-- Parametric fresh-allocation contract for `RawVecInner::finish_grow` (`rfl`-equal to
`finishGrowFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`). -/
@[expose] def finishGrowFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

#derive_abi_frames finishGrowFreshUnifiedSpec

/-- Parametric growth contract for `RawVecInner::finish_grow` (`rfl`-equal to
`finishGrowReallocSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`). -/
@[expose] def finishGrowReallocUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - reallocPhys newReq + freeRefund oldReq)
      (slotsAvail - reallocSlots newReq)

#derive_abi_frames finishGrowReallocUnifiedSpec

theorem spqr_finish_grow_fresh_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        outPtr physAvail slotsAvail allocStackNeed) := by
  rw [← twinPl_addr_fg pl]
  have hbase := finish_grow_fresh_pool_atom_ok
    (heap physAvail slotsAvail)
    (fun req => heap (physAvail - allocPhys req) (slotsAvail - allocSlots req))
    block (fun req _ => req ≤ maxReq ∧ allocPhys req ≤ physAvail ∧ allocSlots req ≤ slotsAvail)
    outPtr allocStackNeed
    (Entails.trans hcode (fg_twin_loaded pl))
    (by rw [twinPl_ven_fg]; exact hven_shim)
    (by rw [twinPl_ven_fg]; exact hven_alloc)
    hshim (halloc_to_pool halloc)
  exact abiConseq hbase
    (fun _ => pure_sepConj_elim_left fun ⟨hx0, hout, hx1, h1, hmax, ha16, han, hp, hs⟩ =>
      pure_sepConj_intro_left
        ⟨hx0, hout, hx1, h1, Nat.le_trans hmax (Nat.le_trans hmaxReq_le max_malloc_req_le_pow62),
          ha16, han, hmax, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

theorem spqr_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) :=
  spqr_finish_grow_fresh_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost outPtr physAvail slotsAvail allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

theorem spqr_finish_grow_realloc_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  rw [← twinPl_addr_fg pl]
  have hbase := finish_grow_realloc_pool_atom_ok
    (heap physAvail slotsAvail)
    (fun oldReq newReq => heap (physAvail - reallocPhys newReq + freeRefund oldReq)
      (slotsAvail - reallocSlots newReq))
    block (fun _ newReq _ => newReq ≤ maxReq ∧ reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail)
    outPtr oldPtr bs reallocStackNeed
    (Entails.trans hcode (fg_twin_loaded pl))
    (by rw [twinPl_ven_fg]; exact hven_realloc)
    (hrealloc_to_pool hrealloc)
  exact abiConseq hbase
    (fun rb => pure_sepConj_elim_left fun ⟨hx0, hout, hx1, hx2, hnz, hbs, hole, h1new, hmax, ha16, han, hp, hs⟩ => by
      have hx5_pos : 1 ≤ rb.x5.toNat :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at h1new; omega
      have hx1_pos : 1 ≤ rb.x1.toNat :=
        Nat.pos_of_ne_zero fun h0 => hx1 (BitVec.eq_of_toNat_eq (by simpa using h0))
      exact pure_sepConj_intro_left
        ⟨hx0, hout, hx1, hx2, hnz, hbs, Nat.mul_pos hx5_pos hx1_pos, hole,
          Nat.le_trans hmax (Nat.le_trans hmaxReq_le max_malloc_req_le_pow62),
          ha16, han, hmax, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

theorem spqr_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) :=
  spqr_finish_grow_realloc_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund outPtr oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode hven_realloc hrealloc

/-! ## 4. `RawVecInner::do_reserve_and_handle` (`spqrDoReserveAtom`) -/

/-- Parametric fresh-allocation contract for `RawVecInner::do_reserve_and_handle` (`rfl`-equal to
`doReserveFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`). -/
@[expose] def doReserveFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize : Nat)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ maxReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

#derive_abi_frames doReserveFreshUnifiedSpec

/-- Parametric growth contract for `RawVecInner::do_reserve_and_handle` (`rfl`-equal to
`doReserveGrowSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`). -/
@[expose] def doReserveGrowUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund oldReq)
        (slotsAvail - reallocSlots newReq)

#derive_abi_frames doReserveGrowUnifiedSpec

theorem spqr_do_reserve_fresh_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr
        elemAlign elemSize physAvail slotsAvail allocStackNeed) := by
  rw [← twinPl_addr_dr pl]
  have hbase := do_reserve_fresh_pool_atom_ok
    (heap physAvail slotsAvail)
    (fun req => heap (physAvail - allocPhys req) (slotsAvail - allocSlots req))
    block (fun req _ => req ≤ maxReq ∧ allocPhys req ≤ physAvail ∧ allocSlots req ≤ slotsAvail)
    selfPtr oldPtr elemAlign elemSize allocStackNeed
    (Entails.trans hcode (dr_twin_loaded pl))
    (Entails.trans hcode_fg (fg_twin_loaded pl))
    (by rw [twinPl_ven_dr]; exact hven_fg)
    (by rw [twinPl_ven_fg]; exact hven_shim)
    (by rw [twinPl_ven_fg]; exact hven_alloc)
    hshim (halloc_to_pool halloc)
  exact abiConseq hbase
    (fun _ => pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hsz, ha16, hasz, hmax, hp, hs⟩ =>
      pure_sepConj_intro_left
        ⟨hx0, hself, hx3, hx4, hsz, ha16, hasz,
          Nat.le_trans hmax (Nat.le_trans hmaxReq_le max_malloc_req_le_pow62),
          hmax, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

theorem spqr_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) :=
  spqr_do_reserve_fresh_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail allocStackNeed hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem spqr_do_reserve_grow_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [← twinPl_addr_dr pl]
  have hbase := do_reserve_grow_pool_atom_ok
    (heap physAvail slotsAvail)
    (fun oldReq newReq => heap (physAvail - reallocPhys newReq + freeRefund oldReq)
      (slotsAvail - reallocSlots newReq))
    block (fun _ newReq _ => newReq ≤ maxReq ∧ reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail)
    selfPtr oldPtr elemAlign elemSize oldCap bs reallocStackNeed
    (Entails.trans hcode (dr_twin_loaded pl))
    (Entails.trans hcode_fg (fg_twin_loaded pl))
    (by rw [twinPl_ven_dr]; exact hven_fg)
    (by rw [twinPl_ven_fg]; exact hven_realloc)
    (hrealloc_to_pool hrealloc)
  exact abiConseq hbase
    (fun _ => pure_sepConj_elim_left fun ⟨hx0, hself, hx3, hx4, hsz, ha16, hasz, hold1, hnz, hbs, hmax, hp, hs⟩ =>
      pure_sepConj_intro_left
        ⟨hx0, hself, hx3, hx4, hsz, ha16, hasz, hold1, hnz, hbs,
          Nat.le_trans hmax (Nat.le_trans hmaxReq_le max_malloc_req_le_pow62),
          hmax, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

theorem spqr_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  spqr_do_reserve_grow_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail reallocStackNeed hcode hcode_fg hven_fg hven_realloc hrealloc

end LibsignalBinary.Proofs.Spqr.RawVecBase
