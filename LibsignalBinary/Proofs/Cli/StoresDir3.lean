/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims

/-! # `libsignal_cli::stores::Dir::put::<&str>` & `Dir::get` Hit (`Cli.StoresDir3`)
Contracts `dir_put_str_ok` and `dir_get_hit_ok` in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches
  ReachesAt regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsToUninit_zero ptsToUninit_add emp_sepConj
  sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec bcmpSpec_frameX16 bcmpSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap
  unifiedRawVecGrowOneFreshSpec unifiedRawVecGrowOneFreshSpec_frameX16 unifiedRawVecGrowOneFreshSpec_frameX30
  unifiedRawVecGrowOneGrowSpec unifiedRawVecGrowOneGrowSpec_frameX16 unifiedRawVecGrowOneGrowSpec_frameX30
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30 ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 reaches_bind_framed
  reaches_forget_vecHdr24 ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert dirGetHitSpec dirPutStrSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresDirPutCtx CliStoresLoadedCtx CliStoresExtDeps)
open LibsignalBinary.Proofs.Cli.StoresDir1 (dirUpsert_eq_append_of_lookup_none
  dirUpsert_length_of_lookup_some VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice reaches_forget_vec_tail
  ptsToUninit_48_split fold_dirOwn_nonempty dirEntrySliceOwn_cons dirEntrySliceOwn_append dirEntryHdrBytes
  dirEntryHdrBytes_len dirEntrySliceOwn_to_hdrs dirEntrySliceOwn_of_hdrs next_entry_bnd max_malloc_req_lt_pow63
  stores_grow_one_dir_entry_fresh_sym_ok stores_grow_one_dir_entry_grow_sym_ok CsAboveX26 ofNat64_inj
  mul48_shift_eq sub48_ofNat64 madd48_eq add1_ofNat64)
open LibsignalBinary.Proofs.Cli.StoresDir2 (readSlice_leBytes64_pair leBytes128_word128_pair leBytes128_append64
  mul48_shift_simple reaches_mat_uninit reaches_finish_tail_dealloc_gen dirGetAtom CsAboveX24 GetLoopRegs getLoopRegs_subst get_elem_mismatch)
open LibsignalBinary.Generated.Cli (rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom)

attribute [local simp] readSlice_leBytes64_pair leBytes128_word128_pair
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
  unifiedRawVecGrowOneFreshSpec_frameX16 unifiedRawVecGrowOneFreshSpec_frameX30
  unifiedRawVecGrowOneGrowSpec_frameX16 unifiedRawVecGrowOneGrowSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 bcmpSpec_frameX16 bcmpSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 rawVecGrowOneFreshSpec_frameX16
  rawVecGrowOneFreshSpec_frameX30 rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30

abbrev dirPutStrAtom := rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom

@[expose] def unifiedDirPutStrSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let keyCost := A.optAllocPhys nameBytes.length
    let keySlots := A.optAllocSlots nameBytes.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 nameBytes.length ∧
      rb.x3 = valVecPtr ∧ keyPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      nameBytes.length ≤ A.maxReq ∧ growReq ≤ A.maxReq ∧
      keyCost + Nat.max (A.allocPhys 192) (A.reallocPhys growReq) ≤ physAvail ∧
      keySlots + Nat.max (A.allocSlots 192) (A.reallocSlots growReq) ≤ slotsAvail⌝ ∗
    DirOwn A.Block dirPtr pathPtr pathLen .full changed ∗
    ptsTo keyPtr dqKey nameBytes ∗
    RustVecU8Own A.Block valVecPtr .full valBytes ∗
    A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let keyCost := A.optAllocPhys nameBytes.length
    let keySlots := A.optAllocSlots nameBytes.length
    DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsTo keyPtr dqKey nameBytes ∗
    ptsToUninit valVecPtr 24 ∗
    A.Heap (physAvail - (keyCost + Nat.max (A.allocPhys 192) (A.reallocPhys growReq)))
      (slotsAvail - (keySlots + Nat.max (A.allocSlots 192) (A.reallocSlots growReq)))

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

/-! ## 1. `Dir::put::<&str>` (`dir_put_str_ok`, `87i`) -/

private def PutRefLoopRegs (rb0 : MachineRegs) (spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64)
    (changedLen remCount nameLen : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spFrame ∧ rb.x19 = BitVec.ofNat 64 nameLen ∧ rb.x20 = valVecPtr ∧ rb.x21 = keyBuf ∧ rb.x22 = dirPtr ∧
  rb.x23 = BitVec.ofNat 64 changedLen ∧ rb.x24 = bufPtr ∧ rb.x25 = elemPtr + 32#64 ∧ rb.x26 = BitVec.ofNat 64 (48 * remCount) ∧ CsAboveX26 rb0 rb

private theorem putRefLoopRegs_subst {rb0 : MachineRegs} {spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64}
    {changedLen remCount nameLen : Nat} {rb : MachineRegs}
    (h : PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameLen rb) :
    rb = { rb with
      sp := spFrame, x19 := BitVec.ofNat 64 nameLen, x20 := valVecPtr, x21 := keyBuf, x22 := dirPtr,
      x23 := BitVec.ofNat 64 changedLen, x24 := bufPtr, x25 := elemPtr + 32#64, x26 := BitVec.ofNat 64 (48 * remCount) } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩; cases rb; subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

private theorem put_ref_elem_mismatch (A : CliAllocIface onExit pl ctx) (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (rb0 rb : MachineRegs) (valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64)
    (changedLen remCount : Nat) (k nameBytes : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63)
    (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (hk_ne : k ≠ nameBytes)
    (hregs : PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirPutStrAtom.id + 0x84#64) (pl.atomAddr dirPutStrAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes)
      (∃ₛ rb' : MachineRegs, ⌜PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameBytes.length rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own A.Block elemPtr .full k ∗ ptsTo keyBuf .full nameBytes) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice A.Block elemPtr .full k]; sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven9c := hpl.no_veneers dirPutStrAtom.id 0x9c; sym_steps; sym_branch hbne
  · sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_bind_regs rbCur; sym_pack_post [rbCur]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
  · have hlen_eq : k.length = nameBytes.length := by simp only [bne_eq_false_iff_eq] at hbne; exact (ofNat64_inj (by omega) (by omega)).mp (beq_iff_eq.mpr hbne)
    sym_steps
    have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = k.length ∧ k.length = nameBytes.length ∧
        kBuf.toNat + k.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hlen_eq.symm, hlen_eq, hkSliceBnd, hk_bnd⟩
    sym_call (hbcmp kBuf keyBuf .full .full k nameBytes); refine reaches_pure_4th fun hiff => ?_; sym_branch hcbnz
    · sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hk_ne (hiff.mp hcbnz)

private theorem put_ref_scan_miss (A : CliAllocIface onExit pl ctx) (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (rb0 : MachineRegs) (valVecPtr keyBuf dirPtr bufPtr : BitVec 64) (changedLen : Nat)
    (nameBytes : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = none → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirPutStrAtom.id + 0x84#64) (pl.atomAddr dirPutStrAtom.id + 0xf4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x20 = valVecPtr ∧ rb'.x21 = keyBuf ∧
            rb'.x22 = dirPtr ∧ rb'.x23 = BitVec.ofNat 64 changedLen ∧ rb'.x24 = bufPtr ∧ CsAboveX26 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes) := by
  intro (k, v) rest; induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs; unfold ReachesAt; dsimp only [dirLookup] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v [])]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_ref_elem_mismatch A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen 1 k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs1]
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v []).symm]; sym_steps to 0xf4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩; intro elemPtr rb hlook hbnd hlen63 hregs; unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes = if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v ((k2, v2) :: rest2))]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_ref_elem_mismatch A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs1]; sym_steps; sym_branch hbeq
    · exfalso; simp only [List.length_cons] at hlen63 hbeq; have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
    · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbNext]; bv_omega, by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub, by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v ((k2, v2) :: rest2)).symm]; sym_pack_post [rb']

set_option maxHeartbeats 400000 in
private theorem put_ref_elem_hit (A : CliAllocIface onExit pl ctx) (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) (spFrame : BitVec 64) (pa sa remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (hfree : A.freeStackNeed ≤ remStack) (rb0 rb : MachineRegs)
    (valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64) (changedLen remCount : Nat) (v nameBytes valBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hregs : PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirPutStrAtom.id + 0x84#64) (pl.atomAddr dirPutStrAtom.id + 0xcc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own A.Block elemPtr .full nameBytes ∗
        RustVecU8Own A.Block (elemPtr + 24#64) .full v ∗ ptsTo keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x21 = keyBuf ∧ CsAboveX26 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own A.Block elemPtr .full nameBytes ∗
        RustVecU8Own A.Block (elemPtr + 24#64) .full valBytes ∗ ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗ A.Heap pa sa) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice A.Block elemPtr .full nameBytes]; sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven9c := hpl.no_veneers dirPutStrAtom.id 0x9c; have hvenb8 := hpl.no_veneers dirPutStrAtom.id 0xb8; sym_steps
  have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧ nameBytes.length = nameBytes.length ∧
      kBuf.toNat + nameBytes.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl, hkSliceBnd, hk_bnd⟩
  sym_call (hbcmp kBuf keyBuf .full .full nameBytes nameBytes)
  refine reaches_pure_4th fun hiff => ?_; sep_rw [rustVecU8Own_close_slice A.Block hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_branch hcbnz
  · exfalso; rw [hiff.mpr trivial] at hcbnz; simp at hcbnz
  · sep_rw [rustVecU8Own_open_slice A.Block (elemPtr + 24#64) .full v]; sym_open_inv as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe0, hvCapBnd, _⟩
    sep_rw [rustVecU8Own_open_slice A.Block valVecPtr .full valBytes]; sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
    by_cases hvCap0 : vCap = 0
    · subst hvCap0; have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega); subst hv0
      rw [show VecU8Tail A.Block 0 vBuf .full [] = emp from rfl, show ptsTo vBuf .full ([] : List (BitVec 8)) = emp from ptsTo_nil vBuf .full]
      sym_steps to 0xbc; sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) 0#64 vBuf)]; sym_steps to 0xcc; rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice A.Block hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
    · have hv_ne0 : (BitVec.ofNat 64 vCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hvCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0xb8; refine reaches_forget_vec_tail hvCap0 hvLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_call (A.dealloc_ok vBuf vCap pa sa)
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 vCap) vBuf)]; sym_steps to 0xcc; rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice A.Block hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

private theorem put_ref_scan_hit (A : CliAllocIface onExit pl ctx) (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) (spFrame : BitVec 64) (pa sa remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (hfree : A.freeStackNeed ≤ remStack) (rb0 : MachineRegs)
    (valVecPtr keyBuf dirPtr bufPtr : BitVec 64) (changedLen : Nat) (nameBytes valBytes oldVal : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = some oldVal → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirPutStrAtom.id + 0x84#64) (pl.atomAddr dirPutStrAtom.id + 0xcc#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (kv :: rest) ∗
          ptsTo keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes ∗ A.Heap pa sa)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x21 = keyBuf ∧ CsAboveX26 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn A.Block elemPtr .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
          ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗ A.Heap pa sa) := by
  intro (k, v) rest; induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs; unfold ReachesAt; dsimp only [dirLookup] at hlook
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full nameBytes v [])]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_elem_hit A hpl hcode hbcmp spFrame pa sa remStack hsp_al hfree rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen 1 v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx21', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full nameBytes valBytes []).symm]; sym_pack_post [rb']
    · simp [hk] at hlook
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩; intro elemPtr rb hlook hbnd hlen63 hregs; unfold ReachesAt
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full nameBytes v ((k2, v2) :: rest2))]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_elem_hit A hpl hcode hbcmp spFrame pa sa remStack hsp_al hfree rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen ((k, v) :: (k2, v2) :: rest2).length v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx21', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full nameBytes valBytes ((k2, v2) :: rest2)).symm]; sym_pack_post [rb']
    · rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes = if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
      rw [show dirUpsert ((k, v) :: (k2, v2) :: rest2) nameBytes valBytes = if k = nameBytes then (k, valBytes) :: (k2, v2) :: rest2 else (k, v) :: dirUpsert ((k2, v2) :: rest2) nameBytes valBytes from rfl]
      simp only [hk, ↓reduceIte] at hlook ⊢; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v ((k2, v2) :: rest2))]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_elem_mismatch A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk hregs) ?_
      sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs1]; sym_steps; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen63 hbeq
        have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
      · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbNext]; bv_omega, by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub, by prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx21', hcs'⟩
        sep_rw [Entails.of_eq (dirEntrySliceOwn_cons A.Block elemPtr .full k v (dirUpsert ((k2, v2) :: rest2) nameBytes valBytes)).symm]; sym_pack_post [rb']

private theorem put_ref_append_at_100 (A : CliAllocIface onExit pl ctx) (hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (rb0 rb : MachineRegs) (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64) (pathLen newCap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hk63 : nameBytes.length < 2 ^ 63) (hkNe0 : keyBuf ≠ 0#64)
    (hkCapBnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (hcap_ge : changed.length + 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = BitVec.ofNat 64 nameBytes.length)
    (hx20 : rb.x20 = valVecPtr) (hx21 : rb.x21 = keyBuf) (hx22 : rb.x22 = dirPtr) (hx23 : rb.x23 = BitVec.ofNat 64 changed.length)
    (hx24 : rb.x24 = newBuf) (_hcs : CsAboveX26 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dirPutStrAtom.id + 0x100#64) (pl.atomAddr dirPutStrAtom.id + 0x128#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dirPtr + 8#64) .full newBuf ∗ ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        DirEntrySliceOwn A.Block newBuf .full changed ∗ ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
        A.Block newBuf (48 * newCap) ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block nameBytes.length keyBuf .full nameBytes ∗ RustVecU8Own A.Block valVecPtr .full valBytes)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ CsAboveX26 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame remStack ∗
        DirOwn A.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗ ptsToUninit valVecPtr 24) := by
  unfold ReachesAt; obtain ⟨slotPtr, hslot_def⟩ : ∃ s, newBuf + BitVec.ofNat 64 (48 * changed.length) = s := ⟨_, rfl⟩
  have hslot_eq : slotPtr.toNat = newBuf.toNat + 48 * changed.length := by
    rw [← hslot_def, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hslot_next : slotPtr + 48#64 = newBuf + BitVec.ofNat 64 (48 * (changed.length + 1)) := by
    rw [← hslot_def, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (48 * changed.length % 2 ^ 64 + 48) % 2 ^ 64 = 48 * (changed.length + 1) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 * changed.length + 48 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 * (changed.length + 1) < 2 ^ 64)]; omega
  have hr : rb = { rb with
      sp := spFrame, x19 := BitVec.ofNat 64 nameBytes.length, x20 := valVecPtr, x21 := keyBuf,
      x22 := dirPtr, x23 := BitVec.ofNat 64 changed.length, x24 := newBuf } := by cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24; rfl
  rw [hr, hslot_def, show 48 * (newCap - changed.length) = 48 + 48 * (newCap - (changed.length + 1)) by omega,
      ptsToUninit_add (addr := slotPtr) (m := 48) (by omega), show slotPtr + BitVec.ofNat 64 48 = slotPtr + 48#64 from rfl, hslot_next, ptsToUninit_48_split slotPtr]
  sep_rw [rustVecU8Own_open_slice A.Block valVecPtr .full valBytes]; sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
  sym_steps to 0x118; rw [madd48_eq newBuf (by omega), hslot_def, add1_ofNat64 (by omega)]; sym_steps to 0x128; rw [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq slotPtr (BitVec.ofNat 64 nameBytes.length) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (slotPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
  rw [show slotPtr + 40#64 = (slotPtr + 24#64) + 16#64 by bv_omega]
  have hslot24_bnd : (slotPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hslot_eq, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [rustVecU8Own_close_slice A.Block (by omega : slotPtr.toNat + 24 ≤ 2 ^ 64) (Nat.le_refl _) hk63 hkNe0 hkCapBnd]
  sep_rw [rustVecU8Own_close_slice A.Block hslot24_bnd hvalLe hval63 hvalNe0 hvalCapBnd]
  refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (show (RustVecU8Own A.Block slotPtr .full nameBytes ∗ RustVecU8Own A.Block (slotPtr + 24#64) .full valBytes) =
    DirEntrySliceOwn A.Block slotPtr .full [(nameBytes, valBytes)] by simp [DirEntrySliceOwn])]
  rw [← hslot_def]; sep_rw [Entails.of_eq (dirEntrySliceOwn_append A.Block newBuf .full changed [(nameBytes, valBytes)] (by omega))]
  rw [← dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook]
  have hup_len : (dirUpsert changed nameBytes valBytes).length = changed.length + 1 := by
    rw [dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook, List.length_append, List.length_singleton]
  have hup_le : (dirUpsert changed nameBytes valBytes).length ≤ newCap := by rw [hup_len]; omega
  have hup_pos : newCap ≠ 0 := by omega
  rw [← hup_len]; sep_rw [fold_dirOwn_nonempty A.Block hdir40 hup_le (by omega) h48_new63 hup_pos hnewNe hnewAl8 hnewBnd]
  sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

set_option maxHeartbeats 400000 in
private theorem put_ref_alloc_key (A : CliAllocIface onExit pl ctx) (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rbAt24 : MachineRegs) (spFrame bufPtr : BitVec 64) (dqKey : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (physAvail slotsAvail remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (_hm_le : 112 + A.allocStackNeed ≤ remStack) (_hm0_le : A.allocStackNeed ≤ remStack)
    (hkeyBnd : rb0.x1.toNat + nameBytes.length ≤ 2 ^ 64) (hnameMax : nameBytes.length ≤ A.maxReq)
    (h48ch_all : 48 * changed.length < 2 ^ 63) (hk_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length)
    (hphys : A.optAllocPhys nameBytes.length ≤ physAvail) (hslots : A.optAllocSlots nameBytes.length ≤ slotsAvail)
    (hsp24 : rbAt24.sp = spFrame) (hx1_24 : rbAt24.x1 = rb0.x1) (hx2_24 : rbAt24.x2 = BitVec.ofNat 64 nameBytes.length)
    (hx19_24 : rbAt24.x19 = BitVec.ofNat 64 nameBytes.length) (hx20_24 : rbAt24.x20 = rb0.x3)
    (hx22_24 : rbAt24.x22 = rb0.x0) (_hcs24 : CsAboveX26 rb0 rbAt24) :
    ReachesAt onExit (pl.atomAddr dirPutStrAtom.id + 0x24#64)
      (if changed.isEmpty then pl.atomAddr dirPutStrAtom.id + 0xf4#64 else pl.atomAddr dirPutStrAtom.id + 0x68#64)
      (ctx ∗ regsOwn rbAt24 ∗ StackBelow spFrame remStack ∗ ptsTo (rb0.x0 + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 changed.length)) ∗
        ptsTo rb0.x1 dqKey nameBytes ∗ A.Heap physAvail slotsAvail)
      (∃ₛ rbK : MachineRegs, ∃ₛ keyBuf : BitVec 64,
        ⌜rbK.sp = spFrame ∧ rbK.x19 = BitVec.ofNat 64 nameBytes.length ∧ rbK.x20 = rb0.x3 ∧ rbK.x21 = keyBuf ∧ rbK.x22 = rb0.x0 ∧
          rbK.x23 = BitVec.ofNat 64 changed.length ∧ rbK.x24 = bufPtr ∧ CsAboveX26 rb0 rbK ∧ keyBuf ≠ 0#64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64⌝ ∗
        regsOwn rbK ∗ StackBelow spFrame remStack ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsTo rb0.x1 dqKey nameBytes ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail A.Block nameBytes.length keyBuf .full nameBytes ∗
        A.Heap (physAvail - A.optAllocPhys nameBytes.length) (slotsAvail - A.optAllocSlots nameBytes.length)) := by
  have hven_2c := hpl.no_veneers dirPutStrAtom.id 0x2c; have hven_38 := hpl.no_veneers dirPutStrAtom.id 0x38
  have hven_4c := hpl.no_veneers dirPutStrAtom.id 0x4c; have h63 := max_malloc_req_lt_pow63; have hmaxLe := A.maxReq_le
  have hr24 : rbAt24 = { rbAt24 with
      sp := spFrame, x1 := rb0.x1, x2 := BitVec.ofNat 64 nameBytes.length,
      x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3, x22 := rb0.x0 } := by
    cases rbAt24; subst hsp24 hx1_24 hx2_24 hx19_24 hx20_24 hx22_24; rfl
  unfold ReachesAt; rw [hr24]; by_cases hk0 : nameBytes.length = 0
  · have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero hk0; subst hn0
    dsimp only [CliAllocIface.optAllocPhys, CliAllocIface.optAllocSlots]; simp only [List.length_nil, ↓reduceIte, Nat.sub_zero]
    rcases changed with _ | ⟨kv, rest⟩
    · simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil]; sym_steps to 0xf4
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr 0#64).symm]
      rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
      simp only [show ∀ b, VecU8Tail A.Block 0 b .full [] = emp from fun _ => rfl, ptsTo_nil]
      sym_bind_regs rbCur; sym_pack_post [rbCur, 1#64]; prove_dir_cs
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch_all; omega)).mp hz; omega
      sym_steps to 0x68; sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 (kv :: rest).length)).symm]
      rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
      simp only [show ∀ b, VecU8Tail A.Block 0 b .full [] = emp from fun _ => rfl, ptsTo_nil]
      sym_bind_regs rbCur; sym_pack_post [rbCur, 1#64]; prove_dir_cs
  · have hk_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hk0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps to 0x2c; sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    have _hcs_s : CsAboveX26 rb0 rb_ret := by prove_dir_cs
    sym_steps to 0x38
    have hp_al : 1 ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧ (BitVec.ofNat 64 nameBytes.length).toNat ≤ A.maxReq ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
        A.allocPhys (BitVec.ofNat 64 nameBytes.length).toNat ≤ physAvail ∧ A.allocSlots (BitVec.ofNat 64 nameBytes.length).toNat ≤ slotsAvail := by
      rw [hk_tn, show (1#64 : BitVec 64).toNat = 1 from rfl]; dsimp only [CliAllocIface.optAllocPhys, CliAllocIface.optAllocSlots] at hphys hslots
      simp only [hk0, ↓reduceIte] at hphys hslots; exact ⟨by omega, hnameMax, by decide, by omega, hphys, hslots⟩
    sym_call (A.alloc_ok physAvail slotsAvail)
    have _hcs_a : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcs24 _hcs_s hc; prove_dir_cs
    sym_open_inv as ⟨hnew_ne, _, _, hnew_bnd⟩; obtain ⟨keyBuf, hkb⟩ : ∃ kb, rb_ret.x0 = kb := ⟨_, rfl⟩
    rw [hkb] at hnew_ne hnew_bnd ⊢; rw [hk_tn] at hnew_bnd ⊢; sym_branch hoom
    · exfalso; simp at hoom; exact hnew_ne hoom
    · sym_steps to 0x4c
      have hmc0 : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat := hk_tn.symm
      have hmc1 : keyBuf.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by rwa [hk_tn]
      have hmc2 : rb0.x1.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by rwa [hk_tn]
      rw [show ptsToUninit keyBuf nameBytes.length = ptsToUninit keyBuf (BitVec.ofNat 64 nameBytes.length).toNat by rw [hk_tn]]
      sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqKey nameBytes hpl.sym_memcpy))
      have _hcs_m : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcs24 _hcs_a hc; prove_dir_cs
      sep_rw [Entails.of_eq (by unfold VecU8Tail; simp [hk0, ptsToUninit_zero] : A.Block keyBuf nameBytes.length = VecU8Tail A.Block nameBytes.length keyBuf .full nameBytes)]
      dsimp only [CliAllocIface.optAllocPhys, CliAllocIface.optAllocSlots]; simp only [hk0, ↓reduceIte]; rcases changed with _ | ⟨kv, rest⟩
      · simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil]; sym_steps to 0xf4
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr 0#64).symm]
        rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]; sym_bind_regs rbCur; sym_pack_post [rbCur, keyBuf]; clear *- _hcs24 _hcs_m; prove_dir_cs
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hch_ne : (BitVec.ofNat 64 (rest.length + 1) != 0#64) = true := by
          rw [bne_iff_ne]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch_all; omega)).mp (beq_iff_eq.mpr hz); omega
        sym_steps to 0x54; sym_branch hcbnz
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 (kv :: rest).length)).symm]
        rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]; sym_bind_regs rbCur; sym_pack_post [rbCur, keyBuf]; clear *- _hcs24 _hcs_m; prove_dir_cs

set_option maxHeartbeats 400000 in
theorem dir_put_str_gen_ok (A : CliAllocIface onExit pl ctx)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hbcmp : ∀ p1 p2 dq1 dq2 bs1 bs2, AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hgrowFresh : ∀ selfPtr oldPtr pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 pa sa))
    (hgrowGrow : ∀ selfPtr oldPtr oldCap bs pa sa,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirPutStrAtom.id) ctx
      (unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded dirPutStrAtom pl := Entails.trans hdirPut (by unfold CliStoresDirPutCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_f0 := hpl.no_veneers dirPutStrAtom.id 0xf0; have hven_144 := hpl.no_veneers dirPutStrAtom.id 0x144; have h63 := max_malloc_req_lt_pow63; have hmaxLe := A.maxReq_le
  let growReq := 48 * rawVecGrowOneCap changed.length; let keyCost := A.optAllocPhys nameBytes.length; let keySlots := A.optAllocSlots nameBytes.length
  let costP := Nat.max (A.allocPhys 192) (A.reallocPhys growReq); let costS := Nat.max (A.allocSlots 192) (A.reallocSlots growReq)
  let pa1 := physAvail - keyCost; let sa1 := slotsAvail - keySlots
  let maxSt := Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  let stackTotal := 224 + maxSt; let remStack := 144 + maxSt
  have hm_le : 112 + A.allocStackNeed ≤ remStack := Nat.add_le_add (by decide : 112 ≤ 144) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _))
  have hm0_le : A.allocStackNeed ≤ remStack := Nat.le_trans (Nat.le_add_left _ 112) hm_le
  have hr_le : 112 + A.reallocStackNeed ≤ remStack := Nat.add_le_add (by decide : 112 ≤ 144)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _)))
  have hf_le : A.freeStackNeed ≤ remStack :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 144)))
  have hf_tot : A.freeStackNeed ≤ stackTotal := Nat.le_trans hf_le (Nat.add_le_add_right (by decide : 144 ≤ 224) _)
  have hst_eq : 144 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)) + 80 =
      224 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) := by
    change 144 + maxSt + 80 = 224 + maxSt; omega
  have hst_eq2 : 80 + remStack = 224 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) := by
    dsimp +zetaDelta only [remStack, maxSt]; omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [unifiedDirPutStrSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hkeyBnd, hnameMax, hgrowMax, hphys, hslots⟩ => ?_; subst hx0 hx1 hx3
  have hk63 : nameBytes.length < 2 ^ 63 := by omega
  have hk_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hphys1 : costP ≤ pa1 := by dsimp +zetaDelta only [pa1, keyCost, costP, growReq] at *; omega
  have hslots1 : costS ≤ sa1 := by dsimp +zetaDelta only [sa1, keySlots, costS, growReq] at *; omega
  have hsubP : pa1 - costP = physAvail - (keyCost + costP) := Nat.sub_sub _ _ _; have hsubS : sa1 - costS = slotsAvail - (keySlots + costS) := Nat.sub_sub _ _ _
  rw [← hst_eq2]; sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn A.Block rb0.x0 pathPtr pathLen .full changed = _)]
  simp only [↓reduceIte]; sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 changed.length))]
  sym_stack_alloc 80; let spFrame := rb0.sp - 80#64
  have hsp_al : spFrame.toNat % 16 = 0 := by
    dsimp +zetaDelta only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 80 ≤ rb0.sp.toNat; omega)]; change (rb0.sp.toNat - 80) % 16 = 0; omega
  sym_steps to 0x24; rw [hx2]; sym_bind_regs rbAt24
  let targetPc := if changed.isEmpty then pl.atomAddr dirPutStrAtom.id + 0xf4#64 else pl.atomAddr dirPutStrAtom.id + 0x68#64
  refine reaches_bind_framed (by dsimp +zetaDelta only [spFrame]; sep_frame; exact Entails.rfl)
    (put_ref_alloc_key A hpl hcode hmc_ctx hrt rb0 rbAt24 spFrame bufPtr dqKey changed nameBytes physAvail slotsAvail remStack
      hsp_al hm_le hm0_le hkeyBnd hnameMax (by omega) hk_tn (by dsimp +zetaDelta only [keyCost] at *; omega) (by dsimp +zetaDelta only [keySlots] at *; omega)
      rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbAt24]; prove_dir_cs)) ?_
  sym_open_inv as ⟨rbK, keyBuf, hspK, hx19K, hx20K, hx21K, hx22K, hx23K, hx24K, hcsK, hkNe0, hkBnd⟩
  cases hlook : dirLookup changed nameBytes with
  | some oldVal =>
    rcases changed with _ | ⟨kv, rest⟩
    · simp [dirLookup] at hlook
    · dsimp +zetaDelta only [targetPc]; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
      have hcapPos : cap ≠ 0 := by simp at hchLe; omega
      simp only [hcapPos, ↓reduceIte]
      have hrK : rbK = { rbK with
          sp := spFrame, x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3, x21 := keyBuf,
          x22 := rb0.x0, x23 := BitVec.ofNat 64 (kv :: rest).length, x24 := bufPtr } := by cases rbK; subst hspK hx19K hx20K hx21K hx22K hx23K hx24K; rfl
      rw [hrK]; sym_steps to 0x84; rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
      sym_bind_regs rbLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_scan_hit A hpl hcode hbcmp spFrame pa1 sa1 remStack hsp_al hf_le rb0 rb0.x3 keyBuf rb0.x0 bufPtr
          (kv :: rest).length nameBytes valBytes oldVal hk63 hkBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rbHit, hspHit, hx19Hit, hx21Hit, hcsHit⟩
      rw [← dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      sep_rw [fold_dirOwn_nonempty A.Block hdir40 (by rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]; exact hchLe) hcap63 h48cap63 hcapPos hbufNe hbufAl8 hbufBnd]
      rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      have hrHit : rbHit = { rbHit with sp := rb0.sp - 80#64, x19 := BitVec.ofNat 64 nameBytes.length, x21 := keyBuf } := by
        dsimp +zetaDelta only [spFrame] at hspHit; cases rbHit; subst hspHit hx19Hit hx21Hit; rfl
      dsimp +zetaDelta only [spFrame]; rw [hrHit]
      by_cases hk0 : nameBytes.length = 0
      · have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero hk0; subst hn0
        simp only [List.length_nil, VecU8Tail, ↓reduceIte, ptsTo_nil]; sym_steps to 0x13c; sym_stack_free
        try rw [hst_eq];
        try rw [hst_eq2]
        unpack_dir_cs hcsHit; sep_rw [A.Heap_mono (Nat.sub_le pa1 costP) (Nat.sub_le sa1 costS)]; rw [hsubP, hsubS]
        dsimp +zetaDelta only [keyCost, keySlots, costP, costS, growReq, List.length]; sym_ret
      · have hk_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; exact hk0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
        refine reaches_forget_vec_tail hk0 (Nat.le_refl _) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0xf0; sym_stack_free
        try rw [hst_eq];
        try rw [hst_eq2]
        sym_step; sym_bind_regs rbTail
        refine Reaches.mono_post (fun _ => ?_)
          (reaches_finish_tail_dealloc_gen
            (R := DirOwn A.Block rb0.x0 pathPtr pathLen .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗ ptsTo rb0.x1 dqKey nameBytes ∗ ptsToUninit rb0.x3 24)
            A rb0 rbTail keyBuf nameBytes.length pa1 sa1
            (224 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)))
            hsp0 hf_tot rfl (by prove_dir_cs) ⟨hkNe0, rfl⟩ (by sep_cancel))
        refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
        sep_rw [A.Heap_mono (Nat.sub_le pa1 costP) (Nat.sub_le sa1 costS)]; rw [hsubP, hsubS]
        dsimp +zetaDelta only [keyCost, keySlots, costP, costS, growReq]; sep_cancel
  | none =>
    let P_dir : SepProp := if cap = 0 then emp else DirEntrySliceOwn A.Block bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ A.Block bufPtr (48 * cap)
    have hstep_f4 : ReachesAt onExit targetPc (pl.atomAddr dirPutStrAtom.id + 0xf4#64)
        (ctx ∗ regsOwn rbK ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x20 = rb0.x3 ∧ rb'.x21 = keyBuf ∧
            rb'.x22 = rb0.x0 ∧ rb'.x23 = BitVec.ofNat 64 changed.length ∧ rb'.x24 = bufPtr ∧ CsAboveX26 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes) := by
      unfold ReachesAt; dsimp +zetaDelta only [targetPc, P_dir]; rcases changed with _ | ⟨kv, rest⟩
      · simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil] at hx23K ⊢; sym_pack_post [rbK]
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
        have hcapPos : cap ≠ 0 := by simp at hchLe; omega
        simp only [hcapPos, ↓reduceIte]
        have hrK : rbK = { rbK with
            sp := spFrame, x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3, x21 := keyBuf,
            x22 := rb0.x0, x23 := BitVec.ofNat 64 (kv :: rest).length, x24 := bufPtr } := by cases rbK; subst hspK hx19K hx20K hx21K hx22K hx23K hx24K; rfl
        rw [hrK]; sym_steps to 0x84; rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]; sym_bind_regs rbLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (put_ref_scan_miss A hpl hcode hbcmp spFrame remStack hsp_al rb0 rb0.x3 keyBuf rb0.x0 bufPtr (kv :: rest).length nameBytes hk63 hkBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by clear *- hcsK; prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', h1, h2, h3, h4, h5, h6, h7, hcs'⟩; sym_pack_post [rb']
    refine reaches_bind_framed (by dsimp +zetaDelta only [P_dir, spFrame]; sep_frame; exact Entails.rfl) hstep_f4 ?_; dsimp +zetaDelta only [P_dir]
    sym_open_inv as ⟨rbF4, hspF4, hx19F4, hx20F4, hx21F4, hx22F4, hx23F4, hx24F4, _hcsF4⟩
    have hrF4 : rbF4 = { rbF4 with
        sp := rb0.sp - 80#64, x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3,
        x21 := keyBuf, x22 := rb0.x0, x23 := BitVec.ofNat 64 changed.length, x24 := bufPtr } := by
      cases rbF4; subst hspF4 hx19F4 hx20F4 hx21F4 hx22F4 hx23F4 hx24F4; rfl
    rw [hrF4]
    by_cases hfull : changed.length = cap
    · by_cases hcap0 : cap = 0
      · subst hcap0; have hnil : changed = [] := List.eq_nil_of_length_eq_zero hfull; subst hnil
        simp only [List.length_nil, ↓reduceIte, emp_sepConj]
        sym_steps to 0x144
        have hp192 : A.allocPhys 192 ≤ pa1 := Nat.le_trans (Nat.le_max_left _ _) hphys1
        have hs192 : A.allocSlots 192 ≤ sa1 := Nat.le_trans (Nat.le_max_left _ _) hslots1
        sym_call (hgrowFresh rb0.x0 bufPtr pa1 sa1)
        have _hcs_g : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcsF4 hc; prove_dir_cs
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0x100; sym_bind_regs rb100
        have hp_m : pa1 - costP ≤ pa1 - A.allocPhys (48 * 4) := by have : A.allocPhys (48 * 4) ≤ costP := Nat.le_max_left _ _; omega
        have hs_m : sa1 - costS ≤ sa1 - A.allocSlots (48 * 4) := by have : A.allocSlots (48 * 4) ≤ costS := Nat.le_max_left _ _; omega
        sep_rw [A.Heap_mono hp_m hs_m]
        have happ := put_ref_append_at_100 A hcode spFrame remStack hsp_al rb0 rb100 rb0.x0 pathPtr rb0.x3 keyBuf newBuf
          pathLen 4 [] nameBytes valBytes hdir40 hk63 hkNe0 hkBnd (by decide) (by decide) hnewNe (by omega) (by omega) hlook
          rfl rfl rfl rfl rfl rfl rfl (by clear *- _hcsF4 _hcs_g; dsimp +zetaDelta only [rb100]; prove_dir_cs)
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, show DirEntrySliceOwn A.Block newBuf .full [] = emp from rfl, emp_sepConj] at happ
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_; sym_open_inv as ⟨rbEnd, hspEnd, hcsEnd⟩
        have hrEnd : rbEnd = { rbEnd with sp := rb0.sp - 80#64 } := by dsimp +zetaDelta only [spFrame] at hspEnd; cases rbEnd; subst hspEnd; rfl
        dsimp +zetaDelta only [spFrame]; rw [hrEnd]; sym_steps to 0x13c; sym_stack_free
        try rw [hst_eq]; try rw [hst_eq2]
        unpack_dir_cs hcsEnd; rw [hsubP, hsubS]
        dsimp +zetaDelta only [keyCost, keySlots, costP, costS, growReq]; simp only [List.length_nil]; sym_ret
      · simp only [hcap0, ↓reduceIte, hfull]; sep_rw [dirEntrySliceOwn_to_hdrs A.Block bufPtr changed (by omega)]; sym_open_inv as ⟨hs, hhs_len⟩
        have hhdr_len : (dirEntryHdrBytes hs).length = 48 * cap := by rw [dirEntryHdrBytes_len, hhs_len, hfull]
        rw [show 48 * (cap - cap) = 48 * cap - (dirEntryHdrBytes hs).length by rw [hhdr_len]; omega]
        sep_rw [Entails.of_eq (show ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * cap)) (48 * cap - (dirEntryHdrBytes hs).length) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 (dirEntryHdrBytes hs).length) (48 * cap - (dirEntryHdrBytes hs).length) by rw [hhdr_len])]
        sym_steps to 0x144; have hgrowMax' : 48 * rawVecGrowOneCap cap ≤ A.maxReq := by rwa [hfull] at hgrowMax
        have hpGrow : A.reallocPhys (48 * rawVecGrowOneCap cap) ≤ pa1 := by
          have := Nat.le_trans (Nat.le_max_right _ _) hphys1; dsimp +zetaDelta only [growReq] at this; rwa [hfull] at this
        have hsGrow : A.reallocSlots (48 * rawVecGrowOneCap cap) ≤ sa1 := by
          have := Nat.le_trans (Nat.le_max_right _ _) hslots1; dsimp +zetaDelta only [growReq] at this; rwa [hfull] at this
        sym_call (hgrowGrow rb0.x0 bufPtr cap (dirEntryHdrBytes hs) pa1 sa1)
        have _hcs_g : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcsF4 hc; prove_dir_cs
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0x100; sym_bind_regs rb100; let newCap := rawVecGrowOneCap cap
        have hnewCap_ge : changed.length + 1 ≤ newCap := by dsimp +zetaDelta only [newCap, rawVecGrowOneCap]; rw [hfull]; change cap + 1 ≤ max (2 * cap) 4; omega
        rw [hhdr_len, show 48 * newCap - 48 * cap = 48 * (newCap - changed.length) by rw [hfull]; omega]
        sep_rw [dirEntrySliceOwn_of_hdrs A.Block newBuf hs changed hhs_len (by omega)]
        have hp_m : pa1 - costP ≤ pa1 - A.reallocPhys (48 * rawVecGrowOneCap cap) + A.freeRefund (48 * cap) := by
          have : A.reallocPhys (48 * rawVecGrowOneCap cap) ≤ costP := by dsimp +zetaDelta only [costP, growReq]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        have hs_m : sa1 - costS ≤ sa1 - A.reallocSlots (48 * rawVecGrowOneCap cap) := by
          have : A.reallocSlots (48 * rawVecGrowOneCap cap) ≤ costS := by dsimp +zetaDelta only [costS, growReq]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        sep_rw [A.Heap_mono hp_m hs_m]; have h48_new63 : 48 * newCap < 2 ^ 63 := by dsimp +zetaDelta only [newCap]; omega
        have happ := put_ref_append_at_100 A hcode spFrame remStack hsp_al rb0 rb100 rb0.x0 pathPtr rb0.x3 keyBuf newBuf
          pathLen newCap changed nameBytes valBytes hdir40 hk63 hkNe0 hkBnd hnewCap_ge h48_new63 hnewNe (by omega) hnewBnd hlook
          rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rb100]; rw [hfull]) rfl (by clear *- _hcsF4 _hcs_g; dsimp +zetaDelta only [rb100]; prove_dir_cs)
        try simp only [hfull] at happ
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_; sym_open_inv as ⟨rbEnd, hspEnd, hcsEnd⟩
        have hrEnd : rbEnd = { rbEnd with sp := rb0.sp - 80#64 } := by dsimp +zetaDelta only [spFrame] at hspEnd; cases rbEnd; subst hspEnd; rfl
        dsimp +zetaDelta only [spFrame]; rw [hrEnd]; sym_steps to 0x13c; sym_stack_free
        try rw [hst_eq]; try rw [hst_eq2]
        unpack_dir_cs hcsEnd; rw [hsubP, hsubS]; dsimp +zetaDelta only [keyCost, keySlots, costP, costS, growReq]; rw [hfull]; sym_ret
    · have hcapPos : cap ≠ 0 := by omega
      simp only [hcapPos, ↓reduceIte]
      have hne_cap : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = false := by
        rw [Bool.eq_false_iff]; intro heq; exact hfull ((ofNat64_inj (by omega) (by omega)).mp heq)
      sym_steps to 0x100; sym_bind_regs rb100; sep_rw [A.Heap_mono (Nat.sub_le pa1 costP) (Nat.sub_le sa1 costS)]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_append_at_100 A hcode spFrame remStack hsp_al rb0 rb100 rb0.x0 pathPtr rb0.x3 keyBuf bufPtr
          pathLen cap changed nameBytes valBytes hdir40 hk63 hkNe0 hkBnd (by omega) h48cap63 hbufNe hbufAl8 hbufBnd hlook
          rfl rfl rfl rfl rfl rfl rfl (by clear *- _hcsF4; dsimp +zetaDelta only [rb100]; prove_dir_cs)) ?_
      sym_open_inv as ⟨rbEnd, hspEnd, hcsEnd⟩
      have hrEnd : rbEnd = { rbEnd with sp := rb0.sp - 80#64 } := by dsimp +zetaDelta only [spFrame] at hspEnd; cases rbEnd; subst hspEnd; rfl
      dsimp +zetaDelta only [spFrame]; rw [hrEnd]; sym_steps to 0x13c; sym_stack_free
      try rw [hst_eq]; try rw [hst_eq2]
      unpack_dir_cs hcsEnd; rw [hsubP, hsubS]; dsimp +zetaDelta only [keyCost, keySlots, costP, costS, growReq]; sym_ret


end

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
  {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
  {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
  {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}

theorem dir_put_str_atom_ok (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    AbiCallOk onExit (pl.atomAddr dirPutStrAtom.id) ctx
      (dirPutStrSpec m dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail) := by
  let A := CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr bs o pa sa => rust_realloc_in_runtime_ctx m ptr bs o pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
  refine AbiCallOk.conseq
    (spec := unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail)
    (by dsimp only [unifiedDirPutStrSpec, dirPutStrSpec, A, CliAllocIface.ofMallocng]
        change 224 + max 64 (max m.mallocStackNeed (max (max 64 m.reallocStackNeed) m.freeStackNeed)) ≤
          224 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)); omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (dir_put_str_gen_ok A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes physAvail slotsAvail
      hpl hctx hdirPut hext.runtimeCtx
      (fun p1 p2 dq1 dq2 bs1 bs2 => hext.runtime.bcmp_ok p1 p2 dq1 dq2 bs1 bs2 hext.runtimeCtx)
      (fun s o pa sa => stores_grow_one_dir_entry_fresh_sym_ok m s o pa sa hpl hctx hext.runtimeCtx hext.mallocCtx)
      (fun s o oc bs pa sa => stores_grow_one_dir_entry_grow_sym_ok m s o oc bs pa sa hpl hctx hext.runtimeCtx hext.mallocCtx))

theorem dir_put_str_ok (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    ∀ dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa,
      AbiCallOk onExit (pl.atomAddr dirPutStrAtom.id) ctx (dirPutStrSpec m dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa) :=
  fun dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa => dir_put_str_atom_ok dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa hpl hctx hdirPut hext

/-! ## 2. `Dir::get` In-Memory Hit (`dir_get_hit_ok`, `132i`) -/

set_option maxHeartbeats 400000 in
private theorem get_elem_hit (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame : BitVec 64) (pa sa remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (hmalloc_st : m.mallocStackNeed ≤ remStack)
    (dqDir dqName : Dfrac) (rb0 rb : MachineRegs) (sretPtr dirPtr namePtr elemPtr : BitVec 64) (remCount : Nat)
    (nameBytes valBytes : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (hvMax : valBytes.length ≤ MAX_MALLOC_REQ) (hphys : optAllocPhysCost valBytes.length ≤ pa) (hslots : optAllocSlotsCost valBytes.length ≤ sa)
    (hregs : GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0x50#64) (pl.atomAddr dirGetAtom.id + 0x110#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own m.Block elemPtr dqDir nameBytes ∗
        RustVecU8Own m.Block (elemPtr + 24#64) dqDir valBytes ∗ ptsTo namePtr dqName nameBytes ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs, ∃ₛ outBuf : BitVec 64,
        ⌜rb'.sp = spFrame ∧ rb'.x19 = sretPtr ∧ rb'.x20 = BitVec.ofNat 64 valBytes.length ∧ rb'.x21 = outBuf ∧
          CsAboveX24 rb0 rb' ∧ outBuf ≠ 0#64 ∧ outBuf.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own m.Block elemPtr dqDir nameBytes ∗
        RustVecU8Own m.Block (elemPtr + 24#64) dqDir valBytes ∗ ptsTo namePtr dqName nameBytes ∗ ptsTo outBuf .full valBytes ∗
        VecU8Tail m.Block valBytes.length outBuf .full valBytes ∗ m.Heap (pa - optAllocPhysCost valBytes.length) (sa - optAllocSlotsCost valBytes.length)) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2; rw [getLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice m.Block elemPtr dqDir nameBytes]; sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven68 := hpl.no_veneers dirGetAtom.id 0x68; have hven7c := hpl.no_veneers dirGetAtom.id 0x7c
  have hven88 := hpl.no_veneers dirGetAtom.id 0x88; have hven9c := hpl.no_veneers dirGetAtom.id 0x9c; sym_steps
  have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧ nameBytes.length = nameBytes.length ∧
      kBuf.toNat + nameBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl, hkSliceBnd, hn_bnd⟩
  sym_call (hext.runtime.bcmp_ok kBuf namePtr dqDir dqName nameBytes nameBytes hext.runtimeCtx)
  refine reaches_pure_4th fun hiff => ?_; sep_rw [rustVecU8Own_close_slice m.Block hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_branch hcbnz
  · exfalso; rw [hiff.mpr trivial] at hcbnz; simp at hcbnz
  · sep_rw [rustVecU8Own_open_slice m.Block (elemPtr + 24#64) dqDir valBytes]; sym_open_inv as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe0, hvCapBnd, _⟩
    by_cases hv0 : valBytes.length = 0
    · have hvnil : valBytes = [] := List.eq_nil_of_length_eq_zero hv0; subst hvnil
      simp only [List.length_nil, optAllocPhysCost, optAllocSlotsCost]; sym_steps to 0x110
      sep_rw [rustVecU8Own_close_slice m.Block hv24 hvLe hv63 hvNe0 hvCapBnd]
      simp only [show ∀ b, VecU8Tail m.Block 0 b .full [] = emp from fun _ => rfl, ptsTo_nil]
      sym_bind_regs rbCur; sym_pack_post [rbCur, 1#64]; prove_get_cs
    · have := max_malloc_req_lt_pow63
      have hv_tn : (BitVec.ofNat 64 valBytes.length).toNat = valBytes.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hv_ne0 : (BitVec.ofNat 64 valBytes.length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hv0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0x7c; sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hext.runtimeCtx); sym_steps to 0x88
      have hp_al : 1 ≤ (BitVec.ofNat 64 valBytes.length).toNat ∧ (BitVec.ofNat 64 valBytes.length).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 valBytes.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 valBytes.length).toNat ≤ pa ∧ mallocSlotsCost (BitVec.ofNat 64 valBytes.length).toNat ≤ sa := by
        rw [hv_tn]; change 1 ≤ valBytes.length ∧ valBytes.length ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ valBytes.length ∧ _ ∧ _
        dsimp [optAllocPhysCost, optAllocSlotsCost] at hphys hslots; simp only [hv0, ↓reduceIte] at hphys hslots
        exact ⟨by omega, hvMax, by decide, by omega, hphys, hslots⟩
      sym_call (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
      have _hcs2 : CsAboveX24 rb0 rb_ret := by prove_get_cs
      sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩; obtain ⟨outBuf, hob⟩ : ∃ ob, rb_ret.x0 = ob := ⟨_, rfl⟩
      rw [hob] at hout_ne hout_bnd ⊢; rw [hv_tn] at hout_bnd ⊢; sym_branch hoom
      · exfalso; simp at hoom; exact hout_ne hoom
      · sym_steps to 0x9c
        have hmc0 : valBytes.length = (BitVec.ofNat 64 valBytes.length).toNat := hv_tn.symm
        have hmc1 : outBuf.toNat + (BitVec.ofNat 64 valBytes.length).toNat ≤ 2 ^ 64 := by rwa [hv_tn]
        have hmc2 : vBuf.toNat + (BitVec.ofNat 64 valBytes.length).toNat ≤ 2 ^ 64 := by rwa [hv_tn]
        rw [show ptsToUninit outBuf valBytes.length = ptsToUninit outBuf (BitVec.ofNat 64 valBytes.length).toNat by rw [hv_tn]]
        sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqDir valBytes hpl.sym_memcpy))
        have _hcs3 : CsAboveX24 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcs0 _hcs2 hc; prove_get_cs
        sym_steps to 0x110; sep_rw [rustVecU8Own_close_slice m.Block hv24 hvLe hv63 hvNe0 hvCapBnd]
        have htail : m.Block outBuf valBytes.length = VecU8Tail m.Block valBytes.length outBuf .full valBytes := by unfold VecU8Tail; simp [hv0, ptsToUninit_zero]
        sep_rw [Entails.of_eq htail]; dsimp only [optAllocPhysCost, optAllocSlotsCost]; simp only [hv0, ↓reduceIte]
        sym_bind_regs rbCur; sym_pack_post [rbCur, outBuf]; clear *- _hcs0 _hcs3; prove_get_cs

private theorem get_scan_hit (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (spFrame : BitVec 64) (pa sa remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0) (hmalloc_st : m.mallocStackNeed ≤ remStack)
    (dqDir dqName : Dfrac) (rb0 : MachineRegs) (sretPtr dirPtr namePtr : BitVec 64)
    (nameBytes valBytes : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63) (hn_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (hvMax : valBytes.length ≤ MAX_MALLOC_REQ) (hphys : optAllocPhysCost valBytes.length ≤ pa) (hslots : optAllocSlotsCost valBytes.length ≤ sa) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = some valBytes → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      GetLoopRegs rb0 spFrame sretPtr dirPtr namePtr elemPtr (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr dirGetAtom.id + 0x50#64) (pl.atomAddr dirGetAtom.id + 0x110#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn m.Block elemPtr dqDir (kv :: rest) ∗ ptsTo namePtr dqName nameBytes ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs, ∃ₛ outBuf : BitVec 64,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = sretPtr ∧ rb'.x20 = BitVec.ofNat 64 valBytes.length ∧ rb'.x21 = outBuf ∧
            CsAboveX24 rb0 rb' ∧ outBuf ≠ 0#64 ∧ outBuf.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn m.Block elemPtr dqDir (kv :: rest) ∗ ptsTo namePtr dqName nameBytes ∗
          ptsTo outBuf .full valBytes ∗ VecU8Tail m.Block valBytes.length outBuf .full valBytes ∗
          m.Heap (pa - optAllocPhysCost valBytes.length) (sa - optAllocSlotsCost valBytes.length)) := by
  intro (k, v) rest; induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs; unfold ReachesAt; dsimp only [dirLookup] at hlook
    by_cases hk : k = nameBytes
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hlook; subst k; subst v
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir nameBytes valBytes [])]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (get_elem_hit hpl hcode hmc_ctx hext spFrame pa sa remStack hsp_al hmalloc_st dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr 1 nameBytes valBytes hname63 hn_bnd hvMax hphys hslots hregs) ?_
      sym_open_inv as ⟨rb', outBuf, h1, h2, h3, h4, hcs', h5, h6⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir nameBytes valBytes []).symm]; sym_pack_post [rb', outBuf]
    · simp [hk] at hlook
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩; intro elemPtr rb hlook hbnd hlen63 hregs; unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes = if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    by_cases hk : k = nameBytes
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hlook; subst k; subst v
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir nameBytes valBytes ((k2, v2) :: rest2))]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (get_elem_hit hpl hcode hmc_ctx hext spFrame pa sa remStack hsp_al hmalloc_st dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr ((nameBytes, valBytes) :: (k2, v2) :: rest2).length nameBytes valBytes hname63 hn_bnd hvMax hphys hslots hregs) ?_
      sym_open_inv as ⟨rb', outBuf, h1, h2, h3, h4, hcs', h5, h6⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir nameBytes valBytes ((k2, v2) :: rest2)).symm]; sym_pack_post [rb', outBuf]
    · simp only [hk, ↓reduceIte] at hlook; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v ((k2, v2) :: rest2))]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (get_elem_mismatch hpl hcode hext spFrame remStack hsp_al dqDir dqName rb0 rb sretPtr dirPtr namePtr elemPtr ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hn_bnd hk hregs) ?_
      sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2; rw [getLoopRegs_subst hregs1]; sym_steps; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen63 hbeq
        have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
      · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega)
            ⟨rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbNext]; bv_omega, by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub, by prove_get_cs⟩) ?_
        sym_open_inv as ⟨rb', outBuf, hsp', hx19', hx20', hx21', hcs', hoNe, hoBnd⟩
        sep_rw [Entails.of_eq (dirEntrySliceOwn_cons m.Block elemPtr dqDir k v ((k2, v2) :: rest2)).symm]; sym_pack_post [rb', outBuf]

theorem pack_ok_vec_sret (block : BitVec 64 → Nat → SepProp) {sretPtr outBuf : BitVec 64} {cap : Nat} {bs pad16 : List (BitVec 8)}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad : pad16.length = 16) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : outBuf ≠ 0#64) (hbnd : outBuf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full outBuf ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo outBuf .full bs ∗ VecU8Tail block cap outBuf .full bs ∗ ptsTo (sretPtr + 32#64) .full pad16) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full (some bs) := by
  have hs8 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega, show sretPtr + 24#64 = (sretPtr + 8#64) + 16#64 by bv_omega]
  sep_rw [rustVecU8Own_close_slice block hs8 hle hc63 hne hbnd]; unfold ResultNeg2AnyErrOwn
  refine Entails.trans ?_ (sepExists_intro _ pad16); refine pure_sepConj_intro_left ⟨hsret48, by decide, hpad⟩ ?_
  rw [show sretPtr + BitVec.ofNat 64 (8 + 24) = sretPtr + 32#64 from rfl]; sep_cancel

theorem dir_get_hit_atom_ok (sretPtr dirPtr pathPtr namePtr : BitVec 64) (pathLen : Nat) (dqDir dqName : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
      (dirGetHitSpec m sretPtr dirPtr pathPtr namePtr pathLen dqDir dqName changed nameBytes valBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have h63 := max_malloc_req_lt_pow63; apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dirGetHitSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hsret48, hnBnd, hlook, hvMax, hphys, hslots⟩ => ?_; subst hx0 hx1 hx2
  rcases changed with _ | ⟨kv, rest⟩
  · simp [dirLookup] at hlook
  · rw [show 160 + m.mallocStackNeed = 112 + (48 + m.mallocStackNeed) by omega]
    sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn m.Block rb0.x1 pathPtr pathLen dqDir (kv :: rest) = _)]
    sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
    have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
    have hcapPos : cap ≠ 0 := by simp at hchLe; omega
    simp only [hcapPos, ↓reduceIte]; sym_stack_alloc 112; let spFrame := rb0.sp - 112#64
    have hsp_al : spFrame.toNat % 16 = 0 := by
      dsimp +zetaDelta only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb0.sp.toNat; omega)]
      change (rb0.sp.toNat - 112) % 16 = 0; omega
    have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
    have hvec63 : ∀ bp, RustVecU8Own m.Block bp dqDir nameBytes ⊢ ⌜nameBytes.length < 2 ^ 63⌝ ∗ RustVecU8Own m.Block bp dqDir nameBytes := by
      intro bp; unfold RustVecU8Own; apply sepExists_elim; intro kc; apply sepExists_elim; intro kb; apply pure_sepConj_elim_left; intro h
      refine pure_sepConj_intro_left (by omega) ?_
      refine Entails.trans ?_ (sepExists_intro _ kc); refine Entails.trans ?_ (sepExists_intro _ kb)
      exact pure_sepConj_intro_left h Entails.rfl
    have hname63_ent : ∀ xs bp, dirLookup xs nameBytes = some valBytes →
        DirEntrySliceOwn m.Block bp dqDir xs ⊢ ⌜nameBytes.length < 2 ^ 63⌝ ∗ DirEntrySliceOwn m.Block bp dqDir xs := by
      intro xs; induction xs with
      | nil => intro _ h; simp [dirLookup] at h
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩; intro bp h
        rw [show dirLookup ((k, v) :: tl) nameBytes = if k = nameBytes then some v else dirLookup tl nameBytes from rfl] at h
        rw [dirEntrySliceOwn_cons]; by_cases hk : k = nameBytes
        · subst k; sep_rw [hvec63 bp]; sep_perm
        · simp only [hk, ↓reduceIte] at h; sep_rw [ih (bp + 48#64) h]; sep_perm
    sep_rw [hname63_ent (kv :: rest) bufPtr hlook]; sym_open_inv as ⟨hname63⟩; sym_steps to 0x50; rw [hx3]
    rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]; sym_bind_regs rbLoop
    refine reaches_bind_framed (by dsimp +zetaDelta only [spFrame]; sep_frame; exact Entails.rfl)
      (get_scan_hit hpl hcode hmc_ctx hext spFrame physAvail slotsAvail (48 + m.mallocStackNeed) hsp_al (by omega)
        dqDir dqName rb0 rb0.x0 rb0.x1 rb0.x2 nameBytes valBytes hname63 hnBnd hvMax hphys hslots kv rest bufPtr rbLoop hlook (by omega) h48ch
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by prove_get_cs⟩) ?_
    sym_open_inv as ⟨rbHit, outBuf, hspHit, hx19Hit, hx20Hit, hx21Hit, hcsHit, houtNe, houtBnd⟩
    have hrHit : rbHit = { rbHit with sp := rb0.sp - 112#64, x19 := rb0.x0, x20 := BitVec.ofNat 64 valBytes.length, x21 := outBuf } := by
      dsimp +zetaDelta only [spFrame] at hspHit; cases rbHit; subst hspHit hx19Hit hx20Hit hx21Hit; rfl
    have hsret_split : ptsToUninit rb0.x0 48 = (ptsToUninit rb0.x0 16 ∗ ptsToUninit (rb0.x0 + 16#64) 16 ∗ ptsToUninit (rb0.x0 + 32#64) 16) := by
      have h0 := ptsToUninit_add (addr := rb0.x0) (m := 16) (n := 32) (by decide); have h1 := ptsToUninit_add (addr := rb0.x0 + 16#64) (m := 16) (n := 16) (by decide)
      change ptsToUninit rb0.x0 48 = _; rw [show (48 : Nat) = 16 + 32 from rfl, h0, show rb0.x0 + BitVec.ofNat 64 16 = rb0.x0 + 16#64 from rfl, show (32 : Nat) = 16 + 16 from rfl, h1, show (rb0.x0 + 16#64) + BitVec.ofNat 64 16 = rb0.x0 + 32#64 by bv_omega]
    dsimp +zetaDelta only [spFrame]; rw [hrHit, hsret_split]; sym_steps to 0x130; sym_stack_free
    try rw [show 48 + m.mallocStackNeed + 112 = 160 + m.mallocStackNeed by omega]
    try rw [show 112 + (48 + m.mallocStackNeed) = 160 + m.mallocStackNeed by omega]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x0 resultOkNeg2Word (BitVec.ofNat 64 valBytes.length)).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 16#64) outBuf (BitVec.ofNat 64 valBytes.length)).symm]
    rw [show (rb0.x0 + 16#64) + 8#64 = rb0.x0 + 24#64 by bv_omega]
    refine reaches_mat_uninit (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
    sep_rw [pack_ok_vec_sret m.Block hsret48 hpad16 (Nat.le_refl _) (by omega) houtNe houtBnd]
    have hfold_dir : (ptsToU64 rb0.x1 dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x1 + 8#64) dqDir bufPtr ∗
        ptsToU64 (rb0.x1 + 16#64) dqDir (BitVec.ofNat 64 (kv :: rest).length) ∗ ptsToU64 (rb0.x1 + 24#64) dqDir pathPtr ∗
        ptsToU64 (rb0.x1 + 32#64) dqDir (BitVec.ofNat 64 pathLen) ∗ DirEntrySliceOwn m.Block bufPtr dqDir (kv :: rest) ∗
        (if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: rest).length)) (48 * (cap - (kv :: rest).length)) ∗ m.Block bufPtr (48 * cap) else emp)) ⊢
        DirOwn m.Block rb0.x1 pathPtr pathLen dqDir (kv :: rest) := by
      unfold DirOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ ?_; simp only [hcapPos, ↓reduceIte]; sep_cancel
    sep_rw [hfold_dir]; unpack_get_cs hcsHit; sym_ret

theorem dir_get_hit_ok (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    ∀ sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa, AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx (dirGetHitSpec m sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa) :=
  fun sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa => dir_get_hit_atom_ok sretPtr dirPtr pathPtr namePtr pathLen dqD dqN ch nm v pa sa hpl hctx hext
end
end LibsignalBinary.Proofs.Cli.StoresDir3
