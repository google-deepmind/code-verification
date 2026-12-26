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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Spqr.KdfConcat

/-!
# `libsignal_cli` 2-Slice `<[&[u8]] as Concat<u8>>::concat` Contract (`Cli.ParseConcat2`)

Proves `0-sorry` 2-slice (`cli_slice_concat2_atom_ok`) `AbiCallOk` contract and shared framing
helpers for `cliSliceConcatAtom` (`124i`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseConcat2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_zero ptsToUninit_add
  bupd_intro sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Generated.Cli (
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (sliceConcatAtom slice_concat2_exact_atom_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev cliSliceConcatAtom :=
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. Allocation Cost Helpers & Exact-Capacity `Vec<u8>` Predicate -/

/-- Physical heap cost of allocating `req` bytes only when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

/-- Slot heap cost of allocating `req` bytes only when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

/-- Exact-capacity Rust `Vec<u8>` (`cap = bs.length` at `+0x00`, `bufPtr` at `+0x08`,
`bs.length` at `+0x10`). Entails `RustVecU8Own` via `cliExactByteVecOwn_to_vec`. -/
@[expose] def CliExactByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if bs.length = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then block bufPtr bs.length else emp))

theorem cliExactByteVecOwn_to_vec {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    CliExactByteVecOwn block hdrPtr dq bs ⊢ RustVecU8Own block hdrPtr dq bs := by
  unfold CliExactByteVecOwn RustVecU8Own
  apply sepExists_elim; intro bufPtr
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hz : bs.length = 0
  · simp only [hz, ↓reduceIte]
    apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
    exact pure_sepConj_intro_left ⟨h1, Nat.le_refl _, h2, h3, h4⟩ (by sep_cancel)
  · by_cases hdq : dq = .full
    · simp only [hz, hdq, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
      exact pure_sepConj_intro_left ⟨h1, Nat.le_refl _, h2, h3, h4⟩ (by sep_cancel)
    · simp only [hz, hdq, ↓reduceIte]
      apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4⟩
      exact pure_sepConj_intro_left ⟨h1, Nat.le_refl _, h2, h3, h4⟩ (by sep_cancel)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

theorem bit63_false_of_lt_pow63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  have h64 : n < 2 ^ 64 := by omega
  rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  exact Nat.testBit_lt_two_pow h

theorem ofNat64_ne_zero {n : Nat} (hpos : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact hpos ht

theorem ofNat64_add {a b : Nat} (_h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ofNat64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact hle

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl

theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp

theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem name_alloc_ptr {p : BitVec 64} (_ : p ≠ 0#64) : ∃ buf : BitVec 64, p = buf :=
  ⟨p, rfl⟩

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := by simp [leBytes64]
  have h1 : (leBytes64 v1).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide)
  rw [h0] at happ; exact happ.symm

theorem pack_exact_sret {block : BitVec 64 → Nat → SepProp}
    {sret bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsret24 : sret.toNat + 24 ≤ 2 ^ 64) (hlt63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo sret .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 bs.length)) ∗
      ptsTo (sret + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)) ⊢
    CliExactByteVecOwn block sret .full bs := by
  unfold CliExactByteVecOwn
  rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq, sepConj_assoc]
  change (ptsToU64 sret .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sret + 8#64) .full bufPtr ∗
      ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ _) ⊢ _
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hsret24, hlt63, hne, hbnd⟩ ?_
  by_cases hz : bs.length = 0 <;> simp only [hz, ↓reduceIte] <;> sep_cancel

theorem ptsTo_opt_merge {buf : BitVec 64} {a b : List (BitVec 8)}
    (hbnd : buf.toNat + (a.length + b.length) ≤ 2 ^ 64) :
    (ptsTo buf .full a ∗ ptsTo (buf + BitVec.ofNat 64 a.length) .full b) ⊢
      ptsTo buf .full (a ++ b) := by
  rw [(ptsTo_append (by omega)).symm]; exact Entails.rfl

theorem optCost_eq {n a b c : Nat} (hn : n = a + b + c) (hne : a + b + c ≠ 0) :
    optAllocPhysCost n = mallocPhysCost (a + b + c) ∧
      optAllocSlotsCost n = mallocSlotsCost (a + b + c) := by
  subst hn; unfold optAllocPhysCost optAllocSlotsCost; split_ifs with h
  · exact absurd h hne
  · exact ⟨rfl, rfl⟩

/-! ## 2. 2-Slice Concatenation (`cliSliceConcat2Spec`) -/

@[expose] def cliSliceConcat2ExactSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let tot := s0.length + s1.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      tot ≤ MAX_MALLOC_REQ ∧ optAllocPhysCost tot ≤ physAvail ∧ optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := s0.length + s1.length
    CliExactByteVecOwn block sret .full (s0 ++ s1) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

@[expose] def cliSliceConcat2Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := (cliSliceConcat2ExactSpec heap block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
    physAvail slotsAvail allocStackNeed).pre
  post := fun _ _ =>
    let tot := s0.length + s1.length
    RustVecU8Own block sret .full (s0 ++ s1) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

#derive_abi_frames cliSliceConcat2Spec

private def cliConcatRemap : PlRemap where
  atoms := [
    (sliceConcatAtom.id, .atom cliSliceConcatAtom.id 0),
    ({ unit := "spqr", idx := 63 }, .atom { unit := "libsignal_cli", idx := 22 } 0),
    ({ unit := "spqr", idx := 380 }, .atom { unit := "libsignal_cli", idx := 91 } 0)
  ]

/-- Generic 2-slice `cliSliceConcatAtom` exact-capacity contract (twin-transferred from
`Spqr.KdfConcat.slice_concat2_exact_atom_ok`). -/
theorem cli_slice_concat2_exact_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
        physAvail slotsAvail allocStackNeed) :=
  abiCallOk_of_twin_entry (m := cliConcatRemap) (aSrc := cliSliceConcatAtom)
    (aDst := sliceConcatAtom) (by rfl_kernel)
    (slice_concat2_exact_atom_ok (pl := cliConcatRemap.apply pl) (cliConcatRemap.liftMallocng m)
      sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 physAvail slotsAvail allocStackNeed
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (cliConcatRemap.apply_no_veneers hno_ven _ _)
      (cliConcatRemap.apply_no_veneers hno_ven _ _)
      (cliConcatRemap.apply_no_veneers hno_ven _ _)
      (cliConcatRemap.apply_no_veneers hno_ven _ _)
      hshim halloc hmemcpy)

theorem cli_slice_concat2_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 : BitVec 64) (dqArr dq0 dq1 : Dfrac)
    (s0 s1 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat2Spec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hexact := cli_slice_concat2_exact_raw_ok m sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
    physAvail slotsAvail m.mallocStackNeed hcode hpl.no_veneers
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
    (fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy))
  refine AbiCallOk.conseq
    (spec := cliSliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1
      physAvail slotsAvail m.mallocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hexact
  dsimp only [cliSliceConcat2ExactSpec, cliSliceConcat2Spec]
  sep_rw [cliExactByteVecOwn_to_vec]; exact Entails.rfl

end LibsignalBinary.Proofs.Cli.ParseConcat2
