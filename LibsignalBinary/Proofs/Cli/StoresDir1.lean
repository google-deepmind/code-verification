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
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# Shared `libsignal_cli::stores::Dir` & `RawVec::grow_one` Helpers (`Cli.StoresDir1`)

Shared `RustVecU8Own` slice-borrowing, `DirEntrySliceOwn` relocation/append, `CliStoresLoadedCtx`
`RawVec<(String, Vec<u8>)>::grow_one` contracts, and callee-saved / arithmetic helpers for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left emp_sepConj sepConj_assoc bupd_mono emp)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 finishGrowFreshSpec finishGrowFreshSpec_frameX16
  finishGrowFreshSpec_frameX30 finishGrowReallocSpec finishGrowReallocSpec_frameX16
  finishGrowReallocSpec_frameX30 finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliFinishGrowAtom growOneDirEntryAtom rawVecGrowOneCap
  rawVecGrowOneFreshSpec rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn CliStoresDropPlacement
  reaches_forget_vec_data)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresLoadedCtx)

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

@[local simp] theorem leBytes128_word128_pair (a b : BitVec 64) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  Carbon.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by simp)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  finishGrowFreshSpec_frameX16 finishGrowFreshSpec_frameX30 finishGrowReallocSpec_frameX16 finishGrowReallocSpec_frameX30
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30 rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30

/-! ## 1. Shared Pure, `RustVecU8Own` Slice-Peek, & `DirEntrySliceOwn` Helpers -/

theorem dropPl_of_stores {pl : LinkPlacement} (hpl : CliStoresPlacement pl) :
    CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }

theorem dirUpsert_eq_append_of_lookup_none (changed : List (List (BitVec 8) × List (BitVec 8)))
    (name val : List (BitVec 8)) (hnone : dirLookup changed name = none) :
    dirUpsert changed name val = changed ++ [(name, val)] := by
  induction changed with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; dsimp only [dirLookup] at hnone
    by_cases hk : k = name <;> simp_all [dirUpsert]

theorem dirUpsert_length_of_lookup_some (changed : List (List (BitVec 8) × List (BitVec 8)))
    {name oldVal : List (BitVec 8)} (val : List (BitVec 8)) (hsome : dirLookup changed name = some oldVal) :
    (dirUpsert changed name val).length = changed.length := by
  induction changed with
  | nil => simp [dirLookup] at hsome
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; dsimp only [dirLookup] at hsome
    by_cases hk : k = name
    · simp [dirUpsert, hk]
    · simp only [hk, ↓reduceIte] at hsome; simp [dirUpsert, hk, ih hsome]

@[expose] def VecU8Tail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp

theorem rustVecU8Own_open_slice (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗ VecU8Tail block cap bufPtr dq bs := by
  unfold RustVecU8Own VecU8Tail; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  apply pure_sepConj_elim_left; intro ⟨hhdr, hle, hc63, hne, hbnd⟩; refine pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbnd, by omega⟩ ?_
  by_cases hc : cap = 0
  · subst hc; have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  · by_cases hdq : dq = .full <;> simp only [hc, hdq, ↓reduceIte] <;> sep_cancel

theorem rustVecU8Own_close_slice (block : BitVec 64 → Nat → SepProp) {hdrPtr bufPtr : BitVec 64} {cap : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗ ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗ VecU8Tail block cap bufPtr dq bs) ⊢ RustVecU8Own block hdrPtr dq bs := by
  unfold RustVecU8Own VecU8Tail; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbnd⟩ ?_
  by_cases hc : cap = 0
  · subst hc; have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  · by_cases hdq : dq = .full <;> simp only [hc, hdq, ↓reduceIte] <;> sep_cancel

theorem reaches_forget_vec_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P R : SepProp} {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcap_ne : cap ≠ 0) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ VecU8Tail block cap bufPtr .full bs) ∗ R) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc ((ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; unfold VecU8Tail; simp only [hcap_ne, ↓reduceIte]
  exact reaches_forget_vec_data (R := block bufPtr cap ∗ R) bufPtr cap bs hle hbnd (by sep_perm) (Reaches.mono_pre (by sep_perm) hk)

theorem ptsToUninit_48_split (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 8) := by
  have h0 : ptsToUninit p 48 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24) := ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)
  have h1 : ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) := ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)
  have h2 : ptsToUninit (p + 24#64) 24 = (ptsToUninit (p + 24#64) 16 ∗ ptsToUninit ((p + 24#64) + 16#64) 8) :=
    ptsToUninit_add (addr := p + 24#64) (m := 16) (n := 8) (by decide)
  rw [h0, h1, h2, show (p + 24#64) + 16#64 = p + 40#64 by bv_omega]; simp only [sepConj_assoc]

theorem fold_dirOwn_nonempty (block : BitVec 64 → Nat → SepProp)
    {dirPtr pathPtr bufPtr : BitVec 64} {pathLen cap : Nat} {changed : List (List (BitVec 8) × List (BitVec 8))}
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hle : changed.length ≤ cap) (hc63 : cap < 2 ^ 63) (h48c63 : 48 * cap < 2 ^ 63)
    (hcNe0 : cap ≠ 0) (hbNe0 : bufPtr ≠ 0#64) (hbAl8 : bufPtr.toNat % 8 = 0) (hbBnd : bufPtr.toNat + 48 * cap ≤ 2 ^ 64) :
    (ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
      ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
      ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗ DirEntrySliceOwn block bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗ block bufPtr (48 * cap)) ⊢
      DirOwn block dirPtr pathPtr pathLen .full changed := by
  unfold DirOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hdir40, hle, hc63, h48c63, hbNe0, hbAl8, hbBnd⟩ ?_; simp only [hcNe0, ↓reduceIte]; sep_cancel

theorem dirEntrySliceOwn_cons (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac)
    (k v : List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) :
    DirEntrySliceOwn block p dq ((k, v) :: rest) =
      (RustVecU8Own block p dq k ∗ RustVecU8Own block (p + 24#64) dq v ∗ DirEntrySliceOwn block (p + 48#64) dq rest) := rfl

theorem dirEntrySliceOwn_append (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (dq : Dfrac)
    (xs ys : List (List (BitVec 8) × List (BitVec 8))) (hbnd : 48 * xs.length < 2 ^ 64) :
    (DirEntrySliceOwn block basePtr dq xs ∗ DirEntrySliceOwn block (basePtr + BitVec.ofNat 64 (48 * xs.length)) dq ys) =
      DirEntrySliceOwn block basePtr dq (xs ++ ys) := by
  induction xs generalizing basePtr with
  | nil => simp only [DirEntrySliceOwn, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append, emp_sepConj]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; simp only [List.length_cons] at hbnd ⊢; have hrest_bnd : 48 * rest.length < 2 ^ 64 := by omega
    have haddr : basePtr + BitVec.ofNat 64 (48 * (rest.length + 1)) = (basePtr + 48#64) + BitVec.ofNat 64 (48 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      change 48 * (rest.length + 1) % 2 ^ 64 = (48 + 48 * rest.length % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt hrest_bnd, Nat.mod_eq_of_lt hbnd, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [DirEntrySliceOwn, List.cons_append, haddr, ← ih (basePtr + 48#64) hrest_bnd, sepConj_assoc]

structure DirEntryHdr where
  kCap : Nat
  kBuf : BitVec 64
  kLen : Nat
  vCap : Nat
  vBuf : BitVec 64
  vLen : Nat

@[expose] def oneEntryHdrBytes (h : DirEntryHdr) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 h.kCap) ++ leBytes64 h.kBuf ++ leBytes64 (BitVec.ofNat 64 h.kLen) ++
  leBytes64 (BitVec.ofNat 64 h.vCap) ++ leBytes64 h.vBuf ++ leBytes64 (BitVec.ofNat 64 h.vLen)

theorem oneEntryHdrBytes_len (h : DirEntryHdr) : (oneEntryHdrBytes h).length = 48 := by simp [oneEntryHdrBytes]

@[expose] def dirEntryHdrBytes : List DirEntryHdr → List (BitVec 8)
  | [] => []
  | h :: hs => oneEntryHdrBytes h ++ dirEntryHdrBytes hs

theorem dirEntryHdrBytes_len (hs : List DirEntryHdr) : (dirEntryHdrBytes hs).length = 48 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h rest ih => simp [dirEntryHdrBytes, oneEntryHdrBytes_len, ih]; omega

@[expose] def VecHeapBufOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap

@[expose] def DirEntryBufsOwn (block : BitVec 64 → Nat → SepProp) : List DirEntryHdr → List (List (BitVec 8) × List (BitVec 8)) → SepProp
  | [], [] => emp
  | h :: hs, (k, v) :: rest => ⌜h.kLen = k.length ∧ h.vLen = v.length⌝ ∗ VecHeapBufOwn block h.kCap h.kBuf k ∗ VecHeapBufOwn block h.vCap h.vBuf v ∗ DirEntryBufsOwn block hs rest
  | _, _ => ⌜False⌝

private theorem vecHdr24_ptsTo_eq (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) = ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
  rw [← sepConj_assoc, ptsToU64_pair_eq p w0 w1, List.append_assoc]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
  rw [show (leBytes64 w0 ++ leBytes64 w1).length = 16 by simp] at happ; exact happ.symm

private theorem entryHdr48_ptsTo_eq (p : BitVec 64) (h : DirEntryHdr) :
    (ptsToU64 p .full (BitVec.ofNat 64 h.kCap) ∗ ptsToU64 (p + 8#64) .full h.kBuf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 h.kLen) ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 h.vCap) ∗
      ptsToU64 (p + 32#64) .full h.vBuf ∗ ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 h.vLen)) = ptsTo p .full (oneEntryHdrBytes h) := by
  have hk := vecHdr24_ptsTo_eq p (BitVec.ofNat 64 h.kCap) h.kBuf (BitVec.ofNat 64 h.kLen)
  have hv := vecHdr24_ptsTo_eq (p + 24#64) (BitVec.ofNat 64 h.vCap) h.vBuf (BitVec.ofNat 64 h.vLen)
  rw [show (p + 24#64) + 8#64 = p + 32#64 by bv_omega, show (p + 24#64) + 16#64 = p + 40#64 by bv_omega] at hv
  have hassoc : (ptsToU64 p .full (BitVec.ofNat 64 h.kCap) ∗ ptsToU64 (p + 8#64) .full h.kBuf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 h.kLen) ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 h.vCap) ∗
      ptsToU64 (p + 32#64) .full h.vBuf ∗ ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 h.vLen)) =
    ((ptsToU64 p .full (BitVec.ofNat 64 h.kCap) ∗ ptsToU64 (p + 8#64) .full h.kBuf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 h.kLen)) ∗
     (ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 h.vCap) ∗ ptsToU64 (p + 32#64) .full h.vBuf ∗ ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 h.vLen))) := by simp only [sepConj_assoc]
  rw [hassoc, hk, hv]
  have happ := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 h.kCap) ++ leBytes64 h.kBuf ++ leBytes64 (BitVec.ofNat 64 h.kLen))
    (bs2 := leBytes64 (BitVec.ofNat 64 h.vCap) ++ leBytes64 h.vBuf ++ leBytes64 (BitVec.ofNat 64 h.vLen)) (by simp)
  rw [show (leBytes64 (BitVec.ofNat 64 h.kCap) ++ leBytes64 h.kBuf ++ leBytes64 (BitVec.ofNat 64 h.kLen)).length = 24 by simp] at happ
  unfold oneEntryHdrBytes; simp only [List.append_assoc] at happ ⊢; exact happ.symm

private theorem rustVecU8Own_to_bufOwn (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢ ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
      ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ VecHeapBufOwn block cap buf bs := by
  unfold RustVecU8Own VecHeapBufOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro buf
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, hne, hbnd⟩
  have h1 : (if cap = 0 then emp else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ⊢
      (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        if cap = 0 then emp else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) :=
    pure_sepConj_intro_left ⟨hle, hc63, hne, hbnd⟩ Entails.rfl
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] at h1 ⊢ <;> (sep_rw [h1]; sep_cancel)

private theorem rustVecU8Own_of_bufOwn (block : BitVec 64 → Nat → SepProp)
    {p buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ VecHeapBufOwn block cap buf bs) ⊢ RustVecU8Own block p .full bs := by
  unfold RustVecU8Own VecHeapBufOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  refine Entails.trans (Q := ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    if cap = 0 then emp else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) (by sep_perm) ?_
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hne, hbnd⟩; refine pure_sepConj_intro_left ⟨hp, hle, hc63, hne, hbnd⟩ ?_
  by_cases hc : cap = 0 <;> simp only [hc, ↓reduceIte] <;> sep_cancel

theorem next_entry_bnd {ptr : BitVec 64} {n : Nat} (hbnd : ptr.toNat + 48 * (n + 1) ≤ 2 ^ 64) : (ptr + 48#64).toNat + 48 * n ≤ 2 ^ 64 := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (ptr + 48#64).isLt
  · rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

theorem dirEntrySliceOwn_to_hdrs (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (changed : List (List (BitVec 8) × List (BitVec 8))) (hbnd : ptr.toNat + 48 * changed.length ≤ 2 ^ 64) :
    DirEntrySliceOwn block ptr .full changed ⊢
      ∃ₛ hs : List DirEntryHdr, ⌜hs.length = changed.length⌝ ∗ ptsTo ptr .full (dirEntryHdrBytes hs) ∗ DirEntryBufsOwn block hs changed := by
  induction changed generalizing ptr with
  | nil =>
    dsimp only [DirEntrySliceOwn]; refine Entails.trans ?_ (sepExists_intro _ [])
    simp only [dirEntryHdrBytes, DirEntryBufsOwn, List.length_nil, ptsTo_nil]; exact pure_sepConj_intro_left trivial (by sep_cancel)
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; simp only [List.length_cons] at hbnd; rw [dirEntrySliceOwn_cons]
    sep_rw [rustVecU8Own_to_bufOwn block ptr k]; sep_rw [rustVecU8Own_to_bufOwn block (ptr + 24#64) v]
    sep_rw [ih (ptr + 48#64) (next_entry_bnd hbnd)]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro kCap; apply sepExists_elim; intro kBuf
    apply sepExists_elim; intro vCap; apply sepExists_elim; intro vBuf; apply sepExists_elim; intro hs
    let h0 : DirEntryHdr := ⟨kCap, kBuf, k.length, vCap, vBuf, v.length⟩
    refine Entails.trans ?_ (sepExists_intro _ (h0 :: hs))
    rw [show (ptr + 24#64) + 8#64 = ptr + 32#64 by bv_omega, show (ptr + 24#64) + 16#64 = ptr + 40#64 by bv_omega]
    refine Entails.trans (Q := ⌜hs.length = rest.length⌝ ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 h0.kCap) ∗ ptsToU64 (ptr + 8#64) .full h0.kBuf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 h0.kLen) ∗ ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 h0.vCap) ∗
        ptsToU64 (ptr + 32#64) .full h0.vBuf ∗ ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 h0.vLen)) ∗
      ptsTo (ptr + 48#64) .full (dirEntryHdrBytes hs) ∗ VecHeapBufOwn block h0.kCap h0.kBuf k ∗
      VecHeapBufOwn block h0.vCap h0.vBuf v ∗ DirEntryBufsOwn block hs rest) (by dsimp only [h0]; sep_perm) ?_
    apply pure_sepConj_elim_left; intro hlen; rw [entryHdr48_ptsTo_eq ptr h0]
    have happ := ptsTo_append (addr := ptr) (dq := .full) (bs1 := oneEntryHdrBytes h0) (bs2 := dirEntryHdrBytes hs)
      (by rw [oneEntryHdrBytes_len, dirEntryHdrBytes_len, hlen]; omega)
    rw [oneEntryHdrBytes_len] at happ; dsimp only [dirEntryHdrBytes, DirEntryBufsOwn, List.length_cons]
    rw [← sepConj_assoc, ← happ]; refine pure_sepConj_intro_left (by omega) ?_
    exact Entails.trans (pure_sepConj_intro_left (⟨rfl, rfl⟩ : h0.kLen = k.length ∧ h0.vLen = v.length) Entails.rfl) (by sep_perm)

theorem dirEntrySliceOwn_of_hdrs (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (hs : List DirEntryHdr) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (hlen : hs.length = changed.length) (hbnd : ptr.toNat + 48 * changed.length ≤ 2 ^ 64) :
    (ptsTo ptr .full (dirEntryHdrBytes hs) ∗ DirEntryBufsOwn block hs changed) ⊢ DirEntrySliceOwn block ptr .full changed := by
  induction changed generalizing ptr hs with
  | nil =>
    cases hs with
    | nil => simp only [DirEntrySliceOwn, dirEntryHdrBytes, DirEntryBufsOwn, ptsTo_nil, emp_sepConj]; exact Entails.rfl
    | cons _ _ => simp at hlen
  | cons kv rest ih =>
    cases hs with
    | nil => simp at hlen
    | cons h0 hsRest =>
      rcases kv with ⟨k, v⟩; simp only [List.length_cons] at hlen hbnd; have hlen' : hsRest.length = rest.length := by omega
      have hp24_v : (ptr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [dirEntryHdrBytes, DirEntryBufsOwn]; rw [dirEntrySliceOwn_cons]
      have happ := ptsTo_append (addr := ptr) (dq := .full) (bs1 := oneEntryHdrBytes h0) (bs2 := dirEntryHdrBytes hsRest)
        (by rw [oneEntryHdrBytes_len, dirEntryHdrBytes_len, hlen']; omega)
      rw [oneEntryHdrBytes_len] at happ; rw [happ, ← entryHdr48_ptsTo_eq ptr h0]
      refine Entails.trans (Q := ⌜h0.kLen = k.length ∧ h0.vLen = v.length⌝ ∗
        (ptsToU64 ptr .full (BitVec.ofNat 64 h0.kCap) ∗ ptsToU64 (ptr + 8#64) .full h0.kBuf ∗
          ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 h0.kLen) ∗ VecHeapBufOwn block h0.kCap h0.kBuf k) ∗
        (ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 h0.vCap) ∗ ptsToU64 (ptr + 32#64) .full h0.vBuf ∗
          ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 h0.vLen) ∗ VecHeapBufOwn block h0.vCap h0.vBuf v) ∗
        (ptsTo (ptr + 48#64) .full (dirEntryHdrBytes hsRest) ∗ DirEntryBufsOwn block hsRest rest)) (by sep_perm) ?_
      apply pure_sepConj_elim_left; intro ⟨hkLen, hvLen⟩
      rw [hkLen, hvLen, show ptr + 32#64 = (ptr + 24#64) + 8#64 by bv_omega, show ptr + 40#64 = (ptr + 24#64) + 16#64 by bv_omega]
      sep_rw [rustVecU8Own_of_bufOwn block (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]
      sep_rw [rustVecU8Own_of_bufOwn block hp24_v]; sep_rw [ih (ptr + 48#64) hsRest hlen' (next_entry_bnd hbnd)]; sep_perm

/-! ## 2. `CliStoresLoadedCtx`-Scoped `RawVec<(String, Vec<u8>)>::grow_one` Contracts -/

private abbrev stdFinishGrowAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
private abbrev stdFgSym : String := "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"

private def twinPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id => if id == stdFinishGrowAtom.id then pl.atomAddr cliFinishGrowAtom.id else pl.atomAddr id
    symAddr := fun s => if s == stdFgSym then pl.atomAddr cliFinishGrowAtom.id else pl.symAddr s
    veneerAt := fun _ _ => none }

private theorem twinPl_addr_fg (pl : LinkPlacement) : (twinPl pl).atomAddr stdFinishGrowAtom.id = pl.atomAddr cliFinishGrowAtom.id := by
  unfold twinPl; dsimp only; rw [beq_self_eq_true]; rfl

private theorem twinPl_sym {s : String} (pl : LinkPlacement) (h : (s == stdFgSym) = false := by decide) :
    (twinPl pl).symAddr s = pl.symAddr s := by unfold twinPl; dsimp only; rw [h]; rfl

private def twinMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) : MallocngIface onExit (twinPl pl) :=
  { m with
    malloc_ok := by rw [twinPl_sym pl]; exact m.malloc_ok
    libc_malloc_impl_ok := by rw [twinPl_sym pl]; exact m.libc_malloc_impl_ok
    realloc_null_ok := by rw [twinPl_sym pl]; exact m.realloc_null_ok
    libc_realloc_null_ok := by rw [twinPl_sym pl]; exact m.libc_realloc_null_ok
    realloc_ok := by rw [twinPl_sym pl]; exact m.realloc_ok
    libc_realloc_ok := by rw [twinPl_sym pl]; exact m.libc_realloc_ok
    free_ok := by rw [twinPl_sym pl]; exact m.free_ok
    libc_free_ok := by rw [twinPl_sym pl]; exact m.libc_free_ok }

private def twinRelocOk (o1 o2 : Option RelocSite) : Bool :=
  match o1, o2 with
  | none, none => true
  | some r1, some r2 =>
    r1.kind == .call26 && r1.addend == 0 && r2.kind == .call26 && r2.addend == 0 &&
    (match r1.target, r2.target with | .sym s1 false, .sym s2 false => s1 == s2 && (s1 != stdFgSym) | _, _ => false)
  | _, _ => false

private def twinWordsOk (a1 a2 : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | 1, off => twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off) (Carbon.ObjLink.relocSiteAt a2.relocs off)
  | k + 2, off =>
    match Carbon.ObjLink.relaxableAdrpAddAt a1 off, Carbon.ObjLink.relaxableAdrpAddAt a2 off with
    | none, none =>
      match Carbon.ObjLink.relaxableGotPairAt a1 off, Carbon.ObjLink.relaxableGotPairAt a2 off with
      | none, none =>
        match Carbon.ObjLink.relaxableTlsIePairAt a1 off, Carbon.ObjLink.relaxableTlsIePairAt a2 off with
        | none, none => twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off) (Carbon.ObjLink.relocSiteAt a2.relocs off) && twinWordsOk a1 a2 (k + 1) (off + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural n => n

private theorem twinWord_realizes_eq {id1 : Carbon.ObjLink.AtomId} (id2 : Carbon.ObjLink.AtomId)
    {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {o1 o2 : Option RelocSite} (hven : pl.veneerAt id1 off = none) :
    twinRelocOk o1 o2 = true →
    (match o1 with | none => wElf == w0 | some r => Carbon.ObjLink.singleRelocRealizesWord id1 pl pc off w0 wElf r) =
    (match o2 with | none => wElf == w0 | some r => Carbon.ObjLink.singleRelocRealizesWord id2 (twinPl pl) pc off w0 wElf r) := by
  intro hok; cases o1 <;> cases o2 <;> simp only [twinRelocOk] at hok ⊢
  · contradiction
  · contradiction
  · rename_i r1 r2; simp only [Bool.and_eq_true, beq_iff_eq] at hok; rcases hok with ⟨⟨⟨⟨hk1, ha1⟩, hk2⟩, ha2⟩, htgt⟩
    unfold Carbon.ObjLink.singleRelocRealizesWord; rw [hk1, hk2, ha1, ha2, hven]; dsimp only [twinPl]
    rcases rt1 : r1.target with ⟨idA, offA⟩ | ⟨s1, w1⟩ <;>
      rcases rt2 : r2.target with ⟨idB, offB⟩ | ⟨s2, w2⟩ <;> rw [rt1, rt2] at htgt <;> try simp at htgt
    cases w1 <;> cases w2 <;> simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htgt <;> try contradiction
    rcases htgt with ⟨rfl, hne⟩
    simp [Carbon.ObjLink.LinkPlacement.isUndefWeakTarget, Carbon.ObjLink.LinkPlacement.resolveTarget,
      Carbon.ObjLink.LinkPlacement.targetBase, beq_eq_false_iff_ne.mpr hne]

private theorem twinWords_realizes_eq (a1 a2 : CodeAtom) (pl : LinkPlacement) (hno_ven : ∀ off, pl.veneerAt a1.id off = none) (base : BitVec 64) :
    ∀ (n off : Nat) (r1 r2 : List (BitVec 8)), twinWordsOk a1 a2 n off = true →
      Carbon.ObjLink.codeAtomRealizesWords a1 pl base n off r1 r2 = Carbon.ObjLink.codeAtomRealizesWords a2 (twinPl pl) base n off r1 r2
  | 0, _, _, _, _ => rfl
  | 1, off, _, _, hok => by simp only [twinWordsOk] at hok; exact twinWord_realizes_eq a2.id (hno_ven off) hok
  | k + 2, off, r1, r2, hok => by
    simp only [twinWordsOk] at hok; simp only [Carbon.ObjLink.codeAtomRealizesWords]
    cases had1 : Carbon.ObjLink.relaxableAdrpAddAt a1 off <;>
      cases had2 : Carbon.ObjLink.relaxableAdrpAddAt a2 off <;> simp only [had1, had2] at hok ⊢ <;> try contradiction
    cases hg1 : Carbon.ObjLink.relaxableGotPairAt a1 off <;>
      cases hg2 : Carbon.ObjLink.relaxableGotPairAt a2 off <;> simp only [hg1, hg2] at hok ⊢ <;> try contradiction
    cases ht1 : Carbon.ObjLink.relaxableTlsIePairAt a1 off <;>
      cases ht2 : Carbon.ObjLink.relaxableTlsIePairAt a2 off <;> simp only [ht1, ht2, Bool.and_eq_true] at hok ⊢ <;> try contradiction
    exact congr (congrArg (· && ·) (twinWord_realizes_eq a2.id (hno_ven off) hok.1))
      (twinWords_realizes_eq a1 a2 pl hno_ven base (k + 1) (off + 4) (List.drop 4 r1) (List.drop 4 r2) hok.2)

set_option maxRecDepth 4096 in
private theorem fg_twin_loaded {pl : LinkPlacement} (hpl : CliStoresPlacement pl) :
    CodeAtomLoaded cliFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) := by
  have haddr : pl.atomAddr cliFinishGrowAtom.id = (twinPl pl).atomAddr stdFinishGrowAtom.id := (twinPl_addr_fg pl).symm
  have hbytes : cliFinishGrowAtom.bytes = stdFinishGrowAtom.bytes := rfl
  have halign : cliFinishGrowAtom.align = stdFinishGrowAtom.align := rfl
  have hrel2 : stdFinishGrowAtom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ stdFinishGrowAtom.bytes.length)) = true := by decide
  have hwords : twinWordsOk cliFinishGrowAtom stdFinishGrowAtom (cliFinishGrowAtom.bytes.length / 4) 0 = true := by decide
  unfold CodeAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal1
  have hreal2 : Carbon.ObjLink.codeAtomRealizesSlice stdFinishGrowAtom (twinPl pl) slice = true := by
    unfold Carbon.ObjLink.codeAtomRealizesSlice at hreal1 ⊢; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal1 ⊢
    rcases hreal1 with ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, _⟩, hw1⟩; have hw2 := hw1
    rw [twinWords_realizes_eq cliFinishGrowAtom stdFinishGrowAtom pl (hpl.no_veneers cliFinishGrowAtom.id)
        (pl.atomAddr cliFinishGrowAtom.id) (cliFinishGrowAtom.bytes.length / 4) 0 cliFinishGrowAtom.bytes slice hwords, haddr, hbytes] at hw2
    rw [hbytes] at hm4 hsl; rw [haddr, halign] at hal; rw [haddr, hbytes] at hbnd; exact ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, hrel2⟩, hw2⟩
  rw [haddr]; exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜Carbon.ObjLink.codeAtomRealizesSlice stdFinishGrowAtom (twinPl pl) s = true⌝ ∗
      Carbon.codeAt ((twinPl pl).atomAddr stdFinishGrowAtom.id) s) slice)

private theorem stores_finish_grow_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) := by
  have hfg_code : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  rw [← twinPl_addr_fg pl]
  exact finish_grow_fresh_atom_ok (twinMallocng m) outPtr physAvail slotsAvail m.mallocStackNeed (Entails.trans hfg_code (fg_twin_loaded hpl)) rfl rfl
    (by rw [twinPl_sym pl]; exact rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (by rw [twinPl_sym pl]; exact rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)

private theorem stores_finish_grow_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  have hfg_code : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  rw [← twinPl_addr_fg pl]
  exact finish_grow_realloc_atom_ok (twinMallocng m) outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
    (Entails.trans hfg_code (fg_twin_loaded hpl)) rfl
    (fun oldReq => by rw [twinPl_sym pl]; exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl.runtime hrt hm)

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) : ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h), Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private theorem grow_one_cap_reg {oldCap : Nat} (hmax : 48 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have := max_malloc_req_lt_pow63; have h2le : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  dsimp only; simp only [decide_eq_true_eq, hdbl_eq]; exact bv_max_if (by omega) (by decide)

private theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
private theorem movw_48 : BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 48#64 := rfl
private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
        else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64 else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl

theorem stores_grow_one_dir_entry_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_dir_entry]
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_fg := hpl.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowOneFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hreqMax, hphys, hslots⟩ => ?_
  subst hx0; sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]; sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have h1_fg : 1 ≤ (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat := by decide
  have hmax_fg : (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := hreqMax
  have h8_fg : (8#64 : BitVec 64).toNat ≤ 16 := by decide
  have h8_le : (8#64 : BitVec 64).toNat ≤ (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat := by decide
  have hp_fg : mallocPhysCost ((48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat) ≤ physAvail := hphys
  have hs_fg : mallocSlotsCost ((48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat) ≤ slotsAvail := hslots
  sym_call (stores_finish_grow_fresh_ok m ((rb.sp - 64#64) + 8#64) physAvail slotsAvail hpl hctx hrt hm)
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

theorem stores_grow_one_dir_entry_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_dir_entry]
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_fg := hpl.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowOneGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hold1, holdNe, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0; have := max_malloc_req_lt_pow63
  have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by intro hz; have ht := congrArg BitVec.toNat hz; rw [ho] at ht; change oldCap = 0 at ht; omega
  have hmo : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = 48 * oldCap := by change 48 * _ = _; rw [ho]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]; sym_stack_alloc 64; sym_steps; rw [grow_one_cap_reg hreqMax, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hbs_fg : bs.length ≤ 48 * (BitVec.ofNat 64 oldCap).toNat := by rwa [ho]
  have hle_fg : 48 * (BitVec.ofNat 64 oldCap).toNat ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [ho, hc]; exact Nat.mul_le_mul_left 48 (by omega)
  have h1_fg : 1 ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hmax_fg : 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat ≤ MAX_MALLOC_REQ := by rwa [hc]
  have h8_fg : 8 ≤ 48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat := by rw [hc]; omega
  have hp_fg : reallocPhysCost (48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ physAvail := by rwa [hc]
  have hs_fg : reallocSlotsCost (48 * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat) ≤ slotsAvail := by rwa [hc]
  sep_rw [Entails.of_eq (show m.Block oldPtr (48 * oldCap) = m.Block oldPtr ((48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat) by rw [hmo])]
  sep_rw [Entails.of_eq (show ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (48 * oldCap - bs.length) =
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) ((48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) by rw [hmo])]
  sym_call (stores_finish_grow_realloc_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs physAvail slotsAvail hpl hctx hrt hm)
  rw [ho, hc]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

/-! ## 3. Callee-Saved & Arithmetic Helpers for `Dir::put` -/

@[expose] def CsAboveX27 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23,
      x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x29 := rb.x29, sp := rb.sp } rb

@[expose] def CsAboveX26 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23,
      x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x29 := rb.x29, sp := rb.sp } rb

macro "prove_dir_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX27, CsAboveX26] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_, x24_eq := ?_, x25_eq := ?_,
            x26_eq := ?_, x27_eq := ?_, x28_eq := ?_, x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_,
            d10_eq := ?_, d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first | rfl | assumption | exact Eq.trans ‹_› ‹_› | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
         | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)) | simp))

macro "unpack_dir_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX27, CsAboveX26] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = true ↔ a = b := by
  simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h => h ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht

theorem mul48_shift_eq {n : Nat} (_hbnd : 48 * n < 2 ^ 64) :
    (let x8 := BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)
     if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then x8 <<< 4
     else (x8 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) <<< 4) = BitVec.ofNat 64 (48 * n) := by
  change ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4) = BitVec.ofNat 64 (48 * n)
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem sub48_ofNat64 {n : Nat} (h1 : 1 ≤ n) (hbnd : 48 * n < 2 ^ 64) :
    BitVec.ofNat 64 (48 * n) - 48#64 = BitVec.ofNat 64 (48 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have htn : (BitVec.ofNat 64 (48 * n)).toNat = 48 * n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbnd]
  have hle : 48#64 ≤ BitVec.ofNat 64 (48 * n) := by rw [BitVec.le_def, htn]; change 48 ≤ 48 * n; omega
  rw [BitVec.toNat_sub_of_le hle, htn, show (48#64 : BitVec 64).toNat = 48 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem madd48_eq (bufPtr : BitVec 64) {len : Nat} (hbnd : 48 * len < 2 ^ 64) :
    bufPtr + BitVec.ofNat 64 len * BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = bufPtr + BitVec.ofNat 64 (48 * len) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 len * 48#64).toNat = (BitVec.ofNat 64 (48 * len)).toNat; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change ((len % 2 ^ 64) * 48) % 2 ^ 64 = (48 * len) % 2 ^ 64; rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.mul_comm]

theorem add1_ofNat64 {n : Nat} (hbnd : n + 1 < 2 ^ 64) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (n % 2 ^ 64 + 1) % 2 ^ 64 = (n + 1) % 2 ^ 64; rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

end LibsignalBinary.Proofs.Cli.StoresDir1
