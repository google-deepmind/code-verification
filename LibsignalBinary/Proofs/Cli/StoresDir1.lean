/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParseAlloc2Decomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.AutoCliEngine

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
open AtomSep (AbiCallOk AbiSpec Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left emp_sepConj sepConj_assoc emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg midAllocaRes midAllocaRes_singleton)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals fnSpecAt_of_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0)
open GeneratedLean.VDec.CliV5ParseAlloc2Decomp (cliParseAlloc2_ccTable cliParseAlloc2_hints
  cliParseAlloc2_l2 cliParseAlloc2_lowerSoundWith)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (finishGrowFreshSpec finishGrowReallocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliFinishGrowAtom growOneDirEntryAtom rawVecGrowOneCap
  rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  cli_finish_grow_fresh_code_gen_ok cli_finish_grow_realloc_code_gen_ok
  ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn CliStoresDropPlacement
  reaches_forget_vec_data)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresLoadedCtx)

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl

@[local simp] theorem leBytes128_word128_pair (a b : BitVec 64) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by simp)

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

private def mkStoresDirAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : CliStoresPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl.runtime hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

private theorem stores_finish_grow_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  cli_finish_grow_fresh_code_gen_ok (mkStoresDirAlloc m hpl hrt hm) outPtr physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)) hrt

private theorem stores_finish_grow_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  cli_finish_grow_realloc_code_gen_ok (mkStoresDirAlloc m hpl hrt hm) outPtr oldPtr bs physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

private def regsOfGpr6 : List (BitVec 64) → MachineRegs
  | [x0, x1, x2, x3, x4, x5] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
  | _ => default

private theorem regsOfGpr6_aapcs6 (rb : MachineRegs) :
    regsOfGpr6 (aapcs64GprVals 6 rb) =
      { (default : MachineRegs) with x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } := rfl

private abbrev fgGprSpec (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec 1 6 0 (fun xs => abi.pre (regsOfGpr6 xs))
    (fun xs _ => ∃ₛ newPtr : BitVec 64, abi.post (regsOfGpr6 xs) { (default : MachineRegs) with x0 := newPtr })

private def growOneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cliFinishGrowAtom.id
  | _ => pl.atomAddr growOneDirEntryAtom.id

private def growOneProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := cliParseAlloc2_l2, cc := 0 }

private def fgParamExt (pl : LinkPlacement) (fgAbi : BitVec 64 → AbiSpec) : Arm64EnvCtx :=
  { symAddr := growOneSymAddr pl, callConvs := cliParseAlloc2_ccTable
    calls := fun s c sp => s = 0 ∧ c = 1 ∧ ∃ outPtr, sp = fgGprSpec (fgAbi outPtr)
    callsInd := fun _ _ _ => False }

private theorem growOne_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fgAbi : BitVec 64 → AbiSpec) (fgStack : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none) (hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl)
    (hStack : ∀ outPtr, (fgAbi outPtr).stackNeed ≤ fgStack)
    (hPre : ∀ outPtr rb, (fgAbi outPtr).pre (regsOfGpr6 (aapcs64GprVals 6 rb)) ⊢ (fgAbi outPtr).pre rb)
    (hPost : ∀ outPtr rb rb', (fgAbi outPtr).post rb rb' ⊢
      ∃ₛ newPtr : BitVec 64, (fgAbi outPtr).post (regsOfGpr6 (aapcs64GprVals 6 rb)) { (default : MachineRegs) with x0 := newPtr })
    (hOk : ∀ outPtr, AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx (fgAbi outPtr)) :
    Arm64ProgLinked onExit ctx growOneProg (fgParamExt pl fgAbi) (fun s => if s = 0 then fgStack else 64 + fgStack) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (fgParamExt pl fgAbi) (fun s => if s = 0 then fgStack else 64 + fgStack) .sysv := by
    intro s cId c sig sp ⟨hs, hc, outPtr, hsp⟩ hCc hSig
    subst hs; subst hc; subst hsp; dsimp only [fgParamExt, cliParseAlloc2_ccTable] at hCc hSig ⊢
    have hcEq : c = ProofLib.Arm64.V4.aapcs64CallConv 6 0 0 0 false := by injection hCc with h; exact h.symm
    subst hcEq
    have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 6 0 fgStack .sysv := by
      simp only [ProofLib.Arm64.V4.callConvToCallSig?, ProofLib.Arm64.V4.aapcs64CallConv] at hSig; injection hSig with h; exact h.symm
    subst hsigEq; exact fnSpecAt_of_abiCallOk_gpr (hStack outPtr) (hPre outPtr) (hPost outPtr) (hOk outPtr)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _hSym _hInd _hConvs hCalls => ?_
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded growOneDirEntryAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  have hLower := cliParseAlloc2_lowerSoundWith onExit pl ctx envCtx fgStack (fun _ => fgStack)
    hcode hven (by intro _ _; exact Nat.le_refl _) fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [cliParseAlloc2_hints, List.mem_singleton] at hMem; subst hMem; refine ⟨rfl, ?_⟩
      have hRes : pl.resolveTarget (.atom cliFinishGrowAtom.id 0) 0 = (fgParamExt pl fgAbi).symAddr 0 := by
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, fgParamExt, growOneSymAddr]
      change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.atom cliFinishGrowAtom.id 0) 0) _
      rw [hRes]; exact hCalls 0 1 calleeCc sig spec hCc hSig hCall
  exact arm64NoTpidr_to_with hLower.forget

private theorem bv_ult_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = true then BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : ((BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = true) ↔ y < x := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ ((BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = true) from fun h => hlt (hlt_iff.mp h), Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private theorem growOne_dir_entry_v5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fgAbi : BitVec 64 → AbiSpec) (fgStack : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (preGuard : Prop) (preExtra : SepProp)
    (postGuard : BitVec 64 → Prop) (postExtra : BitVec 64 → SepProp)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hFgStack : ∀ outPtr, (fgAbi outPtr).stackNeed ≤ fgStack)
    (hFgPreAbi : ∀ outPtr rb, (fgAbi outPtr).pre (regsOfGpr6 (aapcs64GprVals 6 rb)) ⊢ (fgAbi outPtr).pre rb)
    (hFgPostAbi : ∀ outPtr rb rb', (fgAbi outPtr).post rb rb' ⊢
      ∃ₛ newPtr : BitVec 64, (fgAbi outPtr).post (regsOfGpr6 (aapcs64GprVals 6 rb)) { (default : MachineRegs) with x0 := newPtr })
    (hFgOk : ∀ outPtr, AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx (fgAbi outPtr))
    (hNewCap : preGuard → (if (4#64).ult ((BitVec.ofNat 64 oldCap) <<< 1) = true then (BitVec.ofNat 64 oldCap) <<< 1 else 4#64) = BitVec.ofNat 64 newCap)
    (hFgPre : ∀ a : BitVec 64, preGuard → (a + 8#64).toNat + 24 ≤ 2 ^ 64 →
      (preExtra ∗ ptsToUninit (a + 8#64) 24) ⊢
        (fgAbi (a + 8#64)).pre (regsOfGpr6 [a + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap, 8#64, 48#64]))
    (hFgPost : ∀ a newPtr : BitVec 64, preGuard →
      (fgAbi (a + 8#64)).post (regsOfGpr6 [a + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap, 8#64, 48#64])
        { (default : MachineRegs) with x0 := newPtr } ⊢
        ⌜postGuard newPtr⌝ ∗ ptsToU64 (a + 8#64) .full 0#64 ∗ ptsToU64 ((a + 8#64) + 8#64) .full newPtr ∗
          ptsToU64 ((a + 8#64) + 16#64) .full (BitVec.ofNat 64 (48 * newCap)) ∗ postExtra newPtr)
    {spec : AbiSpec} (hStack : 64 + fgStack ≤ spec.stackNeed)
    (hSpecPre : ∀ rb, spec.pre rb ⊢ ⌜rb.x0 = selfPtr ∧ preGuard⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ preExtra)
    (hSpecPost : ∀ rb rb', (∃ₛ newPtr : BitVec 64, ⌜postGuard newPtr⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ postExtra newPtr) ⊢ spec.post rb rb') :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx spec := by
  rw [hpl.sym_grow_one_dir_entry]
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl := Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hLinked := growOne_linked fgAbi fgStack hpl.no_veneers hcode hFgStack hFgPreAbi hFgPostAbi hFgOk
  refine abiCallOk_of_wpProgCall_gpr (P := growOneProg) (ext := fgParamExt pl fgAbi) (tp := 0#64) (sym := 1) (ccId := 0)
    (nArgs := 1) (nRets := 0) hLinked rfl (by change 64 + fgStack ≤ _; exact hStack)
    (fun xs => match xs with
      | [x0] => ⌜x0 = selfPtr ∧ preGuard⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ preExtra
      | _ => ⌜False⌝)
    (fun _ _ => ∃ₛ newPtr : BitVec 64, ⌜postGuard newPtr⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ postExtra newPtr)
    hSpecPre hSpecPost ?_
  intro xs hxs; rcases xs with _ | ⟨x0, _ | _⟩
  · simp at hxs
  · dsimp only
    let R := ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ preExtra
    refine Entails.trans (Q := ⌜x0 = selfPtr ∧ preGuard⌝ ∗ R) (by dsimp only [R]; sep_perm) (pure_sepConj_elim_left fun ⟨hx0, hguard⟩ => ?_)
    subst hx0; prog_inline; intro ab _; dsimp only [List.map]
    rw [show cliParseAlloc2_l2.allocas = [{ size := 32, align := 16 }] from rfl, midAllocaRes_singleton]
    change (R ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp)) ⊢ _
    refine Entails.trans (Q := ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ R ∗ ptsToUninit (ab 0) 32) (by sep_perm) (pure_sepConj_elim_left fun hab32 => ?_)
    have ha24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]; dsimp only [R]
    prog_enter; prog_steps_block; rw [hNewCap hguard]
    refine wpProgOps_call_ext_gpr0 (sym := 0) (cc := 1) (nArgs := 6)
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap, 8#64, 48#64])
      (preFn := fun xs => (fgAbi (ab 0 + 8#64)).pre (regsOfGpr6 xs))
      (postFn := fun xs _ => ∃ₛ newPtr : BitVec 64, (fgAbi (ab 0 + 8#64)).post (regsOfGpr6 xs) { (default : MachineRegs) with x0 := newPtr })
      (F := ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 8)
      rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩ rfl rfl ?_ ?_
    · refine Entails.trans (Q := (preExtra ∗ ptsToUninit (ab 0 + 8#64) 24) ∗
        (ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 8)) (by sep_perm) ?_
      sep_rw [hFgPre (ab 0) hguard ha24]; exact Entails.rfl
    · rw [sepExists_sepConj_left]; apply sepExists_elim; intro newPtr
      sep_rw [hFgPost (ab 0) newPtr hguard]
      rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
      prog_steps_block; prog_enter; prog_steps_block; prog_reclaim
      exact Entails.trans (by sep_perm) (sepExists_intro _ newPtr)
  · simp at hxs

theorem stores_grow_one_dir_entry_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  let fgAbi : BitVec 64 → AbiSpec := fun outPtr => finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed
  refine growOne_dir_entry_v5_ok fgAbi (48 + m.mallocStackNeed) selfPtr oldPtr 0 4
    (selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 48 * 4 ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (48 * 4) ≤ physAvail ∧ mallocSlotsCost (48 * 4) ≤ slotsAvail)
    (m.Heap physAvail slotsAvail)
    (fun newPtr => newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 48 * 4 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 48 * 4 ≤ 2 ^ 64)
    (fun newPtr => ptsToUninit newPtr (48 * 4) ∗ m.Block newPtr (48 * 4) ∗ m.Heap (physAvail - mallocPhysCost (48 * 4)) (slotsAvail - mallocSlotsCost (48 * 4)))
    hpl hctx (fun _ => Nat.le_refl _) (fun _ rb => by rw [regsOfGpr6_aapcs6]; exact Entails.rfl)
    (fun _ rb rb' => by rw [regsOfGpr6_aapcs6]; dsimp only [fgAbi, finishGrowFreshSpec]; refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.rfl)
    (fun outPtr => stores_finish_grow_fresh_ok m outPtr physAvail slotsAvail hpl hctx hrt hm)
    (fun _ => rfl) ?_ ?_ (by dsimp only [rawVecGrowOneFreshSpec]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  · intro a ⟨_, hreqMax, hphys, hslots⟩ ha
    dsimp only [fgAbi, finishGrowFreshSpec, regsOfGpr6]
    rw [show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl]
    exact pure_sepConj_intro_left ⟨rfl, ha, rfl, by decide, hreqMax, by decide, by decide, hphys, hslots⟩ (by sep_perm)
  · intro a newPtr _; dsimp only [fgAbi, finishGrowFreshSpec, regsOfGpr6]; exact Entails.rfl

theorem stores_grow_one_dir_entry_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  let fgAbi : BitVec 64 → AbiSpec := fun outPtr => finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
  let newCap := rawVecGrowOneCap oldCap
  refine growOne_dir_entry_v5_ok fgAbi (48 + Nat.max 64 m.reallocStackNeed) selfPtr oldPtr oldCap newCap
    (selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ 48 * oldCap ∧
      48 * newCap ≤ MAX_MALLOC_REQ ∧ reallocPhysCost (48 * newCap) ≤ physAvail ∧ reallocSlotsCost (48 * newCap) ≤ slotsAvail)
    (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (48 * oldCap - bs.length) ∗
      m.Block oldPtr (48 * oldCap) ∗ m.Heap physAvail slotsAvail)
    (fun newPtr => newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 48 * newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + 48 * newCap ≤ 2 ^ 64)
    (fun newPtr => ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (48 * newCap - bs.length) ∗
      m.Block newPtr (48 * newCap) ∗
      m.Heap (physAvail - reallocPhysCost (48 * newCap) + VerifiedLibraries.Mallocng.Pure.freePhysRefund (48 * oldCap))
        (slotsAvail - reallocSlotsCost (48 * newCap)))
    hpl hctx (fun _ => Nat.le_refl _) (fun _ rb => by rw [regsOfGpr6_aapcs6]; exact Entails.rfl)
    (fun _ rb rb' => by rw [regsOfGpr6_aapcs6]; dsimp only [fgAbi, finishGrowReallocSpec]; refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.rfl)
    (fun outPtr => stores_finish_grow_realloc_ok m outPtr oldPtr bs physAvail slotsAvail hpl hctx hrt hm)
    ?_ ?_ ?_ (by dsimp only [rawVecGrowOneGrowSpec]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  · intro ⟨_, _, _, _, hreqMax, _, _⟩
    have := max_malloc_req_lt_pow63; have hc_ge2 : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
    have hdbl : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    rw [hdbl]; exact bv_ult_max_if (by omega) (by decide)
  · intro a ⟨_, hold1, holdNe, hbsOld, hreqMax, hphys, hslots⟩ ha
    have := max_malloc_req_lt_pow63; have hc_ge4 : 4 ≤ newCap := Nat.le_max_right _ _; have hc_ge2 : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
    have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc : (BitVec.ofNat 64 newCap).toNat = newCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by intro hz; have ht := congrArg BitVec.toNat hz; rw [ho] at ht; change oldCap = 0 at ht; omega
    dsimp only [fgAbi, finishGrowReallocSpec, regsOfGpr6]
    rw [show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl, ho, hc]
    exact pure_sepConj_intro_left
      ⟨rfl, ha, holdBvNe, rfl, holdNe, hbsOld, Nat.mul_le_mul_left 48 (by omega), by omega, hreqMax, by decide, by omega, hphys, hslots⟩
      (by sep_perm)
  · intro a newPtr ⟨_, _, _, _, hreqMax, _, _⟩
    have := max_malloc_req_lt_pow63; have hc_ge2 : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
    have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc : (BitVec.ofNat 64 newCap).toNat = newCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [fgAbi, finishGrowReallocSpec, regsOfGpr6]
    rw [show (48#64 : BitVec 64).toNat = 48 from rfl, ho, hc]; exact Entails.rfl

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
