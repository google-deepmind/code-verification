/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthDefs
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash24CallDecomp
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash24CallBase
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash24CallInPlace
import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash24CallResize

/-!
# Verified `RawTableInner::reserve_rehash` (`elemSize = 24`, `ctrlAlign = 8`, direct `bl hash_one`)

Top-level ProofLib V5 (`MidProg`) dispatch, placement transport, and public `AbiCallOk` / V2
`FnSpecAt` / `SwissTableAt` exports for the 303-instruction canonical
`hashbrown::raw::RawTableInner::reserve_rehash` template with 24-byte entries and an out-of-line
`bl hash_one` callback.

Supports arbitrary `(K, V)` and arbitrary 24-byte `entryRep` carrying external heap ownership
(such as `String` or `Cow<str>`) via `SplitEntryRep24`.
-/

set_option autoImplicit false

open AsmCore.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI
open AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.SwissTable

namespace VerifiedLibraries.RustStd.Collections

/-! ## 1. Public Entry-Relocation, Hash-Callback, & Function Contracts -/

public section

/-- Relocation witness for a 24-byte table entry predicate `entryRep`:
    any `entryRep src k v` exposes 24 inline bytes at `src` that can be copied verbatim to any
    destination bucket address `dst` while preserving any external heap ownership (for example
    `String` or `Cow<str>` heap buffers, including existentially quantified heap pointers). -/
structure SplitEntryRep24 (K V : Type) (entryRep : BitVec 64 → K → V → SepProp) where
  move_bytes : ∀ (src : BitVec 64) (k : K) (v : V),
    entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
      ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
      (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v)

/-- Build `SplitEntryRep24` when `entryRep p k v = ptsTo p .full (inlineBytes k v) ∗ heapOwn k v`. -/
theorem SplitEntryRep24.ofInlineHeap {K V : Type} {entryRep : BitVec 64 → K → V → SepProp}
    (inlineBytes : K → V → List (BitVec 8)) (heapOwn : K → V → SepProp)
    (inline_len : ∀ k v, (inlineBytes k v).length = 24)
    (rep_eq : ∀ p k v, entryRep p k v = (ptsTo p .full (inlineBytes k v) ∗ heapOwn k v)) :
    SplitEntryRep24 K V entryRep where
  move_bytes := fun src k v => by
    rw [rep_eq src k v]
    refine Entails.trans ?_ (sepExists_intro _ (inlineBytes k v))
    refine pure_sepConj_intro_left (inline_len k v) ?_
    refine sepConj_mono_right _ ?_
    refine sepForall_intro fun dst => ?_
    refine sepImp_intro ?_
    rw [rep_eq dst k v, sepConj_comm]
    exact Entails.rfl

/-- Build `SplitEntryRep24` when `entryRep p k v = ∃ₛ a : α, ptsTo p .full (inlineBytes a k v) ∗ heapOwn a k v`
    (supporting existentially quantified heap pointers such as `String` and `Cow<str>`). -/
theorem SplitEntryRep24.ofExistsInlineHeap {α K V : Type} {entryRep : BitVec 64 → K → V → SepProp}
    (inlineBytes : α → K → V → List (BitVec 8)) (heapOwn : α → K → V → SepProp)
    (inline_len : ∀ a k v, (inlineBytes a k v).length = 24)
    (rep_eq : ∀ p k v, entryRep p k v = ∃ₛ a : α, ptsTo p .full (inlineBytes a k v) ∗ heapOwn a k v) :
    SplitEntryRep24 K V entryRep where
  move_bytes := fun src k v => by
    rw [rep_eq src k v]
    refine sepExists_elim fun a => ?_
    refine Entails.trans ?_ (sepExists_intro _ (inlineBytes a k v))
    refine pure_sepConj_intro_left (inline_len a k v) ?_
    refine sepConj_mono_right _ ?_
    refine sepForall_intro fun dst => ?_
    refine sepImp_intro ?_
    rw [rep_eq dst k v, sepConj_comm]
    exact sepExists_intro (fun a => ptsTo dst .full (inlineBytes a k v) ∗ heapOwn a k v) a

/-- Build `SplitEntryRep24` for flat 24-byte values (`entryRep p k v = ptsTo p .full (toBytes k v)`). -/
theorem SplitEntryRep24.ofFlat {K V : Type} {entryRep : BitVec 64 → K → V → SepProp}
    (toBytes : K → V → List (BitVec 8))
    (len_eq : ∀ k v, (toBytes k v).length = 24)
    (rep_eq : ∀ p k v, entryRep p k v = ptsTo p .full (toBytes k v)) :
    SplitEntryRep24 K V entryRep :=
  SplitEntryRep24.ofInlineHeap toBytes (fun _ _ => emp) len_eq
    (fun p k v => by rw [rep_eq, sepConj_emp])

/-- `AbiSpec` for the out-of-line `hash_one(x0 = hasherPtr, x1 = elemPtr) -> x0 = hash k`
    callback invoked during rehash and resize. -/
@[expose] def rawTableHashOneSpec {K V : Type}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp) (stackNeed : Nat)
    (elemPtr : BitVec 64) (k : K) (v : V) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hasherPtr ∧ rb.x1 = elemPtr⌝ ∗ HasherEnv ∗ entryRep elemPtr k v
  post := fun _ rb' =>
    ⌜rb'.x0 = hash k⌝ ∗ HasherEnv ∗ entryRep elemPtr k v

#derive_abi_frames rawTableHashOneSpec

/-- V2 `CallSpec` for `rawTableHashOneSpec`. -/
@[expose] def rawTableHashOneCallSpec {K V : Type}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp) (stackNeed : Nat)
    (elemPtr : BitVec 64) (k : K) (v : V) : CallSpec :=
  CallSpec.fn2 stackNeed
    (pre := fun x0 x1 =>
      ⌜x0 = hasherPtr ∧ x1 = elemPtr⌝ ∗ HasherEnv ∗ entryRep elemPtr k v)
    (post := fun _ _ r =>
      ⌜r = hash k⌝ ∗ HasherEnv ∗ entryRep elemPtr k v)

/-- Callback contract bundle for `bl hash_one(hasherPtr, elemPtr) -> hash k`. -/
structure RawTableHashOneSpec (K V : Type) (onExit : ProcessOutcome → Prop)
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp) (hashOneAddr : BitVec 64)
    (ctx : SepProp) where
  stackNeed : Nat
  hash_one_ok : ∀ (elemPtr : BitVec 64) (k : K) (v : V),
    AbiCallOk onExit hashOneAddr ctx
      (rawTableHashOneSpec entryRep hash hasherPtr HasherEnv stackNeed elemPtr k v)

/-- `AbiSpec` for infallible 24-byte `RawTable::reserve_rehash` with out-of-line `bl hash_one`
    (`x0 = tablePtr`, `x1 = additional`, `x2 = hasherPtr`, `x3 = 1#64`). -/
@[expose] def rawTableReserveRehash24CallSpec {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOps B onExit pl)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp) (hashStackNeed : Nat)
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) : AbiSpec where
  stackNeed := 192 + Nat.max hashStackNeed (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = tablePtr ∧ rb.x1 = additional ∧ rb.x2 = hasherPtr ∧ rb.x3 = 1#64 ∧
      ReserveRehashBudgetOk 24 allocOps st additional.toNat b⌝ ∗
    RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st ∗
    allocOps.Pool b ∗ HasherEnv
  post := fun _ _ =>
    ∃ₛ st' : SwissTableState K V,
      ⌜st'.entries ≠ [] ∧ additional.toNat ≤ st'.growthLeft ∧
        st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
        st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
        (∀ k : K, lookupKey k st'.entries = lookupKey k st.entries) ∧
        (∀ (k : K) (v : V),
          (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
            (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
      RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
      allocOps.Pool (reserveRehashAfterPool 24 allocOps st additional.toNat b) ∗
      HasherEnv

#derive_abi_frames rawTableReserveRehash24CallSpec

/-- V2 `CallSpec` (`fn4`: `x0 = tablePtr`, `x1 = additional`, `x2 = hasherPtr`, `x3 = 1#64`)
    for infallible 24-byte `RawTable::reserve_rehash` with out-of-line `bl hash_one`. -/
@[expose] def rawTableReserveRehash24CallCallSpec {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOps B onExit pl)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp) (hashStackNeed : Nat)
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) : CallSpec :=
  CallSpec.fn4
    (192 + Nat.max hashStackNeed (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed))
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0 = tablePtr ∧ x1 = additional ∧ x2 = hasherPtr ∧ x3 = 1#64 ∧
        ReserveRehashBudgetOk 24 allocOps st additional.toNat b⌝ ∗
      RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st ∗
      allocOps.Pool b ∗ HasherEnv)
    (post := fun _ _ _ _ _ =>
      (rawTableReserveRehash24CallSpec entryRep hash allocOps hasherPtr HasherEnv hashStackNeed
        tablePtr additional st b).post default default)

end

/-! ## 2. Private V5 Linking, Pure Dispatch Helpers, & Entry Proof (`B0 → B1 → (B4 | B2 → B3/B27-28 → B29)`) -/

section PrivateV5

open Arm64
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash24CallDecomp
open VerifiedLibraries.RustStd.Collections.Rehash24CallV5

/-- Canonical symbol-address table for `rawTableReserveRehash24Call_l2`. -/
private def rt24SymAddr (plCanon : LinkPlacement) : SymId → BitVec 64
  | 0 => plCanon.symAddr rtSymHashOne
  | 1 => plCanon.symAddr rtSymNoAllocShim
  | 2 => plCanon.symAddr rtSymAlloc
  | 3 => plCanon.symAddr rtSymMemset
  | 4 => plCanon.symAddr rtSymDealloc
  | 5 => plCanon.symAddr rtSymMemmove
  | _ => plCanon.atomAddr rawTableReserveRehash24CallCanonId

/-- Per-symbol stack requirements for `rawTableReserveRehash24Call_l2` and its 6 callees. -/
private def rt24StackOf (hashStack allocStack deallocStack : Nat) : SymId → Nat
  | 0 => hashStack
  | 1 => 0
  | 2 => allocStack
  | 3 => 0
  | 4 => deallocStack
  | 5 => 0
  | _ => 128 + Nat.max hashStack (Nat.max allocStack deallocStack)

/-- Concrete `Arm64EnvCtx` registering all 6 external callees of `rawTableReserveRehash24Call_l2`. -/
private def rt24Ext {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (allocOps : RawTableAllocOps B onExit pl) (plCanon : LinkPlacement) : Arm64EnvCtx :=
  let base : Arm64EnvCtx :=
    Arm64EnvCtx.empty (rt24SymAddr plCanon) rawTableReserveRehash24Call_ccTable
  (((((base.withCallFam 0 1
      (fun p : K × V × BitVec 64 =>
        rt24HashOneV4Spec entryRep hash hasherPtr HasherEnv p.1 p.2.1 p.2.2)).withCall 1 2
      rt24NoAllocShimV4Spec).withCallFam 2 1
      (fun p : { p : B × Nat // allocOps.CanAlloc p.1 p.2 } =>
        rt24AllocV4Spec allocOps.Pool allocOps.Block allocOps.ValidAlloc allocOps.afterAlloc
          p.1.1 p.1.2)).withCall 3 3
      rt24MemsetUninitV4Spec).withCallFam 4 3
      (fun p : { p : B × BitVec 64 × Nat //
          allocOps.ValidAlloc p.2.1 p.2.2 ∧ allocOps.CanDealloc p.1 p.2.2 } =>
        rt24DeallocV4Spec allocOps.Pool allocOps.Block allocOps.afterDealloc
          p.1.1 p.1.2.1 p.1.2.2)).withCallFam 5 3
      (fun p : List (BitVec 8) × List (BitVec 8) =>
        rt24MemmoveV4Spec p.1 p.2)

private theorem rt24Ext_calls {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (allocOps : RawTableAllocOps B onExit pl) (plCanon : LinkPlacement) :
    Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps
      (rt24Ext entryRep hash hasherPtr HasherEnv allocOps plCanon) where
  hashOne := fun k v elemPtr =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨(k, v, elemPtr), rfl⟩⟩)))))
  noAllocShim :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  alloc := fun b req hcan =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ⟨⟨(b, req), hcan⟩, rfl⟩⟩)))
  memset :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  dealloc := fun b ptr req hva hcan =>
    Or.inr (Or.inl ⟨rfl, rfl, ⟨⟨(b, ptr, req), ⟨hva, hcan⟩⟩, rfl⟩⟩)
  memmove := fun dstBs srcBs =>
    Or.inl ⟨rfl, rfl, ⟨(dstBs, srcBs), rfl⟩⟩

private theorem rt24Ext_sound {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (allocOps : RawTableAllocOps B onExit pl)
    (hashStack : Nat)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hhash_one : ∀ (elemPtr : BitVec 64) (k : K) (v : V),
      AbiCallOk onExit (plCanon.symAddr rtSymHashOne) ctx
        (rawTableHashOneSpec entryRep hash hasherPtr HasherEnv hashStack elemPtr k v))
    (hno_alloc : plCanon.symAddr rtSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : plCanon.symAddr rtSymAlloc = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : plCanon.symAddr rtSymDealloc = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (plCanon.symAddr rtSymMemset) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (plCanon.symAddr rtSymMemmove) ctx (memmoveSpec .full dstBs srcBs)) :
    Arm64ExtSound onExit ctx (rt24Ext entryRep hash hasherPtr HasherEnv allocOps plCanon)
      (rt24StackOf hashStack allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv := by
  have hBase : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (rt24SymAddr plCanon) rawTableReserveRehash24Call_ccTable)
      (rt24StackOf hashStack allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv :=
    arm64ExtSound_empty (rt24SymAddr plCanon) rawTableReserveRehash24Call_ccTable
      (rt24StackOf hashStack allocOps.mallocStackNeed allocOps.freeStackNeed)
  have h0 := arm64ExtSound_withCallFam hBase
    (sym := 0) (ccId := 1) (cc := aapcs64CallConv 2 1 0 0 false)
    (sig := CallSig.c 2 1 hashStack .sysv)
    (specFam := fun p : K × V × BitVec 64 =>
      rt24HashOneV4Spec entryRep hash hasherPtr HasherEnv p.1 p.2.1 p.2.2)
    rfl rfl fun ⟨k, v, elemPtr⟩ =>
      abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 1 0 0 false) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hhash_one elemPtr k v)
  have h1 := arm64ExtSound_withCall h0
    (sym := 1) (ccId := 2) (cc := aapcs64CallConv 0 0 0 0 false)
    (sig := CallSig.c 0 0 0 .sysv)
    (spec := rt24NoAllocShimV4Spec)
    rfl rfl <| by
      refine Entails.trans halloc_ctx ?_
      change allocOps.Ctx ⊢ FnSpecAt onExit (plCanon.symAddr rtSymNoAllocShim) _
      rw [hno_alloc]
      exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 0 0 false) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        allocOps.no_alloc_shim_ok
  have h2 := arm64ExtSound_withCallFam h1
    (sym := 2) (ccId := 1) (cc := aapcs64CallConv 2 1 0 0 false)
    (sig := CallSig.c 2 1 allocOps.mallocStackNeed .sysv)
    (specFam := fun p : { p : B × Nat // allocOps.CanAlloc p.1 p.2 } =>
      rt24AllocV4Spec allocOps.Pool allocOps.Block allocOps.ValidAlloc allocOps.afterAlloc
        p.1.1 p.1.2)
    rfl rfl fun ⟨⟨b, req⟩, hcan⟩ => by
      refine Entails.trans halloc_ctx ?_
      change allocOps.Ctx ⊢ FnSpecAt onExit (plCanon.symAddr rtSymAlloc) _
      rw [halloc_tgt]
      exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 1 0 0 false) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl)
        (fun _ _ => by
          dsimp only [rawTableAllocSpec, rt24AllocV4Spec, readCallConvArgs, readCallConvRets,
            aapcs64CallConv, List.map]
          refine sepExists_elim fun p => ?_
          refine pure_sepConj_elim_left fun ⟨hp, hva⟩ => ?_
          subst hp
          exact pure_sepConj_intro_left hva Entails.rfl)
        (allocOps.rust_alloc_ok b req hcan)
  have h3 := arm64ExtSound_withCall h2
    (sym := 3) (ccId := 3) (cc := aapcs64CallConv 3 0 0 0 false)
    (sig := CallSig.c 3 0 0 .sysv)
    (spec := rt24MemsetUninitV4Spec)
    rfl rfl <|
      abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 0 0 0 false) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => sepConj_elim_left _ _) hmemset
  have h4 := arm64ExtSound_withCallFam h3
    (sym := 4) (ccId := 3) (cc := aapcs64CallConv 3 0 0 0 false)
    (sig := CallSig.c 3 0 allocOps.freeStackNeed .sysv)
    (specFam := fun p : { p : B × BitVec 64 × Nat //
        allocOps.ValidAlloc p.2.1 p.2.2 ∧ allocOps.CanDealloc p.1 p.2.2 } =>
      rt24DeallocV4Spec allocOps.Pool allocOps.Block allocOps.afterDealloc
        p.1.1 p.1.2.1 p.1.2.2)
    rfl rfl fun ⟨⟨b, ptr, req⟩, hva, hcan⟩ => by
      refine Entails.trans halloc_ctx ?_
      change allocOps.Ctx ⊢ FnSpecAt onExit (plCanon.symAddr rtSymDealloc) _
      rw [hdealloc_tgt]
      exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 0 0 0 false) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (allocOps.rust_dealloc_ok b ptr req hva hcan)
  exact arm64ExtSound_withCallFam h4
    (sym := 5) (ccId := 3) (cc := aapcs64CallConv 3 0 0 0 false)
    (sig := CallSig.c 3 0 0 .sysv)
    (specFam := fun p : List (BitVec 8) × List (BitVec 8) => rt24MemmoveV4Spec p.1 p.2)
    rfl rfl fun ⟨dstBs, srcBs⟩ =>
      abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 0 0 0 false) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl)
        (fun _ _ => by
          dsimp only [memmoveSpec, memcpySpec, rt24MemmoveV4Spec, readCallConvArgs, readCallConvRets,
            aapcs64CallConv, List.map]
          exact Entails.trans (by sep_perm : _ ⊢ (ptsTo _ .full srcBs ∗ ptsTo _ .full srcBs) ∗ _)
            (sepConj_elim_left _ _))
        (hmemmove dstBs srcBs)

private theorem rt24_linked {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (allocOps : RawTableAllocOps B onExit pl) (hashStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rawTableReserveRehash24CallCanonAtom plCanon)
    (hVen : ctx ⊢ AtomVeneersLoaded rawTableReserveRehash24CallCanonAtom plCanon)
    (hUndef0 : plCanon.isUndefWeakTarget (.sym rtSymHashOne false) = false)
    (hUndef1 : plCanon.isUndefWeakTarget (.sym rtSymNoAllocShim false) = false)
    (hUndef2 : plCanon.isUndefWeakTarget (.sym rtSymAlloc false) = false)
    (hUndef3 : plCanon.isUndefWeakTarget (.sym rtSymMemset false) = false)
    (hUndef4 : plCanon.isUndefWeakTarget (.sym rtSymDealloc false) = false)
    (hUndef5 : plCanon.isUndefWeakTarget (.sym rtSymMemmove false) = false)
    (hExtSnd : Arm64ExtSound onExit ctx
      (rt24Ext entryRep hash hasherPtr HasherEnv allocOps plCanon)
      (rt24StackOf hashStack allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv) :
    Arm64ProgLinked onExit ctx rt24Prog
      (rt24Ext entryRep hash hasherPtr HasherEnv allocOps plCanon)
      (rt24StackOf hashStack allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv := by
  let maxS := Nat.max hashStack (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed)
  let stackFn := rt24StackOf hashStack allocOps.mallocStackNeed allocOps.freeStackNeed
  refine (arm64ProgLinked_empty hExtSnd).add (cc := aapcs64CallConv 4 1 0 0 false) rfl ?_
  intro envCtx hSym _ hCc hEnvCalls
  have hLower := rawTableReserveRehash24Call_lowerSoundWith onExit plCanon ctx envCtx maxS
    (fun d => stackFn d.sym) hCode hVen
    (by
      intro d hd
      simp only [rawTableReserveRehash24Call_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [stackFn, rt24StackOf, maxS, Nat.max_def] <;> split <;> try split <;> omega)
    (Arm64ExtCallee.lowerCallsBridge (symAddr := rt24SymAddr plCanon)
      (stackOf := stackFn) (flavor := .sysv) hEnvCalls (by
        intro d hd
        simp only [rawTableReserveRehash24Call_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, hUndef0, by simp [rt24SymAddr, rtSymHashOne]⟩
        · exact ⟨rfl, hUndef1, by simp [rt24SymAddr, rtSymNoAllocShim]⟩
        · exact ⟨rfl, hUndef2, by simp [rt24SymAddr, rtSymAlloc]⟩
        · exact ⟨rfl, hUndef3, by simp [rt24SymAddr, rtSymMemset]⟩
        · exact ⟨rfl, hUndef4, by simp [rt24SymAddr, rtSymDealloc]⟩
        · exact ⟨rfl, hUndef5, by simp [rt24SymAddr, rtSymMemmove]⟩))
  exact fun tp rb cap p t hsp hcap => by
    obtain ⟨ab, _, hR⟩ := hLower tp rb cap p t hsp hcap
    exact ⟨ab, trivial, hR⟩

/-- Peek at `hdr.bucketMask` from `RawTableBackingAt` without consuming it. -/
private theorem rawTableBackingAt_peek_mask {K V : Type}
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (validAlloc : BitVec 64 → Nat → Prop) (block : BitVec 64 → Nat → SepProp)
    (hdr : RawTableHdr) (entries : List (BucketEntry K V)) :
    RawTableBackingAt 24 entryRep hash validAlloc block hdr entries ⊢
      ⌜(entries = [] → hdr.bucketMask = 0#64) ∧
        (entries ≠ [] → hdr.bucketMask = BitVec.ofNat 64 (entries.length - 1))⌝ ∗
      RawTableBackingAt 24 entryRep hash validAlloc block hdr entries := by
  unfold RawTableBackingAt
  cases entries with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      refine pure_sepConj_elim_left fun h => ?_
      refine pure_sepConj_intro_left ⟨fun _ => h.2.1, fun hne => False.elim (hne rfl)⟩ ?_
      exact pure_sepConj_intro_left h Entails.rfl
  | cons e es =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      refine pure_sepConj_elim_left fun h => ?_
      refine pure_sepConj_intro_left ⟨fun hnil => (by cases hnil), fun _ => h.1⟩ ?_
      exact pure_sepConj_intro_left h Entails.rfl

/-- `SwissTableState.Inv` ensures unique values per key (`v₁ = v₂` when both occur at `k`). -/
private theorem swissTableInv_unique_val {K V : Type} {hash : K → BitVec 64}
    {st : SwissTableState K V} (hinv : st.Inv hash) {i j : Nat} {k : K} {v₁ v₂ : V}
    (hi : st.entries[i]? = some (.full k v₁)) (hj : st.entries[j]? = some (.full k v₂)) :
    v₁ = v₂ := by
  rcases hinv with ⟨hnil, _, _⟩ | ⟨_, _, _, _, _, _, hnd, _⟩
  · rw [hnil] at hi; simp at hi
  · exact (nodup_filterMap_key?_unique hnd hi hj).2

/-- `B2 → (B3 | B27 → B28) → B29`: compute `newBuckets = 2 ^ newK` from `newCap = max(items+add, fullCap+1)`
    and enter `rt24_b29_resize`. -/
private theorem rt24_b2_dispatch_resize {K V B : Type} [DecidableEq K]
    {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : SplitEntryRep24 K V entryRep)
    {tablePtr additional : BitVec 64} {hdr : RawTableHdr}
    {st : SwissTableState K V} {b : B}
    (hinv : st.Inv hash)
    (hnotInPlace : ¬ reserveRehashInPlace st additional.toNat)
    (hbudget : ReserveRehashBudgetOk 24 allocOps st additional.toNat b)
    (htbl_ne0 : tablePtr ≠ 0#64) (htbl_align : tablePtr.toNat % 8 = 0)
    (htbl_bound : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (hit_eq : hdr.items.toNat = st.items)
    (hsumLt64 : st.items + additional.toNat < 2 ^ 64)
    (hfcLt64 : fullCapacity st.buckets + 1 < 2 ^ 64)
    {R : SepProp}
    (hPost : ∀ (st' : SwissTableState K V),
      st'.Inv hash → st'.entries ≠ [] →
      additional.toNat ≤ st'.growthLeft →
      st'.entries.countP BucketEntry.isDeleted = 0 →
      st'.items = st.items →
      st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items →
      (∀ k : K, lookupKey k st'.entries = lookupKey k st.entries) →
      (∀ (k : K) (v : V),
        (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
          (∃ i : Nat, st.entries[i]? = some (.full k v))) →
      (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
       allocOps.Pool (reserveRehashAfterPool 24 allocOps st additional.toNat b) ∗
       HasherEnv ∗ R) ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    (rawTableHdrOwn tablePtr .full hdr ∗
     RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block hdr st.entries ∗
     allocOps.Pool b ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 2
        [.int .w64 tablePtr, .int .w64 1#64,
         .int .w64 (BitVec.ofNat 64 (st.items + additional.toNat)),
         .int .w64 (BitVec.ofNat 64 st.items), .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (fullCapacity st.buckets)),
         .int .w64 hdr.bucketMask] := by
  have haddPos : 1 ≤ additional.toNat := hbudget.1
  obtain ⟨hnewCapMax, hcanAlloc0, hcanDealloc0⟩ := hbudget.2 hnotInPlace
  let newCap := reserveRehashNewCap st additional.toNat
  have hnewCapPos : 1 ≤ newCap := by
    dsimp only [newCap, reserveRehashNewCap]; omega
  have hnewCapLt64 : newCap < 2 ^ 64 := by omega
  have hcapBvToNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCapLt64]
  obtain ⟨newK, hnewK2, hnewK30, hcapBuckets, _, hhwEq, _, hcapLeGl⟩ :=
    hwCapacityToBuckets_spec (cap := BitVec.ofNat 64 newCap) (by omega) (by omega)
  have hcapBucketsEq : capacityToBuckets newCap = 2 ^ newK := by
    simpa [hcapBvToNat] using hcapBuckets
  have hcapLeGl' : newCap ≤ bucketToGrowthLeft (2 ^ newK) := by
    simpa [hcapBvToNat] using hcapLeGl
  have hfit : st.items ≤ bucketToGrowthLeft (2 ^ newK) := by
    have : st.items + additional.toNat ≤ newCap := Nat.le_max_left _ _
    omega
  have hcanAlloc : allocOps.CanAlloc b (tableAllocBytes 24 8 (2 ^ newK)) := by
    simpa [newCap, hcapBucketsEq] using hcanAlloc0
  have hcanDealloc : st.entries ≠ [] →
      allocOps.CanDealloc (allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK)))
        (tableAllocBytes 24 8 st.buckets) := by
    intro hne; simpa [newCap, hcapBucketsEq] using hcanDealloc0 hne
  have hafterPool :
      (if st.entries.isEmpty = true then allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK))
       else allocOps.afterDealloc (allocOps.afterAlloc b (tableAllocBytes 24 8 (2 ^ newK)))
              (tableAllocBytes 24 8 st.buckets)) =
      reserveRehashAfterPool 24 allocOps st additional.toNat b := by
    unfold reserveRehashAfterPool
    have hcond : (!st.entries.isEmpty && decide (st.items + additional.toNat ≤ fullCapacity st.buckets / 2)) = false := by
      by_cases hemp : st.entries.isEmpty
      · simp [hemp]
      · have hne : st.entries ≠ [] := by intro h; simp [h] at hemp
        have hgt : ¬ (st.items + additional.toNat ≤ fullCapacity st.buckets / 2) := fun h =>
          hnotInPlace ⟨hne, h⟩
        simp [hemp, hgt]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, newCap, hcapBucketsEq]
  -- Build the shared `B29` continuation!
  have hB29 :
      (rawTableHdrOwn tablePtr .full hdr ∗
       RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block hdr st.entries ∗
       allocOps.Pool b ∗
       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 29
        [.int .w64 tablePtr, .int .w64 1#64, .int .w64 (BitVec.ofNat 64 st.items),
         .int .w64 (ab 0 + 32#64), .int .w64 hdr.bucketMask,
         .int .w64 (BitVec.ofNat 64 (2 ^ newK))] := by
    refine rt24_b29_resize hExt hmove.move_bytes hnewK2 hnewK30 hinv hfit hcanAlloc hcanDealloc
      htbl_ne0 htbl_align htbl_bound hit_eq fun newSt hnewInv hnewNe hnewDel0 hnewBk hnewItems hnewGl hnewKv => ?_
    rw [hafterPool]
    have haddLeGl : additional.toNat ≤ newSt.growthLeft := by
      have : st.items + additional.toNat ≤ newCap := Nat.le_max_left _ _
      omega
    have hlookup : ∀ k : K, lookupKey k newSt.entries = lookupKey k st.entries := fun k =>
      lookupKey_congr_mem (fun hi hj => swissTableInv_unique_val hinv hi hj) hnewKv k
    exact hPost newSt hnewInv hnewNe haddLeGl hnewDel0 hnewItems (by rw [hnewBk]; exact hnewGl)
      hlookup hnewKv
  -- Step `B2`: `csinc` computes `BitVec.ofNat 64 newCap`!
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB29 ⊢
  prog_enter
  prog_steps_block
  have hcsinc :
      (if (BitVec.ofNat 64 (fullCapacity st.buckets) + 1#64).ule
          (BitVec.ofNat 64 (st.items + additional.toNat)) = true then
        BitVec.ofNat 64 (st.items + additional.toNat)
      else
        BitVec.ofNat 64 (fullCapacity st.buckets) + 1#64) =
      BitVec.ofNat 64 newCap := by
    have hfc1 : BitVec.ofNat 64 (fullCapacity st.buckets) + 1#64 =
        BitVec.ofNat 64 (fullCapacity st.buckets + 1) := by
      rw [BitVec.ofNat_add]
    rw [hfc1]
    have h1Nat : (BitVec.ofNat 64 (fullCapacity st.buckets + 1)).toNat = fullCapacity st.buckets + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfcLt64]
    have h2Nat : (BitVec.ofNat 64 (st.items + additional.toNat)).toNat = st.items + additional.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt64]
    by_cases hle : fullCapacity st.buckets + 1 ≤ st.items + additional.toNat
    · have hule : (BitVec.ofNat 64 (fullCapacity st.buckets + 1)).ule
          (BitVec.ofNat 64 (st.items + additional.toNat)) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, h1Nat, h2Nat]; omega
      rw [ite_eq_left hule]
      congr 1; dsimp only [newCap, reserveRehashNewCap]; omega
    · have hnule : (BitVec.ofNat 64 (fullCapacity st.buckets + 1)).ule
          (BitVec.ofNat 64 (st.items + additional.toNat)) ≠ true := by
        intro h; rw [BitVec.ule, decide_eq_true_eq, h1Nat, h2Nat] at h; omega
      rw [ite_eq_right hnule]
      congr 1; dsimp only [newCap, reserveRehashNewCap]; omega
  rw [hcsinc]
  -- Dispatch `newCap < 15` (`B3`) vs `15 ≤ newCap` (`B27 → B28`)!
  by_cases h15 : newCap < 15
  · have hlt15 : (15#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) ≠ true := by
      intro h; rw [BitVec.ule, decide_eq_true_eq, hcapBvToNat,
        show (15#64 : BitVec 64).toNat = 15 by decide] at h; omega
    rw [ite_eq_right hlt15]
    prog_steps_block
    have hsmall :
        (if (BitVec.ofNat 64 newCap).ult 4#64 = true then 4#64
         else (BitVec.ofNat 64 newCap &&& 8#64) + 8#64) =
        BitVec.ofNat 64 (2 ^ newK) := by
      have hs := hwCapacityToBucketsSmall_eq hnewCapPos h15
      rw [hcapBucketsEq] at hs
      simpa [hwCapacityToBucketsSmall] using hs
    rw [hsmall]
    exact hB29
  · have hge15 : (15#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = true := by
      simp only [BitVec.ule, decide_eq_true_eq, hcapBvToNat,
        show (15#64 : BitVec 64).toNat = 15 by decide]; omega
    rw [ite_eq_left hge15]
    prog_steps_block
    have hshr61 : (BitVec.ofNat 64 newCap >>> 61) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hcapBvToNat, Nat.shiftRight_eq_div_pow]
      have : newCap / 2 ^ 61 = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    rw [hshr61, ite_eq_right (by decide)]
    prog_steps_block
    rw [bvClz_eq_clz64]
    have hlarge :
        let mul := BitVec.ofNat 64 newCap <<< 3
        let hi := evalBinOp BinOp.mulhU W.w64 mul 0x2492492492492493#64
        let q := (hi + ((mul - hi) >>> 1)) >>> 2
        (0xffffffffffffffff#64 >>> ((BitVec.ofNat 64 (clz64 (q - 1#64))).toNat % 64)) + 1#64 =
          BitVec.ofNat 64 (2 ^ newK) := by
      have hm := (hwCapacityToBucketsLarge_mask_eq (by omega : 15 ≤ newCap) hnewCapMax).2
      rw [hcapBucketsEq] at hm
      have hhi : evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 newCap <<< 3) 0x2492492492492493#64 =
          (((BitVec.ofNat 64 newCap <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64 := by
        rw [umulh64_eq]; unfold evalBinOp; dsimp only [W.bits]
      dsimp only at hm ⊢
      rw [hhi, hm]
      have hpos2k : 1 ≤ 2 ^ newK := Nat.two_pow_pos newK
      have hsum : 2 ^ newK - 1 + 1 = 2 ^ newK := by omega
      rw [← hsum, BitVec.ofNat_add]; rfl
    dsimp only at hlarge
    rw [hlarge]
    exact hB29

/-- Full V5 `wpProgCall` proof for `rt24Prog` (`B0 → B1 → (B4 | B2 → ... → B29)`). -/
private theorem rt24_wp_body {K V B : Type} [DecidableEq K]
    {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : SplitEntryRep24 K V entryRep)
    {tablePtr additional : BitVec 64} {st : SwissTableState K V} {b : B}
    (hbudget : ReserveRehashBudgetOk 24 allocOps st additional.toNat b)
    {post : List Val → SepProp}
    (hPost : ∀ (st' : SwissTableState K V),
      st'.Inv hash → st'.entries ≠ [] →
      additional.toNat ≤ st'.growthLeft →
      st'.entries.countP BucketEntry.isDeleted = 0 →
      st'.items = st.items →
      st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items →
      (∀ k : K, lookupKey k st'.entries = lookupKey k st.entries) →
      (∀ (k : K) (v : V),
        (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
          (∃ i : Nat, st.entries[i]? = some (.full k v))) →
      (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
       allocOps.Pool (reserveRehashAfterPool 24 allocOps st additional.toNat b) ∗
       HasherEnv) ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st ∗
     allocOps.Pool b ∗ HasherEnv) ⊢
      wpProgCall arm64V4Arch .erased rt24Prog ext cfg onExit rt24SelfSym 0
        [.int .w64 tablePtr, .int .w64 additional, .int .w64 hasherPtr, .int .w64 1#64] post := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  -- Unpack `RawTableAt` to obtain `hdr` and `st.Inv hash`.
  unfold RawTableAt
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ hdr : RawTableHdr,
      ⌜tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
        hdr.growthLeft.toNat = st.growthLeft ∧ hdr.items.toNat = st.items ∧ st.Inv hash⌝ ∗
      rawTableHdrOwn tablePtr .full hdr ∗
      RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block hdr st.entries) ∗
    (allocOps.Pool b ∗ HasherEnv ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun hdr => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨htbl_ne0, htbl_align, htbl_bound, hgl_eq, hit_eq, hinv⟩ => ?_
  -- Peek `hdr.bucketMask` from `RawTableBackingAt`.
  refine Entails.trans (by sep_perm : _ ⊢
    RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block hdr st.entries ∗
    (rawTableHdrOwn tablePtr .full hdr ∗ allocOps.Pool b ∗ HasherEnv ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8)) ?_
  refine Entails.trans (sepConj_mono_left _ (rawTableBackingAt_peek_mask _ _ _ _ _ _)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hmaskEmpty, hmaskNonEmpty⟩ => ?_
  -- Compute shared arithmetic bounds (`items + additional < 2^64`, `fullCap + 1 < 2^64`).
  obtain ⟨hbuckLe, _, hitemsLt⟩ := swissTableState_bounds_of_inv hinv
  have hfcLe : fullCapacity st.buckets ≤ 2 ^ 30 := by
    rcases hinv with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, _, _, _, _⟩
    · simp [SwissTableState.buckets, hnil, fullCapacity, bucketToGrowthLeft]
    · simp only [SwissTableState.buckets, hlen, fullCapacity]
      have := bucketToGrowthLeft_lt_pow2 hk2
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk30
      omega
  have hfcLt64 : fullCapacity st.buckets + 1 < 2 ^ 64 := by omega
  have hsumLt64 : st.items + additional.toNat < 2 ^ 64 := by
    by_cases hip : reserveRehashInPlace st additional.toNat
    · have := hip.2; omega
    · have hmax := (hbudget.2 hip).1
      have : st.items + additional.toNat ≤ reserveRehashNewCap st additional.toNat := Nat.le_max_left _ _
      omega
  have hitBv : hdr.items = BitVec.ofNat 64 st.items := by
    apply BitVec.eq_of_toNat_eq; rw [hit_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hitemsLt]
  have hsumBv : hdr.items + additional = BitVec.ofNat 64 (st.items + additional.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hit_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt64]
  have hnoOvf : ¬ (evalOvfPred OvfPred.addU W.w64 hdr.items additional = true) := by
    unfold evalOvfPred; dsimp only [W.bits]
    simp only [decide_eq_true_eq, hit_eq]; omega
  -- Step `B0 → B1`!
  unfold rawTableHdrOwn
  prog_enter
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64]
  rw [ite_eq_right hnoOvf]
  prog_steps_block
  rw [hsumBv, hitBv]
  -- Case split on empty (`st.entries = []`) vs non-empty (`st.entries.length = 2^k`).
  have hinvCopy := hinv
  rcases hinvCopy with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, _, _, _, _⟩
  · -- Empty table (`mask = 0`, `fullCap = 0`): always takes `B1 → B2` (resize)!
    have hmask0 : hdr.bucketMask = 0#64 := hmaskEmpty hnil
    have hnotInPlace : ¬ reserveRehashInPlace st additional.toNat := fun h => h.1 hnil
    have hfc0 : fullCapacity st.buckets = 0 := by
      simp [SwissTableState.buckets, hnil, fullCapacity, bucketToGrowthLeft]
    rw [hmask0]
    rw [show (if (0#64 : BitVec 64).ult 8#64 = true then 0#64
              else ((0#64 + 1#64) >>> 3 <<< 3) - ((0#64 + 1#64) >>> 3)) = 0#64 by decide,
        show (0#64 : BitVec 64) >>> 1 = 0#64 by decide]
    have huleFalse : (BitVec.ofNat 64 (st.items + additional.toNat)).ule 0#64 ≠ true := by
      have hpos := hbudget.1
      intro h
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt64,
        show (0#64 : BitVec 64).toNat = 0 by decide] at h
      omega
    rw [ite_eq_right huleFalse]
    have hfc0Bv : (0#64 : BitVec 64) = BitVec.ofNat 64 (fullCapacity st.buckets) := by
      rw [hfc0]
    rw [hfc0Bv]
    have hpt24 : ptsTo (ab 0 + 24#64) .full (leBytes64 hasherPtr) = ptsToU64 (ab 0 + 24#64) .full hasherPtr := rfl
    rw [hpt24]
    have hB2 := rt24_b2_dispatch_resize (cfg := cfg) (onExit := onExit) (ab := ab) (R := emp)
      hExt hmove hinv hnotInPlace hbudget
      htbl_ne0 htbl_align htbl_bound hit_eq hsumLt64 hfcLt64
      (fun st' h1 h2 h3 h4 h5 h6 h7 h8 => by
        rw [sepConj_emp]; exact hPost st' h1 h2 h3 h4 h5 h6 h7 h8)
    dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB2
    rw [hmask0, hfc0Bv] at hB2
    refine Entails.trans ?_ hB2
    unfold rawTableHdrOwn; rw [hmask0, hfc0Bv, hitBv]; sep_perm
  · -- Non-empty table (`st.entries.length = 2^k`, `2 ≤ k ≤ 30`):
    have hne : st.entries ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; have := Nat.two_pow_pos k; omega
    have hmaskEq : hdr.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) := by
      rw [← hlen]; exact hmaskNonEmpty hne
    have h2kLe : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    have h4le : 4 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk2; simpa using this
    have hadd1 : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
      have : 2 ^ k - 1 + 1 = 2 ^ k := by omega
      rw [← this, BitVec.ofNat_add]; rfl
    have hfcEq :
        (if (BitVec.ofNat 64 (2 ^ k - 1)).ult 8#64 = true then BitVec.ofNat 64 (2 ^ k - 1)
         else ((BitVec.ofNat 64 (2 ^ k) >>> 3) <<< 3) - (BitVec.ofNat 64 (2 ^ k) >>> 3)) =
        BitVec.ofNat 64 (fullCapacity st.buckets) := by
      have h1 := (hwFullCapacityOfMask_eq hk2 hk30).2.1
      simpa [hwFullCapacityOfMask, hadd1, SwissTableState.buckets, hlen] using h1
    have hfcHalf :
        BitVec.ofNat 64 (fullCapacity st.buckets) >>> 1 =
        BitVec.ofNat 64 (fullCapacity st.buckets / 2) := by
      have h1 := hwFullCapacityHalf_eq hk2 hk30
      have h2 := (hwFullCapacityOfMask_eq hk2 hk30).2.1
      simpa [h2, SwissTableState.buckets, hlen] using h1
    rw [hmaskEq, hadd1, hfcEq, hfcHalf]
    have hpt24 : ptsTo (ab 0 + 24#64) .full (leBytes64 hasherPtr) = ptsToU64 (ab 0 + 24#64) .full hasherPtr := rfl
    rw [hpt24]
    by_cases hleHalf : st.items + additional.toNat ≤ fullCapacity st.buckets / 2
    · -- In-place rehash (`B1 → B4`)!
      have hule : (BitVec.ofNat 64 (st.items + additional.toNat)).ule
          (BitVec.ofNat 64 (fullCapacity st.buckets / 2)) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsumLt64, Nat.mod_eq_of_lt (by omega : fullCapacity st.buckets / 2 < 2 ^ 64)]
        omega
      rw [ite_eq_left hule]
      have hinPlace : reserveRehashInPlace st additional.toNat := ⟨hne, hleHalf⟩
      have hafterEq : reserveRehashAfterPool 24 allocOps st additional.toNat b = b := by
        unfold reserveRehashAfterPool
        have hemptyF : st.entries.isEmpty = false := by cases he : st.entries <;> simp [he] at hne ⊢
        simp [hemptyF, hleHalf]
      have hfcSym : fullCapacity st.buckets = bucketToGrowthLeft (2 ^ k) := by
        simp [SwissTableState.buckets, hlen, fullCapacity]
      rw [hfcSym]
      refine Entails.trans (by unfold rawTableHdrOwn; rw [hmaskEq, hitBv]; sep_perm)
        (rt24_b4_in_place (R := allocOps.Pool b) hExt hmove.move_bytes hk2 hk30 hlen hinv
          htbl_ne0 htbl_align htbl_bound hmaskEq hgl_eq hit_eq hinPlace
          fun st' h1 h2 h3 h4 h5 h6 h7 h8 => ?_)
      have hlookup : ∀ key : K, lookupKey key st'.entries = lookupKey key st.entries := fun key =>
        lookupKey_congr_mem (fun hi hj => swissTableInv_unique_val hinv hi hj) h8 key
      rw [← hafterEq]
      refine Entails.trans (by sep_perm)
        (hPost st' h1 h2 h7 h3 h5 (by rw [h4]; exact h6) hlookup h8)
    · -- Resize (`B1 → B2 → ... → B29`)!
      have hnule : (BitVec.ofNat 64 (st.items + additional.toNat)).ule
          (BitVec.ofNat 64 (fullCapacity st.buckets / 2)) ≠ true := by
        intro h
        rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fullCapacity st.buckets / 2 < 2 ^ 64)] at h
        omega
      rw [ite_eq_right hnule]
      have hnotInPlace : ¬ reserveRehashInPlace st additional.toNat := fun h => hleHalf h.2
      have hB2 := rt24_b2_dispatch_resize (cfg := cfg) (onExit := onExit) (ab := ab) (R := emp)
        hExt hmove hinv hnotInPlace hbudget
        htbl_ne0 htbl_align htbl_bound hit_eq hsumLt64 hfcLt64
        (fun st' h1 h2 h3 h4 h5 h6 h7 h8 => by
          rw [sepConj_emp]; exact hPost st' h1 h2 h3 h4 h5 h6 h7 h8)
      dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB2
      rw [hmaskEq] at hB2
      refine Entails.trans ?_ hB2
      unfold rawTableHdrOwn; rw [hmaskEq, hitBv]; sep_perm

/-- Core canonical-placement `AbiCallOk` theorem for `rawTableReserveRehash24CallCanonAtom`. -/
private theorem raw_table_reserve_rehash_24_call_canon_ok {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hmove : SplitEntryRep24 K V entryRep)
    (allocOps : RawTableAllocOps B onExit pl)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (hashSpec : RawTableHashOneSpec K V onExit entryRep hash hasherPtr HasherEnv
      (plCanon.symAddr rtSymHashOne) ctx)
    (hCode : ctx ⊢ CodeAtomLoaded rawTableReserveRehash24CallCanonAtom plCanon)
    (hVen : ctx ⊢ AtomVeneersLoaded rawTableReserveRehash24CallCanonAtom plCanon)
    (hUndef0 : plCanon.isUndefWeakTarget (.sym rtSymHashOne false) = false)
    (hUndef1 : plCanon.isUndefWeakTarget (.sym rtSymNoAllocShim false) = false)
    (hUndef2 : plCanon.isUndefWeakTarget (.sym rtSymAlloc false) = false)
    (hUndef3 : plCanon.isUndefWeakTarget (.sym rtSymMemset false) = false)
    (hUndef4 : plCanon.isUndefWeakTarget (.sym rtSymDealloc false) = false)
    (hUndef5 : plCanon.isUndefWeakTarget (.sym rtSymMemmove false) = false)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc : plCanon.symAddr rtSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : plCanon.symAddr rtSymAlloc = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : plCanon.symAddr rtSymDealloc = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (plCanon.symAddr rtSymMemset) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (plCanon.symAddr rtSymMemmove) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) :
    AbiCallOk onExit (plCanon.atomAddr rawTableReserveRehash24CallCanonId) ctx
      (rawTableReserveRehash24CallSpec entryRep hash allocOps hasherPtr HasherEnv
        hashSpec.stackNeed tablePtr additional st b) := by
  let ext := rt24Ext entryRep hash hasherPtr HasherEnv allocOps plCanon
  let stackFn := rt24StackOf hashSpec.stackNeed allocOps.mallocStackNeed allocOps.freeStackNeed
  have hExtSnd := rt24Ext_sound entryRep hash hasherPtr HasherEnv allocOps hashSpec.stackNeed
    halloc_ctx hashSpec.hash_one_ok hno_alloc halloc_tgt hdealloc_tgt hmemset hmemmove
  have hLinked := rt24_linked entryRep hash hasherPtr HasherEnv allocOps hashSpec.stackNeed
    hCode hVen hUndef0 hUndef1 hUndef2 hUndef3 hUndef4 hUndef5 hExtSnd
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] =>
            ⌜x0 = tablePtr ∧ x1 = additional ∧ x2 = hasherPtr ∧ x3 = 1#64 ∧
              ReserveRehashBudgetOk 24 allocOps st additional.toNat b⌝ ∗
            RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st ∗
            allocOps.Pool b ∗ HasherEnv
        | _ => ⌜False⌝
      post := fun _ _ =>
        (rawTableReserveRehash24CallSpec entryRep hash allocOps hasherPtr HasherEnv
          hashSpec.stackNeed tablePtr additional st b).post default default }
  have hFn := fnSpecAt_of_wpProgCall hLinked
    (tp := 0#64) (sym := rt24SelfSym) (ccId := 0) (cc := aapcs64CallConv 4 1 0 0 false)
    (sig := CallSig.c 4 1 (stackFn rt24SelfSym) .sysv) (spec := v4Spec)
    rfl rfl (by
      intro args
      dsimp only [v4Spec]
      split
      · rename_i x0 x1 x2 x3
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hbud⟩ => ?_
        subst x0; subst x1; subst x2; subst x3
        refine rt24_wp_body (rt24Ext_calls entryRep hash hasherPtr HasherEnv allocOps plCanon)
          hmove hbud fun st' h1 h2 h3 h4 h5 h6 h7 h8 => ?_
        refine Entails.trans ?_ (sepExists_intro _ st')
        exact pure_sepConj_intro_left ⟨h2, h3, h4, h5, h6, h7, h8⟩ Entails.rfl
      · rw [← sepConj_emp ⌜False⌝]
        exact pure_sepConj_elim_left False.elim)
  refine abiCallOk_of_fnSpecAt_c (nArgs := 4) (nRets := 1) (sn := stackFn rt24SelfSym)
    rfl ?_ (fun rb => ?_) (fun rb rb' => ?_) hFn
  · change 128 + Nat.max hashSpec.stackNeed (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed) ≤
      192 + Nat.max hashSpec.stackNeed (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed)
    omega
  · dsimp only [V4CallSpec.toCallSpec, rawTableReserveRehash24CallSpec, aapcs64GprVals, List.map, v4Spec]
    exact Entails.rfl
  · dsimp only [V4CallSpec.toCallSpec, rawTableReserveRehash24CallSpec, aapcs64GprVals, List.map, v4Spec]
    exact Entails.rfl

end PrivateV5

/-! ## 3. Public `AbiCallOk`, V2 `FnSpecAt`, & `SwissTableAt` Exports -/

public section

/-- Placement-generic `AbiCallOk` for any binary atom matching `isRawTableReserveRehash24CallAtom`
    (`elemSize = 24`, `ctrlAlign = 8`, direct `bl hash_one`), polymorphic over `(K, V)`,
    `SplitEntryRep24`, `RawTableAllocOps`, and `RawTableHashOneSpec`, with general
    `AtomVeneersLoaded atom pl`. -/
theorem raw_table_reserve_rehash_24_call_atom_ok {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hmove : SplitEntryRep24 K V entryRep)
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash24CallTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash24CallAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (hashSpec : RawTableHashOneSpec K V onExit entryRep hash hasherPtr HasherEnv
      (pl.resolveTarget targets.hashOne 0) ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableReserveRehash24CallSpec entryRep hash allocOps hasherPtr HasherEnv
        hashSpec.stackNeed tablePtr additional st b) := by
  let plCanon := pullPlacementTarget pl rawTableReserveRehash24CallCanonId atom.id targets.symMap
  have hSymAddr : ∀ s : String, plCanon.symAddr s = pl.resolveTarget (targets.symMap s) 0 := by
    intro s
    rw [pullPlacementTarget_symAddr]
    simp [LinkPlacement.resolveTarget]
  have hEntry : plCanon.atomAddr rawTableReserveRehash24CallCanonId = pl.atomAddr atom.id :=
    pullPlacementTarget_atomAddr_self pl rawTableReserveRehash24CallCanonId atom.id targets.symMap
  rw [← hEntry]
  refine raw_table_reserve_rehash_24_call_canon_ok entryRep hash hmove allocOps hasherPtr HasherEnv
    { stackNeed := hashSpec.stackNeed
      hash_one_ok := fun elemPtr k v => by
        rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymHashOne] using hashSpec.hash_one_ok elemPtr k v }
    (Entails.trans hcode (codeAtomLoaded_of_isRawTableReserveRehash24CallAtom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isRawTableReserveRehash24CallAtom hmatch))
    rfl rfl rfl rfl rfl rfl
    halloc_ctx
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymNoAllocShim, rtSymHashOne] using hno_alloc_tgt)
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using halloc_tgt)
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymDealloc, rtSymMemset, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using hdealloc_tgt)
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymMemset, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using hmemset)
    (fun dstBs srcBs => by
      rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymMemmove, rtSymDealloc, rtSymMemset, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using hmemmove dstBs srcBs)
    tablePtr additional st b

/-- Convenience wrapper for `raw_table_reserve_rehash_24_call_atom_ok` with explicit
    per-site `pl.veneerAt atom.id off = none` hypotheses. -/
theorem raw_table_reserve_rehash_24_call_atom_ok_no_veneers {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hmove : SplitEntryRep24 K V entryRep)
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash24CallTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash24CallAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (he0 : pl.veneerAt atom.id 0x0e0 = none)
    (h2cc : pl.veneerAt atom.id 0x2cc = none)
    (h2d8 : pl.veneerAt atom.id 0x2d8 = none)
    (h30c : pl.veneerAt atom.id 0x30c = none)
    (h378 : pl.veneerAt atom.id 0x378 = none)
    (h430 : pl.veneerAt atom.id 0x430 = none)
    (h470 : pl.veneerAt atom.id 0x470 = none)
    (h484 : pl.veneerAt atom.id 0x484 = none)
    (h4b4 : pl.veneerAt atom.id 0x4b4 = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (hashSpec : RawTableHashOneSpec K V onExit entryRep hash hasherPtr HasherEnv
      (pl.resolveTarget targets.hashOne 0) ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableReserveRehash24CallSpec entryRep hash allocOps hasherPtr HasherEnv
        hashSpec.stackNeed tablePtr additional st b) := by
  let plCanon := pullPlacementTarget pl rawTableReserveRehash24CallCanonId atom.id targets.symMap
  have hSymAddr : ∀ s : String, plCanon.symAddr s = pl.resolveTarget (targets.symMap s) 0 := by
    intro s
    rw [pullPlacementTarget_symAddr]
    simp [LinkPlacement.resolveTarget]
  have hEntry : plCanon.atomAddr rawTableReserveRehash24CallCanonId = pl.atomAddr atom.id :=
    pullPlacementTarget_atomAddr_self pl rawTableReserveRehash24CallCanonId atom.id targets.symMap
  rw [← hEntry]
  refine raw_table_reserve_rehash_24_call_canon_ok entryRep hash hmove allocOps hasherPtr HasherEnv
    { stackNeed := hashSpec.stackNeed
      hash_one_ok := fun elemPtr k v => by
        rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymHashOne] using hashSpec.hash_one_ok elemPtr k v }
    (Entails.trans hcode (codeAtomLoaded_of_isRawTableReserveRehash24CallAtom hmatch))
    (atomVeneersLoaded_of_rawTableReserveRehash24Call_no_veneers ctx he0 h2cc h2d8 h30c h378 h430 h470 h484 h4b4)
    rfl rfl rfl rfl rfl rfl
    halloc_ctx
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymNoAllocShim, rtSymHashOne] using hno_alloc_tgt)
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using halloc_tgt)
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymDealloc, rtSymMemset, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using hdealloc_tgt)
    (by rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymMemset, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using hmemset)
    (fun dstBs srcBs => by
      rw [hSymAddr]; simpa [RawTableReserveRehash24CallTargets.symMap, rtSymMemmove, rtSymDealloc, rtSymMemset, rtSymAlloc, rtSymNoAllocShim, rtSymHashOne] using hmemmove dstBs srcBs)
    tablePtr additional st b

/-- V2 `FnSpecAt` export for `raw_table_reserve_rehash_24_call_atom_ok` under
    `rawTableReserveRehash24CallCallSpec`. -/
theorem raw_table_reserve_rehash_24_call_fnSpecAt {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hmove : SplitEntryRep24 K V entryRep)
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash24CallTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash24CallAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (hashSpec : RawTableHashOneSpec K V onExit entryRep hash hasherPtr HasherEnv
      (pl.resolveTarget targets.hashOne 0) ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64) (st : SwissTableState K V) (b : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (rawTableReserveRehash24CallCallSpec entryRep hash allocOps hasherPtr HasherEnv
        hashSpec.stackNeed tablePtr additional st b) := by
  refine fnSpecAt_of_abiCallOk <| AbiCallOk.conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (raw_table_reserve_rehash_24_call_atom_ok entryRep hash hmove allocOps targets atom hmatch
      hcode hven halloc_ctx hasherPtr HasherEnv hashSpec hno_alloc_tgt halloc_tgt hdealloc_tgt
      hmemset hmemmove tablePtr additional st b)

/-- Direct `SwissTableAt` lift of `raw_table_reserve_rehash_24_call_atom_ok` for non-empty
    tables: consumes `rawTableHdrOwn ∗ SwissTableAt` and returns updated `rawTableHdrOwn ∗ SwissTableAt`
    with zero tombstones, preserved key-value bindings, `additional.toNat ≤ st'.growthLeft`,
    and preserved `HasherEnv`. -/
theorem raw_table_reserve_rehash_24_call_swiss_ok {K V B : Type} [DecidableEq K]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (hmove : SplitEntryRep24 K V entryRep)
    (allocOps : RawTableAllocOps B onExit pl)
    (targets : RawTableReserveRehash24CallTargets) (atom : CodeAtom)
    (hmatch : isRawTableReserveRehash24CallAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hasherPtr : BitVec 64) (HasherEnv : SepProp)
    (hashSpec : RawTableHashOneSpec K V onExit entryRep hash hasherPtr HasherEnv
      (pl.resolveTarget targets.hashOne 0) ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx (memmoveSpec .full dstBs srcBs))
    (tablePtr additional : BitVec 64) (h : RawTableHdr) (st : SwissTableState K V) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 192 + Nat.max hashSpec.stackNeed
          (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed)
        pre := fun rb =>
          ⌜rb.x0 = tablePtr ∧ rb.x1 = additional ∧ rb.x2 = hasherPtr ∧ rb.x3 = 1#64 ∧
            tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
            st.entries ≠ [] ∧ st.Inv hash ∧
            h.bucketMask = BitVec.ofNat 64 (st.buckets - 1) ∧
            h.growthLeft.toNat = st.growthLeft ∧ h.items.toNat = st.items ∧
            allocOps.ValidAlloc (h.ctrl - BitVec.ofNat 64 (24 * st.buckets))
              (tableAllocBytes 24 8 st.buckets) ∧
            ReserveRehashBudgetOk 24 allocOps st additional.toNat b⌝ ∗
          rawTableHdrOwn tablePtr .full h ∗
          SwissTableAt allocOps.Block 24 8 hash entryRep h.ctrl st ∗
          allocOps.Pool b ∗ HasherEnv
        post := fun _ _ =>
          ∃ₛ st' : SwissTableState K V, ∃ₛ h' : RawTableHdr,
            ⌜st'.entries ≠ [] ∧ st'.Inv hash ∧ additional.toNat ≤ st'.growthLeft ∧
              st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
              st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
              h'.bucketMask = BitVec.ofNat 64 (st'.buckets - 1) ∧
              h'.growthLeft.toNat = st'.growthLeft ∧ h'.items.toNat = st'.items ∧
              allocOps.ValidAlloc (h'.ctrl - BitVec.ofNat 64 (24 * st'.buckets))
                (tableAllocBytes 24 8 st'.buckets) ∧
              (∀ k : K, lookupKey k st'.entries = lookupKey k st.entries) ∧
              (∀ (k : K) (v : V),
                (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
                  (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
            rawTableHdrOwn tablePtr .full h' ∗
            SwissTableAt allocOps.Block 24 8 hash entryRep h'.ctrl st' ∗
            allocOps.Pool (reserveRehashAfterPool 24 allocOps st additional.toNat b) ∗
            HasherEnv } := by
  have hok := raw_table_reserve_rehash_24_call_atom_ok entryRep hash hmove allocOps targets atom
    hmatch hcode hven halloc_ctx hasherPtr HasherEnv hashSpec hno_alloc_tgt halloc_tgt hdealloc_tgt
    hmemset hmemmove tablePtr additional st b
  refine AbiCallOk.conseq
    (spec := rawTableReserveRehash24CallSpec entryRep hash allocOps hasherPtr HasherEnv
      hashSpec.stackNeed tablePtr additional st b)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [rawTableReserveRehash24CallSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hne0, hal, hbd, hne, hinv, hmask, hgl, hit, hva, hbud⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hbud⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (rawTableHdrOwn tablePtr .full h ∗
       SwissTableAt allocOps.Block 24 8 hash entryRep h.ctrl st) ∗
      (allocOps.Pool b ∗ HasherEnv)) ?_
    refine sepConj_mono_left _ ?_
    unfold RawTableAt
    refine Entails.trans ?_ (sepExists_intro _ h)
    refine pure_sepConj_intro_left ⟨hne0, hal, hbd, hgl, hit, hinv⟩ ?_
    refine sepConj_mono_right _ ?_
    exact swissTableAt_to_rawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block
      h st hne ⟨3 * st.buckets, by omega⟩ hmask hva
  · dsimp only [rawTableReserveRehash24CallSpec]
    refine sepExists_elim fun st' => ?_
    refine pure_sepConj_elim_left fun ⟨hne', haddLe, hdel0, hit', hgl', hlook, hkv⟩ => ?_
    unfold RawTableAt
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun h' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, _, _, hgl'Eq, hit'Eq, hinv'⟩ => ?_
    have hemptyF : st'.entries.isEmpty = false := by cases he : st'.entries <;> simp [he] at hne' ⊢
    refine Entails.trans (by sep_perm : _ ⊢
      RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block h' st'.entries ∗
      (rawTableHdrOwn tablePtr .full h' ∗
       allocOps.Pool (reserveRehashAfterPool 24 allocOps st additional.toNat b) ∗ HasherEnv)) ?_
    -- Extract `h'.bucketMask` and `allocOps.ValidAlloc` from `RawTableBackingAt` before converting to `SwissTableAt`.
    have hbackToSwiss :
        RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block h' st'.entries ⊢
        ⌜h'.bucketMask = BitVec.ofNat 64 (st'.buckets - 1) ∧
          allocOps.ValidAlloc (h'.ctrl - BitVec.ofNat 64 (24 * st'.buckets))
            (tableAllocBytes 24 8 st'.buckets)⌝ ∗
        SwissTableAt allocOps.Block 24 8 hash entryRep h'.ctrl st' := by
      unfold RawTableBackingAt
      rw [hemptyF]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine pure_sepConj_elim_left fun ⟨hm, hva', hctrl'⟩ => ?_
      refine pure_sepConj_intro_left ⟨hm, hva'⟩ ?_
      refine Entails.trans ?_
        (rawTableBackingAt_to_swissTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block
          h' st' allocOps.validAlloc_basic hinv' hne' (by omega) ⟨3 * st'.buckets, by omega⟩)
      unfold RawTableBackingAt
      rw [hemptyF]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hm, hva', hctrl'⟩ Entails.rfl
    refine Entails.trans (sepConj_mono_left _ hbackToSwiss) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hm', hva'⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ h')
    refine pure_sepConj_intro_left ⟨hne', hinv', haddLe, hdel0, hit', hgl', hm', hgl'Eq,
      by omega, hva', hlook, hkv⟩ ?_
    sep_perm

end

end VerifiedLibraries.RustStd.Collections
