/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.Leaves
public import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
public import VerifiedLibraries.MallocngX86.Proofs.Calloc

import ProofLib.X86.Sep.Tactics

/-!
# Compositional Allocator Interface & Combinators (`VerifiedLibraries.MallocngX86.Proofs.Iface`)

Provides downstream-ready combinators over `MallocngX86Iface` and `MallocngX86OomIface`:
1. `reclaim_ptsTo`, `reclaim_vec_prefix`, `free_init_of_free_fnSpecAt`: buffer-reclamation laws
   bridging initialized `ptsTo` / `Vec`-shaped buffers to `freeFnSpec`;
2. `calloc_of_malloc_weak_allzerop_fnSpecAt`: composes V5 cert-backed `calloc` (`Calloc.lean`)
   with `weak_allzerop_fnSpecAt` (`Leaves.lean`) over any standard `mallocFnSpec` + `memset`;
3. Context-lifting helpers (`*_ok_in_ctx`) and `MallocngX86Iface.toOomIface`;
4. `MallocngX86Iface.ofCoreImpl`: constructs a full `MallocngX86Iface` (and `MallocngX86OomIface`)
   by wiring our verified `malloc`/`free`/`realloc` trampolines, `free(NULL)`,
   `malloc_usable_size(NULL)`, and `calloc` around the core internal allocator implementations.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Buffer Reclamation & `freeInitFnSpec` Derivation -/

/-- Reclaim an initialized byte buffer `ptsTo ptr .full bs` into `ptsToUninit ptr req`. -/
public theorem reclaim_ptsTo {block : BitVec 64 → Nat → X86.SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat} (hlen : bs.length = req) :
    (X86.ptsTo ptr .full bs ∗ block ptr req) ⊢ |==> (X86.ptsToUninit ptr req ∗ block ptr req) := by
  subst hlen
  exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit ptr bs))
    (X86.bupd_frame_r _ _)

/-- Reclaim a `Vec`-shaped buffer (`bs` initialized prefix + `req - bs.length` uninit tail)
    into contiguous `ptsToUninit ptr req`. -/
public theorem reclaim_vec_prefix {block : BitVec 64 → Nat → X86.SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat}
    (hle : bs.length ≤ req) (hbound : req ≤ 2 ^ 64) :
    (X86.ptsTo ptr .full bs ∗
     X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
     block ptr req) ⊢
    |==> (X86.ptsToUninit ptr req ∗ block ptr req) := by
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit ptr bs)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  have hSum : bs.length + (req - bs.length) = req := by omega
  have hMerge :
      (X86.ptsToUninit ptr bs.length ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length)) =
      X86.ptsToUninit ptr req := by
    rw [← X86.ptsToUninit_add (by omega), hSum]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit ptr bs.length ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length)) ∗ block ptr req)) ?_
  rw [hMerge]
  exact X86.Entails.rfl

/-- Derive `freeInitFnSpec` (freeing initialized bytes `bs`) directly from `freeFnSpec`. -/
public theorem free_init_of_free_fnSpecAt {cfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {heap : Nat → Nat → X86.SepProp} {block : BitVec 64 → Nat → X86.SepProp}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {physAvail slotsAvail stackNeed : Nat}
    (hFree : FnSpecAt cfg addr ctx (freeFnSpec heap block ptr bs.length physAvail slotsAvail stackNeed)) :
    FnSpecAt cfg addr ctx (freeInitFnSpec heap block ptr bs physAvail slotsAvail stackNeed) := by
  have hBupd := FnSpecAt.bupd_pre hFree
  refine FnSpec.weaken (s := { freeFnSpec heap block ptr bs.length physAvail slotsAvail stackNeed with
      spec := { (freeFnSpec heap block ptr bs.length physAvail slotsAvail stackNeed).spec with
        pre := fun args =>
          |==> (freeFnSpec heap block ptr bs.length physAvail slotsAvail stackNeed).spec.pre args } })
    (Nat.le_refl stackNeed) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hBupd
  dsimp only [freeInitFnSpec, freeFnSpec]
  cases args with
  | nil => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
  | cons a0 rest =>
    cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        refine X86.pure_sepConj_elim_left fun hEq => ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit ptr bs)) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        exact X86.pure_sepConj_intro_left hEq X86.Entails.rfl
      | w8 | w16 | w32 => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
    | _ => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)

/-! ## 2. `calloc` Composed With Standard `malloc` + Weak `__malloc_allzerop` -/

/-- Lift a standard `mallocFnSpec` into `mallocCalleeForCallocFnSpec` tagging every returned block
    with `⌜isZero = false⌝`. -/
public theorem mallocCalleeForCalloc_of_mallocFnSpec {cfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {heap : Nat → Nat → X86.SepProp} {block : BitVec 64 → Nat → X86.SepProp}
    {physAvail slotsAvail stackNeed maxReq : Nat}
    (hMalloc : FnSpecAt cfg addr ctx (mallocFnSpec heap block physAvail slotsAvail stackNeed maxReq)) :
    FnSpecAt cfg addr ctx
      (mallocCalleeForCallocFnSpec heap (fun p r b => ⌜b = false⌝ ∗ block p r)
        physAvail slotsAvail stackNeed maxReq) := by
  refine FnSpec.weaken (Nat.le_refl stackNeed) (fun _ => X86.Entails.rfl) (fun args rets => ?_) hMalloc
  dsimp only [mallocFnSpec, mallocCalleeForCallocFnSpec]
  cases args with
  | nil => exact X86.Entails.rfl
  | cons a0 _ =>
    cases a0 with
    | int w0 reqBv =>
      cases w0 with
      | w64 =>
        cases rets with
        | nil => exact X86.Entails.rfl
        | cons r0 rs =>
          cases rs with
          | nil =>
            cases r0 with
            | int wr ptr =>
              cases wr with
              | w64 =>
                refine X86.Entails.trans ?_
                  (X86.sepExists_intro (fun isZero : Bool =>
                    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                      ptr.toNat + reqBv.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
                      ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
                    (if isZero then X86.ptsTo ptr .full (List.replicate reqBv.toNat 0#8)
                     else X86.ptsToUninit ptr reqBv.toNat) ∗
                    (⌜isZero = false⌝ ∗ block ptr reqBv.toNat) ∗
                    heap (physAvail - Pure.mallocPhysCost reqBv.toNat)
                      (slotsAvail - Pure.mallocSlotsCost reqBv.toNat)) false)
                dsimp only
                refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
                refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ := (false = false)) rfl X86.Entails.rfl) ?_
                sep_perm
              | w8 | w16 | w32 => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl
      | w8 | w16 | w32 => exact X86.Entails.rfl
    | _ => exact X86.Entails.rfl

/-- Lift `weak_allzerop_fnSpecAt` (which unconditionally returns `0#64`) into `allzeropBoolFnSpec`
    for `isZero = false` with any framed resource `F`. -/
public theorem allzeropBool_false_of_weak {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hprog : cfg.prog = X86.Program.pureMem)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (ptr : BitVec 64) (F : X86.SepProp) (sn : Nat := 0) :
    FnSpecAt cfg (pl.atomAddr mallocng_calloc_malloc_allzeropAtomId) ctx
      (allzeropBoolFnSpec ptr false F sn) := by
  have hBase := FnSpecAt.mono_ctx hCode (weak_allzerop_fnSpecAt (cfg := cfg) (pl := pl) hprog sn)
  have hFramed := FnSpec.frame F hBase
  refine FnSpec.weaken (Nat.le_refl sn) (fun args => ?_) (fun args rets => ?_) hFramed
  · dsimp only [FnSpec.withFrame, allzeropBoolFnSpec, weakAllzeropFnSpec]
    cases args with
    | nil => exact X86.pure_elim False.elim
    | cons a0 _ =>
      cases a0 with
      | int w0 p =>
        cases w0 with
        | w64 =>
          refine X86.pure_sepConj_elim_left fun _ => ?_
          rw [X86.emp_sepConj]
          exact X86.Entails.rfl
        | w8 | w16 | w32 => exact X86.pure_elim False.elim
      | _ => exact X86.pure_elim False.elim
  · dsimp only [FnSpec.withFrame, allzeropBoolFnSpec, weakAllzeropFnSpec]
    refine X86.pure_sepConj_elim_left fun hEq => ?_
    subst hEq
    exact X86.pure_sepConj_intro_left (by decide) X86.Entails.rfl

/-- Full-range verified `calloc(nmemb, size)` composed directly with any standard `mallocFnSpec`,
    `memsetUninitFnSpec`, and the weak `__malloc_allzerop` stub (`Leaves.lean`). -/
public theorem calloc_of_malloc_weak_allzerop_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {heap : Nat → Nat → X86.SepProp} {block : BitVec 64 → Nat → X86.SepProp}
    {physAvail slotsAvail mallocStackNeed maxReq : Nat} {qRep : Dfrac}
    (hprog : runCfg.prog = X86.Program.pureMem)
    (hCode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hWeakCode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hMalloc : FnSpecAt runCfg (pl.symAddr "malloc") ctx
      (mallocFnSpec heap block physAvail slotsAvail mallocStackNeed maxReq))
    (hMemset : ∀ dst len, FnSpecAt runCfg (pl.symAddr "memset") ctx
      (memsetUninitFnSpec dst 0#8 len)) :
    FnSpecAt runCfg (pl.atomAddr callocAtomId) ctx
      (callocFnSpec heap block physAvail slotsAvail (mallocStackNeed + 32) maxReq) := by
  have hNoExt : ∀ addr, runCfg.prog.externAt? addr = none := fun addr => by
    rw [hprog]; rfl
  have hCal := calloc_of_malloc_allzerop_fnSpecAt
    (runCfg := runCfg) (pl := pl) (ctx := ctx)
    (heap := heap) (block := fun p r b => ⌜b = false⌝ ∗ block p r) (blockOut := block)
    (physAvail := physAvail) (slotsAvail := slotsAvail)
    (mallocStackNeed := mallocStackNeed) (allzeropStackNeed := 0) (maxReq := maxReq)
    (qRep := qRep)
    hNoExt hCode hRep hMallocDef hMemsetDef hErrnoDef hAllzeropDef hRepDef
    (mallocCalleeForCalloc_of_mallocFnSpec hMalloc)
    hMemset
    (fun ptr req isZero phys' slots' => by
      rw [hSymWeak]
      cases isZero with
      | false =>
        exact allzeropBool_false_of_weak hprog hWeakCode ptr _ 0
      | true =>
        have hFalseSpec := FnSpec.frame (⌜False⌝ : X86.SepProp)
          (FnSpecAt.mono_ctx hWeakCode (weak_allzerop_fnSpecAt (cfg := runCfg) (pl := pl) hprog 0))
        refine FnSpec.weaken (Nat.le_refl 0) (fun args => ?_) (fun _ _ => ?_) hFalseSpec
        · dsimp only [FnSpec.withFrame, allzeropBoolFnSpec, weakAllzeropFnSpec]
          cases args with
          | nil => exact X86.pure_elim False.elim
          | cons a0 _ =>
            cases a0 with
            | int w0 p =>
              cases w0 with
              | w64 =>
                refine X86.pure_sepConj_elim_left fun _ => ?_
                refine X86.Entails.trans (by sep_perm :
                  ((⌜true = false⌝ ∗ block ptr req) ∗ heap phys' slots') ⊢
                  (⌜true = false⌝ ∗ (block ptr req ∗ heap phys' slots'))) ?_
                exact X86.pure_sepConj_elim_left (by intro h; cases h)
              | w8 | w16 | w32 => exact X86.pure_elim False.elim
            | _ => exact X86.pure_elim False.elim
        · dsimp only [FnSpec.withFrame]
          rw [X86.sepConj_comm]
          exact X86.pure_sepConj_elim_left False.elim)
    (fun _ _ _ => X86.sepConj_elim_right _ _)
  simpa [Nat.max_eq_left (Nat.zero_le _)] using hCal

/-! ## 3. Context-Lifting Helpers & `.oomAllowed` Projection (`MallocngX86Iface`) -/

namespace MallocngX86Iface

/-- Lift `malloc_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem malloc_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "malloc") ctx
      (mallocFnSpec m.Heap m.Block physAvail slotsAvail m.stackNeed m.maxReq) :=
  FnSpecAt.mono_ctx hctx (m.malloc_ok physAvail slotsAvail)

/-- Lift `malloc_zero_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem malloc_zero_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "malloc") ctx
      (mallocZeroFnSpec m.Heap m.Block physAvail slotsAvail m.stackNeed) :=
  FnSpecAt.mono_ctx hctx (m.malloc_zero_ok physAvail slotsAvail)

/-- Lift `free_null_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem free_null_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx) :
    FnSpecAt cfg (pl.symAddr "free") ctx (freeNullFnSpec m.stackNeed) :=
  FnSpecAt.mono_ctx hctx m.free_null_ok

/-- Lift `free_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem free_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "free") ctx
      (freeFnSpec m.Heap m.Block ptr req physAvail slotsAvail m.stackNeed) :=
  FnSpecAt.mono_ctx hctx (m.free_ok ptr req physAvail slotsAvail)

/-- Lift initialized `freeInitFnSpec` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem free_init_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "free") ctx
      (freeInitFnSpec m.Heap m.Block ptr bs physAvail slotsAvail m.stackNeed) :=
  free_init_of_free_fnSpecAt (m.free_ok_in_ctx hctx ptr bs.length physAvail slotsAvail)

/-- Lift `realloc_null_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem realloc_null_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "realloc") ctx
      (reallocNullFnSpec m.Heap m.Block physAvail slotsAvail m.stackNeed m.maxReq) :=
  FnSpecAt.mono_ctx hctx (m.realloc_null_ok physAvail slotsAvail)

/-- Lift `realloc_grow_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem realloc_grow_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "realloc") ctx
      (reallocGrowFnSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail m.stackNeed m.maxReq) :=
  FnSpecAt.mono_ctx hctx (m.realloc_grow_ok ptr bs oldReq physAvail slotsAvail)

private theorem heap_to_exists {H : Nat → Nat → X86.SepProp} (p s : Nat) :
    H p s ⊢ ∃ₛ p' s', H p' s' :=
  X86.Entails.trans
    (X86.sepExists_intro (fun s' => H p s') s)
    (X86.sepExists_intro (fun p' => ∃ₛ s', H p' s') p)

/-- Project any budgeted `MallocngX86Iface` down to a budget-free `MallocngX86OomIface`
    (`Heap := ∃ₛ p s, m.Heap p s`) by instantiating the existential budget to the headroom needed
    for each operation. -/
public def toOomIface {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    MallocngX86OomIface cfg pl where
  Ctx := m.Ctx
  ctx_pers := m.ctx_pers
  Heap := ∃ₛ p s, m.Heap p s
  Block := m.Block
  stackNeed := m.stackNeed
  maxReq := m.maxReq
  block_align := m.block_align
  malloc_ok := by
    refine FnSpec.weaken (Nat.le_refl m.stackNeed) (fun args => ?_) (fun args rets => ?_)
      (m.malloc_ok (Pure.mallocPhysCost m.maxReq) 32)
    · dsimp only [mallocFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 _ =>
        cases a0 with
        | int w0 reqBv =>
          cases w0 with
          | w64 => exact X86.sepConj_mono_right _ (hHeapInf _ _)
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
    · dsimp only [mallocFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 _ =>
        cases a0 with
        | int w0 reqBv =>
          cases w0 with
          | w64 =>
            cases rets with
            | nil => exact X86.Entails.rfl
            | cons r0 rs =>
              cases rs with
              | nil =>
                cases r0 with
                | int wr ptr =>
                  cases wr with
                  | w64 =>
                    exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                      (X86.sepConj_mono_right _ (heap_to_exists _ _)))
                  | w8 | w16 | w32 => exact X86.Entails.rfl
                | _ => exact X86.Entails.rfl
              | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
  malloc_zero_ok := by
    refine FnSpec.weaken (Nat.le_refl m.stackNeed) (fun args => ?_) (fun _ rets => ?_)
      (m.malloc_zero_ok (Pure.mallocPhysCost 1) 32)
    · dsimp only [mallocZeroFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 _ =>
        cases a0 with
        | int w0 _ =>
          cases w0 with
          | w64 => exact X86.sepConj_mono_right _ (hHeapInf _ _)
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
    · dsimp only [mallocZeroFnSpec]
      cases rets with
      | nil => exact X86.Entails.rfl
      | cons r0 rs =>
        cases rs with
        | nil =>
          cases r0 with
          | int wr _ =>
            cases wr with
            | w64 => exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (heap_to_exists _ _))
            | w8 | w16 | w32 => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
        | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl
  free_null_ok := m.free_null_ok
  free_ok := fun ptr req => by
    refine FnSpec.weaken (Nat.le_refl m.stackNeed) (fun args => ?_) (fun _ _ => ?_)
      (m.free_ok ptr req 0 0)
    · dsimp only [freeFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 _ =>
        cases a0 with
        | int w0 p =>
          cases w0 with
          | w64 =>
            exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hHeapInf 0 0)))
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
    · exact heap_to_exists _ _
  realloc_null_ok := by
    refine FnSpec.weaken (Nat.le_refl m.stackNeed) (fun args => ?_) (fun args rets => ?_)
      (m.realloc_null_ok (Pure.mallocPhysCost m.maxReq) 32)
    · dsimp only [reallocNullFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 r0 =>
        cases a0 with
        | int w0 ptr =>
          cases w0 with
          | w64 =>
            cases r0 with
            | nil => exact X86.Entails.rfl
            | cons a1 _ =>
              cases a1 with
              | int w1 reqBv =>
                cases w1 with
                | w64 => exact X86.sepConj_mono_right _ (hHeapInf _ _)
                | w8 | w16 | w32 => exact X86.Entails.rfl
              | _ => exact X86.Entails.rfl
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
    · dsimp only [reallocNullFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons _ r0 =>
        cases r0 with
        | nil => exact X86.Entails.rfl
        | cons a1 _ =>
          cases a1 with
          | int w1 reqBv =>
            cases w1 with
            | w64 =>
              cases rets with
              | nil => exact X86.Entails.rfl
              | cons r0 rs =>
                cases rs with
                | nil =>
                  cases r0 with
                  | int wr ptr =>
                    cases wr with
                    | w64 =>
                      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                        (X86.sepConj_mono_right _ (heap_to_exists _ _)))
                    | w8 | w16 | w32 => exact X86.Entails.rfl
                  | _ => exact X86.Entails.rfl
                | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl
            | w8 | w16 | w32 => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
  realloc_grow_ok := fun ptr bs oldReq => by
    refine FnSpec.weaken (Nat.le_refl m.stackNeed) (fun args => ?_) (fun args rets => ?_)
      (m.realloc_grow_ok ptr bs oldReq (Pure.reallocPhysCost m.maxReq) 32)
    · dsimp only [reallocGrowFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 r0 =>
        cases a0 with
        | int w0 p =>
          cases w0 with
          | w64 =>
            cases r0 with
            | nil => exact X86.Entails.rfl
            | cons a1 _ =>
              cases a1 with
              | int w1 newReqBv =>
                cases w1 with
                | w64 =>
                  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hHeapInf _ _))))
                | w8 | w16 | w32 => exact X86.Entails.rfl
              | _ => exact X86.Entails.rfl
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
    · dsimp only [reallocGrowFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons _ r0 =>
        cases r0 with
        | nil => exact X86.Entails.rfl
        | cons a1 _ =>
          cases a1 with
          | int w1 newReqBv =>
            cases w1 with
            | w64 =>
              cases rets with
              | nil => exact X86.Entails.rfl
              | cons r0 rs =>
                cases rs with
                | nil =>
                  cases r0 with
                  | int wr newPtr =>
                    cases wr with
                    | w64 =>
                      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (heap_to_exists _ _))))
                    | w8 | w16 | w32 => exact X86.Entails.rfl
                  | _ => exact X86.Entails.rfl
                | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl
            | w8 | w16 | w32 => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl

@[simp] public theorem toOomIface_Ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    (m.toOomIface hHeapInf).Ctx = m.Ctx := by rfl

@[simp] public theorem toOomIface_Heap {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    (m.toOomIface hHeapInf).Heap = (∃ₛ p s, m.Heap p s) := by rfl

@[simp] public theorem toOomIface_Block {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    (m.toOomIface hHeapInf).Block = m.Block := by rfl

@[simp] public theorem toOomIface_stackNeed {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    (m.toOomIface hHeapInf).stackNeed = m.stackNeed := by rfl

@[simp] public theorem toOomIface_maxReq {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86Iface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    (m.toOomIface hHeapInf).maxReq = m.maxReq := by rfl

/-! ## 4. Compositional `MallocngX86Iface` & `MallocngX86ExtIface` Constructors -/

/-- Assemble a core `MallocngX86Iface` (`malloc`, `malloc(0)`, `free(NULL)`, `free`,
    `realloc(NULL)`, `realloc` growth) from the verified core internal implementations
    (`__libc_malloc_impl`, `__libc_free`, `__libc_realloc`) using ONLY `MallocngX86Placement`
    and `MallocngX86CoreLoadedAtoms` (zero `calloc` / `aligned_alloc` / `malloc_usable_size` /
    `__malloc_allzerop` / `__malloc_replaced` / `memset` dependencies). -/
public def ofCore {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hPl : MallocngX86Placement pl)
    (hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq)) :
    MallocngX86Iface cfg pl :=
  have hMallocCode : Ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    X86.Entails.trans hCore (X86.sepConj_elim_left _ _)
  have hFreeCode : Ctx ⊢ CodeAtomLoaded freeAtom pl :=
    X86.Entails.trans hCore
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))))
  have hLibcFreeCode : Ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    X86.Entails.trans hCore
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))))
  have hReallocCode : Ctx ⊢ CodeAtomLoaded reallocAtom pl :=
    X86.Entails.trans hCore
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.trans (X86.sepConj_elim_right _ _)
                  (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))))))
  { Ctx := Ctx
    ctx_pers := inferInstance
    Heap := Heap
    Block := Block
    stackNeed := coreStack
    maxReq := maxReq
    heap_mono := hHeapMono
    block_align := hBlockAlign
    malloc_ok := fun p s => by
      rw [hPl.sym_malloc]
      exact malloc_of_libc_malloc_impl_fnSpecAt hprog hImplWeak hMallocCode (hImplMalloc p s)
    malloc_zero_ok := fun p s => by
      rw [hPl.sym_malloc]
      exact malloc_of_libc_malloc_impl_fnSpecAt hprog hImplWeak hMallocCode (hImplMallocZero p s)
    free_null_ok := by
      rw [hPl.sym_free]
      refine free_of_libc_free_fnSpecAt hprog hFreeCode ?_
      rw [hPl.sym_libc_free]
      exact FnSpecAt.mono_ctx hLibcFreeCode (libc_free_null_fnSpecAt hprog coreStack)
    free_ok := fun ptr req p s => by
      rw [hPl.sym_free]
      exact free_of_libc_free_fnSpecAt hprog hFreeCode (hImplFree ptr req p s)
    realloc_null_ok := fun p s => by
      rw [hPl.sym_realloc]
      exact realloc_of_libc_realloc_fnSpecAt hprog hReallocCode (hImplReallocNull p s)
    realloc_grow_ok := fun ptr bs oldReq p s => by
      rw [hPl.sym_realloc]
      exact realloc_of_libc_realloc_fnSpecAt hprog hReallocCode (hImplReallocGrow ptr bs oldReq p s) }

@[simp] public theorem ofCore_Ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86Placement pl)
    (hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq)) :
    (ofCore hprog hPl hCore hImplWeak hHeapMono hBlockAlign
      hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow).Ctx = Ctx := by rfl

@[simp] public theorem ofCore_Heap {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86Placement pl)
    (hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq)) :
    (ofCore hprog hPl hCore hImplWeak hHeapMono hBlockAlign
      hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow).Heap = Heap := by rfl

@[simp] public theorem ofCore_Block {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86Placement pl)
    (hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq)) :
    (ofCore hprog hPl hCore hImplWeak hHeapMono hBlockAlign
      hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow).Block = Block := by rfl

@[simp] public theorem ofCore_stackNeed {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86Placement pl)
    (hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq)) :
    (ofCore hprog hPl hCore hImplWeak hHeapMono hBlockAlign
      hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow).stackNeed = coreStack := by rfl

@[simp] public theorem ofCore_maxReq {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86Placement pl)
    (hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq)) :
    (ofCore hprog hPl hCore hImplWeak hHeapMono hBlockAlign
      hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow).maxReq = maxReq := by rfl

end MallocngX86Iface

namespace MallocngX86ExtIface

/-- Lift `calloc_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem calloc_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86ExtIface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "calloc") ctx
      (callocFnSpec m.Heap m.Block physAvail slotsAvail m.stackNeed m.maxReq) :=
  FnSpecAt.mono_ctx hctx (m.calloc_ok physAvail slotsAvail)

/-- Lift `aligned_alloc_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem aligned_alloc_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86ExtIface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "aligned_alloc") ctx
      (alignedAllocFnSpec m.Heap m.Block physAvail slotsAvail m.stackNeed m.maxReq) :=
  FnSpecAt.mono_ctx hctx (m.aligned_alloc_ok physAvail slotsAvail)

/-- Lift `malloc_usable_size_null_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem malloc_usable_size_null_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86ExtIface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx) :
    FnSpecAt cfg (pl.symAddr "malloc_usable_size") ctx (mallocUsableSizeNullFnSpec m.stackNeed) :=
  FnSpecAt.mono_ctx hctx m.malloc_usable_size_null_ok

/-- Lift `malloc_usable_size_ok` into any stronger persistent context `ctx ⊢ m.Ctx`. -/
public theorem malloc_usable_size_ok_in_ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86ExtIface cfg pl) {ctx : X86.SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    FnSpecAt cfg (pl.symAddr "malloc_usable_size") ctx
      (mallocUsableSizeFnSpec m.Heap m.Block ptr req physAvail slotsAvail m.stackNeed) :=
  FnSpecAt.mono_ctx hctx (m.malloc_usable_size_ok ptr req physAvail slotsAvail)

private theorem heap_to_exists {H : Nat → Nat → X86.SepProp} (p s : Nat) :
    H p s ⊢ ∃ₛ p' s', H p' s' :=
  X86.Entails.trans
    (X86.sepExists_intro (fun s' => H p s') s)
    (X86.sepExists_intro (fun p' => ∃ₛ s', H p' s') p)

/-- Project any budgeted `MallocngX86ExtIface` down to a budget-free `MallocngX86ExtOomIface`. -/
public def toExtOomIface {cfg : X86.RunCfg} {pl : LinkPlacement}
    (m : MallocngX86ExtIface cfg pl)
    (hHeapInf : ∀ (p s : Nat), (∃ₛ p' s', m.Heap p' s') ⊢ m.Heap p s) :
    MallocngX86ExtOomIface cfg pl where
  toMallocngX86OomIface := m.toMallocngX86Iface.toOomIface hHeapInf
  malloc_usable_size_null_ok := m.malloc_usable_size_null_ok
  malloc_usable_size_ok := fun ptr req => by
    refine FnSpec.weaken (Nat.le_refl m.stackNeed) (fun args => ?_) (fun _ rets => ?_)
      (m.malloc_usable_size_ok ptr req 0 0)
    · dsimp only [mallocUsableSizeFnSpec]
      cases args with
      | nil => exact X86.Entails.rfl
      | cons a0 _ =>
        cases a0 with
        | int w0 _ =>
          cases w0 with
          | w64 => exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hHeapInf 0 0))
          | w8 | w16 | w32 => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
    · dsimp only [mallocUsableSizeFnSpec]
      cases rets with
      | nil => exact X86.Entails.rfl
      | cons r0 rs =>
        cases rs with
        | nil =>
          cases r0 with
          | int wr _ =>
            cases wr with
            | w64 =>
              exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (heap_to_exists _ _))
            | w8 | w16 | w32 => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
        | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl

/-- Assemble a complete `MallocngX86ExtIface` from the verified core internal implementations
    (`__libc_malloc_impl`, `__libc_free`, `__libc_realloc`, `aligned_alloc`, `malloc_usable_size`)
    by automatically wiring the verified machine-code wrappers (`malloc`, `free`, `realloc`,
    `free(NULL)`, `malloc_usable_size(NULL)`, and full-range `calloc` over `callocAtom`). -/
public def ofCoreImpl {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat} {qRep : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hPl : MallocngX86ExtPlacement pl)
    (hLoaded : Ctx ⊢ MallocngX86LoadedAtoms pl)
    (hWeakCode : Ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : Ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hMemset : ∀ dst len, FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst 0#8 len))
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq))
    (hAlignedAlloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
        (alignedAllocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hUsableSize : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
        (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail coreStack)) :
    MallocngX86ExtIface cfg pl :=
  let sn := coreStack + 32
  have hSnGe : coreStack ≤ sn := by omega
  have hCore : Ctx ⊢ MallocngX86CoreLoadedAtoms pl :=
    X86.Entails.trans hLoaded (X86.sepConj_elim_left _ _)
  have hCallocCode : Ctx ⊢ CodeAtomLoaded callocAtom pl :=
    X86.Entails.trans hLoaded
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))
  have hUsableCode : Ctx ⊢ CodeAtomLoaded malloc_usable_sizeAtom pl :=
    X86.Entails.trans hLoaded
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))))))
  let core : MallocngX86Iface cfg pl :=
    MallocngX86Iface.ofCore hprog hPl.toMallocngX86Placement hCore hImplWeak
      hHeapMono hBlockAlign hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow
  { Ctx := Ctx
    ctx_pers := inferInstance
    Heap := Heap
    Block := Block
    stackNeed := sn
    maxReq := maxReq
    heap_mono := hHeapMono
    block_align := hBlockAlign
    malloc_ok := fun p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) (core.malloc_ok p s)
    malloc_zero_ok := fun p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) (core.malloc_zero_ok p s)
    free_null_ok :=
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) core.free_null_ok
    free_ok := fun ptr req p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) (core.free_ok ptr req p s)
    realloc_null_ok := fun p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) (core.realloc_null_ok p s)
    realloc_grow_ok := fun ptr bs oldReq p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl)
        (core.realloc_grow_ok ptr bs oldReq p s)
    calloc_ok := fun p s => by
      rw [hPl.sym_calloc]
      exact calloc_of_malloc_weak_allzerop_fnSpecAt hprog hCallocCode hWeakCode hSymWeak hRep
        hMallocDef hMemsetDef hErrnoDef hAllzeropDef hRepDef (core.malloc_ok p s) hMemset
    aligned_alloc_ok := fun p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) (hAlignedAlloc p s)
    malloc_usable_size_null_ok := by
      rw [hPl.sym_malloc_usable_size]
      exact FnSpecAt.mono_ctx hUsableCode (malloc_usable_size_null_fnSpecAt hprog sn)
    malloc_usable_size_ok := fun ptr req p s =>
      FnSpec.weaken hSnGe (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl)
        (hUsableSize ptr req p s) }

@[simp] public theorem ofCoreImpl_Ctx {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat} {qRep : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86ExtPlacement pl)
    (hLoaded : Ctx ⊢ MallocngX86LoadedAtoms pl)
    (hWeakCode : Ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : Ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hMemset : ∀ dst len, FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst 0#8 len))
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq))
    (hAlignedAlloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
        (alignedAllocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hUsableSize : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
        (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail coreStack)) :
    (ofCoreImpl hprog hPl hLoaded hWeakCode hSymWeak hRep hImplWeak hMallocDef hMemsetDef
      hErrnoDef hAllzeropDef hRepDef hHeapMono hBlockAlign hMemset hImplMalloc hImplMallocZero
      hImplFree hImplReallocNull hImplReallocGrow hAlignedAlloc hUsableSize).Ctx = Ctx := by rfl

@[simp] public theorem ofCoreImpl_Heap {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat} {qRep : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86ExtPlacement pl)
    (hLoaded : Ctx ⊢ MallocngX86LoadedAtoms pl)
    (hWeakCode : Ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : Ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hMemset : ∀ dst len, FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst 0#8 len))
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq))
    (hAlignedAlloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
        (alignedAllocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hUsableSize : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
        (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail coreStack)) :
    (ofCoreImpl hprog hPl hLoaded hWeakCode hSymWeak hRep hImplWeak hMallocDef hMemsetDef
      hErrnoDef hAllzeropDef hRepDef hHeapMono hBlockAlign hMemset hImplMalloc hImplMallocZero
      hImplFree hImplReallocNull hImplReallocGrow hAlignedAlloc hUsableSize).Heap = Heap := by rfl

@[simp] public theorem ofCoreImpl_Block {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat} {qRep : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86ExtPlacement pl)
    (hLoaded : Ctx ⊢ MallocngX86LoadedAtoms pl)
    (hWeakCode : Ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : Ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hMemset : ∀ dst len, FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst 0#8 len))
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq))
    (hAlignedAlloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
        (alignedAllocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hUsableSize : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
        (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail coreStack)) :
    (ofCoreImpl hprog hPl hLoaded hWeakCode hSymWeak hRep hImplWeak hMallocDef hMemsetDef
      hErrnoDef hAllzeropDef hRepDef hHeapMono hBlockAlign hMemset hImplMalloc hImplMallocZero
      hImplFree hImplReallocNull hImplReallocGrow hAlignedAlloc hUsableSize).Block = Block := by rfl

@[simp] public theorem ofCoreImpl_stackNeed {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat} {qRep : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86ExtPlacement pl)
    (hLoaded : Ctx ⊢ MallocngX86LoadedAtoms pl)
    (hWeakCode : Ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : Ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hMemset : ∀ dst len, FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst 0#8 len))
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq))
    (hAlignedAlloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
        (alignedAllocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hUsableSize : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
        (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail coreStack)) :
    (ofCoreImpl hprog hPl hLoaded hWeakCode hSymWeak hRep hImplWeak hMallocDef hMemsetDef
      hErrnoDef hAllzeropDef hRepDef hHeapMono hBlockAlign hMemset hImplMalloc hImplMallocZero
      hImplFree hImplReallocNull hImplReallocGrow hAlignedAlloc hUsableSize).stackNeed =
      coreStack + 32 := by rfl

@[simp] public theorem ofCoreImpl_maxReq {cfg : X86.RunCfg} {pl : LinkPlacement}
    {Ctx : X86.SepProp} [X86.SepPersistent Ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {coreStack maxReq : Nat} {qRep : Dfrac}
    (hprog : cfg.prog = X86.Program.pureMem) (hPl : MallocngX86ExtPlacement pl)
    (hLoaded : Ctx ⊢ MallocngX86LoadedAtoms pl)
    (hWeakCode : Ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hSymWeak : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId)
    (hRep : Ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hImplWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hHeapMono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁)
    (hBlockAlign : ∀ (ptr : BitVec 64) (req : Nat),
      Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝)
    (hMemset : ∀ dst len, FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst 0#8 len))
    (hImplMalloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplMallocZero : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec Heap Block physAvail slotsAvail coreStack))
    (hImplFree : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec Heap Block ptr req physAvail slotsAvail coreStack))
    (hImplReallocNull : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hImplReallocGrow : ∀ ptr bs oldReq physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail coreStack maxReq))
    (hAlignedAlloc : ∀ physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
        (alignedAllocFnSpec Heap Block physAvail slotsAvail coreStack maxReq))
    (hUsableSize : ∀ ptr req physAvail slotsAvail,
      FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
        (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail coreStack)) :
    (ofCoreImpl hprog hPl hLoaded hWeakCode hSymWeak hRep hImplWeak hMallocDef hMemsetDef
      hErrnoDef hAllzeropDef hRepDef hHeapMono hBlockAlign hMemset hImplMalloc hImplMallocZero
      hImplFree hImplReallocNull hImplReallocGrow hAlignedAlloc hUsableSize).maxReq = maxReq := by rfl

end MallocngX86ExtIface

end VerifiedLibraries.MallocngX86
