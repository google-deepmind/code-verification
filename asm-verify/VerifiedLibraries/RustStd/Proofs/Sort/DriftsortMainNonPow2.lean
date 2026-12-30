/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortMainAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain2A1Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain24A8Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain48A8Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain56A8Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain80A8Decomp

/-!
# ProofLib V5 Universal Non-Power-of-2 `driftsort_main` Templates (`2A1`, `24A8`, `48A8`, `56A8`, `80A8`)

Verifies the 5 non-power-of-2 universal comparator- and type-agnostic AArch64 `CodeAtom`
templates for Rust 1.98.1 `core::slice::sort::stable::driftsort_main`:

1. `2A1` (`elemSize = 2`, `elemAlign = 1`)
2. `24A8` (`elemSize = 24`, `elemAlign = 8`)
3. `48A8` (`elemSize = 48`, `elemAlign = 8`)
4. `56A8` (`elemSize = 56`, `elemAlign = 8`)
5. `80A8` (`elemSize = 80`, `elemAlign = 8`)

For each layout `<L>`, exports:
- `ruststd_driftsort_main_<L>_fnSpecAt` and `ruststd_driftsort_main_<L>_abi_ok` (full stack +
  heap scratch contract `driftsortMainSpec` over an arbitrary `DriftsortAllocOps`, with arbitrary
  `deallocStackNeed` via `arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers`).
- `ruststd_driftsort_main_<L>_stack_only_fnSpecAt` and `ruststd_driftsort_main_<L>_stack_only_abi_ok`
  (stack-only corollary `driftsortMainStackOnlySpec` requiring zero allocator ops or heap pool).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AsmCore.Process
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain2A1Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain24A8Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain48A8Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain56A8Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain80A8Decomp

/-! ## 1. Shared Separation-Logic, Placement, & Tail-Alloca Bridge Helpers -/

private theorem fnSpecAt_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec1 spec2 : CallSpec}
    (hSig : spec1.sig = spec2.sig)
    (hPre : ∀ args, spec2.pre args ⊢ |==> (spec1.pre args ∗
      ∀ₛ rets : List AbiVal, (spec1.post args rets -∗ spec2.post args rets)))
    (hok : ctx ⊢ FnSpecAt onExit entry spec1) :
    ctx ⊢ FnSpecAt onExit entry spec2 := by
  have hAbi := abiCallOk_of_fnSpecAt hok
  refine fnSpecAt_of_abiCallOk ?_
  rw [AbiCallOk.def_iff] at hAbi ⊢
  intro rb cap hsp hcap
  simp only [CallSpec.toAbiSpec] at hAbi hcap ⊢
  rw [← hSig] at hcap ⊢
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre (spec1.sig.readArgs rb))))) ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))) ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)) ?_
  refine Reaches.mono_pre (AtomSep.bupd_frame_l _ _) ?_
  refine Reaches.bupd_elim ?_
  refine Reaches.mono_pre
    (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec1.pre (spec1.sig.readArgs rb) ∗
        ∀ₛ rets : List AbiVal, (spec1.post (spec1.sig.readArgs rb) rets -∗
          spec2.post (spec1.sig.readArgs rb) rets)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec1.pre (spec1.sig.readArgs rb)) ∗
        (∀ₛ rets : List AbiVal, (spec1.post (spec1.sig.readArgs rb) rets -∗
          spec2.post (spec1.sig.readArgs rb) rets))) ?_
  refine Reaches.mono_post (fun _ => ?_)
    (Reaches.frame (∀ₛ rets : List AbiVal, (spec1.post (spec1.sig.readArgs rb) rets -∗
      spec2.post (spec1.sig.readArgs rb) rets))
      (hAbi rb cap hsp hcap))
  refine Entails.trans (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine Entails.trans (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ (spec1.sig.readRets rb'))) ?_
  rw [sepConj_comm]; exact sepImp_mp _ _

/-- Stack-path `drift::sort` `CallSpec` absorbing the 8-byte stack probe `[ab 0 .. ab 0 + 8)`
    and trailing `[ab 0 + 8 .. ab 0 + 4096)` uninit slice into `ptsToUninit (ab 0) 4096`. -/
private def driftSortStackCallSpec (elemSize : Nat) (ptr len scratchPtr cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat) : CallSpec :=
  .fn6_void (stackNeed := driftStackNeed)
    (pre := fun x0 x1 x2 x3 x4 x5 =>
      ⌜x0 = ptr ∧ x1 = len ∧ x2 = scratchPtr ∧
        x3 = BitVec.ofNat 64 (driftsortStackCap elemSize) ∧
        x4 = (if decide (len.toNat < 65) then 1#64 else 0#64) ∧
        x5 = cmpPtr ∧
        0 < elemSize ∧ elemSize ≤ 80 ∧
        len.toNat ≤ driftsortStackCap elemSize⌝ ∗
      P ∗ ptsTo scratchPtr .full (Arm64.leBytes64 0#64) ∗
      ptsToUninit (scratchPtr + 8#64) 4088)
    (post := fun _ _ _ _ _ _ => Q ∗ ptsToUninit scratchPtr 4096)

private theorem driftSortStackCallSpec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (elemSize : Nat) (ptr len scratchPtr cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hSort : ctx ⊢ FnSpecAt onExit entry
      (driftSortAbstractSpec elemSize ptr len scratchPtr
        (BitVec.ofNat 64 (driftsortStackCap elemSize)) (decide (len.toNat < 65)) cmpPtr
        P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (driftSortStackCallSpec elemSize ptr len scratchPtr cmpPtr P Q driftStackNeed) := by
  refine fnSpecAt_bupd_pre
    (spec1 := driftSortAbstractSpec elemSize ptr len scratchPtr
      (BitVec.ofNat 64 (driftsortStackCap elemSize)) (decide (len.toNat < 65)) cmpPtr
      P Q driftStackNeed)
    (spec2 := driftSortStackCallSpec elemSize ptr len scratchPtr cmpPtr P Q driftStackNeed)
    rfl (fun args => ?_) hSort
  simp only [driftSortStackCallSpec, driftSortAbstractSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hpos, h80, hle⟩ => ?_
  have h51 := driftsortStackCap_ge_51 hpos h80
  have h4096 := driftsortStackCap_mul_le_4096 elemSize
  have hCapLt : driftsortStackCap elemSize < 2 ^ 64 := by
    have := Nat.div_le_self 4096 elemSize; unfold driftsortStackCap; omega
  have hCapNat : (BitVec.ofNat 64 (driftsortStackCap elemSize)).toNat =
      driftsortStackCap elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapLt]
  have hReclaim := ptsToUninit_4096_of_probe_bytes scratchPtr 0#64
  refine Entails.trans (sepConj_mono_right P hReclaim) ?_
  refine Entails.trans (AtomSep.bupd_frame_l P _) (bupd_mono ?_)
  refine Entails.trans (sepConj_mono_right P (ptsToUninit_4096_split_ent scratchPtr elemSize)) ?_
  let pad := ptsToUninit (scratchPtr + BitVec.ofNat 64 (elemSize * driftsortStackCap elemSize))
    (4096 - elemSize * driftsortStackCap elemSize)
  refine Entails.trans (Q :=
    (⌜CallSpec.a64 args 0 = ptr ∧ CallSpec.a64 args 1 = len ∧ CallSpec.a64 args 2 = scratchPtr ∧
      CallSpec.a64 args 3 = BitVec.ofNat 64 (driftsortStackCap elemSize) ∧
      CallSpec.a64 args 4 = (if decide (len.toNat < 65) then 1#64 else 0#64) ∧
      CallSpec.a64 args 5 = cmpPtr ∧
      max (len.toNat - len.toNat / 2) 48 ≤
        (BitVec.ofNat 64 (driftsortStackCap elemSize)).toNat ∧
      elemSize * (BitVec.ofNat 64 (driftsortStackCap elemSize)).toNat ≤ 2 ^ 63⌝ ∗
      P ∗ ptsToUninit scratchPtr
        (elemSize * (BitVec.ofNat 64 (driftsortStackCap elemSize)).toNat)) ∗
    pad) ?_ ?_
  · rw [hCapNat]
    refine Entails.trans ?_ (sepConj_mono_left pad
      (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hx5, by omega, by omega⟩
        Entails.rfl))
    sep_perm
  · refine sepConj_mono_right _ (sepForall_intro fun _ => sepImp_intro ?_)
    dsimp only [CallSpec.fn6_void]
    rw [hCapNat]
    refine Entails.trans (Q := Q ∗ (ptsToUninit scratchPtr (elemSize * driftsortStackCap elemSize) ∗ pad))
      (by sep_perm) ?_
    exact sepConj_mono_right Q (ptsToUninit_4096_merge_ent scratchPtr elemSize)

/-- Heap-path allocator capabilities required only when `driftsortStackCap elemSize < len.toNat`. -/
private structure HeapScratchOps (onExit : ProcessOutcome → Prop) (plCanon : LinkPlacement)
    (ctx : SepProp) (elemSize elemAlign len : Nat) (PoolPre PoolPost : SepProp)
    (allocStackNeed deallocStackNeed : Nat) where
  Block : BitVec 64 → Nat → SepProp
  ValidAlloc : BitVec 64 → Nat → Nat → Prop
  validAlloc_ne_zero : ∀ p req align, ValidAlloc p req align → p ≠ 0#64
  PoolMid : SepProp
  no_alloc_ok : ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymNoAllocShim)
    driftsortNoAllocShimCallSpec
  alloc_ok : ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymAlloc)
    (CallSpec.fn2 allocStackNeed
      (pre := fun size al =>
        ⌜size = BitVec.ofNat 64 (elemSize * driftsortScratchCap elemSize len) ∧
          al = BitVec.ofNat 64 elemAlign⌝ ∗ PoolPre)
      (post := fun _ _ p =>
        ⌜ValidAlloc p (elemSize * driftsortScratchCap elemSize len) elemAlign⌝ ∗
        Block p (elemSize * driftsortScratchCap elemSize len) ∗
        ptsToUninit p (elemSize * driftsortScratchCap elemSize len) ∗
        PoolMid))
  dealloc_ok : ∀ p, ValidAlloc p (elemSize * driftsortScratchCap elemSize len) elemAlign →
    ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymDealloc)
      (CallSpec.fn3_void deallocStackNeed
        (pre := fun x0 x1 x2 =>
          ⌜x0 = p ∧ x1 = BitVec.ofNat 64 (elemSize * driftsortScratchCap elemSize len) ∧
            x2 = BitVec.ofNat 64 elemAlign⌝ ∗
          Block p (elemSize * driftsortScratchCap elemSize len) ∗
          ptsToUninit p (elemSize * driftsortScratchCap elemSize len) ∗
          PoolMid)
        (post := fun _ _ _ => PoolPost))

/-- Wrap a `dealloc` `V4CallSpec` with the 4096-byte stack-probe frame resources so the tail-call
    bridge reclaims `allocaRes [{ size := 4096, align := 16 }] ab` right before `b dealloc`. -/
private def wrapDeallocWithProbe (ab : AllocaId → BitVec 64) (realSpec : V4CallSpec SepProp) :
    V4CallSpec SepProp where
  cc := realSpec.cc
  pre := fun args =>
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
    ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗
    ptsToUninit (ab 0 + 8#64) 4088 ∗
    realSpec.pre args
  post := realSpec.post

private def driftMainSymAddr (plCanon : LinkPlacement) (canonId : AtomId) : SymId → BitVec 64
  | 0 => plCanon.symAddr driftSymSort
  | 1 => plCanon.symAddr driftSymNoAllocShim
  | 2 => plCanon.symAddr driftSymAlloc
  | 3 => plCanon.symAddr driftSymDealloc
  | _ => plCanon.atomAddr canonId

private def driftMainStackEnv
    (plCanon : LinkPlacement) (canonId : AtomId) (ccTable : CallConvTable Arm64Loc)
    (elemSize : Nat) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (driftMainSymAddr plCanon canonId) ccTable).withCall 0 1
    (V4CallSpec.ofCallSpecExact 1 6 0
      (driftSortStackCallSpec elemSize ptr len (ab 0) cmpPtr P Q driftStackNeed))

private def driftMainHeapEnv {onExit : ProcessOutcome → Prop}
    {plCanon : LinkPlacement} {ctx : SepProp}
    {elemSize elemAlign : Nat} {PoolPre PoolPost : SepProp}
    {allocStackNeed deallocStackNeed : Nat}
    (canonId : AtomId) (ccTable : CallConvTable Arm64Loc)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx elemSize elemAlign len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  let req := elemSize * driftsortScratchCap elemSize len.toNat
  let sc := BitVec.ofNat 64 (driftsortScratchCap elemSize len.toNat)
  ((((Arm64EnvCtx.empty (driftMainSymAddr plCanon canonId) ccTable)
    |>.withCallFam 0 1 (fun scratchPtr : BitVec 64 =>
        V4CallSpec.ofCallSpecExact 1 6 0
          (driftSortAbstractSpec elemSize ptr len scratchPtr sc
            (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)))
    |>.withCall 1 2 (V4CallSpec.ofCallSpecExact 2 0 0 driftsortNoAllocShimCallSpec))
    |>.withCall 2 3 (V4CallSpec.ofCallSpecExact 3 2 1
      (CallSpec.fn2 allocStackNeed
        (pre := fun size al =>
          ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 elemAlign⌝ ∗ PoolPre)
        (post := fun _ _ p =>
          ⌜ho.ValidAlloc p req elemAlign⌝ ∗ ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid))))
    |>.withCallFam 3 4 (fun p : { p : BitVec 64 // ho.ValidAlloc p req elemAlign } =>
      wrapDeallocWithProbe ab
        (V4CallSpec.ofCallSpecExact 4 3 0
          (CallSpec.fn3_void deallocStackNeed
            (pre := fun x0 x1 x2 =>
              ⌜x0 = p.1 ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 elemAlign⌝ ∗
              ho.Block p.1 req ∗ ptsToUninit p.1 req ∗ ho.PoolMid)
            (post := fun _ _ _ => PoolPost))))

private theorem arm64WpOps_call_exact {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P F : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  simp only [wpOps, wpOp]
  refine Entails.trans hPre ?_
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hCall ?_
  refine sepConj_mono_right (spec.pre (envGetList env argVars)) ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  rw [sepConj_comm]
  exact hCont rets

private theorem entails_ite_true {P A B : SepProp} {b : Bool} (hb : b = true) (h : P ⊢ A) :
    P ⊢ (if b = true then A else B) := by rw [hb]; exact h

private theorem entails_ite_false {P A B : SepProp} {b : Bool} (hb : b = false) (h : P ⊢ B) :
    P ⊢ (if b = true then A else B) := by rw [hb]; exact h

private theorem matchGprList_map_w64 : ∀ (xs : List (BitVec 64)) (k : List (BitVec 64) → SepProp),
    matchGprList xs.length (xs.map (Val.int .w64)) k = k xs
  | [], _ => rfl
  | x :: xs, k => matchGprList_map_w64 xs (fun rest => k (x :: rest))

private theorem matchGprList_3_elim {args : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 3 args k ⊢
      ∃ₛ x0 : BitVec 64, ∃ₛ x1 : BitVec 64, ∃ₛ x2 : BitVec 64,
        ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗ k [x0, x1, x2] := by
  rcases args with _ | ⟨v0, rest0⟩
  · exact pure_elim False.elim
  cases v0 with
  | int w0 x0 =>
    cases w0 <;> try exact pure_elim False.elim
    rcases rest0 with _ | ⟨v1, rest1⟩
    · exact pure_elim False.elim
    cases v1 with
    | int w1 x1 =>
      cases w1 <;> try exact pure_elim False.elim
      rcases rest1 with _ | ⟨v2, rest2⟩
      · exact pure_elim False.elim
      cases v2 with
      | int w2 x2 =>
        cases w2 <;> try exact pure_elim False.elim
        rcases rest2 with _ | _
        · dsimp only [matchGprList]
          refine Entails.trans ?_ (sepExists_intro _ (x0 : BitVec 64))
          refine Entails.trans ?_ (sepExists_intro _ (x1 : BitVec 64))
          refine Entails.trans ?_ (sepExists_intro _ (x2 : BitVec 64))
          exact pure_sepConj_intro_left rfl Entails.rfl
        · exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim
  | _ => exact pure_elim False.elim

private def fnNoTail012 (fn : V4Fn) : Bool :=
  fn.blocks.all fun bk =>
    match bk.term with
    | .tailCall 0 1 _ | .tailCall 1 2 _ | .tailCall 2 3 _ => false
    | _ => true

private def fnNoCall3 (fn : V4Fn) : Bool :=
  fn.blocks.all fun bk =>
    bk.ops.all fun op =>
      match op with
      | .call 3 4 _ => false
      | _ => true

private theorem fnNoTail012_spec {fn : V4Fn} (h : fnNoTail012 fn = true) :
    ∀ bk ∈ fn.blocks, ∀ argVars,
      bk.term ≠ .tailCall 0 1 argVars ∧
      bk.term ≠ .tailCall 1 2 argVars ∧
      bk.term ≠ .tailCall 2 3 argVars := by
  intro bk hbk argVars
  have h1 := List.all_eq_true.mp h bk hbk
  refine ⟨fun heq => (by rw [heq] at h1; cases h1),
          fun heq => (by rw [heq] at h1; cases h1),
          fun heq => (by rw [heq] at h1; cases h1)⟩

private theorem fnNoCall3_spec {fn : V4Fn} (h : fnNoCall3 fn = true) :
    ∀ bk ∈ fn.blocks, ∀ argVars, Op.call 3 4 argVars ∉ bk.ops := by
  intro bk hbk argVars hmem
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h bk hbk) (.call 3 4 argVars) hmem
  cases h1

private theorem arm64WpOps_call_gpr0 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : CallSpec} {xs : List (BitVec 64)}
    {P F : SepProp}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofCallSpecExact cc nArgs 0 spec))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : P ⊢ spec.pre (xs.map AbiVal.gpr) ∗ F)
    (hCont : (spec.post (xs.map AbiVal.gpr) [] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine arm64WpOps_call_exact (F := F) hCall ?_ ?_
  · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
    rw [hArgs, ← hLen, matchGprList_map_w64]
    exact hPre
  · intro rets
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
    rw [hArgs, ← hLen, matchGprList_map_w64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hR => ?_
    subst hR
    simpa only [List.map_nil, List.reverse_nil, List.nil_append] using hCont

private theorem arm64WpOps_call_gpr1 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {nArgs : Nat} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {spec : CallSpec} {xs : List (BitVec 64)}
    {P F : SepProp}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofCallSpecExact cc nArgs 1 spec))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : P ⊢ spec.pre (xs.map AbiVal.gpr) ∗ F)
    (hCont : ∀ r0 : BitVec 64, (spec.post (xs.map AbiVal.gpr) [.gpr r0] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r0 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine arm64WpOps_call_exact (F := F) hCall ?_ ?_
  · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
    rw [hArgs, ← hLen, matchGprList_map_w64]
    exact hPre
  · intro rets
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
    rw [hArgs, ← hLen, matchGprList_map_w64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun r0 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hR => ?_
    subst hR
    simpa only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append] using hCont r0

private theorem arm64WpTerm_tailCall_probe_gpr0 {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {nArgs : Nat}
    {argVars : List VarId} {env : List Val} {spec : CallSpec} {xs : List (BitVec 64)}
    {P F : SepProp}
    (hCall : envCtx.calls sym cc (wrapDeallocWithProbe ab (V4CallSpec.ofCallSpecExact cc nArgs 0 spec)))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hAbBnd : (ab 0).toNat + 4096 ≤ 2 ^ 64)
    (hPre : P ⊢
      (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
        spec.pre (xs.map AbiVal.gpr)) ∗ F)
    (hCont : (spec.post (xs.map AbiVal.gpr) [] ∗ F) ⊢ tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym cc argVars) env := by
  simp only [wpTerm]
  refine Entails.trans ?_ (sepExists_intro _ (wrapDeallocWithProbe ab (V4CallSpec.ofCallSpecExact cc nArgs 0 spec)))
  refine pure_sepConj_intro_left hCall ?_
  refine Entails.trans hPre ?_
  dsimp only [wrapDeallocWithProbe, V4CallSpec.ofCallSpecExact, mkV4GprSpec]
  rw [hArgs, ← hLen, matchGprList_map_w64]
  refine Entails.trans (sepConj_mono_left F (pure_sepConj_intro_left hAbBnd Entails.rfl)) ?_
  refine sepConj_mono_right _ (sepForall_intro fun rets => sepImp_intro ?_)
  rw [sepConj_comm, matchGprList_map_w64]
  refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hR => ?_
  subst hR
  simpa only [List.map_nil] using hCont

/-- Generic `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` constructor for all 5 non-pow2
    `driftsort_main` canonical atoms, handling both stack-only and heap paths with arbitrary
    `deallocStackNeed`. -/
private theorem driftsortMain_lowerSound_tailAlloca
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (canon : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn1 fn2 : V4Fn)
    (driftStackNeed allocStackNeed deallocStackNeed : Nat)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hcc : ccTable.lookup fn1.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn1 = false)
    (hChk : checkArm64Atom canon ccTable hints fn1 = true)
    (hFn2 : fn2 = L2.raiseFn .erased fn1 {})
    (hFrame : hints.frameSize = 4176)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym driftSymSort false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 1, target := .sym driftSymNoAllocShim false, addend := 0, ccId := 2, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 2, target := .sym driftSymAlloc false, addend := 0, ccId := 3, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 3, target := .sym driftSymDealloc false, addend := 0, ccId := 4, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] }])
    (hNoData : hints.dataRefs = []) (hNoInd : hints.indCalls = [])
    (hNoGot : hints.gotRefs = []) (hNoSyms : hints.syms = [])
    (hNoIndC : hints.indCallees = []) (hNoGotP : hints.gotPairs = [])
    (hNoTlsD : hints.tlsDescRefs = []) (hNoTailA : hints.tailAllocCallees = [])
    (hNoIndE : hints.indCalleesExt = []) (hNoTailI : hints.tailAllocIndCallees = [])
    (hNoJT : hints.jumpTablesExt = [])
    (hCode : ctx ⊢ CodeAtomLoaded canon plCanon)
    (hVen : ctx ⊢ AtomVeneersLoaded canon plCanon)
    (hCallsOk : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn1.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc
        (match desc.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed)
        desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      plCanon.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (plCanon.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailCallsOk : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc
        (match desc.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed)
        desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn1.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        plCanon.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (plCanon.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fn1 = true := by decide) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (plCanon.atomAddr canon.id) ctx envCtx cc
      (driftsortMainStackNeed driftStackNeed allocStackNeed deallocStackNeed) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn2 := by
  let maxCS := max driftStackNeed (max allocStackNeed deallocStackNeed)
  let cStack : Arm64AtomCalleeDesc → Nat := fun d =>
    match d.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
    onExit canon plCanon ctx ccTable cc hints fn1 envCtx maxCS cStack (fun d => d.stackNeed)
    hcc hPres hNoTls hCode (hVen.trans atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (by
      intro d hd _
      rw [hCallees] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [cStack, maxCS] <;> omega)
    (by
      intro d hd _
      rw [hCallees] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [cStack, maxCS] <;> omega)
    (by intro _ h; rw [hNoInd] at h; cases h)
    hCallsOk hTailCallsOk
    (by intro _ _ _ h; rw [hNoData] at h; cases h)
    (by intro _ _ _ _ _ _ h; rw [hNoInd] at h; cases h)
    (by intro _ _ _ h; rw [hNoGot] at h; cases h)
    (by intro _ _ _ h; rw [hNoSyms] at h; cases h)
    (by intro _ h; rw [hNoIndC] at h; cases h)
    (by intro _ h; rw [hNoIndC] at h; cases h)
    (by intro _ _ _ _ _ _ _ h; rw [hNoIndC] at h; cases h)
    (by intro _ _ _ h; rw [hNoGotP] at h; cases h)
    (by intro _ _ _ h; rw [hNoTlsD] at h; cases h)
    (by intro _ h; rw [hNoTailA] at h; cases h)
    (by intro _ h; rw [hNoIndE] at h; cases h)
    (by intro _ h; rw [hNoTailI] at h; cases h)
    (by intro _ _ _ h; rw [hNoJT] at h; cases h) (hNoStxr := hNoStxr)
  have hEmpPers : arm64V4Arch.logic.Persistent emp := by
    exact ⟨SepPersistent.persistent (P := emp)⟩
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hEmpPers fn2 fn1 := by
    rw [hFn2]
    exact L2.raiseFn_refines_term arm64V4Arch .erased emp hEmpPers fn1 {}
      (by intro _ _ h; cases h) (by intro _ _ h; simp [L2.rawTableLookup] at h)
  have hAllocEq : fn2.allocas = fn1.allocas := by
    rw [hFn2]; exact (L2.raiseFn_meta .erased fn1 {}).2.2
  have hLower2 := Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines hAllocEq
    (affine_elim ctx) hRef hLower1
  simpa only [hFrame, driftsortMainStackNeed, maxCS] using hLower2

/-- Discharge `hCallsOk` and `hTailCallsOk` for `driftMainStackEnv` (only `sym = 0` is live). -/
private theorem driftMainStackEnv_calls_ok
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (canon : CodeAtom) (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn1 : V4Fn)
    (elemSize : Nat) (ptr len cmpPtr : BitVec 64) (P Q : SepProp)
    (driftStackNeed allocStackNeed deallocStackNeed : Nat)
    (hNoTail0 : ∀ b ∈ fn1.blocks, ∀ argVars, b.term ≠ .tailCall 0 1 argVars)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym driftSymSort false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 1, target := .sym driftSymNoAllocShim false, addend := 0, ccId := 2, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 2, target := .sym driftSymAlloc false, addend := 0, ccId := 3, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 3, target := .sym driftSymDealloc false, addend := 0, ccId := 4, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] }])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymSort)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn1.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc
        (match desc.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed)
        desc.flavor = some sig →
      (driftMainStackEnv plCanon canon.id ccTable elemSize ptr len cmpPtr P Q driftStackNeed ab).calls
        desc.sym desc.ccId spec →
      plCanon.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (plCanon.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) ∧
    (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc
        (match desc.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed)
        desc.flavor = some sig →
      (driftMainStackEnv plCanon canon.id ccTable elemSize ptr len cmpPtr P Q driftStackNeed ab).calls
        desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn1.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        plCanon.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (plCanon.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec))) := by
  constructor
  · intro ab desc calleeCc sig spec _ _ hMem hCc hSig hCall
    rw [hCallees] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · simp only [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty, or_false] at hCall
      rcases hCall with ⟨_, _, rfl⟩
      rw [hCc1] at hCc; injection hCc with hCcEq; subst hCcEq
      have hSigEq : sig = CallSig.c 6 0 driftStackNeed .sysv := Option.some.inj hSig.symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget_sym_zero]
      have hSt := driftSortStackCallSpec_fnSpecAt elemSize ptr len (ab 0) cmpPtr P Q driftStackNeed
        (hSort (ab 0) (BitVec.ofNat 64 (driftsortStackCap elemSize)))
      exact fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 6) (nRets := 0)
        (sn := driftStackNeed) (stackNeed := driftStackNeed) rfl (Nat.le_refl _) hSt
    · simp [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
    · simp [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
    · simp [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
  · intro ab desc calleeCc sig spec _ hTail hMem _ _ hCall
    rw [hCallees] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · rcases hTail with ⟨b, hbMem, argVars, hbTerm⟩
      exact absurd hbTerm (hNoTail0 b hbMem argVars)
    · simp [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
    · simp [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
    · simp [driftMainStackEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
        ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall

/-- Discharge `hCallsOk` and `hTailCallsOk` for `driftMainHeapEnv`. -/
private theorem driftMainHeapEnv_calls_ok
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {elemSize elemAlign : Nat} {PoolPre PoolPost : SepProp}
    {allocStackNeed deallocStackNeed : Nat}
    (canon : CodeAtom) (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn1 : V4Fn)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx elemSize elemAlign len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (hAllocas : fn1.allocas = [{ size := 4096, align := 16 }])
    (hNoTail012 : ∀ b ∈ fn1.blocks, ∀ argVars,
      b.term ≠ .tailCall 0 1 argVars ∧ b.term ≠ .tailCall 1 2 argVars ∧ b.term ≠ .tailCall 2 3 argVars)
    (hNoCall3 : ∀ b ∈ fn1.blocks, ∀ argVars, Op.call 3 4 argVars ∉ b.ops)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym driftSymSort false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 1, target := .sym driftSymNoAllocShim false, addend := 0, ccId := 2, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 2, target := .sym driftSymAlloc false, addend := 0, ccId := 3, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 3, target := .sym driftSymDealloc false, addend := 0, ccId := 4, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] }])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hCc2 : ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false))
    (hCc3 : ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false))
    (hCc4 : ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false))
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymSort)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn1.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc
        (match desc.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed)
        desc.flavor = some sig →
      (driftMainHeapEnv canon.id ccTable ptr len cmpPtr P Q driftStackNeed ho ab).calls
        desc.sym desc.ccId spec →
      plCanon.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (plCanon.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) ∧
    (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc
        (match desc.sym with | 0 => driftStackNeed | 1 => 0 | 2 => allocStackNeed | _ => deallocStackNeed)
        desc.flavor = some sig →
      (driftMainHeapEnv canon.id ccTable ptr len cmpPtr P Q driftStackNeed ho ab).calls
        desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn1.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        plCanon.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (plCanon.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec))) := by
  constructor
  · intro ab desc calleeCc sig spec _ hHasCall hMem hCc hSig hCall
    rw [hCallees] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · simp [driftMainHeapEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
        ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
      rcases hCall with ⟨scratchPtr, rfl⟩
      rw [hCc1] at hCc; injection hCc with hCcEq; subst hCcEq
      have hSigEq : sig = CallSig.c 6 0 driftStackNeed .sysv := Option.some.inj hSig.symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget_sym_zero]
      exact fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 6) (nRets := 0)
        (sn := driftStackNeed) (stackNeed := driftStackNeed) rfl (Nat.le_refl _)
        (hSort scratchPtr (BitVec.ofNat 64 (driftsortScratchCap elemSize len.toNat)))
    · simp [driftMainHeapEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
        ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
      subst hCall
      rw [hCc2] at hCc; injection hCc with hCcEq; subst hCcEq
      have hSigEq : sig = CallSig.c 0 0 0 .sysv := Option.some.inj hSig.symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget_sym_zero]
      exact fnSpecAt_ofCallSpecExact (ccId := 2) (nArgs := 0) (nRets := 0)
        (sn := 0) (stackNeed := 0) rfl (Nat.le_refl _) ho.no_alloc_ok
    · simp [driftMainHeapEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
        ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
      subst hCall
      rw [hCc3] at hCc; injection hCc with hCcEq; subst hCcEq
      have hSigEq : sig = CallSig.c 2 1 allocStackNeed .sysv := Option.some.inj hSig.symm
      subst hSigEq
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget_sym_zero]
      exact fnSpecAt_ofCallSpecExact (ccId := 3) (nArgs := 2) (nRets := 1)
        (sn := allocStackNeed) (stackNeed := allocStackNeed) rfl (Nat.le_refl _) ho.alloc_ok
    · rcases hHasCall with ⟨b, hbMem, argVars, hOp⟩
      exact absurd hOp (hNoCall3 b hbMem argVars)
  · intro ab desc calleeCc sig spec _ hTail hMem hCc hSig hCall
    rw [hCallees] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · rcases hTail with ⟨b, hbMem, argVars, hbTerm⟩
      exact absurd hbTerm (hNoTail012 b hbMem argVars).1
    · rcases hTail with ⟨b, hbMem, argVars, hbTerm⟩
      exact absurd hbTerm (hNoTail012 b hbMem argVars).2.1
    · rcases hTail with ⟨b, hbMem, argVars, hbTerm⟩
      exact absurd hbTerm (hNoTail012 b hbMem argVars).2.2
    · simp [driftMainHeapEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
        ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty] at hCall
      rcases hCall with ⟨p, hValid, rfl⟩
      rw [hCc4] at hCc; injection hCc with hCcEq; subst hCcEq
      have hSigEq : sig = CallSig.c 3 0 deallocStackNeed .sysv := Option.some.inj hSig.symm
      subst hSigEq
      let realSpec := V4CallSpec.ofCallSpecExact 4 3 0
        (CallSpec.fn3_void deallocStackNeed
          (pre := fun x0 x1 x2 =>
            ⌜x0 = p ∧ x1 = BitVec.ofNat 64 (elemSize * driftsortScratchCap elemSize len.toNat) ∧
              x2 = BitVec.ofNat 64 elemAlign⌝ ∗
            ho.Block p (elemSize * driftsortScratchCap elemSize len.toNat) ∗
            ptsToUninit p (elemSize * driftsortScratchCap elemSize len.toNat) ∗
            ho.PoolMid)
          (post := fun _ _ _ => PoolPost))
      refine ⟨realSpec, ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
      · intro args
        simp only [wrapDeallocWithProbe, hAllocas, allocaRes_singleton]
        refine pure_sepConj_elim_left fun hAbBnd => ?_
        have hRec := ptsToUninit_4096_of_probe_bytes (ab 0) 0#64
        refine Entails.trans (by sep_perm :
          (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ realSpec.pre args) ⊢
          (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088) ∗ realSpec.pre args) ?_
        refine Entails.trans (sepConj_mono_left _ hRec) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
        refine Entails.trans ?_ (sepConj_mono_left (realSpec.pre args)
          (pure_sepConj_intro_left hAbBnd (Entails.of_eq (sepConj_emp _).symm)))
        exact Entails.rfl
      · simp only [LinkPlacement.resolveTarget_sym_zero]
        exact fnSpecAt_ofCallSpecExact (ccId := 4) (nArgs := 3) (nRets := 0)
          (sn := deallocStackNeed) (stackNeed := deallocStackNeed) rfl (Nat.le_refl _)
          (ho.dealloc_ok p hValid)

/-! ## 2. Shared Pure Arithmetic Helpers for Non-Power-of-2 `driftsort_main` -/

private theorem bv64_sub_ushr1 (len : BitVec 64) :
    len - (len >>> 1) = BitVec.ofNat 64 (len.toNat - len.toNat / 2) := by
  apply BitVec.eq_of_toNat_eq
  have hle : len.toNat / 2 ≤ len.toNat := Nat.div_le_self _ _
  have hlt : len.toNat < 2 ^ 64 := len.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

private theorem bv64_min_ult (len : BitVec 64) (maxHeap : Nat) (hMax : maxHeap < 2 ^ 64) :
    (if len.ult (BitVec.ofNat 64 maxHeap) = true then len else BitVec.ofNat 64 maxHeap) =
      BitVec.ofNat 64 (min len.toNat maxHeap) := by
  apply BitVec.eq_of_toNat_eq
  split <;> rename_i h
  · rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax] at h
    rw [Nat.min_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt]
  · rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax] at h
    rw [Nat.min_eq_right (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax]

private theorem bv64_max_ult (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = true then BitVec.ofNat 64 a
     else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  apply BitVec.eq_of_toNat_eq
  split <;> rename_i h
  · rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
    rw [Nat.max_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  · rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
    rw [Nat.max_eq_right (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

private theorem bv64_drift_x8 (len : BitVec 64) (elemSize : Nat) :
    (if (len - len >>> 1).ult
        (if len.ult (BitVec.ofNat 64 (8000000 / elemSize)) = true then len
         else BitVec.ofNat 64 (8000000 / elemSize)) = true then
      (if len.ult (BitVec.ofNat 64 (8000000 / elemSize)) = true then len
       else BitVec.ofNat 64 (8000000 / elemSize))
    else len - len >>> 1) =
      BitVec.ofNat 64 (max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2)) := by
  have hMax : 8000000 / elemSize < 2 ^ 64 := by
    have := Nat.div_le_self 8000000 elemSize; omega
  rw [bv64_min_ult len (8000000 / elemSize) hMax, bv64_sub_ushr1 len]
  exact bv64_max_ult (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2)
    (by omega) (by have := len.isLt; omega)

private theorem bv64_drift_x20 (len : BitVec 64) (elemSize : Nat) :
    (if (48#64).ult
        (BitVec.ofNat 64 (max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2))) = true
     then BitVec.ofNat 64 (max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2))
     else 48#64) =
      BitVec.ofNat 64 (driftsortScratchCap elemSize len.toNat) := by
  have h1 : max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) < 2 ^ 64 := by
    have := len.isLt; omega
  exact bv64_max_ult _ 48 h1 (by omega)

private theorem bv64_drift_ule_false {len : BitVec 64} {elemSize : Nat}
    (hpos : 0 < elemSize) (h80 : elemSize ≤ 80) (hle : len.toNat ≤ driftsortStackCap elemSize) :
    (BitVec.ofNat 64 (driftsortStackCap elemSize + 1)).ule
      (BitVec.ofNat 64 (max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2))) =
      false := by
  have hsc := (driftsort_use_stack_iff hpos h80).mp hle
  have hCapLt : driftsortStackCap elemSize + 1 < 2 ^ 64 := by
    unfold driftsortStackCap; have := Nat.div_le_self 4096 elemSize; omega
  have hX8Lt : max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) < 2 ^ 64 := by
    have := len.isLt; omega
  rw [Bool.eq_false_iff]
  intro h
  rw [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hCapLt, Nat.mod_eq_of_lt hX8Lt] at h
  omega

private theorem bv64_drift_ule_true {len : BitVec 64} {elemSize : Nat}
    (hpos : 0 < elemSize) (h80 : elemSize ≤ 80) (hgt : driftsortStackCap elemSize < len.toNat) :
    (BitVec.ofNat 64 (driftsortStackCap elemSize + 1)).ule
      (BitVec.ofNat 64 (max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2))) =
      true := by
  have hnot : ¬ max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) ≤
      driftsortStackCap elemSize := fun h => by
    have := (driftsort_use_stack_iff hpos h80).mpr h; omega
  have hCapLt : driftsortStackCap elemSize + 1 < 2 ^ 64 := by
    unfold driftsortStackCap; have := Nat.div_le_self 4096 elemSize; omega
  have hX8Lt : max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) < 2 ^ 64 := by
    have := len.isLt; omega
  rw [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hCapLt, Nat.mod_eq_of_lt hX8Lt]
  omega

private theorem bv64_cset_eager (len : BitVec 64) :
    BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32) =
      if decide (len.toNat < 65) then 1#64 else 0#64 := by
  have hiff : ((65#64).ule len = true) ↔ (65 ≤ len.toNat) := by
    simp [BitVec.ule_iff_toNat_le]
  by_cases h : len.toNat < 65
  · have hnot : ¬ (65#64).ule len = true := fun hu => by have := hiff.mp hu; omega
    simp [h, hnot]
  · have hge : (65#64).ule len = true := hiff.mpr (by omega)
    simp [h, hge]

private theorem bv64_mul2_eq {n : Nat} (h : 2 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h, Nat.shiftLeft_eq, Nat.pow_one]
  omega

private theorem bv64_mul24_eq {n : Nat} (h : 24 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + n * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (n + n * 2 ^ 1) * 2 ^ 3 < 2 ^ 64)]
  omega

private theorem bv64_mul48_eq {n : Nat} (h : 48 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + n * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (n + n * 2 ^ 1) * 2 ^ 4 < 2 ^ 64)]
  omega

private theorem bv64_mul56_eq {n : Nat} (h : 64 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< 6) - (BitVec.ofNat 64 n <<< 3) = BitVec.ofNat 64 (56 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 56 * n < 2 ^ 64), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n * 2 ^ 6 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 2 ^ 3 < 2 ^ 64)]
  omega

private theorem bv64_mul80_eq {n : Nat} (h : 80 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 2)) <<< 4 = BitVec.ofNat 64 (80 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n * 2 ^ 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + n * 2 ^ 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (n + n * 2 ^ 2) * 2 ^ 4 < 2 ^ 64)]
  omega

private theorem bv64_or_bit63_zero {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · subst h63
    have h1 : (BitVec.ofNat 64 a).getLsbD 63 = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit a 63 = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha]; rfl
      simp [this]
    have h2 : (BitVec.ofNat 64 b).getLsbD 63 = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit b 63 = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hb]; rfl
      simp [this]
    rw [h1, h2]; rfl
  · have h3 : (0x8000000000000000#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have : Nat.testBit (2 ^ 63) i = false := by
        rw [Nat.testBit_two_pow]; simp [Ne.symm h63]
      change (decide (i < 64) && Nat.testBit (2 ^ 63) i) = false
      simp [this]
    rw [h3, Bool.and_false]

private theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  simp at this
  omega

private theorem bv64_ule_ofNat_true {a b : Nat} (hab : a ≤ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true := by
  rw [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact hab

/-! ## 3. Layout `2A1` (`elemSize = 2, elemAlign = 1`) -/

private theorem driftsortMain2A1_wp_stack
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    (ptr len cmpPtr : BitVec 64) (P Q Pool : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hLenLe : len.toNat ≤ driftsortStackCap 2) :
    (P ∗ Pool ∗ allocaRes driftsortMain2A1_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainStackEnv plCanon canonDriftsortMain2A1AtomId
        driftsortMain2A1_ccTable 2 ptr len cmpPtr P Q driftStackNeed ab)
      { tlsBase := 0#64 } driftsortMain2A1_l2 ab
      (fun rets => |==> (allocaRes driftsortMain2A1_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ Pool))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain2A1_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ Pool ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ Pool))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 2
  have hCond : (2049#64).ule (if (len - len >>> 1).ult
        (if len.ult 4000000#64 = true then len else 4000000#64) = true then
      if len.ult 4000000#64 = true then len else 4000000#64
    else len - len >>> 1) = false := by
    rw [show (4000000#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 2) from rfl, hx8]
    exact bv64_drift_ule_false (elemSize := 2) (by omega) (by omega) hLenLe
  refine entails_ite_false hCond ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftSortStackCallSpec 2 ptr len (ab 0) cmpPtr P Q driftStackNeed)
    (xs := [ptr, len, ab 0, 2048#64,
      BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
    (F := Pool)
    (Arm64EnvCtx.withCall_self _ 0 1 _) rfl rfl ?_ ?_
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
    refine Entails.trans ?_ (sepConj_mono_left Pool
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
        by omega, by omega, hLenLe⟩ Entails.rfl))
    sep_perm
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void]
    prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left (Q ∗ Pool)
      (pure_sepConj_intro_left hAbBnd (Entails.of_eq (sepConj_emp _).symm)))
    sep_perm

private theorem driftsortMain2A1_wp_heap
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement} {ctx : SepProp}
    {PoolPre PoolPost : SepProp} {allocStackNeed deallocStackNeed : Nat}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx 2 1 len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (ab : AllocaId → BitVec 64)
    (hLenGt : driftsortStackCap 2 < len.toNat)
    (hLenBnd : 2 * len.toNat < 2 ^ 62) :
    (P ∗ PoolPre ∗ allocaRes driftsortMain2A1_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainHeapEnv canonDriftsortMain2A1AtomId driftsortMain2A1_ccTable
        ptr len cmpPtr P Q driftStackNeed ho ab)
      { tlsBase := 0#64 } driftsortMain2A1_l2 ab
      (fun rets => |==> (allocaRes driftsortMain2A1_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ PoolPost))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ PoolPost)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain2A1_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ PoolPre ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ PoolPre))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 2
  have hCond : (2049#64).ule (if (len - len >>> 1).ult
        (if len.ult 4000000#64 = true then len else 4000000#64) = true then
      if len.ult 4000000#64 = true then len else 4000000#64
    else len - len >>> 1) = true := by
    rw [show (4000000#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 2) from rfl, hx8]
    exact bv64_drift_ule_true (elemSize := 2) (by omega) (by omega) hLenGt
  refine entails_ite_true hCond ?_
  rw [show (4000000#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 2) from rfl, hx8,
    bv64_drift_x20 len 2]
  obtain ⟨_, hScGe, hScLe⟩ := driftsortScratchCap_of_gt_stackCap (elemSize := 2) (len := len.toNat)
    (by omega) (by omega) hLenGt
  have hReqLt : 2 * driftsortScratchCap 2 len.toNat < 2 ^ 62 := by omega
  have hScLt : driftsortScratchCap 2 len.toNat < 2 ^ 62 := by omega
  have hMul2 := bv64_mul2_eq (n := driftsortScratchCap 2 len.toNat) (by omega)
  prog_enter
  prog_steps
  rw [hMul2]
  have hOvf : (((BitVec.ofNat 64 (2 * driftsortScratchCap 2 len.toNat) |||
      BitVec.ofNat 64 (driftsortScratchCap 2 len.toNat)) &&& 0x8000000000000000#64) == 0#64) = true := by
    rw [beq_iff_eq]; exact bv64_or_bit63_zero (by omega) (by omega)
  refine entails_ite_true hOvf ?_
  prog_enter
  prog_steps
  have hNe0 : (BitVec.ofNat 64 (2 * driftsortScratchCap 2 len.toNat) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; exact bv64_ofNat_ne_zero (by omega) (by omega)
  refine entails_ite_false hNe0 ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftsortNoAllocShimCallSpec) (xs := [])
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P ∗ PoolPre)
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ 1 2 _)))
    rfl rfl ?_ ?_
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    sep_perm
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    prog_steps
    let req := 2 * driftsortScratchCap 2 len.toNat
    refine arm64WpOps_call_gpr1
      (spec := CallSpec.fn2 allocStackNeed
        (pre := fun size al =>
          ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 1⌝ ∗ PoolPre)
        (post := fun _ _ p =>
          ⌜ho.ValidAlloc p req 1⌝ ∗ ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid))
      (xs := [BitVec.ofNat 64 req, 1#64])
      (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P)
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 2 3 _)) rfl rfl ?_ ?_
    · dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      sep_perm
    · intro p
      dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hValid => ?_
      prog_steps
      have hpNe : (p == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact ho.validAlloc_ne_zero p req 1 hValid
      refine entails_ite_false hpNe ?_
      prog_enter
      prog_steps
      let sc := BitVec.ofNat 64 (driftsortScratchCap 2 len.toNat)
      have hScNat : sc.toNat = driftsortScratchCap 2 len.toNat := by
        simp only [sc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : driftsortScratchCap 2 len.toNat < 2 ^ 64)]
      refine arm64WpOps_call_gpr0
        (spec := driftSortAbstractSpec 2 ptr len p sc (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)
        (xs := [ptr, len, p, sc,
          BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
          ho.Block p req ∗ ho.PoolMid)
        (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
          (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)))) rfl rfl ?_ ?_
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
        rw [hScNat]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
            by have := driftsortScratchCap_ge_half 2 len.toNat; have := driftsortScratchCap_ge_48 2 len.toNat; omega,
            by omega⟩ Entails.rfl))
        sep_perm
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void]
        rw [hScNat]
        prog_steps
        refine arm64WpTerm_tailCall_probe_gpr0 (ab := ab) (nArgs := 3)
          (spec := CallSpec.fn3_void deallocStackNeed
            (pre := fun x0 x1 x2 =>
              ⌜x0 = p ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 1⌝ ∗
              ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid)
            (post := fun _ _ _ => PoolPost))
          (xs := [p, sc <<< 1, 1#64]) (F := Q)
          (Arm64EnvCtx.withCallFam_self _ 3 4 _
            (⟨p, hValid⟩ : { p : BitVec 64 // ho.ValidAlloc p req 1 })) rfl rfl hAbBnd ?_ ?_
        · dsimp only [CallSpec.fn3_void, List.map, CallSpec.a64]
          rw [show sc <<< 1 = BitVec.ofNat 64 req from hMul2]
          refine Entails.trans ?_ (sepConj_mono_left Q
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl))))
          sep_perm
        · dsimp only [CallSpec.fn3_void]
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [matchGprList]
          sep_perm

/-! ### Generic Export Wrappers (`full` & `stack_only`) -/

private theorem fnSpecAt_of_pre_prop {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec} {φ : Prop}
    (hExt : ∀ args, spec.pre args ⊢ ⌜φ⌝ ∗ spec.pre args)
    (hBody : φ → ctx ⊢ FnSpecAt onExit entry spec) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  by_cases hφ : φ
  · exact hBody hφ
  · refine fnSpecAt_of_abiCallOk (AbiCallOk.def_iff.mpr fun rb cap _ _ => ?_)
    simp only [CallSpec.toAbiSpec]
    refine Reaches.mono_pre
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hExt (spec.sig.readArgs rb))))) ?_
    refine Reaches.mono_pre
      (by sep_perm :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜φ⌝ ∗ spec.pre (spec.sig.readArgs rb)) ⊢
        ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb))) ?_
    exact Reaches.pure_left fun h => absurd h hφ

private theorem driftsortMain_export_full
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (canon atom : CodeAtom) (t : DriftsortMainTargets)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn1 fn2 : V4Fn)
    (elemSize elemAlign : Nat)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hcc : ccTable.lookup fn1.cc = some (aapcs64CallConv 3 0 0 0 false))
    (hNoTls : fnUsesTlsBase fn1 = false)
    (hChk : checkArm64Atom canon ccTable hints fn1 = true)
    (hFn2 : fn2 = L2.raiseFn .erased fn1 {})
    (hFrame : hints.frameSize = 4176)
    (hAllocas : fn1.allocas = [{ size := 4096, align := 16 }])
    (hNoTail012 : fnNoTail012 fn1 = true)
    (hNoCall3 : fnNoCall3 fn1 = true)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym driftSymSort false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 1, target := .sym driftSymNoAllocShim false, addend := 0, ccId := 2, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 2, target := .sym driftSymAlloc false, addend := 0, ccId := 3, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 3, target := .sym driftSymDealloc false, addend := 0, ccId := 4, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] }])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hCc2 : ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false))
    (hCc3 : ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false))
    (hCc4 : ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false))
    (hNoData : hints.dataRefs = []) (hNoInd : hints.indCalls = [])
    (hNoGot : hints.gotRefs = []) (hNoSyms : hints.syms = [])
    (hNoIndC : hints.indCallees = []) (hNoGotP : hints.gotPairs = [])
    (hNoTlsD : hints.tlsDescRefs = []) (hNoTailA : hints.tailAllocCallees = [])
    (hNoIndE : hints.indCalleesExt = []) (hNoTailI : hints.tailAllocIndCallees = [])
    (hNoJT : hints.jumpTablesExt = [])
    (hCode : ctx ⊢ CodeAtomLoaded canon (driftPullPlacementTarget pl canon.id atom.id t.symMap))
    (hVen : ctx ⊢ AtomVeneersLoaded canon (driftPullPlacementTarget pl canon.id atom.id t.symMap))
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed))
    (hWpStack : ∀ (Pool : SepProp) (ab : AllocaId → BitVec 64),
      len.toNat ≤ driftsortStackCap elemSize →
      (P ∗ Pool ∗ allocaRes fn2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftMainStackEnv (driftPullPlacementTarget pl canon.id atom.id t.symMap) canon.id
          ccTable elemSize ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } fn2 ab
        (fun rets => |==> (allocaRes fn2.allocas ab ∗ matchGprList 0 rets fun _ => Q ∗ Pool))
        (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
        (fun out _ => onExit out) [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr])
    (hWpHeap : ∀ (PoolPre PoolPost : SepProp)
        (ho : HeapScratchOps onExit (driftPullPlacementTarget pl canon.id atom.id t.symMap) ctx
          elemSize elemAlign len.toNat PoolPre PoolPost ops.allocStackNeed ops.deallocStackNeed)
        (ab : AllocaId → BitVec 64),
      driftsortStackCap elemSize < len.toNat →
      elemSize * len.toNat < 2 ^ 62 →
      (P ∗ PoolPre ∗ allocaRes fn2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftMainHeapEnv canon.id ccTable ptr len cmpPtr P Q driftStackNeed ho ab)
        { tlsBase := 0#64 } fn2 ab
        (fun rets => |==> (allocaRes fn2.allocas ab ∗ matchGprList 0 rets fun _ => Q ∗ PoolPost))
        (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ PoolPost)
        (fun out _ => onExit out) [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr])
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fn1 = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed) := by
  let plCanon := driftPullPlacementTarget pl canon.id atom.id t.symMap
  have hEntry : plCanon.atomAddr canon.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canon.id atom.id t.symMap
  have hSortC : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymSort)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed) := by
    intro sp sc; simpa [plCanon, DriftsortMainTargets.symMap] using hSort sp sc
  refine fnSpecAt_of_pre_prop (φ := elemSize * len.toNat < 2 ^ 62 ∧ ops.CanSort b elemSize elemAlign len.toNat)
    (fun args => by
      simp only [driftsortMainSpec, CallSpec.fn3_void]
      refine pure_sepConj_elim_left fun h => ?_
      exact pure_sepConj_intro_left ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        (pure_sepConj_intro_left h Entails.rfl)) ?_
  intro ⟨hLenBnd, hCanSort⟩
  rw [← hEntry]
  by_cases hLe : len.toNat ≤ driftsortStackCap elemSize
  · have hAfter : ops.afterSort b elemSize len.toNat = b := by
      simp [DriftsortAllocOps.afterSort, hLe]
    obtain ⟨hC, hT⟩ := driftMainStackEnv_calls_ok canon ccTable hints fn1 elemSize ptr len cmpPtr
      P Q driftStackNeed ops.allocStackNeed ops.deallocStackNeed
      (fun bk hb av => (fnNoTail012_spec hNoTail012 bk hb av).1) hCallees hCc1 hSortC
    have hLower := driftsortMain_lowerSound_tailAlloca canon ccTable
      (aapcs64CallConv 3 0 0 0 false) hints fn1 fn2 driftStackNeed ops.allocStackNeed
      ops.deallocStackNeed
      (driftMainStackEnv plCanon canon.id ccTable elemSize ptr len cmpPtr P Q driftStackNeed)
      hcc (fun _ h => h) hNoTls hChk hFn2 hFrame hCallees
      hNoData hNoInd hNoGot hNoSyms hNoIndC hNoGotP hNoTlsD hNoTailA hNoIndE hNoTailI hNoJT
      hCode hVen hC hT (hNoStxr := hNoStxr)
    refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 3) (nRets := 0)
      (sn := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
      (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
      rfl (Nat.le_refl _) ?_
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower fun args ab _ => ?_
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
    rw [sepConj_comm]
    refine Entails.trans (sepConj_mono_right _ matchGprList_3_elim) ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun x0 => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun x1 => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun x2 => ?_
    refine Entails.trans (by sep_perm :
      (allocaRes fn2.allocas ab ∗ ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗
        (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed).pre
          [.gpr x0, .gpr x1, .gpr x2]) ⊢
      ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗
        ((driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed).pre
          [.gpr x0, .gpr x1, .gpr x2] ∗ allocaRes fn2.allocas ab)) ?_
    refine pure_sepConj_elim_left fun hArgs => ?_
    subst hArgs
    dsimp only [driftsortMainSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, _, _⟩ => ?_
    subst x0; subst x1; subst x2
    rw [hAfter]
    refine Entails.trans (by sep_perm) ?_
    refine Entails.trans (hWpStack (ops.Pool b) ab hLe) ?_
    refine wpFnTerm_mono arm64V4Arch .erased _ _ fn2 ab
      (fun rets => bupd_mono (sepConj_mono_right _ (by
        dsimp only [matchGprList]
        exact Entails.rfl)))
      (fun rets => bupd_mono (by
        dsimp only [matchGprList]
        exact Entails.rfl))
      (fun _ _ h => h) _
  · have hGt : driftsortStackCap elemSize < len.toNat := by omega
    obtain ⟨hCanA, hCanD⟩ := hCanSort hGt
    let req := elemSize * driftsortScratchCap elemSize len.toNat
    have hAfter : ops.afterSort b elemSize len.toNat =
        ops.afterDealloc (ops.afterAlloc b req) req := by
      simp [DriftsortAllocOps.afterSort, hLe, req]
    let ho : HeapScratchOps onExit plCanon ctx elemSize elemAlign len.toNat
        (ops.Pool b) (ops.Pool (ops.afterSort b elemSize len.toNat))
        ops.allocStackNeed ops.deallocStackNeed := {
      Block := ops.Block
      ValidAlloc := ops.ValidAlloc
      validAlloc_ne_zero := fun p r a hv => (ops.validAlloc_basic p r a hv).1
      PoolMid := ops.Pool (ops.afterAlloc b req)
      no_alloc_ok := by
        have hAddr : plCanon.symAddr driftSymNoAllocShim = pl.symAddr ops.noAllocSym := by
          simpa [plCanon, DriftsortMainTargets.symMap, driftSymNoAllocShim, driftSymSort] using
            hNoAllocAddr
        rw [hAddr]
        exact hAllocCtx.trans ops.no_alloc_shim_fnSpecAt
      alloc_ok := by
        have hAddr : plCanon.symAddr driftSymAlloc = pl.symAddr ops.allocSym := by
          simpa [plCanon, DriftsortMainTargets.symMap, driftSymAlloc, driftSymSort,
            driftSymNoAllocShim] using hAllocAddr
        rw [hAddr]
        exact hAllocCtx.trans (ops.rust_alloc_fnSpecAt b req elemAlign hCanA)
      dealloc_ok := fun p hv => by
        have hAddr : plCanon.symAddr driftSymDealloc = pl.symAddr ops.deallocSym := by
          simpa [plCanon, DriftsortMainTargets.symMap, driftSymDealloc, driftSymSort,
            driftSymNoAllocShim, driftSymAlloc] using hDeallocAddr
        rw [hAddr, hAfter]
        exact hAllocCtx.trans (ops.rust_dealloc_fnSpecAt (ops.afterAlloc b req) p req elemAlign hv hCanD)
    }
    obtain ⟨hC, hT⟩ := driftMainHeapEnv_calls_ok canon ccTable hints fn1 ptr len cmpPtr
      P Q driftStackNeed ho hAllocas (fnNoTail012_spec hNoTail012) (fnNoCall3_spec hNoCall3)
      hCallees hCc1 hCc2 hCc3 hCc4 hSortC
    have hLower := driftsortMain_lowerSound_tailAlloca canon ccTable
      (aapcs64CallConv 3 0 0 0 false) hints fn1 fn2 driftStackNeed ops.allocStackNeed
      ops.deallocStackNeed
      (driftMainHeapEnv canon.id ccTable ptr len cmpPtr P Q driftStackNeed ho)
      hcc (fun _ h => h) hNoTls hChk hFn2 hFrame hCallees
      hNoData hNoInd hNoGot hNoSyms hNoIndC hNoGotP hNoTlsD hNoTailA hNoIndE hNoTailI hNoJT
      hCode hVen hC hT (hNoStxr := hNoStxr)
    refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 3) (nRets := 0)
      (sn := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
      (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
      rfl (Nat.le_refl _) ?_
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower fun args ab _ => ?_
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
    rw [sepConj_comm]
    refine Entails.trans (sepConj_mono_right _ matchGprList_3_elim) ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun x0 => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun x1 => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun x2 => ?_
    refine Entails.trans (by sep_perm :
      (allocaRes fn2.allocas ab ∗ ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗
        (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed).pre
          [.gpr x0, .gpr x1, .gpr x2]) ⊢
      ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗
        ((driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed).pre
          [.gpr x0, .gpr x1, .gpr x2] ∗ allocaRes fn2.allocas ab)) ?_
    refine pure_sepConj_elim_left fun hArgs => ?_
    subst hArgs
    dsimp only [driftsortMainSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, _, _⟩ => ?_
    subst x0; subst x1; subst x2
    refine Entails.trans (by sep_perm) ?_
    refine Entails.trans (hWpHeap (ops.Pool b) (ops.Pool (ops.afterSort b elemSize len.toNat))
      ho ab hGt hLenBnd) ?_
    refine wpFnTerm_mono arm64V4Arch .erased _ _ fn2 ab
      (fun rets => bupd_mono (sepConj_mono_right _ (by
        dsimp only [matchGprList]
        exact Entails.rfl)))
      (fun rets => bupd_mono (by
        dsimp only [matchGprList]
        exact Entails.rfl))
      (fun _ _ h => h) _

private theorem driftsortMain_export_stack_only
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (canon atom : CodeAtom) (t : DriftsortMainTargets)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (fn1 fn2 : V4Fn)
    (elemSize : Nat)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hcc : ccTable.lookup fn1.cc = some (aapcs64CallConv 3 0 0 0 false))
    (hNoTls : fnUsesTlsBase fn1 = false)
    (hChk : checkArm64Atom canon ccTable hints fn1 = true)
    (hFn2 : fn2 = L2.raiseFn .erased fn1 {})
    (hFrame : hints.frameSize = 4176)
    (hNoTail012 : fnNoTail012 fn1 = true)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym driftSymSort false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 1, target := .sym driftSymNoAllocShim false, addend := 0, ccId := 2, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 2, target := .sym driftSymAlloc false, addend := 0, ccId := 3, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] },
      { sym := 3, target := .sym driftSymDealloc false, addend := 0, ccId := 4, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [] }])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hNoData : hints.dataRefs = []) (hNoInd : hints.indCalls = [])
    (hNoGot : hints.gotRefs = []) (hNoSyms : hints.syms = [])
    (hNoIndC : hints.indCallees = []) (hNoGotP : hints.gotPairs = [])
    (hNoTlsD : hints.tlsDescRefs = []) (hNoTailA : hints.tailAllocCallees = [])
    (hNoIndE : hints.indCalleesExt = []) (hNoTailI : hints.tailAllocIndCallees = [])
    (hNoJT : hints.jumpTablesExt = [])
    (hCode : ctx ⊢ CodeAtomLoaded canon (driftPullPlacementTarget pl canon.id atom.id t.symMap))
    (hVen : ctx ⊢ AtomVeneersLoaded canon (driftPullPlacementTarget pl canon.id atom.id t.symMap))
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed))
    (hWpStack : ∀ (Pool : SepProp) (ab : AllocaId → BitVec 64),
      len.toNat ≤ driftsortStackCap elemSize →
      (P ∗ Pool ∗ allocaRes fn2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftMainStackEnv (driftPullPlacementTarget pl canon.id atom.id t.symMap) canon.id
          ccTable elemSize ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } fn2 ab
        (fun rets => |==> (allocaRes fn2.allocas ab ∗ matchGprList 0 rets fun _ => Q ∗ Pool))
        (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
        (fun out _ => onExit out) [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr])
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fn1 = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed) := by
  let plCanon := driftPullPlacementTarget pl canon.id atom.id t.symMap
  have hEntry : plCanon.atomAddr canon.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canon.id atom.id t.symMap
  have hSortC : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (plCanon.symAddr driftSymSort)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed) := by
    intro sp sc; simpa [plCanon, DriftsortMainTargets.symMap] using hSort sp sc
  refine fnSpecAt_of_pre_prop (φ := len.toNat ≤ driftsortStackCap elemSize)
    (fun args => by
      simp only [driftsortMainStackOnlySpec, CallSpec.fn3_void]
      refine pure_sepConj_elim_left fun h => ?_
      exact pure_sepConj_intro_left h.2.2.2.2.2 (pure_sepConj_intro_left h Entails.rfl)) ?_
  intro hLe
  rw [← hEntry]
  obtain ⟨hC, hT⟩ := driftMainStackEnv_calls_ok canon ccTable hints fn1 elemSize ptr len cmpPtr
    P Q driftStackNeed 0 0 (fun bk hb av => (fnNoTail012_spec hNoTail012 bk hb av).1)
    hCallees hCc1 hSortC
  have hLower := driftsortMain_lowerSound_tailAlloca canon ccTable
    (aapcs64CallConv 3 0 0 0 false) hints fn1 fn2 driftStackNeed 0 0
    (driftMainStackEnv plCanon canon.id ccTable elemSize ptr len cmpPtr P Q driftStackNeed)
    hcc (fun _ h => h) hNoTls hChk hFn2 hFrame hCallees
    hNoData hNoInd hNoGot hNoSyms hNoIndC hNoGotP hNoTlsD hNoTailA hNoIndE hNoTailI hNoJT
    hCode hVen hC hT (hNoStxr := hNoStxr)
  have hNeedEq : driftsortMainStackNeed driftStackNeed 0 0 =
      driftsortMainStackOnlyNeed driftStackNeed := by
    simp [driftsortMainStackNeed, driftsortMainStackOnlyNeed]
  rw [hNeedEq] at hLower
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 3) (nRets := 0)
    (sn := driftsortMainStackOnlyNeed driftStackNeed)
    (stackNeed := driftsortMainStackOnlyNeed driftStackNeed)
    rfl (Nat.le_refl _) ?_
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower fun args ab _ => ?_
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
  rw [sepConj_comm]
  refine Entails.trans (sepConj_mono_right _ matchGprList_3_elim) ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun x0 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun x1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun x2 => ?_
  refine Entails.trans (by sep_perm :
    (allocaRes fn2.allocas ab ∗ ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗
      (driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed).pre
        [.gpr x0, .gpr x1, .gpr x2]) ⊢
    ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗
      ((driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed).pre
        [.gpr x0, .gpr x1, .gpr x2] ∗ allocaRes fn2.allocas ab)) ?_
  refine pure_sepConj_elim_left fun hArgs => ?_
  subst hArgs
  dsimp only [driftsortMainStackOnlySpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, _⟩ => ?_
  subst x0; subst x1; subst x2
  refine Entails.trans (by sep_perm : P ∗ allocaRes fn2.allocas ab ⊢ P ∗ emp ∗ allocaRes fn2.allocas ab) ?_
  refine Entails.trans (hWpStack emp ab hLe) ?_
  refine wpFnTerm_mono arm64V4Arch .erased _ _ fn2 ab
    (fun rets => bupd_mono (sepConj_mono_right _ (by
      cases rets with
      | nil => dsimp only [matchGprList]; sep_perm
      | cons _ _ => dsimp only [matchGprList]; exact pure_elim False.elim)))
    (fun rets => bupd_mono (by
      cases rets with
      | nil => dsimp only [matchGprList]; sep_perm
      | cons _ _ => dsimp only [matchGprList]; exact pure_elim False.elim))
    (fun _ _ h => h) _

/-- Full stack + heap `FnSpecAt` for `driftsort_main` (`2A1`: `elemSize = 2, elemAlign = 1`). -/
public theorem ruststd_driftsort_main_2a1_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 2 1 b ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_full driftsortMain2A1CanonAtom atom t driftsortMain2A1_ccTable
    driftsortMain2A1_hints driftsortMain2A1_l1 driftsortMain2A1_l2 2 1 ops b ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain2A1_atom_ok rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain2A1Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain2A1Atom hMatch))
    hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort
    (fun Pool ab hLe => driftsortMain2A1_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)
    (fun _ _ ho ab hGt hBnd => driftsortMain2A1_wp_heap ptr len cmpPtr P Q driftStackNeed ho ab hGt hBnd)

/-- Full stack + heap `AbiCallOk` for `driftsort_main` (`2A1`: `elemSize = 2, elemAlign = 1`). -/
public theorem ruststd_driftsort_main_2a1_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 2 1 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_2a1_fnSpecAt atom t ops b ptr len cmpPtr P Q
    driftStackNeed hMatch hCode hVen hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort)

/-- Stack-only `FnSpecAt` for `driftsort_main` (`2A1`: `len ≤ 2048`, zero allocator ops). -/
public theorem ruststd_driftsort_main_2a1_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_stack_only driftsortMain2A1CanonAtom atom t driftsortMain2A1_ccTable
    driftsortMain2A1_hints driftsortMain2A1_l1 driftsortMain2A1_l2 2 ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain2A1_atom_ok rfl rfl
    (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain2A1Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain2A1Atom hMatch))
    hSort
    (fun Pool ab hLe => driftsortMain2A1_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)

/-- Stack-only `AbiCallOk` for `driftsort_main` (`2A1`: `len ≤ 2048`, zero allocator ops). -/
public theorem ruststd_driftsort_main_2a1_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_2a1_stack_only_fnSpecAt atom t ptr len cmpPtr
    P Q driftStackNeed hMatch hCode hVen hSort)

/-! ## 4. Layout `24A8` (`elemSize = 24, elemAlign = 8`) -/

private theorem driftsortMain24A8_wp_stack
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    (ptr len cmpPtr : BitVec 64) (P Q Pool : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hLenLe : len.toNat ≤ driftsortStackCap 24) :
    (P ∗ Pool ∗ allocaRes driftsortMain24A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainStackEnv plCanon canonDriftsortMain24A8AtomId
        driftsortMain24A8_ccTable 24 ptr len cmpPtr P Q driftStackNeed ab)
      { tlsBase := 0#64 } driftsortMain24A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain24A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ Pool))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain24A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ Pool ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ Pool))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 24
  have hCond : (171#64).ule (if (len - len >>> 1).ult
        (if len.ult 333333#64 = true then len else 333333#64) = true then
      if len.ult 333333#64 = true then len else 333333#64
    else len - len >>> 1) = false := by
    rw [show (333333#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 24) from rfl, hx8]
    exact bv64_drift_ule_false (elemSize := 24) (by omega) (by omega) hLenLe
  refine entails_ite_false hCond ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftSortStackCallSpec 24 ptr len (ab 0) cmpPtr P Q driftStackNeed)
    (xs := [ptr, len, ab 0, 170#64,
      BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
    (F := Pool)
    (Arm64EnvCtx.withCall_self _ 0 1 _) rfl rfl ?_ ?_
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
    refine Entails.trans ?_ (sepConj_mono_left Pool
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
        by omega, by omega, hLenLe⟩ Entails.rfl))
    sep_perm
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void]
    prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left (Q ∗ Pool)
      (pure_sepConj_intro_left hAbBnd (Entails.of_eq (sepConj_emp _).symm)))
    sep_perm

private theorem driftsortMain24A8_wp_heap
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement} {ctx : SepProp}
    {PoolPre PoolPost : SepProp} {allocStackNeed deallocStackNeed : Nat}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx 24 8 len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (ab : AllocaId → BitVec 64)
    (hLenGt : driftsortStackCap 24 < len.toNat)
    (hLenBnd : 24 * len.toNat < 2 ^ 62) :
    (P ∗ PoolPre ∗ allocaRes driftsortMain24A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainHeapEnv canonDriftsortMain24A8AtomId driftsortMain24A8_ccTable
        ptr len cmpPtr P Q driftStackNeed ho ab)
      { tlsBase := 0#64 } driftsortMain24A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain24A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ PoolPost))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ PoolPost)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain24A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ PoolPre ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ PoolPre))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 24
  have hCond : (171#64).ule (if (len - len >>> 1).ult
        (if len.ult 333333#64 = true then len else 333333#64) = true then
      if len.ult 333333#64 = true then len else 333333#64
    else len - len >>> 1) = true := by
    rw [show (333333#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 24) from rfl, hx8]
    exact bv64_drift_ule_true (elemSize := 24) (by omega) (by omega) hLenGt
  refine entails_ite_true hCond ?_
  rw [show (333333#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 24) from rfl, hx8,
    bv64_drift_x20 len 24]
  obtain ⟨_, hScGe, hScLe⟩ := driftsortScratchCap_of_gt_stackCap (elemSize := 24) (len := len.toNat)
    (by omega) (by omega) hLenGt
  have hReqLt : 24 * driftsortScratchCap 24 len.toNat < 2 ^ 62 := by omega
  have hScLt : driftsortScratchCap 24 len.toNat < 2 ^ 62 := by omega
  have hMul24 := bv64_mul24_eq (n := driftsortScratchCap 24 len.toNat) (by omega)
  prog_enter
  prog_steps
  rw [hMul24]
  have hOvf : (len - len >>> 1).ule 0x0555555555555555#64 = true := by
    rw [bv64_sub_ushr1 len]
    exact bv64_ule_ofNat_true (by omega) (by omega) (by omega)
  refine entails_ite_true hOvf ?_
  prog_enter
  prog_steps
  have hNe0 : (BitVec.ofNat 64 (24 * driftsortScratchCap 24 len.toNat) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; exact bv64_ofNat_ne_zero (by omega) (by omega)
  refine entails_ite_false hNe0 ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftsortNoAllocShimCallSpec) (xs := [])
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P ∗ PoolPre)
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ 1 2 _)))
    rfl rfl ?_ ?_
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    sep_perm
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    prog_steps
    let req := 24 * driftsortScratchCap 24 len.toNat
    refine arm64WpOps_call_gpr1
      (spec := CallSpec.fn2 allocStackNeed
        (pre := fun size al =>
          ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 8⌝ ∗ PoolPre)
        (post := fun _ _ p =>
          ⌜ho.ValidAlloc p req 8⌝ ∗ ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid))
      (xs := [BitVec.ofNat 64 req, 8#64])
      (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P)
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 2 3 _)) rfl rfl ?_ ?_
    · dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      sep_perm
    · intro p
      dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hValid => ?_
      prog_steps
      have hpNe : (p == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact ho.validAlloc_ne_zero p req 8 hValid
      refine entails_ite_false hpNe ?_
      prog_enter
      prog_steps
      let sc := BitVec.ofNat 64 (driftsortScratchCap 24 len.toNat)
      have hScNat : sc.toNat = driftsortScratchCap 24 len.toNat := by
        simp only [sc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : driftsortScratchCap 24 len.toNat < 2 ^ 64)]
      refine arm64WpOps_call_gpr0
        (spec := driftSortAbstractSpec 24 ptr len p sc (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)
        (xs := [ptr, len, p, sc,
          BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
          ho.Block p req ∗ ho.PoolMid)
        (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
          (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)))) rfl rfl ?_ ?_
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
        rw [hScNat]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
            by have := driftsortScratchCap_ge_half 24 len.toNat; have := driftsortScratchCap_ge_48 24 len.toNat; omega,
            by omega⟩ Entails.rfl))
        sep_perm
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void]
        rw [hScNat]
        prog_steps
        refine arm64WpTerm_tailCall_probe_gpr0 (ab := ab) (nArgs := 3)
          (spec := CallSpec.fn3_void deallocStackNeed
            (pre := fun x0 x1 x2 =>
              ⌜x0 = p ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 8⌝ ∗
              ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid)
            (post := fun _ _ _ => PoolPost))
          (xs := [p, (sc + (sc <<< 1)) <<< 3, 8#64]) (F := Q)
          (Arm64EnvCtx.withCallFam_self _ 3 4 _
            (⟨p, hValid⟩ : { p : BitVec 64 // ho.ValidAlloc p req 8 })) rfl rfl hAbBnd ?_ ?_
        · dsimp only [CallSpec.fn3_void, List.map, CallSpec.a64]
          rw [show (sc + (sc <<< 1)) <<< 3 = BitVec.ofNat 64 req from hMul24]
          refine Entails.trans ?_ (sepConj_mono_left Q
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl))))
          sep_perm
        · dsimp only [CallSpec.fn3_void]
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [matchGprList]
          sep_perm

/-- Full stack + heap `FnSpecAt` for `driftsort_main` (`24A8`: `elemSize = 24, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_24a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain24A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 24 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 24 8 b ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_full driftsortMain24A8CanonAtom atom t driftsortMain24A8_ccTable
    driftsortMain24A8_hints driftsortMain24A8_l1 driftsortMain24A8_l2 24 8 ops b ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain24A8_atom_ok rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain24A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain24A8Atom hMatch))
    hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort
    (fun Pool ab hLe => driftsortMain24A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)
    (fun _ _ ho ab hGt hBnd => driftsortMain24A8_wp_heap ptr len cmpPtr P Q driftStackNeed ho ab hGt hBnd)

/-- Full stack + heap `AbiCallOk` for `driftsort_main` (`24A8`: `elemSize = 24, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_24a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain24A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 24 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 24 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_24a8_fnSpecAt atom t ops b ptr len cmpPtr P Q
    driftStackNeed hMatch hCode hVen hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort)

/-- Stack-only `FnSpecAt` for `driftsort_main` (`24A8`: `len ≤ 170`, zero allocator ops). -/
public theorem ruststd_driftsort_main_24a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain24A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 24 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 24 ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_stack_only driftsortMain24A8CanonAtom atom t driftsortMain24A8_ccTable
    driftsortMain24A8_hints driftsortMain24A8_l1 driftsortMain24A8_l2 24 ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain24A8_atom_ok rfl rfl
    (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain24A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain24A8Atom hMatch))
    hSort
    (fun Pool ab hLe => driftsortMain24A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)

/-- Stack-only `AbiCallOk` for `driftsort_main` (`24A8`: `len ≤ 170`, zero allocator ops). -/
public theorem ruststd_driftsort_main_24a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain24A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 24 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 24 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_24a8_stack_only_fnSpecAt atom t ptr len cmpPtr
    P Q driftStackNeed hMatch hCode hVen hSort)

/-! ## 5. Layout `48A8` (`elemSize = 48, elemAlign = 8`) -/

private theorem driftsortMain48A8_wp_stack
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    (ptr len cmpPtr : BitVec 64) (P Q Pool : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hLenLe : len.toNat ≤ driftsortStackCap 48) :
    (P ∗ Pool ∗ allocaRes driftsortMain48A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainStackEnv plCanon canonDriftsortMain48A8AtomId
        driftsortMain48A8_ccTable 48 ptr len cmpPtr P Q driftStackNeed ab)
      { tlsBase := 0#64 } driftsortMain48A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain48A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ Pool))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain48A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ Pool ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ Pool))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 48
  have hCond : (86#64).ule (if (len - len >>> 1).ult
        (if len.ult 166666#64 = true then len else 166666#64) = true then
      if len.ult 166666#64 = true then len else 166666#64
    else len - len >>> 1) = false := by
    rw [show (166666#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 48) from rfl, hx8]
    exact bv64_drift_ule_false (elemSize := 48) (by omega) (by omega) hLenLe
  refine entails_ite_false hCond ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftSortStackCallSpec 48 ptr len (ab 0) cmpPtr P Q driftStackNeed)
    (xs := [ptr, len, ab 0, 85#64,
      BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
    (F := Pool)
    (Arm64EnvCtx.withCall_self _ 0 1 _) rfl rfl ?_ ?_
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
    refine Entails.trans ?_ (sepConj_mono_left Pool
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
        by omega, by omega, hLenLe⟩ Entails.rfl))
    sep_perm
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void]
    prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left (Q ∗ Pool)
      (pure_sepConj_intro_left hAbBnd (Entails.of_eq (sepConj_emp _).symm)))
    sep_perm

private theorem driftsortMain48A8_wp_heap
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement} {ctx : SepProp}
    {PoolPre PoolPost : SepProp} {allocStackNeed deallocStackNeed : Nat}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx 48 8 len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (ab : AllocaId → BitVec 64)
    (hLenGt : driftsortStackCap 48 < len.toNat)
    (hLenBnd : 48 * len.toNat < 2 ^ 62) :
    (P ∗ PoolPre ∗ allocaRes driftsortMain48A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainHeapEnv canonDriftsortMain48A8AtomId driftsortMain48A8_ccTable
        ptr len cmpPtr P Q driftStackNeed ho ab)
      { tlsBase := 0#64 } driftsortMain48A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain48A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ PoolPost))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ PoolPost)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain48A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ PoolPre ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ PoolPre))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 48
  have hCond : (86#64).ule (if (len - len >>> 1).ult
        (if len.ult 166666#64 = true then len else 166666#64) = true then
      if len.ult 166666#64 = true then len else 166666#64
    else len - len >>> 1) = true := by
    rw [show (166666#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 48) from rfl, hx8]
    exact bv64_drift_ule_true (elemSize := 48) (by omega) (by omega) hLenGt
  refine entails_ite_true hCond ?_
  rw [show (166666#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 48) from rfl, hx8,
    bv64_drift_x20 len 48]
  obtain ⟨_, hScGe, hScLe⟩ := driftsortScratchCap_of_gt_stackCap (elemSize := 48) (len := len.toNat)
    (by omega) (by omega) hLenGt
  have hReqLt : 48 * driftsortScratchCap 48 len.toNat < 2 ^ 62 := by omega
  have hScLt : driftsortScratchCap 48 len.toNat < 2 ^ 62 := by omega
  have hMul48 := bv64_mul48_eq (n := driftsortScratchCap 48 len.toNat) (by omega)
  prog_enter
  prog_steps
  rw [hMul48]
  have hOvf : (len - len >>> 1).ule 0x02aaaaaaaaaaaaaa#64 = true := by
    rw [bv64_sub_ushr1 len]
    exact bv64_ule_ofNat_true (by omega) (by omega) (by omega)
  refine entails_ite_true hOvf ?_
  prog_enter
  prog_steps
  have hNe0 : (BitVec.ofNat 64 (48 * driftsortScratchCap 48 len.toNat) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; exact bv64_ofNat_ne_zero (by omega) (by omega)
  refine entails_ite_false hNe0 ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftsortNoAllocShimCallSpec) (xs := [])
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P ∗ PoolPre)
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ 1 2 _)))
    rfl rfl ?_ ?_
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    sep_perm
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    prog_steps
    let req := 48 * driftsortScratchCap 48 len.toNat
    refine arm64WpOps_call_gpr1
      (spec := CallSpec.fn2 allocStackNeed
        (pre := fun size al =>
          ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 8⌝ ∗ PoolPre)
        (post := fun _ _ p =>
          ⌜ho.ValidAlloc p req 8⌝ ∗ ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid))
      (xs := [BitVec.ofNat 64 req, 8#64])
      (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P)
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 2 3 _)) rfl rfl ?_ ?_
    · dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      sep_perm
    · intro p
      dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hValid => ?_
      prog_steps
      have hpNe : (p == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact ho.validAlloc_ne_zero p req 8 hValid
      refine entails_ite_false hpNe ?_
      prog_enter
      prog_steps
      let sc := BitVec.ofNat 64 (driftsortScratchCap 48 len.toNat)
      have hScNat : sc.toNat = driftsortScratchCap 48 len.toNat := by
        simp only [sc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : driftsortScratchCap 48 len.toNat < 2 ^ 64)]
      refine arm64WpOps_call_gpr0
        (spec := driftSortAbstractSpec 48 ptr len p sc (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)
        (xs := [ptr, len, p, sc,
          BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
          ho.Block p req ∗ ho.PoolMid)
        (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
          (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)))) rfl rfl ?_ ?_
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
        rw [hScNat]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
            by have := driftsortScratchCap_ge_half 48 len.toNat; have := driftsortScratchCap_ge_48 48 len.toNat; omega,
            by omega⟩ Entails.rfl))
        sep_perm
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void]
        rw [hScNat]
        prog_steps
        refine arm64WpTerm_tailCall_probe_gpr0 (ab := ab) (nArgs := 3)
          (spec := CallSpec.fn3_void deallocStackNeed
            (pre := fun x0 x1 x2 =>
              ⌜x0 = p ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 8⌝ ∗
              ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid)
            (post := fun _ _ _ => PoolPost))
          (xs := [p, (sc + (sc <<< 1)) <<< 4, 8#64]) (F := Q)
          (Arm64EnvCtx.withCallFam_self _ 3 4 _
            (⟨p, hValid⟩ : { p : BitVec 64 // ho.ValidAlloc p req 8 })) rfl rfl hAbBnd ?_ ?_
        · dsimp only [CallSpec.fn3_void, List.map, CallSpec.a64]
          rw [show (sc + (sc <<< 1)) <<< 4 = BitVec.ofNat 64 req from hMul48]
          refine Entails.trans ?_ (sepConj_mono_left Q
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl))))
          sep_perm
        · dsimp only [CallSpec.fn3_void]
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [matchGprList]
          sep_perm

/-- Full stack + heap `FnSpecAt` for `driftsort_main` (`48A8`: `elemSize = 48, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_48a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain48A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 48 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 48 8 b ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_full driftsortMain48A8CanonAtom atom t driftsortMain48A8_ccTable
    driftsortMain48A8_hints driftsortMain48A8_l1 driftsortMain48A8_l2 48 8 ops b ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain48A8_atom_ok rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain48A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain48A8Atom hMatch))
    hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort
    (fun Pool ab hLe => driftsortMain48A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)
    (fun _ _ ho ab hGt hBnd => driftsortMain48A8_wp_heap ptr len cmpPtr P Q driftStackNeed ho ab hGt hBnd)

/-- Full stack + heap `AbiCallOk` for `driftsort_main` (`48A8`: `elemSize = 48, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_48a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain48A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 48 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 48 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_48a8_fnSpecAt atom t ops b ptr len cmpPtr P Q
    driftStackNeed hMatch hCode hVen hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort)

/-- Stack-only `FnSpecAt` for `driftsort_main` (`48A8`: `len ≤ 85`, zero allocator ops). -/
public theorem ruststd_driftsort_main_48a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain48A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 48 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 48 ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_stack_only driftsortMain48A8CanonAtom atom t driftsortMain48A8_ccTable
    driftsortMain48A8_hints driftsortMain48A8_l1 driftsortMain48A8_l2 48 ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain48A8_atom_ok rfl rfl
    (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain48A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain48A8Atom hMatch))
    hSort
    (fun Pool ab hLe => driftsortMain48A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)

/-- Stack-only `AbiCallOk` for `driftsort_main` (`48A8`: `len ≤ 85`, zero allocator ops). -/
public theorem ruststd_driftsort_main_48a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain48A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 48 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 48 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_48a8_stack_only_fnSpecAt atom t ptr len cmpPtr
    P Q driftStackNeed hMatch hCode hVen hSort)

/-! ## 6. Layout `56A8` (`elemSize = 56, elemAlign = 8`) -/

private theorem driftsortMain56A8_wp_stack
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    (ptr len cmpPtr : BitVec 64) (P Q Pool : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hLenLe : len.toNat ≤ driftsortStackCap 56) :
    (P ∗ Pool ∗ allocaRes driftsortMain56A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainStackEnv plCanon canonDriftsortMain56A8AtomId
        driftsortMain56A8_ccTable 56 ptr len cmpPtr P Q driftStackNeed ab)
      { tlsBase := 0#64 } driftsortMain56A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain56A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ Pool))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain56A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ Pool ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ Pool))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 56
  have hCond : (74#64).ule (if (len - len >>> 1).ult
        (if len.ult 142857#64 = true then len else 142857#64) = true then
      if len.ult 142857#64 = true then len else 142857#64
    else len - len >>> 1) = false := by
    rw [show (142857#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 56) from rfl, hx8]
    exact bv64_drift_ule_false (elemSize := 56) (by omega) (by omega) hLenLe
  refine entails_ite_false hCond ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftSortStackCallSpec 56 ptr len (ab 0) cmpPtr P Q driftStackNeed)
    (xs := [ptr, len, ab 0, 73#64,
      BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
    (F := Pool)
    (Arm64EnvCtx.withCall_self _ 0 1 _) rfl rfl ?_ ?_
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
    refine Entails.trans ?_ (sepConj_mono_left Pool
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
        by omega, by omega, hLenLe⟩ Entails.rfl))
    sep_perm
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void]
    prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left (Q ∗ Pool)
      (pure_sepConj_intro_left hAbBnd (Entails.of_eq (sepConj_emp _).symm)))
    sep_perm

private theorem driftsortMain56A8_wp_heap
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement} {ctx : SepProp}
    {PoolPre PoolPost : SepProp} {allocStackNeed deallocStackNeed : Nat}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx 56 8 len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (ab : AllocaId → BitVec 64)
    (hLenGt : driftsortStackCap 56 < len.toNat)
    (hLenBnd : 56 * len.toNat < 2 ^ 62) :
    (P ∗ PoolPre ∗ allocaRes driftsortMain56A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainHeapEnv canonDriftsortMain56A8AtomId driftsortMain56A8_ccTable
        ptr len cmpPtr P Q driftStackNeed ho ab)
      { tlsBase := 0#64 } driftsortMain56A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain56A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ PoolPost))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ PoolPost)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain56A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ PoolPre ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ PoolPre))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 56
  have hCond : (74#64).ule (if (len - len >>> 1).ult
        (if len.ult 142857#64 = true then len else 142857#64) = true then
      if len.ult 142857#64 = true then len else 142857#64
    else len - len >>> 1) = true := by
    rw [show (142857#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 56) from rfl, hx8]
    exact bv64_drift_ule_true (elemSize := 56) (by omega) (by omega) hLenGt
  refine entails_ite_true hCond ?_
  rw [show (142857#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 56) from rfl, hx8,
    bv64_drift_x20 len 56]
  obtain ⟨_, hScGe, hScLe⟩ := driftsortScratchCap_of_gt_stackCap (elemSize := 56) (len := len.toNat)
    (by omega) (by omega) hLenGt
  have hReqLt : 56 * driftsortScratchCap 56 len.toNat < 2 ^ 62 := by omega
  have hScLt : driftsortScratchCap 56 len.toNat < 2 ^ 62 := by omega
  have hMul56 := bv64_mul56_eq (n := driftsortScratchCap 56 len.toNat) (by omega)
  prog_enter
  prog_steps
  rw [hMul56]
  have hOvf : (len - len >>> 1).ule 0x0249249249249249#64 = true := by
    rw [bv64_sub_ushr1 len]
    exact bv64_ule_ofNat_true (by omega) (by omega) (by omega)
  refine entails_ite_true hOvf ?_
  prog_enter
  prog_steps
  have hNe0 : (BitVec.ofNat 64 (56 * driftsortScratchCap 56 len.toNat) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; exact bv64_ofNat_ne_zero (by omega) (by omega)
  refine entails_ite_false hNe0 ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftsortNoAllocShimCallSpec) (xs := [])
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P ∗ PoolPre)
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ 1 2 _)))
    rfl rfl ?_ ?_
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    sep_perm
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    prog_steps
    let req := 56 * driftsortScratchCap 56 len.toNat
    refine arm64WpOps_call_gpr1
      (spec := CallSpec.fn2 allocStackNeed
        (pre := fun size al =>
          ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 8⌝ ∗ PoolPre)
        (post := fun _ _ p =>
          ⌜ho.ValidAlloc p req 8⌝ ∗ ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid))
      (xs := [BitVec.ofNat 64 req, 8#64])
      (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P)
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 2 3 _)) rfl rfl ?_ ?_
    · dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      sep_perm
    · intro p
      dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hValid => ?_
      prog_steps
      have hpNe : (p == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact ho.validAlloc_ne_zero p req 8 hValid
      refine entails_ite_false hpNe ?_
      prog_enter
      prog_steps
      let sc := BitVec.ofNat 64 (driftsortScratchCap 56 len.toNat)
      have hScNat : sc.toNat = driftsortScratchCap 56 len.toNat := by
        simp only [sc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : driftsortScratchCap 56 len.toNat < 2 ^ 64)]
      refine arm64WpOps_call_gpr0
        (spec := driftSortAbstractSpec 56 ptr len p sc (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)
        (xs := [ptr, len, p, sc,
          BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
          ho.Block p req ∗ ho.PoolMid)
        (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
          (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)))) rfl rfl ?_ ?_
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
        rw [hScNat]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
            by have := driftsortScratchCap_ge_half 56 len.toNat; have := driftsortScratchCap_ge_48 56 len.toNat; omega,
            by omega⟩ Entails.rfl))
        sep_perm
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void]
        rw [hScNat]
        prog_steps
        refine arm64WpTerm_tailCall_probe_gpr0 (ab := ab) (nArgs := 3)
          (spec := CallSpec.fn3_void deallocStackNeed
            (pre := fun x0 x1 x2 =>
              ⌜x0 = p ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 8⌝ ∗
              ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid)
            (post := fun _ _ _ => PoolPost))
          (xs := [p, (sc <<< 6) - (sc <<< 3), 8#64]) (F := Q)
          (Arm64EnvCtx.withCallFam_self _ 3 4 _
            (⟨p, hValid⟩ : { p : BitVec 64 // ho.ValidAlloc p req 8 })) rfl rfl hAbBnd ?_ ?_
        · dsimp only [CallSpec.fn3_void, List.map, CallSpec.a64]
          rw [show (sc <<< 6) - (sc <<< 3) = BitVec.ofNat 64 req from hMul56]
          refine Entails.trans ?_ (sepConj_mono_left Q
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl))))
          sep_perm
        · dsimp only [CallSpec.fn3_void]
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [matchGprList]
          sep_perm

/-- Full stack + heap `FnSpecAt` for `driftsort_main` (`56A8`: `elemSize = 56, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_56a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain56A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 56 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 56 8 b ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_full driftsortMain56A8CanonAtom atom t driftsortMain56A8_ccTable
    driftsortMain56A8_hints driftsortMain56A8_l1 driftsortMain56A8_l2 56 8 ops b ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain56A8_atom_ok rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain56A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain56A8Atom hMatch))
    hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort
    (fun Pool ab hLe => driftsortMain56A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)
    (fun _ _ ho ab hGt hBnd => driftsortMain56A8_wp_heap ptr len cmpPtr P Q driftStackNeed ho ab hGt hBnd)

/-- Full stack + heap `AbiCallOk` for `driftsort_main` (`56A8`: `elemSize = 56, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_56a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain56A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 56 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 56 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_56a8_fnSpecAt atom t ops b ptr len cmpPtr P Q
    driftStackNeed hMatch hCode hVen hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort)

/-- Stack-only `FnSpecAt` for `driftsort_main` (`56A8`: `len ≤ 73`, zero allocator ops). -/
public theorem ruststd_driftsort_main_56a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain56A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 56 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 56 ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_stack_only driftsortMain56A8CanonAtom atom t driftsortMain56A8_ccTable
    driftsortMain56A8_hints driftsortMain56A8_l1 driftsortMain56A8_l2 56 ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain56A8_atom_ok rfl rfl
    (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain56A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain56A8Atom hMatch))
    hSort
    (fun Pool ab hLe => driftsortMain56A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)

/-- Stack-only `AbiCallOk` for `driftsort_main` (`56A8`: `len ≤ 73`, zero allocator ops). -/
public theorem ruststd_driftsort_main_56a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain56A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 56 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 56 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_56a8_stack_only_fnSpecAt atom t ptr len cmpPtr
    P Q driftStackNeed hMatch hCode hVen hSort)

/-! ## 7. Layout `80A8` (`elemSize = 80, elemAlign = 8`) -/

private theorem driftsortMain80A8_wp_stack
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement}
    (ptr len cmpPtr : BitVec 64) (P Q Pool : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hLenLe : len.toNat ≤ driftsortStackCap 80) :
    (P ∗ Pool ∗ allocaRes driftsortMain80A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainStackEnv plCanon canonDriftsortMain80A8AtomId
        driftsortMain80A8_ccTable 80 ptr len cmpPtr P Q driftStackNeed ab)
      { tlsBase := 0#64 } driftsortMain80A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain80A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ Pool))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ Pool)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain80A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ Pool ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ Pool))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 80
  have hCond : (52#64).ule (if (len - len >>> 1).ult
        (if len.ult 100000#64 = true then len else 100000#64) = true then
      if len.ult 100000#64 = true then len else 100000#64
    else len - len >>> 1) = false := by
    rw [show (100000#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 80) from rfl, hx8]
    exact bv64_drift_ule_false (elemSize := 80) (by omega) (by omega) hLenLe
  refine entails_ite_false hCond ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftSortStackCallSpec 80 ptr len (ab 0) cmpPtr P Q driftStackNeed)
    (xs := [ptr, len, ab 0, 51#64,
      BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
    (F := Pool)
    (Arm64EnvCtx.withCall_self _ 0 1 _) rfl rfl ?_ ?_
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
    refine Entails.trans ?_ (sepConj_mono_left Pool
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
        by omega, by omega, hLenLe⟩ Entails.rfl))
    sep_perm
  · dsimp only [driftSortStackCallSpec, CallSpec.fn6_void]
    prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left (Q ∗ Pool)
      (pure_sepConj_intro_left hAbBnd (Entails.of_eq (sepConj_emp _).symm)))
    sep_perm

private theorem driftsortMain80A8_wp_heap
    {onExit : ProcessOutcome → Prop} {plCanon : LinkPlacement} {ctx : SepProp}
    {PoolPre PoolPost : SepProp} {allocStackNeed deallocStackNeed : Nat}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ho : HeapScratchOps onExit plCanon ctx 80 8 len.toNat PoolPre PoolPost
      allocStackNeed deallocStackNeed)
    (ab : AllocaId → BitVec 64)
    (hLenGt : driftsortStackCap 80 < len.toNat)
    (hLenBnd : 80 * len.toNat < 2 ^ 62) :
    (P ∗ PoolPre ∗ allocaRes driftsortMain80A8_l2.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased
      (driftMainHeapEnv canonDriftsortMain80A8AtomId driftsortMain80A8_ccTable
        ptr len cmpPtr P Q driftStackNeed ho ab)
      { tlsBase := 0#64 } driftsortMain80A8_l2 ab
      (fun rets => |==> (allocaRes driftsortMain80A8_l2.allocas ab ∗
        matchGprList 0 rets fun _ => Q ∗ PoolPost))
      (fun rets => |==> matchGprList 0 rets fun _ => Q ∗ PoolPost)
      (fun out _ => onExit out)
      [.int .w64 ptr, .int .w64 len, .int .w64 cmpPtr] := by
  simp only [show driftsortMain80A8_l2.allocas = [{ size := 4096, align := 16 }] from rfl,
    allocaRes_singleton]
  refine Entails.trans (by sep_perm :
    (P ∗ PoolPre ∗ (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp)) ⊢
    ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 4096 ∗ (P ∗ PoolPre))) ?_
  refine pure_sepConj_elim_left fun hAbBnd => ?_
  prog_enter
  prog_steps
  have hx8 := bv64_drift_x8 len 80
  have hCond : (52#64).ule (if (len - len >>> 1).ult
        (if len.ult 100000#64 = true then len else 100000#64) = true then
      if len.ult 100000#64 = true then len else 100000#64
    else len - len >>> 1) = true := by
    rw [show (100000#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 80) from rfl, hx8]
    exact bv64_drift_ule_true (elemSize := 80) (by omega) (by omega) hLenGt
  refine entails_ite_true hCond ?_
  rw [show (100000#64 : BitVec 64) = BitVec.ofNat 64 (8000000 / 80) from rfl, hx8,
    bv64_drift_x20 len 80]
  obtain ⟨_, hScGe, hScLe⟩ := driftsortScratchCap_of_gt_stackCap (elemSize := 80) (len := len.toNat)
    (by omega) (by omega) hLenGt
  have hReqLt : 80 * driftsortScratchCap 80 len.toNat < 2 ^ 62 := by omega
  have hScLt : driftsortScratchCap 80 len.toNat < 2 ^ 62 := by omega
  have hMul80 := bv64_mul80_eq (n := driftsortScratchCap 80 len.toNat) (by omega)
  prog_enter
  prog_steps
  rw [hMul80]
  have hOvf : (len - len >>> 1).ule 0x0199999999999999#64 = true := by
    rw [bv64_sub_ushr1 len]
    exact bv64_ule_ofNat_true (by omega) (by omega) (by omega)
  refine entails_ite_true hOvf ?_
  prog_enter
  prog_steps
  have hNe0 : (BitVec.ofNat 64 (80 * driftsortScratchCap 80 len.toNat) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; exact bv64_ofNat_ne_zero (by omega) (by omega)
  refine entails_ite_false hNe0 ?_
  prog_enter
  prog_steps
  refine arm64WpOps_call_gpr0
    (spec := driftsortNoAllocShimCallSpec) (xs := [])
    (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P ∗ PoolPre)
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ 1 2 _)))
    rfl rfl ?_ ?_
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    sep_perm
  · dsimp only [driftsortNoAllocShimCallSpec, CallSpec.fn0_void]
    prog_steps
    let req := 80 * driftsortScratchCap 80 len.toNat
    refine arm64WpOps_call_gpr1
      (spec := CallSpec.fn2 allocStackNeed
        (pre := fun size al =>
          ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 8⌝ ∗ PoolPre)
        (post := fun _ _ p =>
          ⌜ho.ValidAlloc p req 8⌝ ∗ ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid))
      (xs := [BitVec.ofNat 64 req, 8#64])
      (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗ P)
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 2 3 _)) rfl rfl ?_ ?_
    · dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      sep_perm
    · intro p
      dsimp only [CallSpec.fn2, List.map, CallSpec.a64]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hValid => ?_
      prog_steps
      have hpNe : (p == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; exact ho.validAlloc_ne_zero p req 8 hValid
      refine entails_ite_false hpNe ?_
      prog_enter
      prog_steps
      let sc := BitVec.ofNat 64 (driftsortScratchCap 80 len.toNat)
      have hScNat : sc.toNat = driftsortScratchCap 80 len.toNat := by
        simp only [sc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : driftsortScratchCap 80 len.toNat < 2 ^ 64)]
      refine arm64WpOps_call_gpr0
        (spec := driftSortAbstractSpec 80 ptr len p sc (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)
        (xs := [ptr, len, p, sc,
          BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32), cmpPtr])
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
          ho.Block p req ∗ ho.PoolMid)
        (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
          (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)))) rfl rfl ?_ ?_
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void, List.map, CallSpec.a64]
        rw [hScNat]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, bv64_cset_eager len, rfl,
            by have := driftsortScratchCap_ge_half 80 len.toNat; have := driftsortScratchCap_ge_48 80 len.toNat; omega,
            by omega⟩ Entails.rfl))
        sep_perm
      · dsimp only [driftSortAbstractSpec, CallSpec.fn6_void]
        rw [hScNat]
        prog_steps
        refine arm64WpTerm_tailCall_probe_gpr0 (ab := ab) (nArgs := 3)
          (spec := CallSpec.fn3_void deallocStackNeed
            (pre := fun x0 x1 x2 =>
              ⌜x0 = p ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 8⌝ ∗
              ho.Block p req ∗ ptsToUninit p req ∗ ho.PoolMid)
            (post := fun _ _ _ => PoolPost))
          (xs := [p, (sc + (sc <<< 2)) <<< 4, 8#64]) (F := Q)
          (Arm64EnvCtx.withCallFam_self _ 3 4 _
            (⟨p, hValid⟩ : { p : BitVec 64 // ho.ValidAlloc p req 8 })) rfl rfl hAbBnd ?_ ?_
        · dsimp only [CallSpec.fn3_void, List.map, CallSpec.a64]
          rw [show (sc + (sc <<< 2)) <<< 4 = BitVec.ofNat 64 req from hMul80]
          refine Entails.trans ?_ (sepConj_mono_left Q
            (sepConj_mono_right _ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl))))
          sep_perm
        · dsimp only [CallSpec.fn3_void]
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [matchGprList]
          sep_perm

/-- Full stack + heap `FnSpecAt` for `driftsort_main` (`80A8`: `elemSize = 80, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_80a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain80A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 80 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 80 8 b ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_full driftsortMain80A8CanonAtom atom t driftsortMain80A8_ccTable
    driftsortMain80A8_hints driftsortMain80A8_l1 driftsortMain80A8_l2 80 8 ops b ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain80A8_atom_ok rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain80A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain80A8Atom hMatch))
    hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort
    (fun Pool ab hLe => driftsortMain80A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)
    (fun _ _ ho ab hGt hBnd => driftsortMain80A8_wp_heap ptr len cmpPtr P Q driftStackNeed ho ab hGt hBnd)

/-- Full stack + heap `AbiCallOk` for `driftsort_main` (`80A8`: `elemSize = 80, elemAlign = 8`). -/
public theorem ruststd_driftsort_main_80a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain80A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAllocCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.targetBase t.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocAddr : pl.targetBase t.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocAddr : pl.targetBase t.deallocTarget = pl.symAddr ops.deallocSym)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 80 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 80 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_80a8_fnSpecAt atom t ops b ptr len cmpPtr P Q
    driftStackNeed hMatch hCode hVen hAllocCtx hNoAllocAddr hAllocAddr hDeallocAddr hSort)

/-- Stack-only `FnSpecAt` for `driftsort_main` (`80A8`: `len ≤ 51`, zero allocator ops). -/
public theorem ruststd_driftsort_main_80a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain80A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 80 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 80 ptr len cmpPtr P Q driftStackNeed) :=
  driftsortMain_export_stack_only driftsortMain80A8CanonAtom atom t driftsortMain80A8_ccTable
    driftsortMain80A8_hints driftsortMain80A8_l1 driftsortMain80A8_l2 80 ptr len cmpPtr
    P Q driftStackNeed rfl (by decide) driftsortMain80A8_atom_ok rfl rfl
    (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hCode.trans (codeAtomLoaded_of_isDriftsortMain80A8Atom hMatch))
    (hVen.trans (atomVeneersLoaded_of_isDriftsortMain80A8Atom hMatch))
    hSort
    (fun Pool ab hLe => driftsortMain80A8_wp_stack ptr len cmpPtr P Q Pool driftStackNeed ab hLe)

/-- Stack-only `AbiCallOk` for `driftsort_main` (`80A8`: `len ≤ 51`, zero allocator ops). -/
public theorem ruststd_driftsort_main_80a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain80A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortAbstractSpec 80 ptr len scratchPtr scratchCap
          (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 80 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_driftsort_main_80a8_stack_only_fnSpecAt atom t ptr len cmpPtr
    P Q driftStackNeed hMatch hCode hVen hSort)

end VerifiedLibraries.RustStd.Sort
