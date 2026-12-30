/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import Iris.BI.DerivedLaws

/-!
# Concurrent Specification DSL Core (`ProofLib.Arm64.Concurrent.Dsl.Core`)

- **Layer / Role**: Untrusted AArch64 concurrency specification DSL (`Role::Proof`, `0` TCB edits).
- **Purpose**: Semantic foundation for human-readable concurrent AArch64 subroutine specifications
  over `ProofLib.Core.MtWpUnified.wpModeStop`:
  1. **Named configuration inductives** (`ExclMonMode`, `CalleeMode`, `TraceMode`, `StackMode`)
     avoiding bare `Bool` flags in specification headers.
  2. **Thread-independent stack & byte helpers** (`mtStackUninitAt`, `mtStackUninit`,
     `mtStackBytes`, `mtPtsTo8`, `mtPtsTo16`, `mtPtsTo128`, `mtDecodeNiche64`, `MtSemType`,
     `MtU64Cell`, `MtU32Cell`, `MtBytes`).
  3. **Concurrent specification record (`MtFnSpec`)** and definitional lowering (`mtFnPre`,
     `mtFnCont`) onto `MtWpUnified.wpModeStop`.
  4. **Propositional Hoare triples (`MtFnTriple`, `MtFnTripleWith`)** and **first-class persistent
     Iris contracts (`FnSpecAtMt`)** with exact bi-directional equivalences
     (`fnSpecAtMt_iff_mtFnTriple`, `fnSpecAtMt_iff_mtFnTripleWith`), `wpStop`/`twpStop` call
     bridges, framing rules, and weakening combinators.
-/

set_option autoImplicit false

local stepindex Nat

public section

namespace ProofLib.Arm64.Concurrent.Dsl

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep (MachineRegs fragPtsToUninit)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI

/-! ## 1. Configuration Inductives -/

/-- Slot-13 LL/SC exclusive-monitor (`exclMonAt`) policy for a concurrent subroutine.
    - `none`: does not touch `exclMonAt` (pure register/load routines).
    - `clobber`: consumes arbitrary `exclMonAt tid r` and returns `exclMonAt tid none`
      (standard for atomics, syscalls, and lifted sequential code).
    - `arbitrary`: consumes arbitrary `exclMonAt tid r` and returns `∃ r', exclMonAt tid r'`
      (opaque compiled allocators or mixed runtime routines). -/
inductive ExclMonMode where
  | none
  | clobber
  | arbitrary
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Callee-saved register preservation policy for a concurrent subroutine.
    - `aapcs64`: preserves AAPCS64 callee-saved GPRs (`x19`–`x30`) and `sp` (`PreservesCalleeRegs`).
    - `exactRegs`: imposes no implicit `PreservesCalleeRegs` guard (the postcondition specifies
      output registers directly, e.g. `rb' = { rb with x0 := v }`). -/
inductive CalleeMode where
  | aapcs64
  | exactRegs
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Effect-trace ownership policy for a concurrent subroutine.
    - `erased`: automatically includes persistent `erasedTrace` in the entry precondition.
    - `none`: does not include `erasedTrace` automatically. -/
inductive TraceMode where
  | erased
  | none
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Downward caller stack headroom below `rb.sp` required by a concurrent subroutine.
    - `none`: `0` bytes of caller stack headroom required.
    - `uninit n`: `rb.sp.toNat % 16 = 0 ∧ n ≤ rb.sp.toNat` together with uninitialized writable
      stack scratch `[rb.sp - n, rb.sp)` (`mtStackUninit rb.sp n`, definitionally identical to
      `mtPtsToUninit (rb.sp - BitVec.ofNat 64 n) n`).
    - `bytes n`: `rb.sp.toNat % 16 = 0` together with an `n`-byte `ptsToBytes` slice at
      `[rb.sp - n, rb.sp)` on entry and a fresh `n`-byte `ptsToBytes` slice on return. -/
inductive StackMode where
  | none
  | uninit (n : Nat)
  | bytes (n : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## 2. Stack, Scalar Points-To, Niche, & Opt-In Refinement Helpers -/

/-- Thread-independent uninitialized writable byte range `[addr, addr + len)` in `MtWorld`.
    Definitionally equal to `SeqLift.mtPtsToUninit addr len`. -/
@[expose] def mtStackUninitAt {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsToUninit addr len))

/-- Downward uninitialized stack scratch `[sp - n, sp)` below stack pointer `sp`. -/
@[expose] def mtStackUninit {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (n : Nat) : MtIPropFor Extra :=
  mtStackUninitAt (Extra := Extra) (sp - BitVec.ofNat 64 n) n

/-- Downward initialized-byte stack scratch `[sp - n, sp)` of length `n`. -/
@[expose] def mtStackBytes {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (n : Nat) : MtIPropFor Extra :=
  iprop(∃ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗
    ptsToBytes (Extra := Extra) (sp - BitVec.ofNat 64 n) (.own 1) bs)

instance instTimelessMtStackUninitAt {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) :
    Timeless (mtStackUninitAt (Extra := Extra) addr len) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragPtsToUninit addr len)))

instance instTimelessMtStackUninit {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (n : Nat) :
    Timeless (mtStackUninit (Extra := Extra) sp n) :=
  instTimelessMtStackUninitAt (sp - BitVec.ofNat 64 n) n

instance instTimelessMtStackBytes {Extra : Nat → Iris.GFunctor}
    (sp : BitVec 64) (n : Nat) :
    Timeless (mtStackBytes (Extra := Extra) sp n) := by
  unfold mtStackBytes; infer_instance

/-- Single-byte fractional points-to via `ptsToBytes`. -/
@[expose] def mtPtsTo8 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) : MtIPropFor Extra :=
  ptsToBytes (Extra := Extra) addr dq [b]

/-- Little-endian 16-bit fractional points-to via `ptsToBytes`. -/
@[expose] def mtPtsTo16 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (v : BitVec 16) : MtIPropFor Extra :=
  ptsToBytes (Extra := Extra) addr dq [v.extractLsb' 0 8, v.extractLsb' 8 8]

/-- Little-endian 128-bit fractional points-to as two adjacent `ptsTo64` words. -/
@[expose] def mtPtsTo128 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (v : BitVec 128) : MtIPropFor Extra :=
  iprop(ptsTo64 (Extra := Extra) addr dq (v.extractLsb' 0 64) ∗
        ptsTo64 (Extra := Extra) (addr + 8#64) dq (v.extractLsb' 64 64))

/-- Decode a niche-optimized 64-bit value (`0` = `none`, non-zero `v` = `some v`). -/
@[expose] def mtDecodeNiche64 (r : BitVec 64) : Option (BitVec 64) :=
  if r = 0#64 then none else some r

/-- Opt-in Iris semantic refinement type mirroring `Specs.Dsl.SemType`: pairs a mathematical
    model `m : M` with its spatial Iris representation `interp p m` and pure well-formedness
    predicate `pureWf p m`. -/
structure MtSemType (Extra : Nat → Iris.GFunctor) (M : Type) where
  tyName : String
  interp : BitVec 64 → M → MtIPropFor Extra
  pureWf : BitVec 64 → M → Prop := fun _ _ => True

/-- Opt-in `MtSemType` for an exclusively owned 64-bit scalar cell. -/
@[expose] def MtU64Cell {Extra : Nat → Iris.GFunctor} : MtSemType Extra (BitVec 64) where
  tyName := "uint64_t"
  interp := fun p v => ptsTo64 p (.own 1) v

/-- Opt-in `MtSemType` for an exclusively owned 32-bit scalar cell. -/
@[expose] def MtU32Cell {Extra : Nat → Iris.GFunctor} : MtSemType Extra (BitVec 32) where
  tyName := "uint32_t"
  interp := fun p v => ptsTo32 p (.own 1) v

/-- Opt-in `MtSemType` for a byte slice at fractional ownership `dq` (default exclusive `.own 1`). -/
@[expose] def MtBytes {Extra : Nat → Iris.GFunctor} (dq : DFrac := .own 1) :
    MtSemType Extra (List (BitVec 8)) where
  tyName := "uint8_t[]"
  interp := fun p bs => ptsToBytes p dq bs

/-- Out-pointer postcondition: slot `p` holds a pointer `q` satisfying `ty.pureWf q m` and
    `ty.interp q m`. -/
@[expose] def mtOutPtrPost {Extra : Nat → Iris.GFunctor} {M : Type}
    (ty : MtSemType Extra M) (p : BitVec 64) (m : M) : MtIPropFor Extra :=
  iprop(∃ q : BitVec 64, ⌜ty.pureWf q m⌝ ∗ ptsTo64 p (.own 1) q ∗ ty.interp q m)

/-! ## 3. Concurrent Function Specification (`MtFnSpec`), `MtFnTriple`, & `FnSpecAtMt` -/

/-- Pure entry side-condition imposed by `StackMode` on register bank `rb`. -/
@[expose] def StackMode.prePure (sm : StackMode) (rb : MachineRegs) : Prop :=
  match sm with
  | .none => True
  | .uninit n => rb.sp.toNat % 16 = 0 ∧ n ≤ rb.sp.toNat
  | .bytes _ => rb.sp.toNat % 16 = 0

/-- Callee-saved register preservation predicate selected by `CalleeMode`. -/
@[expose] def CalleeMode.holds (cm : CalleeMode) (rb rb' : MachineRegs) : Prop :=
  match cm with
  | .aapcs64 => PreservesCalleeRegs rb rb'
  | .exactRegs => True

/-- Reusable concurrent AArch64 subroutine specification over `MtWpUnified.wpModeStop`.
    - `Extra`: user ghost-camera extension (`Nat → Iris.GFunctor`).
    - `α`: packed ABI argument + logical/ghost witness type (default `Unit`).
    - `mode`: `.div` (`wpStop`, default) or `.tot` (`twpStop`).
    - `prog`: machine program (`Program.pureMem` by default).
    - `callee`: callee-saved register policy (`.aapcs64` by default).
    - `exclMon`: Slot-13 exclusive-monitor policy (`.none` by default).
    - `trace`: effect-trace policy (`.erased` by default).
    - `maskOk`: mask admissibility predicate on `(x, E)` (default `True`).
    - `stack`: downward caller stack requirement below `rb.sp` (default `.none`).
    - `prePure`: pure entry side-conditions on `(x, tid, E, rb)` (register bindings, alignment,
      bounds, view-shift hypotheses).
    - `pre`: Iris precondition on `(x, tid, E, rb)`.
    - `post`: Iris postcondition on `(x, tid, E, rb, rb')`. -/
structure MtFnSpec (Extra : Nat → Iris.GFunctor) (α : Type := Unit) where
  mode    : WpMode := .div
  prog    : Arm64.Program := Program.pureMem
  callee  : CalleeMode := .aapcs64
  exclMon : ExclMonMode := .none
  trace   : TraceMode := .erased
  maskOk  : α → CoPset → Prop := fun _ _ => True
  stack   : α → StackMode := fun _ => .none
  prePure : α → Tid → CoPset → MachineRegs → Prop := fun _ _ _ _ => True
  pre     : α → Tid → CoPset → MachineRegs → MtIPropFor Extra
  post    : α → Tid → CoPset → MachineRegs → MachineRegs → MtIPropFor Extra

/-- Assembled entry spatial/persistent resources for calling `spec` at `(x, tid, E, rb, r)`.
    Omits unused optional atoms (`stack = .none`, `exclMon = .none`, `trace = .none`)
    definitionally when concrete. -/
@[expose] def mtFnPre {Extra : Nat → Iris.GFunctor} {α : Type}
    (spec : MtFnSpec Extra α) (x : α) (tid : Tid) (E : CoPset)
    (rb : MachineRegs) (r : ExclRes) : MtIPropFor Extra :=
  let p0 := spec.pre x tid E rb
  let p1 := match spec.stack x with
    | .none => p0
    | .uninit n => iprop(mtStackUninit rb.sp n ∗ p0)
    | .bytes n => iprop(mtStackBytes rb.sp n ∗ p0)
  let p2 := match spec.exclMon with
    | .none => p1
    | .clobber => iprop(exclMonAt tid r ∗ p1)
    | .arbitrary => iprop(exclMonAt tid r ∗ p1)
  let p3 := iprop(regsOwnAt tid rb ∗ p2)
  match spec.trace with
  | .erased => iprop(erasedTrace ∗ p3)
  | .none => p3

/-- Assembled CPS return continuation for calling `spec` at `(stop, x, tid, E, rb)`, returning
    to caller link register `rb.x30` under `MtWpUnified.wpModeStop`. -/
@[expose] def mtFnCont {Extra : Nat → Iris.GFunctor} {α : Type}
    (spec : MtFnSpec Extra α)
    (stop : MtState → List Arm64.Effect → Prop)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) : MtIPropFor Extra :=
  let k0 (rb' : MachineRegs) : MtIPropFor Extra :=
    iprop(spec.post x tid E rb rb' -∗ wpModeStop spec.mode spec.prog stop tid E rb.x30)
  let k1 (rb' : MachineRegs) : MtIPropFor Extra :=
    match spec.stack x with
    | .none => k0 rb'
    | .uninit n => iprop(mtStackUninit rb.sp n -∗ k0 rb')
    | .bytes n => iprop(∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = n⌝ -∗
        ptsToBytes (rb.sp - BitVec.ofNat 64 n) (.own 1) stkBs' -∗ k0 rb')
  let k2 (rb' : MachineRegs) : MtIPropFor Extra :=
    match spec.exclMon with
    | .none => k1 rb'
    | .clobber => iprop(exclMonAt tid none -∗ k1 rb')
    | .arbitrary => iprop(∀ r' : ExclRes, exclMonAt tid r' -∗ k1 rb')
  let k3 (rb' : MachineRegs) : MtIPropFor Extra :=
    iprop(regsOwnAt tid rb' -∗ k2 rb')
  match spec.callee with
  | .aapcs64 => iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ k3 rb')
  | .exactRegs => iprop(∀ rb' : MachineRegs, k3 rb')

/-- Propositional concurrent function Hoare triple at `entry` with ambient context `ctx`,
    elaborating definitionally onto `MtWpUnified.wpModeStop`. -/
@[expose] def MtFnTripleWith {Extra : Nat → Iris.GFunctor} {α : Type}
    (ctx : MtIPropFor Extra)
    (stop : MtState → List Arm64.Effect → Prop)
    (entry : BitVec 64)
    (spec : MtFnSpec Extra α) : Prop :=
  ∀ (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes),
    spec.maskOk x E →
    (spec.stack x).prePure rb →
    spec.prePure x tid E rb →
    iprop(ctx ∗ mtFnPre spec x tid E rb r ∗ mtFnCont spec stop x tid E rb) ⊢
      wpModeStop spec.mode spec.prog stop tid E entry

/-- Propositional concurrent function Hoare triple at `entry` (empty ambient context),
    elaborating definitionally onto `MtWpUnified.wpModeStop`. -/
@[expose] def MtFnTriple {Extra : Nat → Iris.GFunctor} {α : Type}
    (stop : MtState → List Arm64.Effect → Prop)
    (entry : BitVec 64)
    (spec : MtFnSpec Extra α) : Prop :=
  ∀ (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes),
    spec.maskOk x E →
    (spec.stack x).prePure rb →
    spec.prePure x tid E rb →
    iprop(mtFnPre spec x tid E rb r ∗ mtFnCont spec stop x tid E rb) ⊢
      wpModeStop spec.mode spec.prog stop tid E entry

/-- First-class persistent Iris concurrent function contract at `entry` over
    `MtWpUnified.wpModeStop`. Mirror of sequential `ProofLib.ABI.V2.FnSpecAt` in
    `MtIPropFor Extra`: duplicable in persistent contexts (`□`), storable in invariants,
    and directly composable across arbitrary caller frames via CPS continuation framing. -/
@[expose] def FnSpecAtMt {Extra : Nat → Iris.GFunctor} {α : Type}
    (stop : MtState → List Arm64.Effect → Prop)
    (entry : BitVec 64)
    (spec : MtFnSpec Extra α) : MtIPropFor Extra :=
  iprop(□ (∀ (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes),
    ⌜spec.maskOk x E ∧ (spec.stack x).prePure rb ∧ spec.prePure x tid E rb⌝ -∗
    mtFnPre spec x tid E rb r -∗
    mtFnCont spec stop x tid E rb -∗
    wpModeStop spec.mode spec.prog stop tid E entry))

instance instPersistentFnSpecAtMt {Extra : Nat → Iris.GFunctor} {α : Type}
    (stop : MtState → List Arm64.Effect → Prop)
    (entry : BitVec 64) (spec : MtFnSpec Extra α) :
    Persistent (FnSpecAtMt stop entry spec) := by
  unfold FnSpecAtMt; infer_instance

/-! ## 4. Exact Bijections (`FnSpecAtMt` ↔ `MtFnTripleWith` / `MtFnTriple`) & Call Rules -/

private theorem bi_pure_wand_intro {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    {φ : Prop} (h : φ → P ⊢ Q) : P ⊢ iprop(⌜φ⌝ -∗ Q) :=
  wand_intro (sep_comm.mp.trans (wand_elim (pure_elim' fun hφ =>
    wand_intro ((sep_mono Affine.affine .rfl).trans (emp_sep.mp.trans (h hφ))))))

private theorem bi_pure_wand_elim {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    {φ : Prop} (h : P ⊢ iprop(⌜φ⌝ -∗ Q)) (hφ : φ) : P ⊢ Q :=
  emp_sep.mpr.trans ((sep_mono (pure_intro hφ) h).trans (sep_comm.mp.trans (wand_elim .rfl)))

/-- Exact bijection between persistent `ctx ⊢ FnSpecAtMt stop entry spec` and
    `MtFnTripleWith ctx stop entry spec`. -/
theorem fnSpecAtMt_iff_mtFnTripleWith {Extra : Nat → Iris.GFunctor} {α : Type}
    {ctx : MtIPropFor Extra} [Persistent ctx]
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} :
    (ctx ⊢ FnSpecAtMt stop entry spec) ↔ MtFnTripleWith ctx stop entry spec := by
  constructor
  · intro h x tid E rb r hMask hStk hPre
    unfold FnSpecAtMt at h
    have h1 : ctx ⊢ iprop(mtFnPre spec x tid E rb r -∗ mtFnCont spec stop x tid E rb -∗
        wpModeStop spec.mode spec.prog stop tid E entry) :=
      bi_pure_wand_elim
        (h.trans (intuitionistically_elim.trans
          ((forall_elim x).trans ((forall_elim tid).trans ((forall_elim E).trans
            ((forall_elim rb).trans (forall_elim r)))))))
        ⟨hMask, hStk, hPre⟩
    exact sep_assoc.mpr.trans
      ((sep_mono (wand_elim h1) .rfl).trans (wand_elim .rfl))
  · intro h
    unfold FnSpecAtMt
    have hBox : ctx ⊢ iprop(□ ctx) :=
      and_intro (true_intro.trans true_emp.mp) (Persistent.persistent (P := ctx))
    refine hBox.trans (intuitionistically_mono ?_)
    refine forall_intro fun x => forall_intro fun tid => forall_intro fun E =>
      forall_intro fun rb => forall_intro fun r => ?_
    refine bi_pure_wand_intro fun ⟨hMask, hStk, hPre⟩ => ?_
    refine wand_intro (wand_intro ?_)
    exact sep_assoc.mp.trans (h x tid E rb r hMask hStk hPre)

/-- Exact bijection between `emp ⊢ FnSpecAtMt stop entry spec` and `MtFnTriple stop entry spec`. -/
theorem fnSpecAtMt_iff_mtFnTriple {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} :
    ((iprop(emp) : MtIPropFor Extra) ⊢ FnSpecAtMt stop entry spec) ↔
      MtFnTriple stop entry spec := by
  rw [fnSpecAtMt_iff_mtFnTripleWith]
  constructor
  · intro h x tid E rb r hMask hStk hPre
    exact emp_sep.mpr.trans (h x tid E rb r hMask hStk hPre)
  · intro h x tid E rb r hMask hStk hPre
    exact emp_sep.mp.trans (h x tid E rb r hMask hStk hPre)

/-- Pack a `MtFnTripleWith` into a first-class persistent `FnSpecAtMt` under `[Persistent ctx]`. -/
theorem FnSpecAtMt.of_mtFnTripleWith {Extra : Nat → Iris.GFunctor} {α : Type}
    {ctx : MtIPropFor Extra} [Persistent ctx]
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (h : MtFnTripleWith ctx stop entry spec) :
    ctx ⊢ FnSpecAtMt stop entry spec :=
  fnSpecAtMt_iff_mtFnTripleWith.mpr h

/-- Pack a `MtFnTriple` into a first-class persistent `FnSpecAtMt`. -/
theorem FnSpecAtMt.of_mtFnTriple {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (h : MtFnTriple stop entry spec) :
    (iprop(emp) : MtIPropFor Extra) ⊢ FnSpecAtMt stop entry spec :=
  fnSpecAtMt_iff_mtFnTriple.mpr h

/-- Unpack `ctx ⊢ FnSpecAtMt` back into `MtFnTripleWith`. -/
theorem FnSpecAtMt.to_mtFnTripleWith {Extra : Nat → Iris.GFunctor} {α : Type}
    {ctx : MtIPropFor Extra} [Persistent ctx]
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (h : ctx ⊢ FnSpecAtMt stop entry spec) :
    MtFnTripleWith ctx stop entry spec :=
  fnSpecAtMt_iff_mtFnTripleWith.mp h

/-- Unpack `emp ⊢ FnSpecAtMt` back into `MtFnTriple`. -/
theorem FnSpecAtMt.to_mtFnTriple {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (h : (iprop(emp) : MtIPropFor Extra) ⊢ FnSpecAtMt stop entry spec) :
    MtFnTriple stop entry spec :=
  fnSpecAtMt_iff_mtFnTriple.mp h

/-- Direct call elimination rule for a first-class `FnSpecAtMt` hypothesis. -/
theorem FnSpecAtMt.apply_call {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(FnSpecAtMt stop entry spec ∗ mtFnPre spec x tid E rb r ∗
          mtFnCont spec stop x tid E rb) ⊢
      wpModeStop spec.mode spec.prog stop tid E entry :=
  fnSpecAtMt_iff_mtFnTripleWith.mp .rfl x tid E rb r hMask hStk hPre

/-- Direct `wpStop` (`.div`) call elimination rule for `FnSpecAtMt`. -/
theorem FnSpecAtMt.apply_call_div {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (hmode : spec.mode = .div)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(FnSpecAtMt stop entry spec ∗ mtFnPre spec x tid E rb r ∗
          mtFnCont spec stop x tid E rb) ⊢
      wpStop spec.prog stop tid E entry := by
  have h := FnSpecAtMt.apply_call (stop := stop) (entry := entry) (spec := spec)
    x tid E rb r hMask hStk hPre
  rwa [hmode, wpModeStop_div] at h

/-- Direct `twpStop` (`.tot`) call elimination rule for `FnSpecAtMt`. -/
theorem FnSpecAtMt.apply_call_tot {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (hmode : spec.mode = .tot)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(FnSpecAtMt stop entry spec ∗ mtFnPre spec x tid E rb r ∗
          mtFnCont spec stop x tid E rb) ⊢
      twpStop spec.prog stop tid E entry := by
  have h := FnSpecAtMt.apply_call (stop := stop) (entry := entry) (spec := spec)
    x tid E rb r hMask hStk hPre
  rwa [hmode, wpModeStop_tot] at h

/-- Direct `wpStop` (`.div`) call rule for a propositional `MtFnTriple`. -/
theorem MtFnTriple.apply_call_div {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (h : MtFnTriple stop entry spec) (hmode : spec.mode = .div)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(mtFnPre spec x tid E rb r ∗ mtFnCont spec stop x tid E rb) ⊢
      wpStop spec.prog stop tid E entry := by
  have h1 := h x tid E rb r hMask hStk hPre
  rwa [hmode, wpModeStop_div] at h1

/-- Direct `twpStop` (`.tot`) call rule for a propositional `MtFnTriple`. -/
theorem MtFnTriple.apply_call_tot {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (h : MtFnTriple stop entry spec) (hmode : spec.mode = .tot)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(mtFnPre spec x tid E rb r ∗ mtFnCont spec stop x tid E rb) ⊢
      twpStop spec.prog stop tid E entry := by
  have h1 := h x tid E rb r hMask hStk hPre
  rwa [hmode, wpModeStop_tot] at h1

/-- Direct `wpStop` (`.div`) call rule for `MtFnTripleWith`. -/
theorem MtFnTripleWith.apply_call_div {Extra : Nat → Iris.GFunctor} {α : Type}
    {ctx : MtIPropFor Extra} {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (h : MtFnTripleWith ctx stop entry spec) (hmode : spec.mode = .div)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(ctx ∗ mtFnPre spec x tid E rb r ∗ mtFnCont spec stop x tid E rb) ⊢
      wpStop spec.prog stop tid E entry := by
  have h1 := h x tid E rb r hMask hStk hPre
  rwa [hmode, wpModeStop_div] at h1

/-- Direct `twpStop` (`.tot`) call rule for `MtFnTripleWith`. -/
theorem MtFnTripleWith.apply_call_tot {Extra : Nat → Iris.GFunctor} {α : Type}
    {ctx : MtIPropFor Extra} {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (h : MtFnTripleWith ctx stop entry spec) (hmode : spec.mode = .tot)
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    iprop(ctx ∗ mtFnPre spec x tid E rb r ∗ mtFnCont spec stop x tid E rb) ⊢
      twpStop spec.prog stop tid E entry := by
  have h1 := h x tid E rb r hMask hStk hPre
  rwa [hmode, wpModeStop_tot] at h1

/-- Curried wand form of `FnSpecAtMt` call rule, convenient for `mt_apply`. -/
theorem FnSpecAtMt.call_wand {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (x : α) (tid : Tid) (E : CoPset) (rb : MachineRegs) (r : ExclRes)
    (hMask : spec.maskOk x E)
    (hStk : (spec.stack x).prePure rb)
    (hPre : spec.prePure x tid E rb) :
    FnSpecAtMt stop entry spec ⊢
      iprop(mtFnPre spec x tid E rb r -∗ mtFnCont spec stop x tid E rb -∗
            wpModeStop spec.mode spec.prog stop tid E entry) :=
  wand_intro (wand_intro (sep_assoc.mp.trans
    (FnSpecAtMt.apply_call x tid E rb r hMask hStk hPre)))

/-- Lift a context-free `MtFnTriple` to any stronger ambient context `ctx`. -/
theorem MtFnTriple.to_with {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α} (ctx : MtIPropFor Extra)
    (h : MtFnTriple stop entry spec) :
    MtFnTripleWith ctx stop entry spec := by
  intro x tid E rb r hMask hStk hPre
  exact (sep_mono Affine.affine .rfl).trans (emp_sep.mp.trans (h x tid E rb r hMask hStk hPre))

/-- Strengthen the ambient context of `MtFnTripleWith`. -/
theorem MtFnTripleWith.mono_ctx {Extra : Nat → Iris.GFunctor} {α : Type}
    {ctx1 ctx2 : MtIPropFor Extra}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec : MtFnSpec Extra α}
    (hctx : ctx2 ⊢ ctx1) (h : MtFnTripleWith ctx1 stop entry spec) :
    MtFnTripleWith ctx2 stop entry spec := by
  intro x tid E rb r hMask hStk hPre
  exact (sep_mono hctx .rfl).trans (h x tid E rb r hMask hStk hPre)

/-- Strengthen `MtFnTriple` precondition / weaken postcondition (rule of consequence). -/
theorem MtFnTriple.conseq {Extra : Nat → Iris.GFunctor} {α : Type}
    {stop : MtState → List Arm64.Effect → Prop} {entry : BitVec 64}
    {spec1 spec2 : MtFnSpec Extra α}
    (hmode : spec2.mode = spec1.mode)
    (hprog : spec2.prog = spec1.prog)
    (hcallee : spec2.callee = spec1.callee)
    (hexcl : spec2.exclMon = spec1.exclMon)
    (htrace : spec2.trace = spec1.trace)
    (hstack : spec2.stack = spec1.stack)
    (hmask : ∀ x E, spec2.maskOk x E → spec1.maskOk x E)
    (hprePure : ∀ x tid E rb, spec2.maskOk x E → (spec2.stack x).prePure rb →
      spec2.prePure x tid E rb → spec1.prePure x tid E rb)
    (hpre : ∀ x tid E rb, spec2.maskOk x E → (spec2.stack x).prePure rb →
      spec2.prePure x tid E rb → spec2.pre x tid E rb ⊢ spec1.pre x tid E rb)
    (hpost : ∀ x tid E rb rb', spec2.maskOk x E → (spec2.stack x).prePure rb →
      spec2.prePure x tid E rb → spec1.callee.holds rb rb' →
      spec1.post x tid E rb rb' ⊢ spec2.post x tid E rb rb')
    (h : MtFnTriple stop entry spec1) :
    MtFnTriple stop entry spec2 := by
  rcases spec1 with ⟨m, prog, callee, excl, trace, mask1, stack1, prePure1, pre1, post1⟩
  rcases spec2 with ⟨m2, prog2, callee2, excl2, trace2, mask2, stack2, prePure2, pre2, post2⟩
  dsimp only at hmode hprog hcallee hexcl htrace hstack hmask hprePure hpre hpost
  subst m2 prog2 callee2 excl2 trace2 stack2
  intro x tid E rb r hMask2 hStk2 hPre2
  have hMask1 := hmask x E hMask2
  have hPre1 := hprePure x tid E rb hMask2 hStk2 hPre2
  have hPreMono :
      mtFnPre ⟨m, prog, callee, excl, trace, mask2, stack1, prePure2, pre2, post2⟩ x tid E rb r ⊢
      mtFnPre ⟨m, prog, callee, excl, trace, mask1, stack1, prePure1, pre1, post1⟩ x tid E rb r := by
    dsimp only [mtFnPre]
    have hp0 := hpre x tid E rb hMask2 hStk2 hPre2
    cases trace <;> cases excl <;> cases stack1 x <;>
      first
        | exact hp0
        | exact sep_mono .rfl hp0
        | exact sep_mono .rfl (sep_mono .rfl hp0)
        | exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl hp0))
        | exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl hp0)))
  have hContMono :
      mtFnCont ⟨m, prog, callee, excl, trace, mask2, stack1, prePure2, pre2, post2⟩ stop x tid E rb ⊢
      mtFnCont ⟨m, prog, callee, excl, trace, mask1, stack1, prePure1, pre1, post1⟩ stop x tid E rb := by
    dsimp only [mtFnCont]
    have hstep (rb' : MachineRegs) (hcal : callee.holds rb rb') :
        (iprop(post2 x tid E rb rb' -∗ wpModeStop m prog stop tid E rb.x30) : MtIPropFor Extra) ⊢
        iprop(post1 x tid E rb rb' -∗ wpModeStop m prog stop tid E rb.x30) :=
      wand_intro ((sep_mono .rfl (hpost x tid E rb rb' hMask2 hStk2 hPre2 hcal)).trans (wand_elim .rfl))
    let k1Of (post : α → Tid → CoPset → MachineRegs → MachineRegs → MtIPropFor Extra)
        (rb' : MachineRegs) : MtIPropFor Extra :=
      match stack1 x with
      | .none => iprop(post x tid E rb rb' -∗ wpModeStop m prog stop tid E rb.x30)
      | .uninit n => iprop(mtStackUninit rb.sp n -∗ post x tid E rb rb' -∗
          wpModeStop m prog stop tid E rb.x30)
      | .bytes n => iprop(∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = n⌝ -∗
          ptsToBytes (rb.sp - BitVec.ofNat 64 n) (.own 1) stkBs' -∗
          post x tid E rb rb' -∗ wpModeStop m prog stop tid E rb.x30)
    have hk1 (rb' : MachineRegs) (hcal : callee.holds rb rb') :
        k1Of post2 rb' ⊢ k1Of post1 rb' := by
      dsimp only [k1Of]
      cases stack1 x with
      | none => exact hstep rb' hcal
      | uninit n => exact wand_intro ((wand_elim .rfl).trans (hstep rb' hcal))
      | bytes n =>
        refine forall_intro fun stkBs' => bi_pure_wand_intro fun hlen => wand_intro ?_
        exact (sep_mono (bi_pure_wand_elim (forall_elim stkBs') hlen) .rfl).trans
          ((wand_elim .rfl).trans (hstep rb' hcal))
    cases callee with
    | aapcs64 =>
      refine forall_intro fun rb' => bi_pure_wand_intro fun hcal => wand_intro ?_
      refine (sep_mono (bi_pure_wand_elim (forall_elim rb') hcal) .rfl).trans ((wand_elim .rfl).trans ?_)
      cases excl with
      | none => exact hk1 rb' hcal
      | clobber => exact wand_intro ((wand_elim .rfl).trans (hk1 rb' hcal))
      | arbitrary =>
        exact forall_intro fun r' => wand_intro
          ((sep_mono (forall_elim r') .rfl).trans ((wand_elim .rfl).trans (hk1 rb' hcal)))
    | exactRegs =>
      refine forall_intro fun rb' => wand_intro ?_
      refine (sep_mono (forall_elim rb') .rfl).trans ((wand_elim .rfl).trans ?_)
      cases excl with
      | none => exact hk1 rb' trivial
      | clobber => exact wand_intro ((wand_elim .rfl).trans (hk1 rb' trivial))
      | arbitrary =>
        exact forall_intro fun r' => wand_intro
          ((sep_mono (forall_elim r') .rfl).trans ((wand_elim .rfl).trans (hk1 rb' trivial)))
  exact (sep_mono hPreMono hContMono).trans (h x tid E rb r hMask1 hStk2 hPre1)

end ProofLib.Arm64.Concurrent.Dsl
