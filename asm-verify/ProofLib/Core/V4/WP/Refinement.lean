/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import AsmCore.Linux.Effects
public import AsmCore.Process.Types
public import ProofLib.Core.IPM.Core

/-!
# ProofLib V4 Weakest Precondition & Function Refinement (`ProofLib.Core.V4.WP.Refinement`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Contract Version**: `4.0.0` (frozen clean-slate V4 WP and L1+ refinement contract).
- **Design**:
  1. **Architecture carrier (`V4Arch`, `V4CallSpec`)**: plain structure (not a typeclass) combining
     an `AtomSep.IPM.IpmLogic Prop_` carrier with ISA-provided call tables, pure-island tables,
     syscall WP, LL/SC exclusive fuel, and constant-time leakage hooks (`emitLeak`, `ditInv`) that
     collapse definitionally/equationally to `emp` when `LeakModel.erased`.
  2. **Total structural WP (`wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`)**: covers every V4
     operation and terminator cleanly with zero `partial` definitions, zero leakage overhead on
     non-division pure ops or in `.erased` mode, and universal step-indexed block fuel.
  3. **Compositional refinement (`FnRefines`)**: persistent-context WP refinement from a higher-level
     function `fnHi` to a lower-level function `fnLo`, closed under reflexivity, transitivity,
     context weakening, and block/op-level equivalence rewrites in both `.erased` and `.traced`
     modes.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AtomSep
open AtomSep.IPM

/-! ## 1. Call Specifications & Plain Architecture Carrier (`V4CallSpec`, `V4Arch`) -/

/-- Function call specification over V4 runtime values (`List Val` arguments and returns). -/
structure V4CallSpec (Prop_ : Type) where
  /-- Calling convention governing argument/return passing and callee-saved locations. -/
  cc : CallConvId
  /-- Separation-logic precondition parameterized by incoming argument values. -/
  pre : List Val → Prop_
  /-- Separation-logic postcondition parameterized by `(argVals, retVals)`. -/
  post : List Val → List Val → Prop_

/-- Plain architecture carrier supplying the separation-logic algebra, symbol/call environment,
    pure-island semantics, syscall WP, LL/SC fuel, and constant-time leakage hooks for V4 WP. -/
structure V4Arch (Prop_ : Type) where
  /-- Architecture-neutral separation-logic algebra. -/
  logic : AtomSep.IPM.IpmLogic Prop_
  /-- Architectural division-width tag for `AsmCore.Effect`. -/
  DivW : Type
  /-- Static symbol and call-specification environment context. -/
  EnvCtx : Type
  /-- Per-call configuration context (e.g., TLS base and runtime parameters). -/
  CallCfg : Type
  /-- Architectural register/location identifier type. -/
  Loc : Type
  /-- Thread-local storage base address read by `CorePureOp.tlsBase`. -/
  tlsBase : CallCfg → BitVec 64
  /-- Resolve an interned `SymId` to its virtual address in `EnvCtx`. -/
  symAddr : EnvCtx → SymId → BitVec 64
  /-- Direct symbol call lookup binding `(sym, cc)` to a verified `V4CallSpec`. -/
  hasCall : EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop
  /-- Indirect function-pointer call lookup binding `(targetAddr, cc)` to a verified `V4CallSpec`. -/
  hasCallInd : EnvCtx → BitVec 64 → CallConvId → V4CallSpec Prop_ → Prop
  /-- Static metadata table for pure ISA islands (`Op.isaRaw`). -/
  rawTable : RawId → Option (RawEffect × RawTiming × List Ty)
  /-- Pure input-output relation for `Op.isaRaw`. -/
  rawRel : CallCfg → RawId → List Val → List Val → Prop
  /-- Emit one constant-time leakage observation under `LeakModel`. -/
  emitLeak : LeakModel → LeakEvent → Prop_
  /-- In `.erased` mode, every leakage observation collapses to `emp`. -/
  emitLeak_erased : ∀ ev, emitLeak .erased ev = logic.emp
  /-- CPS trace-advancing constant-time leakage transformer in `LeakModel.traced` mode. -/
  emitLeakTraced : LeakEvent → Prop_ → Prop_
  /-- Monotonicity of `emitLeakTraced` in the continuation `k`. -/
  emitLeakTraced_mono : ∀ ev k1 k2,
    logic.Entails k1 k2 → logic.Entails (emitLeakTraced ev k1) (emitLeakTraced ev k2)
  /-- Left separation-logic framing of `emitLeakTraced`. -/
  emitLeakTraced_frame : ∀ ev R k,
    logic.Entails (logic.sepConj R (emitLeakTraced ev k))
      (emitLeakTraced ev (logic.sepConj R k))
  /-- Hardware data-independent timing invariant (active in `.traced` mode). -/
  ditInv : LeakModel → Prop_
  /-- In `.erased` mode, the DIT invariant collapses to `emp`. -/
  ditInv_erased : ditInv .erased = logic.emp
  /-- The DIT invariant is persistent in every leakage mode. -/
  ditInv_pers : ∀ lm, logic.Persistent (ditInv lm)
  /-- `Nat`-indexed LL/SC exclusive-store fuel consumed/decremented by `Op.storeExcl`. -/
  exclFuel : Nat → Prop_
  /-- Weakest precondition for a whitelisted Linux syscall (`Op.syscall`). -/
  wpSyscall :
    LeakModel → CallCfg →
      (AsmCore.Process.ProcessOutcome → List (AsmCore.Effect DivW) → Prop) →
      BitVec 64 → List Val → (Val → Prop_) → Prop_
  /-- Monotonicity of `wpSyscall` in both the process-exit predicate and return continuation. -/
  wpSyscall_mono : ∀ lm cfg onExit1 onExit2 nr args k1 k2,
    (∀ o tr, onExit1 o tr → onExit2 o tr) →
    (∀ v, logic.Entails (k1 v) (k2 v)) →
    logic.Entails (wpSyscall lm cfg onExit1 nr args k1) (wpSyscall lm cfg onExit2 nr args k2)

/-- Mode-switched leakage step: static `emitLeak .erased ev ∗ k` in `.erased` mode (collapsing
    to `emp ∗ k`) and CPS `emitLeakTraced ev k` in `.traced` mode. -/
@[expose, reducible] def V4Arch.stepLeak {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ev : LeakEvent) (k : Prop_) : Prop_ :=
  match lm with
  | .erased => A.logic.sepConj (A.emitLeak .erased ev) k
  | .traced => A.emitLeakTraced ev k

/-- Monotonicity of `V4Arch.stepLeak` in the continuation `k`. -/
theorem V4Arch.stepLeak_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ev : LeakEvent) {k1 k2 : Prop_} (hk : A.logic.Entails k1 k2) :
    A.logic.Entails (A.stepLeak lm ev k1) (A.stepLeak lm ev k2) := by
  cases lm with
  | erased => exact A.logic.sepConj_mono (A.logic.entails_refl _) hk
  | traced => exact A.emitLeakTraced_mono ev k1 k2 hk

/-- Left separation-logic framing of `V4Arch.stepLeak`. -/
theorem V4Arch.stepLeak_frame {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ev : LeakEvent) (R k : Prop_) :
    A.logic.Entails (A.logic.sepConj R (A.stepLeak lm ev k))
      (A.stepLeak lm ev (A.logic.sepConj R k)) := by
  cases lm with
  | erased =>
      dsimp only [V4Arch.stepLeak]
      rw [← A.logic.sepConj_assoc, A.logic.sepConj_comm R (A.emitLeak .erased ev),
        A.logic.sepConj_assoc]
      exact A.logic.entails_refl _
  | traced => exact A.emitLeakTraced_frame ev R k

/-- Typeclass witness restricting a separation-logic simulation theorem to `LeakModel.erased`. -/
class IsErasedLeakModel (lm : LeakModel) : Prop where
  eq_erased : lm = .erased

instance : IsErasedLeakModel .erased := ⟨rfl⟩

/-- Typeclass witness that `A.stepLeak lm` reduces to static separation conjunction
    `A.emitLeak lm ev ∗ k`. Always holds for `LeakModel.erased`; never holds for CPS
    trace-advancing architectures like `arm64V4Arch` in `.traced` mode. -/
class StaticLeakModel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) : Prop where
  stepLeak_eq : ∀ ev k, A.stepLeak lm ev k = A.logic.sepConj (A.emitLeak lm ev) k

instance {Prop_ : Type} (A : V4Arch Prop_) : StaticLeakModel A .erased where
  stepLeak_eq _ _ := rfl

/-! ## 2. Pure Helpers for WP Evaluation -/

/-- Whether a `CorePureOp` is a variable-latency integer division or remainder operator. -/
@[expose, reducible] def CorePureOp.isDiv : CorePureOp → Bool
  | .bin bop _ => bop.isDiv
  | _ => false

/-- Extract an unsigned natural index from a runtime value (used for `Term.switch` scrutinees). -/
@[expose] def Val.asNat : Val → Nat
  | .int _ v => v.toNat
  | .v128 v => v.toNat
  | .bool b => if b then 1 else 0

/-- Bitvector evaluation of an atomic read-modify-write operator `op`. -/
@[expose] def evalRmwBv {n : Nat} (op : RmwOp) (old v : BitVec n) : BitVec n :=
  match op with
  | .xchg => v
  | .add => old + v
  | .sub => old - v
  | .and => old &&& v
  | .or => old ||| v
  | .xor => old ^^^ v
  | .umax => if old.ult v then v else old
  | .umin => if old.ult v then old else v
  | .smax => if old.slt v then v else old
  | .smin => if old.slt v then old else v

/-- Runtime-value evaluation of an atomic read-modify-write operator at memory width `w`. -/
@[expose] def evalRmwVal (op : RmwOp) (w : MemW) (old v : Val) : Val :=
  match w with
  | .w8 => .int .w8 (evalRmwBv op (old.asInt .w8) (v.asInt .w8))
  | .w16 => .int .w16 (evalRmwBv op (old.asInt .w16) (v.asInt .w16))
  | .w32 => .int .w32 (evalRmwBv op (old.asInt .w32) (v.asInt .w32))
  | .w64 => .int .w64 (evalRmwBv op old.as64 v.as64)
  | .w128 => .v128 (evalRmwBv op old.as128 v.as128)

/-- Smallest proposition above `Q` closed under both view-shift updates (`L.bupd`) and
    uninitialized-memory materialization (`ptsToUninit` → `∀ bs, bs.length = len → ptsTo .full bs`),
    defined via impredicative Knaster-Tarski intersection over any `IpmLogic Prop_`. -/
def uninitBupd {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (Q : Prop_) : Prop_ :=
  L.sepForallT fun Φ : Prop_ =>
    L.sepImp
      (L.pure
        (L.Entails Q Φ ∧
          L.Entails (L.bupd Φ) Φ ∧
          (∀ (addr : BitVec 64) (len : Nat) (P : Prop_),
            (∀ bs : List (BitVec 8), bs.length = len → L.Entails (L.sepConj (L.ptsTo addr .full bs) P) Φ) →
            L.Entails (L.sepConj (L.ptsToUninit addr len) P) Φ)))
      Φ

theorem uninitBupd_intro {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (Q : Prop_) :
    L.Entails Q (uninitBupd L Q) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left fun ⟨hQ, _, _⟩ => hQ

theorem uninitBupd_elim {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) {Q Φ : Prop_}
    (hQ : L.Entails Q Φ)
    (hBupd : L.Entails (L.bupd Φ) Φ)
    (hMat : ∀ (addr : BitVec 64) (len : Nat) (P : Prop_),
      (∀ bs : List (BitVec 8), bs.length = len → L.Entails (L.sepConj (L.ptsTo addr .full bs) P) Φ) →
      L.Entails (L.sepConj (L.ptsToUninit addr len) P) Φ) :
    L.Entails (uninitBupd L Q) Φ := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.entails_trans (L.sepForallT_elim _ Φ) ?_
  refine L.entails_trans (L.pure_sepConj_intro_left (And.intro hQ (And.intro hBupd hMat)) (L.entails_refl _)) ?_
  exact AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _

theorem uninitBupd_mono {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) {Q₁ Q₂ : Prop_}
    (h : L.Entails Q₁ Q₂) : L.Entails (uninitBupd L Q₁) (uninitBupd L Q₂) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hQ, hBupd, hMat⟩ => ?_
  exact uninitBupd_elim L (L.entails_trans h hQ) hBupd hMat

theorem uninitBupd_bupd {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (Q : Prop_) :
    L.Entails (L.bupd (uninitBupd L Q)) (uninitBupd L Q) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hQ, hBupd, hMat⟩ => ?_
  exact L.entails_trans (L.bupd_mono (uninitBupd_elim L hQ hBupd hMat)) hBupd

theorem uninitBupd_materialize {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (addr : BitVec 64) (len : Nat) (P Q : Prop_)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      L.Entails (L.sepConj (L.ptsTo addr .full bs) P) (uninitBupd L Q)) :
    L.Entails (L.sepConj (L.ptsToUninit addr len) P) (uninitBupd L Q) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hQ, hBupd, hMat⟩ => ?_
  exact hMat addr len P fun bs hbs =>
    L.entails_trans (h bs hbs) (uninitBupd_elim L hQ hBupd hMat)

theorem uninitBupd_frame_l {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (R Q : Prop_) :
    L.Entails (L.sepConj R (uninitBupd L Q)) (uninitBupd L (L.sepConj R Q)) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hRQ, hBupd, hMat⟩ => ?_
  rw [L.sepConj_comm]
  refine L.sepImp_elim ?_
  refine uninitBupd_elim L (Φ := L.sepImp R Φ) ?_ ?_ ?_
  · exact L.sepImp_intro (by rw [L.sepConj_comm]; exact hRQ)
  · refine L.sepImp_intro ?_
    exact L.entails_trans (L.bupd_frame_r _ R) (L.entails_trans (L.bupd_mono (AtomSep.IPM.IpmLogic.sepImp_mp R Φ)) hBupd)
  · intro addr len P hP
    refine L.sepImp_intro ?_
    rw [L.sepConj_assoc]
    refine hMat addr len (L.sepConj P R) fun bs hbs => ?_
    rw [← L.sepConj_assoc]
    exact L.sepImp_elim (hP bs hbs)

theorem uninitBupd_idemp {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (Q : Prop_) :
    L.Entails (uninitBupd L (uninitBupd L Q)) (uninitBupd L Q) :=
  uninitBupd_elim L (L.entails_refl _) (uninitBupd_bupd L Q) (fun addr len P h => uninitBupd_materialize L addr len P Q h)

instance instElimBupdUninitBupd {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (Q : Prop_) :
    @AtomSep.IPM.ElimBupd Prop_ L (uninitBupd L Q) :=
  @AtomSep.IPM.ElimBupd.mk Prop_ L _ (uninitBupd_bupd L Q)

instance instElimUninitUninitBupd {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (Q : Prop_) :
    @AtomSep.IPM.ElimUninit Prop_ L (uninitBupd L Q) :=
  @AtomSep.IPM.ElimUninit.mk Prop_ L _ fun addr len P h =>
    uninitBupd_materialize L addr len P Q h

/-- Exclusive writable ownership of `n` bytes at `a`: either uninitialized (`ptsToUninit`) or full
    initialized ownership (`ptsTo a .full oldBs`) of length `n`. -/
@[expose] def wpWritable {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (a : BitVec 64) (n : Nat) : Prop_ :=
  L.sepOr (L.ptsToUninit a n)
    (L.sepExistsT fun oldBs : List (BitVec 8) =>
      L.sepConj (L.pure (oldBs.length = n)) (L.ptsTo a .full oldBs))

/-! ## 3. Weakest Precondition (`wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`) -/

/-- Weakest precondition for a single V4 IR operation `op` in SSA environment `env` with
    continuation `k`. -/
@[expose] def wpOp {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (op : Op) (env : List Val) (k : List Val → Prop_) : Prop_ :=
  let L := A.logic
  match op with
  | .pure pop args =>
      let argVals := envGetList env args
      let v := evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop argVals
      match pop with
      | .bin bop w =>
          if bop.isDiv then
            let a64 := ((argAt argVals 0).asInt w).zeroExtend 64
            let b64 := ((argAt argVals 1).asInt w).zeroExtend 64
            match lm with
            | .erased => L.sepConj (A.emitLeak .erased (.divOp w bop.isSignedDiv a64 b64)) (k (v :: env))
            | .traced => A.emitLeakTraced (.divOp w bop.isSignedDiv a64 b64) (k (v :: env))
          else
            k (v :: env)
      | _ => k (v :: env)
  | .undef ty =>
      L.sepForallT fun v : Val => L.sepImp (L.pure (v.ty = ty)) (k (v :: env))
  | .assert cond =>
      L.sepConj (L.pure ((envGet env cond).asBool = true)) (k env)
  | .load w addr =>
      let a := (envGet env addr).as64
      let body :=
        L.sepOr
          (L.sepExistsT fun dq : AtomSep.Dfrac =>
            L.sepExistsT fun bs : List (BitVec 8) =>
              L.sepConj (L.pure (bs.length = w.bytes))
                (L.sepConj (L.ptsTo a dq bs)
                  (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env)))))
          (L.sepConj (L.ptsToUninit a w.bytes)
            (L.sepForallT fun bs : List (BitVec 8) =>
              L.sepImp (L.pure (bs.length = w.bytes))
                (L.sepImp (L.ptsTo a .full bs) (k (Val.decodeLE w bs :: env)))))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memRead a w)) (uninitBupd L body)
      | .traced => A.emitLeakTraced (.memRead a w) body
  | .store w addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      let body :=
        L.bupd (L.sepConj (wpWritable L a w.bytes)
          (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env)))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memWrite a w)) body
      | .traced => A.emitLeakTraced (.memWrite a w) body
  | .loadAtm w _ord addr =>
      let a := (envGet env addr).as64
      let body :=
        L.sepExistsT fun dq : AtomSep.Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env))))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memRead a w)) body
      | .traced => A.emitLeakTraced (.memRead a w) body
  | .storeAtm w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      let body :=
        L.bupd (L.sepConj (wpWritable L a w.bytes)
          (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env)))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memWrite a w)) body
      | .traced => A.emitLeakTraced (.memWrite a w) body
  | .rmwAtm rop w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      let inner :=
        L.sepExistsT fun bs : List (BitVec 8) =>
          let old := Val.decodeLE w bs
          let next := evalRmwVal rop w old v
          L.sepConj (L.pure (bs.length = w.bytes))
            (L.sepConj (L.ptsTo a .full bs)
              (L.sepImp (L.ptsTo a .full (Val.encodeLE w next)) (k (old :: env))))
      let afterRead :=
        match lm with
        | .erased => L.sepConj (A.emitLeak .erased (.memWrite a w)) inner
        | .traced => A.emitLeakTraced (.memWrite a w) inner
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memRead a w)) afterRead
      | .traced => A.emitLeakTraced (.memRead a w) afterRead
  | .casAtm w _ordSucc _ordFail addr expected desired =>
      let a := (envGet env addr).as64
      let exp := envGet env expected
      let des := envGet env desired
      let body :=
        L.sepExistsT fun bs : List (BitVec 8) =>
          let old := Val.decodeLE w bs
          let matched := decide (old = exp)
          let newBs := if matched then Val.encodeLE w des else bs
          let access :=
            L.sepConj (L.ptsTo a .full bs)
              (L.sepImp (L.ptsTo a .full newBs) (k (old :: env)))
          L.sepConj (L.pure (bs.length = w.bytes))
            (if matched then
              match lm with
              | .erased => L.sepConj (A.emitLeak .erased (.memWrite a w)) access
              | .traced => A.emitLeakTraced (.memWrite a w) access
            else
              L.sepConj L.emp access)
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memRead a w)) body
      | .traced => A.emitLeakTraced (.memRead a w) body
  | .loadExcl w _ord addr =>
      let a := (envGet env addr).as64
      let body :=
        L.sepExistsT fun dq : AtomSep.Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env))))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.memRead a w)) body
      | .traced => A.emitLeakTraced (.memRead a w) body
  | .storeExcl w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      L.sepExistsT fun fuel : Nat =>
        let body :=
          L.sepOr
            (L.sepConj (L.ptsToUninit a w.bytes)
              (L.sepForallT fun succeeded : Bool =>
                if succeeded then
                  L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
                else
                  L.sepImp (L.pure (0 < fuel))
                    (L.sepImp (A.exclFuel (fuel - 1))
                      (L.sepImp (L.ptsToUninit a w.bytes) (k (.bool false :: env))))))
            (L.sepExistsT fun oldBs : List (BitVec 8) =>
              L.sepConj (L.pure (oldBs.length = w.bytes))
                (L.sepConj (L.ptsTo a .full oldBs)
                  (L.sepForallT fun succeeded : Bool =>
                    if succeeded then
                      L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
                    else
                      L.sepImp (L.pure (0 < fuel))
                        (L.sepImp (A.exclFuel (fuel - 1))
                          (L.sepImp (L.ptsTo a .full oldBs) (k (.bool false :: env)))))))
        L.sepConj (A.exclFuel fuel)
          (match lm with
          | .erased => L.sepConj (A.emitLeak .erased (.memWrite a w)) body
          | .traced => A.emitLeakTraced (.memWrite a w) body)
  | .call sym cc args =>
      let argVals := envGetList env args
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj (spec.pre argVals)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post argVals retVals) (k (retVals.reverse ++ env))))
  | .callInd target cc args =>
      let tgt := (envGet env target).as64
      let argVals := envGetList env args
      let body :=
        L.bupd (L.sepExistsT fun spec : V4CallSpec Prop_ =>
          L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
            (L.sepConj (spec.pre argVals)
              (L.sepForallT fun retVals : List Val =>
                L.sepImp (spec.post argVals retVals) (k (retVals.reverse ++ env)))))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.indTarget tgt)) body
      | .traced => A.emitLeakTraced (.indTarget tgt) body
  | .syscall nr args =>
      let nr64 := (envGet env nr).as64
      let argVals := envGetList env args
      let arg64s := argVals.map Val.as64
      let body := A.wpSyscall lm cfg onExit nr64 argVals (fun r => k (r :: env))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.syscallObs nr64 arg64s)) body
      | .traced => A.emitLeakTraced (.syscallObs nr64 arg64s) body
  | .isaRaw id args =>
      let argVals := envGetList env args
      match A.rawTable id with
      | none => L.pure False
      | some (_eff, timing, retTys) =>
          let body :=
            L.sepForallT fun outs : List Val =>
              L.sepImp
                (L.pure (A.rawRel cfg id argVals outs ∧ outs.length = retTys.length))
                (k (outs.reverse ++ env))
          match timing with
          | .ditSafe => L.sepConj L.emp body
          | .leakInputs =>
              match lm with
              | .erased => L.sepConj (A.emitLeak .erased (.rawInputs id argVals)) body
              | .traced => A.emitLeakTraced (.rawInputs id argVals) body
          | .varTime =>
              match lm with
              | .erased => L.sepConj (A.emitLeak .erased (.rawVarTime id)) body
              | .traced => A.emitLeakTraced (.rawVarTime id) body

/-- Weakest precondition for a list of operations executed sequentially in SSA environment `env`. -/
@[expose] def wpOps {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops : List Op) (env : List Val) (k : List Val → Prop_) : Prop_ :=
  match ops with
  | [] => k env
  | op :: rest =>
      wpOp A lm envCtx cfg ab onExit op env fun env' =>
        wpOps A lm envCtx cfg ab onExit rest env' k

/-- Weakest precondition for a basic-block terminator `t` in block `blkId`. -/
@[expose] def wpTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_)
    (post tailPost : List Val → Prop_)
    (t : Term) (env : List Val) : Prop_ :=
  let L := A.logic
  match t with
  | .br target args =>
      jump target (envGetList env args)
  | .condBr cond thenBlk thenArgs elseBlk elseArgs =>
      let taken := (envGet env cond).asBool
      let body :=
        if taken then
          jump thenBlk (envGetList env thenArgs)
        else
          jump elseBlk (envGetList env elseArgs)
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.branch blkId taken)) body
      | .traced => A.emitLeakTraced (.branch blkId taken) body
  | .switch scrut arms defTgt =>
      let idx := (envGet env scrut).asNat
      match arms[idx]? with
      | some (tgt, args) =>
          match lm with
          | .erased => L.sepConj (A.emitLeak .erased (.switchArm blkId idx)) (jump tgt (envGetList env args))
          | .traced => A.emitLeakTraced (.switchArm blkId idx) (jump tgt (envGetList env args))
      | none =>
          match defTgt with
          | some (tgt, args) =>
              match lm with
              | .erased => L.sepConj (A.emitLeak .erased (.switchArm blkId idx)) (jump tgt (envGetList env args))
              | .traced => A.emitLeakTraced (.switchArm blkId idx) (jump tgt (envGetList env args))
          | none => L.pure False
  | .ret vals =>
      post (envGetList env vals)
  | .tailCall sym cc args =>
      let argVals := envGetList env args
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj (spec.pre argVals)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post argVals retVals) (tailPost retVals)))
  | .tailCallInd target cc args =>
      let tgt := (envGet env target).as64
      let argVals := envGetList env args
      let body :=
        L.bupd (L.sepExistsT fun spec : V4CallSpec Prop_ =>
          L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
            (L.sepConj (spec.pre argVals)
              (L.sepForallT fun retVals : List Val =>
                L.sepImp (spec.post argVals retVals) (tailPost retVals))))
      match lm with
      | .erased => L.sepConj (A.emitLeak .erased (.indTarget tgt)) body
      | .traced => A.emitLeakTraced (.indTarget tgt) body
  | .unreachable =>
      L.pure False

/-- Step-indexed weakest precondition executing `fn` from `(blkId, args)` for up to `fuel` basic
    block transitions. -/
@[expose] def wpBlockFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    Nat → BlockId → List Val → Prop_
  | 0, _, _ => A.logic.emp
  | fuel + 1, blkId, args =>
      match fn.blocks[blkId]? with
      | none => A.logic.pure False
      | some blk =>
          let body :=
            wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId
                (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel)
                post tailPost blk.term env'
          match lm with
          | .erased => A.logic.sepConj (A.emitLeak .erased (.blockEntry blkId)) body
          | .traced => A.emitLeakTraced (.blockEntry blkId) body

/-- Whole-function weakest precondition binding `entryArgs` to `fn.entry` universally across all
    block-transition fuel budgets. -/
@[expose] def wpFn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  A.logic.sepForallT fun fuel : Nat =>
    wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs

/-- One basic-block transition step of `fn` from `(blkId, args)`, delegating successor jumps to
    `jump`. -/
@[expose] def wpBlockStep {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  match fn.blocks[blkId]? with
  | none => A.logic.pure False
  | some blk =>
      let body :=
        wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          wpTerm A lm envCtx blkId jump post tailPost blk.term env'
      match lm with
      | .erased => A.logic.sepConj (A.emitLeak .erased (.blockEntry blkId)) body
      | .traced => A.emitLeakTraced (.blockEntry blkId) body

/-- Total-correctness least-fixed-point weakest precondition executing `fn` from `(blkId, args)`
    without fuel exhaustion (defined via Knaster-Tarski over `wpBlockStep`). -/
@[expose] def wpBlockTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  A.logic.sepForallT fun (Φ : BlockId → List Val → Prop_) =>
    A.logic.sepImp
      (A.logic.pure (∀ b vs,
        A.logic.Entails
          (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b vs)
          (Φ b vs)))
      (Φ blkId args)

/-- Whole-function total-correctness weakest precondition binding `entryArgs` to `fn.entry`. -/
@[expose] def wpFnTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-- Partial-correctness greatest-fixed-point weakest precondition executing `fn` from `(blkId, args)`
    with unbounded cyclic loops (defined via Knaster-Tarski GFP over `wpBlockStep`). -/
@[expose] def wpBlockPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  A.logic.sepExistsT fun (I : BlockId → List Val → Prop_) =>
    A.logic.sepConj
      (A.logic.pure (∀ b vs,
        A.logic.Entails (I b vs)
          (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit I b vs)))
      (I blkId args)

/-- Whole-function partial-correctness weakest precondition binding `entryArgs` to `fn.entry`. -/
@[expose] def wpFnPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-! ## 4. Function Refinement (`FnRefines`, `FnRefinesTerm`, `FnRefinesPartial`) -/

set_option linter.unusedVariables false in
/-- Persistent-context WP refinement from `fnHi` to `fnLo` under leakage mode `lm`. -/
@[expose] def FnRefines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fnHi fnLo : V4Fn) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpFn A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFn A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)

set_option linter.unusedVariables false in
/-- Persistent-context total-correctness WP refinement (`wpFnTerm`) from `fnHi` to `fnLo` under
    leakage mode `lm`. -/
@[expose] def FnRefinesTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fnHi fnLo : V4Fn) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpFnTerm A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFnTerm A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)

set_option linter.unusedVariables false in
/-- Persistent-context partial-correctness WP refinement (`wpFnPartial`) from `fnHi` to `fnLo`
    under leakage mode `lm`. -/
@[expose] def FnRefinesPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fnHi fnLo : V4Fn) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpFnPartial A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFnPartial A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)

/-! ## 5. Private Separation-Logic Monotonicity Helpers -/

private theorem sepExistsT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepExistsT Φ) (L.sepExistsT Ψ) :=
  L.sepExistsT_elim fun x => L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepForallT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepForallT Φ) (L.sepForallT Ψ) :=
  L.sepForallT_intro fun x => L.entails_trans (L.sepForallT_elim Φ x) (h x)

private theorem sepOr_mono {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {P1 P2 Q1 Q2 : Prop_} (hp : L.Entails P1 P2) (hq : L.Entails Q1 Q2) :
    L.Entails (L.sepOr P1 Q1) (L.sepOr P2 Q2) :=
  L.sepOr_elim
    (L.entails_trans hp (L.sepOr_intro_left P2 Q2))
    (L.entails_trans hq (L.sepOr_intro_right P2 Q2))

/-! ## 6. Core WP & Refinement Metatheorems -/

/-- `wpOp` is monotone in `onExit` and the continuation `k`. -/
theorem wpOp_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (op : Op) (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit1 op env k1)
      (wpOp A lm envCtx cfg ab onExit2 op env k2) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases op with
  | pure pop args =>
      simp only [wpOp]
      cases pop with
      | bin bop w =>
          simp only
          split
          · exact A.stepLeak_mono lm _ (hk _)
          · exact hk _
      | _ => exact hk _
  | undef ty =>
      simp only [wpOp]
      exact sepForallT_mono A.logic fun v =>
        IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | assert cond =>
      simp only [wpOp]
      exact IpmLogic.sepConj_mono_right _ (hk _)
  | load w addr =>
      simp only [wpOp]
      cases lm <;>
        (first
          | refine IpmLogic.sepConj_mono_right _ (uninitBupd_mono A.logic (sepOr_mono A.logic ?_ ?_))
          | refine A.stepLeak_mono .traced _ (sepOr_mono A.logic ?_ ?_)) <;>
        (first
          | exact sepExistsT_mono A.logic fun dq =>
              sepExistsT_mono A.logic fun bs =>
                IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
                  (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)))
          | exact IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun bs =>
              IpmLogic.sepImp_mono (A.logic.entails_refl _)
                (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _))))
  | store w addr val =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (A.logic.bupd_mono (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | loadAtm w ord addr =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (sepExistsT_mono A.logic fun dq =>
        sepExistsT_mono A.logic fun bs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | storeAtm w ord addr val =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (A.logic.bupd_mono (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | rmwAtm rop w ord addr val =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (A.stepLeak_mono lm _
        (sepExistsT_mono A.logic fun bs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | casAtm w ordSucc ordFail addr expected desired =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (sepExistsT_mono A.logic fun bs =>
        IpmLogic.sepConj_mono_right _ ?_)
      split
      · refine A.stepLeak_mono lm _ (IpmLogic.sepConj_mono_right _ ?_)
        exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
      · refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
        exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | loadExcl w ord addr =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (sepExistsT_mono A.logic fun dq =>
        sepExistsT_mono A.logic fun bs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | storeExcl w ord addr val =>
      simp only [wpOp]
      refine sepExistsT_mono A.logic fun fuel =>
        IpmLogic.sepConj_mono_right _ (A.stepLeak_mono lm _ (sepOr_mono A.logic ?_ ?_))
      · refine IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun succeeded => ?_)
        cases succeeded
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _)
            (IpmLogic.sepImp_mono (A.logic.entails_refl _)
              (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)))
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
      · refine sepExistsT_mono A.logic fun oldBs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
            (sepForallT_mono A.logic fun succeeded => ?_))
        cases succeeded
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _)
            (IpmLogic.sepImp_mono (A.logic.entails_refl _)
              (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)))
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | call sym cc args =>
      simp only [wpOp]
      refine sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | callInd target cc args =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ (A.logic.bupd_mono (sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_))))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | syscall nr args =>
      simp only [wpOp]
      refine A.stepLeak_mono lm _ ?_
      exact A.wpSyscall_mono lm cfg onExit1 onExit2 _ _ _ _ hExit (fun r => hk (r :: env))
  | isaRaw id args =>
      simp only [wpOp]
      cases hTab : A.rawTable id with
      | none => exact A.logic.entails_refl _
      | some entry =>
          rcases entry with ⟨eff, timing, retTys⟩
          cases timing with
          | ditSafe =>
              refine IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun outs => ?_)
              exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
          | leakInputs | varTime =>
              refine A.stepLeak_mono lm _ (sepForallT_mono A.logic fun outs => ?_)
              exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)

/-- `wpOps` is monotone in `onExit` and the continuation `k`. -/
theorem wpOps_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (ops : List Op) (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOps A lm envCtx cfg ab onExit1 ops env k1)
      (wpOps A lm envCtx cfg ab onExit2 ops env k2) := by
  induction ops generalizing env with
  | nil => exact hk env
  | cons op rest ih =>
      exact wpOp_mono A lm envCtx cfg ab hExit op env (fun env' => ih env')

/-- Splitting/appending a sequence of operations composes `wpOps` sequentially. -/
theorem wpOps_append {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → Prop_) :
    wpOps A lm envCtx cfg ab onExit (ops1 ++ ops2) env k =
      wpOps A lm envCtx cfg ab onExit ops1 env (fun env' =>
        wpOps A lm envCtx cfg ab onExit ops2 env' k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, wpOps]
      congr 1
      funext env'
      exact ih env'

/-- `wpTerm` is monotone in `jump`, `post`, and `tailPost`. -/
theorem wpTerm_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    {jump1 jump2 : BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    (hJump : ∀ b vs, A.logic.Entails (jump1 b vs) (jump2 b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (t : Term) (env : List Val) :
    A.logic.Entails
      (wpTerm A lm envCtx blkId jump1 post1 tailPost1 t env)
      (wpTerm A lm envCtx blkId jump2 post2 tailPost2 t env) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases t with
  | br target args =>
      exact hJump target (envGetList env args)
  | condBr cond thenBlk thenArgs elseBlk elseArgs =>
      simp only [wpTerm]
      refine A.stepLeak_mono lm _ ?_
      split
      · exact hJump thenBlk (envGetList env thenArgs)
      · exact hJump elseBlk (envGetList env elseArgs)
  | switch scrut arms defTgt =>
      simp only [wpTerm]
      cases arms[(envGet env scrut).asNat]? with
      | some tgtArgs =>
          exact A.stepLeak_mono lm _ (hJump tgtArgs.1 (envGetList env tgtArgs.2))
      | none =>
          cases defTgt with
          | some tgtArgs =>
              exact A.stepLeak_mono lm _ (hJump tgtArgs.1 (envGetList env tgtArgs.2))
          | none => exact A.logic.entails_refl _
  | ret vals =>
      exact hPost (envGetList env vals)
  | tailCall sym cc args =>
      simp only [wpTerm]
      refine sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hTail retVals)
  | tailCallInd target cc args =>
      simp only [wpTerm]
      refine A.stepLeak_mono lm _ (A.logic.bupd_mono (sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_))))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hTail retVals)
  | unreachable =>
      exact A.logic.entails_refl _

/-- `wpBlockFuel` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockFuel_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuel A lm envCtx cfg fn ab post1 tailPost1 onExit1 fuel blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post2 tailPost2 onExit2 fuel blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing blkId args with
  | zero => exact A.logic.entails_refl _
  | succ fuel ih =>
      simp only [wpBlockFuel]
      cases fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          refine A.stepLeak_mono lm _ ?_
          exact wpOps_mono A lm envCtx cfg ab hExit blk.ops args.reverse fun env' =>
            wpTerm_mono A lm envCtx blkId (fun b vs => ih b vs) hPost hTail blk.term env'

/-- `wpFn` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFn_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFn A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFn A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  sepForallT_mono A.logic fun fuel =>
    wpBlockFuel_mono A lm envCtx cfg fn ab hPost hTail hExit fuel fn.entry entryArgs

/-- Zero-leakage reduction for any non-division pure operation in both `.erased` and `.traced`
    modes. -/
theorem wpOp_pure_nonDiv_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hNonDiv : pop.isDiv = false) :
    wpOp A lm envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w =>
      simp only [CorePureOp.isDiv] at hNonDiv
      simp [wpOp, hNonDiv]
  | _ => rfl

/-- Zero-leakage reduction for every pure operation (including division) in `.erased` mode. -/
theorem wpOp_pure_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w =>
      simp only [wpOp]
      split
      · rw [A.emitLeak_erased, A.logic.emp_sepConj]
      · rfl
  | _ => rfl

namespace FnRefines

/-- Reflexivity of `FnRefines`. -/
theorem refl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A lm ctx hPers fn fn := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact IpmLogic.sepConj_elim_right _ _

/-- Transitivity of `FnRefines` under a shared persistent context `ctx`. -/
theorem trans {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {hPers : A.logic.Persistent ctx} {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefines A lm ctx hPers fn1 fn2)
    (h23 : FnRefines A lm ctx hPers fn2 fn3) :
    FnRefines A lm ctx hPers fn1 fn3 := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  have hDup :
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx)
          (wpFn A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))
        (A.logic.sepConj (A.logic.pers ctx)
          (A.logic.sepConj (A.logic.pers ctx)
            (wpFn A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))) := by
    rw [← A.logic.sepConj_assoc, ← A.logic.pers_dup_box ctx]
    exact A.logic.entails_refl _
  exact A.logic.entails_trans hDup
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right (A.logic.pers ctx)
        (h12 envCtx cfg ab post tailPost onExit entryArgs))
      (h23 envCtx cfg ab post tailPost onExit entryArgs))

/-- Strengthen the persistent context assumed by a `FnRefines` derivation (`ctx2 ⊢ ctx1`). -/
theorem weaken_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (hRef : FnRefines A lm ctx1 hPers1 fnHi fnLo) :
    FnRefines A lm ctx2 hPers2 fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.pers_mono hCtx))
    (hRef envCtx cfg ab post tailPost onExit entryArgs)

/-- Lift per-block WP refinement across matching block indices to whole-function `FnRefines`
    in both `.erased` and `.traced` modes (supporting L2 pure rewrites such as `insertBits`
    folding and dead-code elimination). -/
theorem of_block_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bHi.term env')
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  rw [wpFn, wpFn, hEntry]
  refine sepForallT_mono A.logic fun fuel => ?_
  suffices hFuel : ∀ f blkId args,
      A.logic.Entails
        (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f blkId args)
        (wpBlockFuel A lm envCtx cfg fnLo ab post tailPost onExit f blkId args) by
    exact hFuel fuel fnLo.entry entryArgs
  intro f
  induction f with
  | zero =>
      intro blkId args
      exact A.logic.entails_refl _
  | succ f ih =>
      intro blkId args
      simp only [wpBlockFuel]
      cases hHi : fnHi.blocks[blkId]? with
      | none =>
          rw [hNone blkId hHi]
          exact A.logic.entails_refl _
      | some bHi =>
          obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
          rw [hLo]
          refine A.stepLeak_mono lm _ ?_
          refine A.logic.entails_trans
            (hBlk envCtx cfg ab onExit
              (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f) post tailPost args) ?_
          exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) bLo.ops args.reverse fun env' =>
            wpTerm_mono A lm envCtx blkId (fun b vs => ih b vs)
              (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) bLo.term env'

/-- Lift per-block `wpOps` refinement (keeping identical terminators) directly to `FnRefines`. -/
theorem of_ops_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k)
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  refine of_block_equiv A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jump post tailPost args
  rw [hTerm]
  exact hOp envCtx cfg ab onExit args _

end FnRefines

/-! ## 7. Total-Correctness Least-Fixed-Point WP & Refinement (`wpBlockTerm`, `wpFnTerm`, `FnRefinesTerm`) -/

/-- `wpBlockStep` is monotone in `jump`, `post`, `tailPost`, and `onExit`. -/
theorem wpBlockStep_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {jump1 jump2 : BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hJump : ∀ b vs, A.logic.Entails (jump1 b vs) (jump2 b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post1 tailPost1 onExit1 jump1 blkId args)
      (wpBlockStep A lm envCtx cfg fn ab post2 tailPost2 onExit2 jump2 blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  simp only [wpBlockStep]
  cases fn.blocks[blkId]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      refine A.stepLeak_mono lm _ ?_
      exact wpOps_mono A lm envCtx cfg ab hExit blk.ops args.reverse fun env' =>
        wpTerm_mono A lm envCtx blkId hJump hPost hTail blk.term env'

/-- Knaster-Tarski induction principle for `wpBlockTerm`: any prefixpoint `Φ` of `wpBlockStep`
    is entailed by `wpBlockTerm`. -/
theorem wpBlockTerm_ind {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (Φ : BlockId → List Val → Prop_)
    (hStep : ∀ b vs,
      A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b vs)
        (Φ b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (Φ blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ Φ) ?_
  refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- One-step folding law for `wpBlockTerm`: `wpBlockStep (wpBlockTerm ...) ⊢ wpBlockTerm ...`
    (valid for every `V4Fn`, including functions with syscalls). -/
theorem wpBlockTerm_unfold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  unfold wpBlockTerm
  refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hStep => ?_
  refine A.logic.entails_trans ?_ (hStep blkId args)
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b vs => wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit Φ hStep b vs)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    blkId args

/-- One-step elimination law for `wpBlockTerm`: `wpBlockTerm ... ⊢ wpBlockStep (wpBlockTerm ...)`. -/
theorem wpBlockTerm_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args) := by
  refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit)) ?_ blkId args
  intro b vs
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b' vs' => wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost onExit b' vs')
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    b vs

/-- Fixed-point equation for `wpBlockTerm`. -/
theorem wpBlockTerm_eq_step {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args =
      wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args :=
  A.logic.entails_antisymm
    (wpBlockTerm_elim A lm envCtx cfg fn ab post tailPost onExit blkId args)
    (wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args)

/-- `wpBlockTerm` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockTerm_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post1 tailPost1 onExit1 blkId args)
      (wpBlockTerm A lm envCtx cfg fn ab post2 tailPost2 onExit2 blkId args) := by
  refine wpBlockTerm_ind A lm envCtx cfg fn ab post1 tailPost1 onExit1
    (wpBlockTerm A lm envCtx cfg fn ab post2 tailPost2 onExit2) ?_ blkId args
  intro b vs
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A lm envCtx cfg fn ab post2 tailPost2 onExit2 b vs)
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun _ _ => A.logic.entails_refl _) hPost hTail hExit b vs

/-- `wpFnTerm` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnTerm_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnTerm A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  wpBlockTerm_mono A lm envCtx cfg fn ab hPost hTail hExit fn.entry entryArgs

/-- Total-correctness `wpBlockTerm` entails `wpBlockFuel` at every fuel budget `fuel`. -/
theorem wpBlockTerm_to_wpBlockFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  have hAll : A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (A.logic.sepForallT fun f : Nat =>
        wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit f blkId args) := by
    refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit
      (fun b vs => A.logic.sepForallT fun f : Nat =>
        wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit f b vs) ?_ blkId args
    intro b vs
    refine A.logic.sepForallT_intro fun f => ?_
    cases f with
    | zero =>
        simp only [wpBlockFuel]
        exact IpmLogic.affine_elim _
    | succ f =>
        simp only [wpBlockStep, wpBlockFuel]
        cases fn.blocks[b]? with
        | none => exact A.logic.entails_refl _
        | some blk =>
            refine A.stepLeak_mono lm _ ?_
            exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' =>
              wpTerm_mono A lm envCtx b (fun b' vs' => A.logic.sepForallT_elim _ f)
                (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) blk.term env'
  exact A.logic.entails_trans hAll (A.logic.sepForallT_elim _ fuel)

/-- Total-correctness `wpFnTerm` entails the step-indexed `wpFn`. -/
theorem wpFnTerm_to_wpFn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  A.logic.sepForallT_intro fun fuel =>
    wpBlockTerm_to_wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs

namespace FnRefinesTerm

/-- Reflexivity of `FnRefinesTerm`. -/
theorem refl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers fn fn := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact IpmLogic.sepConj_elim_right _ _

/-- Transitivity of `FnRefinesTerm` under a shared persistent context `ctx`. -/
theorem trans {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {hPers : A.logic.Persistent ctx} {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefinesTerm A lm ctx hPers fn1 fn2)
    (h23 : FnRefinesTerm A lm ctx hPers fn2 fn3) :
    FnRefinesTerm A lm ctx hPers fn1 fn3 := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  have hDup :
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx)
          (wpFnTerm A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))
        (A.logic.sepConj (A.logic.pers ctx)
          (A.logic.sepConj (A.logic.pers ctx)
            (wpFnTerm A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))) := by
    rw [← A.logic.sepConj_assoc, ← A.logic.pers_dup_box ctx]
    exact A.logic.entails_refl _
  exact A.logic.entails_trans hDup
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right (A.logic.pers ctx)
        (h12 envCtx cfg ab post tailPost onExit entryArgs))
      (h23 envCtx cfg ab post tailPost onExit entryArgs))

/-- Strengthen the persistent context assumed by a `FnRefinesTerm` derivation (`ctx2 ⊢ ctx1`). -/
theorem weaken_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (hRef : FnRefinesTerm A lm ctx1 hPers1 fnHi fnLo) :
    FnRefinesTerm A lm ctx2 hPers2 fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.pers_mono hCtx))
    (hRef envCtx cfg ab post tailPost onExit entryArgs)

/-- Lift per-block WP refinement across matching block indices to whole-function `FnRefinesTerm`
    in both `.erased` and `.traced` modes. -/
theorem of_block_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bHi.term env')
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesTerm A lm ctx hPers fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  rw [wpFnTerm, wpFnTerm, hEntry]
  refine wpBlockTerm_ind A lm envCtx cfg fnHi ab post tailPost onExit
    (wpBlockTerm A lm envCtx cfg fnLo ab post tailPost onExit) ?_ fnLo.entry entryArgs
  intro blkId args
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A lm envCtx cfg fnLo ab post tailPost onExit blkId args)
  simp only [wpBlockStep]
  cases hHi : fnHi.blocks[blkId]? with
  | none =>
      rw [hNone blkId hHi]
      exact A.logic.entails_refl _
  | some bHi =>
      obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
      rw [hLo]
      exact A.stepLeak_mono lm _
        (hBlk envCtx cfg ab onExit
          (wpBlockTerm A lm envCtx cfg fnLo ab post tailPost onExit) post tailPost args)

/-- Lift per-block `wpOps` refinement (keeping identical terminators) directly to `FnRefinesTerm`. -/
theorem of_ops_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k)
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefinesTerm A lm ctx hPers fnHi fnLo := by
  refine of_block_equiv A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jump post tailPost args
  rw [hTerm]
  exact hOp envCtx cfg ab onExit args _

end FnRefinesTerm

/-! ## 8. Partial-Correctness Greatest-Fixed-Point WP & Refinement (`wpBlockPartial`, `wpFnPartial`, `FnRefinesPartial`) -/

/-- Knaster-Tarski coinduction principle for `wpBlockPartial`: any post-fixpoint `I` of
    `wpBlockStep` entails `wpBlockPartial`. -/
theorem wpBlockPartial_coind {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (I : BlockId → List Val → Prop_)
    (hStep : ∀ b vs,
      A.logic.Entails (I b vs)
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit I b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (I blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  unfold wpBlockPartial
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ I)
  exact A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _)

/-- One-step unfolding law for `wpBlockPartial`: `wpBlockPartial ⊢ wpBlockStep (wpBlockPartial)`. -/
theorem wpBlockPartial_unfold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit) blkId args) := by
  unfold wpBlockPartial
  refine A.logic.sepExistsT_elim fun I => ?_
  refine A.logic.pure_sepConj_elim_left fun hStep => ?_
  refine A.logic.entails_trans (hStep blkId args) ?_
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b vs => wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit I hStep b vs)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    blkId args

/-- One-step folding law for `wpBlockPartial`: `wpBlockStep (wpBlockPartial) ⊢ wpBlockPartial`. -/
theorem wpBlockPartial_fold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit) blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit)) ?_ blkId args
  intro b vs
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b' vs' => wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit b' vs')
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    b vs

/-- Fixed-point equation for `wpBlockPartial`. -/
theorem wpBlockPartial_eq_step {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args =
      wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit) blkId args :=
  A.logic.entails_antisymm
    (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args)
    (wpBlockPartial_fold A lm envCtx cfg fn ab post tailPost onExit blkId args)

/-- `wpBlockPartial` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockPartial_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post1 tailPost1 onExit1 blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post2 tailPost2 onExit2 blkId args) := by
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post2 tailPost2 onExit2
    (wpBlockPartial A lm envCtx cfg fn ab post1 tailPost1 onExit1) ?_ blkId args
  intro b vs
  refine A.logic.entails_trans
    (wpBlockPartial_unfold A lm envCtx cfg fn ab post1 tailPost1 onExit1 b vs) ?_
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun _ _ => A.logic.entails_refl _) hPost hTail hExit b vs

/-- `wpFnPartial` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnPartial_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnPartial A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnPartial A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  wpBlockPartial_mono A lm envCtx cfg fn ab hPost hTail hExit fn.entry entryArgs

/-- Coinduction up to `wpBlockPartial`: allows a loop body to exit either back into `I` or into
    any already-proved `wpBlockPartial` continuation (including terminating fragments via
    `wpBlockTerm_to_wpBlockPartial` or nested partial loops). -/
theorem wpBlockPartial_coind_upTo {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (I : BlockId → List Val → Prop_)
    (hStep : ∀ b vs,
      A.logic.Entails (I b vs)
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
          (fun b' vs' => A.logic.sepOr (I b' vs')
            (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs')) b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (I blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  let J : BlockId → List Val → Prop_ := fun b vs =>
    A.logic.sepOr (I b vs)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b vs)
  refine A.logic.entails_trans
    (A.logic.sepOr_intro_left (I blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args)) ?_
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit J ?_ blkId args
  intro b vs
  refine A.logic.sepOr_elim (hStep b vs) ?_
  refine A.logic.entails_trans
    (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit b vs) ?_
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun _ _ => A.logic.sepOr_intro_right _ _)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    b vs

/-- Ergonomic single-header partial-correctness loop rule: supply a loop invariant `Inv` at header
    block `hdr` and step through any intermediate blocks using `hStep` (`wpBlockStep jump ⊢ jump`),
    nested partial/terminating continuations using `hPart` (`wpBlockPartial ⊢ jump`), and loop
    back-edges using `hBack` (`Inv ⊢ jump hdr`). -/
theorem wpBlockPartial_loop {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hdr : BlockId) (Inv : List Val → Prop_)
    (hBody : ∀ (jump : BlockId → List Val → Prop_),
      (∀ vs, A.logic.Entails (Inv vs) (jump hdr vs)) →
      (∀ b vs, A.logic.Entails
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b vs) (jump b vs)) →
      (∀ b vs, A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit jump b vs) (jump b vs)) →
      ∀ vs, A.logic.Entails (Inv vs)
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit jump hdr vs))
    (args : List Val) :
    A.logic.Entails (Inv args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit hdr args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  let J : BlockId → List Val → Prop_ := fun b vs =>
    A.logic.sepForallT fun (Φ : BlockId → List Val → Prop_) =>
      A.logic.sepImp
        (A.logic.pure
          ((∀ vs', A.logic.Entails (Inv vs') (Φ hdr vs')) ∧
           (∀ b' vs', A.logic.Entails
             (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs') (Φ b' vs')) ∧
           (∀ b' vs', A.logic.Entails
             (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b' vs') (Φ b' vs'))))
        (Φ b vs)
  have hInvJ : ∀ vs, A.logic.Entails (Inv vs) (J hdr vs) := fun vs => by
    refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    exact A.logic.pure_sepConj_elim_left fun ⟨h1, _, _⟩ => h1 vs
  have hPartJ : ∀ b vs, A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b vs) (J b vs) := fun b vs => by
    refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    exact A.logic.pure_sepConj_elim_left fun ⟨_, h2, _⟩ => h2 b vs
  have hJInd : ∀ (Φ : BlockId → List Val → Prop_),
      (∀ vs', A.logic.Entails (Inv vs') (Φ hdr vs')) →
      (∀ b' vs', A.logic.Entails
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs') (Φ b' vs')) →
      (∀ b' vs', A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b' vs') (Φ b' vs')) →
      ∀ b vs, A.logic.Entails (J b vs) (Φ b vs) := fun Φ h1 h2 h3 b vs => by
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ Φ) ?_
    have hAll :
        (∀ vs', A.logic.Entails (Inv vs') (Φ hdr vs')) ∧
        (∀ b' vs', A.logic.Entails
          (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs') (Φ b' vs')) ∧
        (∀ b' vs', A.logic.Entails
          (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b' vs') (Φ b' vs')) :=
      ⟨h1, h2, h3⟩
    refine A.logic.entails_trans
      (A.logic.pure_sepConj_intro_left hAll (A.logic.entails_refl _)) ?_
    exact IpmLogic.sepImp_mp_symm _ _
  have hStepJ : ∀ b vs, A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit J b vs) (J b vs) := fun b vs => by
    refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
    refine A.logic.entails_trans ?_ (h3 b vs)
    exact wpBlockStep_mono A lm envCtx cfg fn ab (hJInd Φ h1 h2 h3)
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b vs
  refine A.logic.entails_trans (hInvJ args) ?_
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit J ?_ hdr args
  intro b vs
  refine hJInd (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit J)
    (hBody J hInvJ hPartJ hStepJ) ?_ ?_ b vs
  · intro b' vs'
    refine A.logic.entails_trans
      (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit b' vs') ?_
    exact wpBlockStep_mono A lm envCtx cfg fn ab hPartJ
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b' vs'
  · intro b' vs'
    exact wpBlockStep_mono A lm envCtx cfg fn ab hStepJ
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b' vs'

/-- Total-correctness `wpBlockTerm` entails partial-correctness `wpBlockPartial`. -/
theorem wpBlockTerm_to_wpBlockPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit)
    (wpBlockTerm_elim A lm envCtx cfg fn ab post tailPost onExit)
    blkId args

/-- Total-correctness `wpFnTerm` entails partial-correctness `wpFnPartial`. -/
theorem wpFnTerm_to_wpFnPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFnPartial A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockTerm_to_wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-- Partial-correctness `wpBlockPartial` entails `wpBlockFuel` at every fuel budget `fuel`. -/
theorem wpBlockPartial_to_wpBlockFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing blkId args with
  | zero =>
      simp only [wpBlockFuel]
      exact IpmLogic.affine_elim _
  | succ f ih =>
      refine A.logic.entails_trans
        (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args) ?_
      simp only [wpBlockStep, wpBlockFuel]
      cases fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          refine A.stepLeak_mono lm _ ?_
          exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops args.reverse fun env' =>
            wpTerm_mono A lm envCtx blkId (fun b' vs' => ih b' vs')
              (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) blk.term env'

/-- Partial-correctness `wpFnPartial` entails step-indexed `wpFn`. -/
theorem wpFnPartial_to_wpFn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnPartial A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  A.logic.sepForallT_intro fun fuel =>
    wpBlockPartial_to_wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs

namespace FnRefinesPartial

/-- Reflexivity of `FnRefinesPartial`. -/
theorem refl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers fn fn := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact IpmLogic.sepConj_elim_right _ _

/-- Transitivity of `FnRefinesPartial` under a shared persistent context `ctx`. -/
theorem trans {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {hPers : A.logic.Persistent ctx} {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefinesPartial A lm ctx hPers fn1 fn2)
    (h23 : FnRefinesPartial A lm ctx hPers fn2 fn3) :
    FnRefinesPartial A lm ctx hPers fn1 fn3 := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  have hDup :
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx)
          (wpFnPartial A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))
        (A.logic.sepConj (A.logic.pers ctx)
          (A.logic.sepConj (A.logic.pers ctx)
            (wpFnPartial A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))) := by
    rw [← A.logic.sepConj_assoc, ← A.logic.pers_dup_box ctx]
    exact A.logic.entails_refl _
  exact A.logic.entails_trans hDup
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right (A.logic.pers ctx)
        (h12 envCtx cfg ab post tailPost onExit entryArgs))
      (h23 envCtx cfg ab post tailPost onExit entryArgs))

/-- Strengthen the persistent context assumed by a `FnRefinesPartial` derivation (`ctx2 ⊢ ctx1`). -/
theorem weaken_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (hRef : FnRefinesPartial A lm ctx1 hPers1 fnHi fnLo) :
    FnRefinesPartial A lm ctx2 hPers2 fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.pers_mono hCtx))
    (hRef envCtx cfg ab post tailPost onExit entryArgs)

/-- Lift per-block WP refinement across matching block indices to whole-function
    `FnRefinesPartial` in both `.erased` and `.traced` modes. -/
theorem of_block_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bHi.term env')
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesPartial A lm ctx hPers fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  rw [wpFnPartial, wpFnPartial, hEntry]
  refine wpBlockPartial_coind A lm envCtx cfg fnLo ab post tailPost onExit
    (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit) ?_ fnLo.entry entryArgs
  intro blkId args
  refine A.logic.entails_trans
    (wpBlockPartial_unfold A lm envCtx cfg fnHi ab post tailPost onExit blkId args) ?_
  simp only [wpBlockStep]
  cases hHi : fnHi.blocks[blkId]? with
  | none =>
      rw [hNone blkId hHi]
      exact A.logic.entails_refl _
  | some bHi =>
      obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
      rw [hLo]
      exact A.stepLeak_mono lm _
        (hBlk envCtx cfg ab onExit
          (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit) post tailPost args)

/-- Lift per-block `wpOps` refinement (keeping identical terminators) directly to
    `FnRefinesPartial`. -/
theorem of_ops_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k)
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefinesPartial A lm ctx hPers fnHi fnLo := by
  refine of_block_equiv A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jump post tailPost args
  rw [hTerm]
  exact hOp envCtx cfg ab onExit args _

end FnRefinesPartial


/-! ## 9. Monitor-Tracked Weakest Preconditions (`wpOpM` .. `wpFnTermM`) -/

/-- Monitor-tracked weakest precondition for a single V4 IR operation.
    `mon = some (ea, sz)` records that the local LL/SC exclusive monitor has been armed by
    `Op.loadExcl` at `(ea, sz)` and not subsequently cleared by `Op.storeExcl`, memory-writing
    operations (`.store`, `.storeAtm`, `.rmwAtm`, `.casAtm`), `.call`, `.callInd`, or `.syscall`. -/
@[expose] def wpOpM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (op : Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → Prop_) : Prop_ :=
  match op with
  | .loadExcl w ord addr =>
      wpOp A lm envCtx cfg ab onExit (.loadAtm w ord addr) env
        (fun env' => k (some ((envGet env addr).as64, w.bytes)) env')
  | .storeExcl w ord addr val =>
      A.logic.sepConj (A.logic.pure (mon = some ((envGet env addr).as64, w.bytes)))
        (wpOp A lm envCtx cfg ab onExit (.storeExcl w ord addr val) env (fun env' => k none env'))
  | .store _ _ _ | .storeAtm _ _ _ _ | .rmwAtm _ _ _ _ _ | .casAtm _ _ _ _ _ _
  | .call _ _ _ | .callInd _ _ _ | .syscall _ _ =>
      wpOp A lm envCtx cfg ab onExit op env (fun env' => k none env')
  | _ =>
      wpOp A lm envCtx cfg ab onExit op env (fun env' => k mon env')

/-- Monitor-tracked weakest precondition for a list of operations executed sequentially. -/
@[expose] def wpOpsM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (ops : List Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → Prop_) : Prop_ :=
  match ops with
  | [] => k mon env
  | op :: rest =>
      wpOpM A lm envCtx cfg ab onExit mon op env fun mon' env' =>
        wpOpsM A lm envCtx cfg ab onExit mon' rest env' k

/-- Monitor-tracked weakest precondition for a basic-block terminator `t` in block `blkId`.
    Preserves `mon` across intra-function jumps (`.br`/`.condBr`/`.switch`) and forgets `mon`
    on `.ret`/`.tailCall`/`.tailCallInd`/`.unreachable`. -/
@[expose] def wpTermM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_)
    (post tailPost : List Val → Prop_)
    (mon : Option (BitVec 64 × Nat)) (t : Term) (env : List Val) : Prop_ :=
  wpTerm A lm envCtx blkId (jump mon) post tailPost t env

/-- Monitor-tracked step-indexed weakest precondition executing `fn` from `(mon, blkId, args)`. -/
@[expose] def wpBlockFuelM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    Nat → Option (BitVec 64 × Nat) → BlockId → List Val → Prop_
  | 0, _, _, _ => A.logic.emp
  | fuel + 1, mon, blkId, args =>
      match fn.blocks[blkId]? with
      | none => A.logic.pure False
      | some blk =>
          let body :=
            wpOpsM A lm envCtx cfg ab onExit mon blk.ops args.reverse fun mon' env' =>
              wpTermM A lm envCtx blkId
                (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel)
                post tailPost mon' blk.term env'
          match lm with
          | .erased => A.logic.sepConj (A.emitLeak .erased (.blockEntry blkId)) body
          | .traced => A.emitLeakTraced (.blockEntry blkId) body

/-- Monitor-tracked whole-function weakest precondition starting at `mon = none`. -/
@[expose] def wpFnM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  A.logic.sepForallT fun fuel : Nat =>
    wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel none fn.entry entryArgs

/-- One monitor-tracked basic-block transition step of `fn` from `(mon, blkId, args)`. -/
@[expose] def wpBlockStepM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) : Prop_ :=
  match fn.blocks[blkId]? with
  | none => A.logic.pure False
  | some blk =>
      let body :=
        wpOpsM A lm envCtx cfg ab onExit mon blk.ops args.reverse fun mon' env' =>
          wpTermM A lm envCtx blkId jump post tailPost mon' blk.term env'
      match lm with
      | .erased => A.logic.sepConj (A.emitLeak .erased (.blockEntry blkId)) body
      | .traced => A.emitLeakTraced (.blockEntry blkId) body

/-- Monitor-tracked total-correctness least-fixed-point weakest precondition via Knaster-Tarski
    over `wpBlockStepM`. -/
@[expose] def wpBlockTermM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) : Prop_ :=
  A.logic.sepForallT fun (Φ : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_) =>
    A.logic.sepImp
      (A.logic.pure (∀ m b vs,
        A.logic.Entails
          (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit Φ m b vs)
          (Φ m b vs)))
      (Φ mon blkId args)

/-- Monitor-tracked whole-function total-correctness weakest precondition starting at `mon = none`. -/
@[expose] def wpFnTermM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit none fn.entry entryArgs

/-- `wpOpM` is monotone in `onExit` and the continuation `k`. -/
theorem wpOpM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (mon : Option (BitVec 64 × Nat)) (op : Op) (env : List Val)
    {k1 k2 : Option (BitVec 64 × Nat) → List Val → Prop_}
    (hk : ∀ m env', A.logic.Entails (k1 m env') (k2 m env')) :
    A.logic.Entails
      (wpOpM A lm envCtx cfg ab onExit1 mon op env k1)
      (wpOpM A lm envCtx cfg ab onExit2 mon op env k2) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases op with
  | loadExcl w ord addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.loadAtm w ord addr) env
        (fun env' => hk (some ((envGet env addr).as64, w.bytes)) env')
  | storeExcl w ord addr val =>
      exact IpmLogic.sepConj_mono_right _
        (wpOp_mono A lm envCtx cfg ab hExit (.storeExcl w ord addr val) env (fun env' => hk none env'))
  | store w addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.store w addr val) env (fun env' => hk none env')
  | storeAtm w ord addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.storeAtm w ord addr val) env (fun env' => hk none env')
  | rmwAtm rop w ord addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.rmwAtm rop w ord addr val) env (fun env' => hk none env')
  | casAtm w os of_ addr expected desired =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.casAtm w os of_ addr expected desired) env (fun env' => hk none env')
  | call sym cc args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.call sym cc args) env (fun env' => hk none env')
  | callInd target cc args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.callInd target cc args) env (fun env' => hk none env')
  | syscall nr args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.syscall nr args) env (fun env' => hk none env')
  | pure pop args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.pure pop args) env (fun env' => hk mon env')
  | undef ty =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.undef ty) env (fun env' => hk mon env')
  | assert cond =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.assert cond) env (fun env' => hk mon env')
  | load w addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.load w addr) env (fun env' => hk mon env')
  | loadAtm w ord addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.loadAtm w ord addr) env (fun env' => hk mon env')
  | isaRaw id args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.isaRaw id args) env (fun env' => hk mon env')

/-- `wpOpsM` is monotone in `onExit` and the continuation `k`. -/
theorem wpOpsM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (mon : Option (BitVec 64 × Nat)) (ops : List Op) (env : List Val)
    {k1 k2 : Option (BitVec 64 × Nat) → List Val → Prop_}
    (hk : ∀ m env', A.logic.Entails (k1 m env') (k2 m env')) :
    A.logic.Entails
      (wpOpsM A lm envCtx cfg ab onExit1 mon ops env k1)
      (wpOpsM A lm envCtx cfg ab onExit2 mon ops env k2) := by
  induction ops generalizing mon env with
  | nil => exact hk mon env
  | cons op rest ih =>
      exact wpOpM_mono A lm envCtx cfg ab hExit mon op env (fun m' env' => ih m' env')

/-- Splitting/appending a sequence of operations composes `wpOpsM` sequentially. -/
theorem wpOpsM_append {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (ops1 ops2 : List Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → Prop_) :
    wpOpsM A lm envCtx cfg ab onExit mon (ops1 ++ ops2) env k =
      wpOpsM A lm envCtx cfg ab onExit mon ops1 env (fun mon' env' =>
        wpOpsM A lm envCtx cfg ab onExit mon' ops2 env' k) := by
  induction ops1 generalizing mon env with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, wpOpsM]
      congr 1
      funext mon' env'
      exact ih mon' env'

/-- `wpTermM` is monotone in `jump`, `post`, and `tailPost`. -/
theorem wpTermM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    {jump1 jump2 : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    (hJump : ∀ m b vs, A.logic.Entails (jump1 m b vs) (jump2 m b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (mon : Option (BitVec 64 × Nat)) (t : Term) (env : List Val) :
    A.logic.Entails
      (wpTermM A lm envCtx blkId jump1 post1 tailPost1 mon t env)
      (wpTermM A lm envCtx blkId jump2 post2 tailPost2 mon t env) :=
  wpTerm_mono A lm envCtx blkId (fun b vs => hJump mon b vs) hPost hTail t env

/-- `wpBlockStepM` is monotone in `jump`, `post`, `tailPost`, and `onExit`. -/
theorem wpBlockStepM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {jump1 jump2 : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hJump : ∀ m b vs, A.logic.Entails (jump1 m b vs) (jump2 m b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStepM A lm envCtx cfg fn ab post1 tailPost1 onExit1 jump1 mon blkId args)
      (wpBlockStepM A lm envCtx cfg fn ab post2 tailPost2 onExit2 jump2 mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  simp only [wpBlockStepM]
  cases fn.blocks[blkId]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      refine A.stepLeak_mono lm _ ?_
      exact wpOpsM_mono A lm envCtx cfg ab hExit mon blk.ops args.reverse fun mon' env' =>
        wpTermM_mono A lm envCtx blkId hJump hPost hTail mon' blk.term env'

/-- `wpBlockFuelM` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockFuelM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (fuel : Nat) (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuelM A lm envCtx cfg fn ab post1 tailPost1 onExit1 fuel mon blkId args)
      (wpBlockFuelM A lm envCtx cfg fn ab post2 tailPost2 onExit2 fuel mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing mon blkId args with
  | zero => exact A.logic.entails_refl _
  | succ fuel ih =>
      simp only [wpBlockFuelM]
      cases fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          refine A.stepLeak_mono lm _ ?_
          exact wpOpsM_mono A lm envCtx cfg ab hExit mon blk.ops args.reverse fun mon' env' =>
            wpTermM_mono A lm envCtx blkId (fun m b vs => ih m b vs) hPost hTail mon' blk.term env'

/-- `wpFnM` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnM A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnM A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  sepForallT_mono A.logic fun fuel =>
    wpBlockFuelM_mono A lm envCtx cfg fn ab hPost hTail hExit fuel none fn.entry entryArgs

/-- Knaster-Tarski induction principle for `wpBlockTermM`. -/
theorem wpBlockTermM_ind {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (Φ : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_)
    (hStep : ∀ m b vs,
      A.logic.Entails
        (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit Φ m b vs)
        (Φ m b vs))
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args)
      (Φ mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ Φ) ?_
  refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- One-step folding law for `wpBlockTermM`. -/
theorem wpBlockTermM_unfold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit) mon blkId args)
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  unfold wpBlockTermM
  refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hStep => ?_
  refine A.logic.entails_trans ?_ (hStep mon blkId args)
  exact wpBlockStepM_mono A lm envCtx cfg fn ab
    (fun m b vs => wpBlockTermM_ind A lm envCtx cfg fn ab post tailPost onExit Φ hStep m b vs)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    mon blkId args

/-- One-step elimination law for `wpBlockTermM`. -/
theorem wpBlockTermM_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args)
      (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit) mon blkId args) := by
  refine wpBlockTermM_ind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit)) ?_ mon blkId args
  intro m b vs
  exact wpBlockStepM_mono A lm envCtx cfg fn ab
    (fun m' b' vs' => wpBlockTermM_unfold A lm envCtx cfg fn ab post tailPost onExit m' b' vs')
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    m b vs

/-- Fixed-point equation for `wpBlockTermM`. -/
theorem wpBlockTermM_eq_step {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args =
      wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit) mon blkId args :=
  A.logic.entails_antisymm
    (wpBlockTermM_elim A lm envCtx cfg fn ab post tailPost onExit mon blkId args)
    (wpBlockTermM_unfold A lm envCtx cfg fn ab post tailPost onExit mon blkId args)

/-- `wpBlockTermM` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockTermM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post1 tailPost1 onExit1 mon blkId args)
      (wpBlockTermM A lm envCtx cfg fn ab post2 tailPost2 onExit2 mon blkId args) := by
  refine wpBlockTermM_ind A lm envCtx cfg fn ab post1 tailPost1 onExit1
    (wpBlockTermM A lm envCtx cfg fn ab post2 tailPost2 onExit2) ?_ mon blkId args
  intro m b vs
  refine A.logic.entails_trans ?_
    (wpBlockTermM_unfold A lm envCtx cfg fn ab post2 tailPost2 onExit2 m b vs)
  exact wpBlockStepM_mono A lm envCtx cfg fn ab
    (fun _ _ _ => A.logic.entails_refl _) hPost hTail hExit m b vs

/-- `wpFnTermM` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnTermM_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTermM A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnTermM A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  wpBlockTermM_mono A lm envCtx cfg fn ab hPost hTail hExit none fn.entry entryArgs

/-- Total-correctness `wpBlockTermM` entails `wpBlockFuelM` at every fuel budget `fuel`. -/
theorem wpBlockTermM_to_wpBlockFuelM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args)
      (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  have hAll : A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args)
      (A.logic.sepForallT fun f : Nat =>
        wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit f mon blkId args) := by
    refine wpBlockTermM_ind A lm envCtx cfg fn ab post tailPost onExit
      (fun m b vs => A.logic.sepForallT fun f : Nat =>
        wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit f m b vs) ?_ mon blkId args
    intro m b vs
    refine A.logic.sepForallT_intro fun f => ?_
    cases f with
    | zero =>
        simp only [wpBlockFuelM]
        exact IpmLogic.affine_elim _
    | succ f =>
        simp only [wpBlockStepM, wpBlockFuelM]
        cases fn.blocks[b]? with
        | none => exact A.logic.entails_refl _
        | some blk =>
            refine A.stepLeak_mono lm _ ?_
            exact wpOpsM_mono A lm envCtx cfg ab (fun _ _ h => h) m blk.ops vs.reverse fun m' env' =>
              wpTermM_mono A lm envCtx b (fun m'' b' vs' => A.logic.sepForallT_elim _ f)
                (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) m' blk.term env'
  exact A.logic.entails_trans hAll (A.logic.sepForallT_elim _ fuel)

/-- Total-correctness `wpFnTermM` entails step-indexed `wpFnM`. -/
theorem wpFnTermM_to_wpFnM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTermM A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFnM A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  A.logic.sepForallT_intro fun fuel =>
    wpBlockTermM_to_wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel none fn.entry entryArgs

/-! ### Monitor Monotonicity (`mon = none` is Stronger than any `mon`) -/

/-- `wpOpM` is monotone in the monitor reservation (`none ≤ some p`) whenever the continuation is
    monotone: having an armed monitor only makes `Op.storeExcl` easier to satisfy. -/
theorem wpOpM_mon_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {mon1 mon2 : Option (BitVec 64 × Nat)} (hMon : ∀ p, mon1 = some p → mon2 = some p)
    (op : Op) (env : List Val) {k1 k2 : Option (BitVec 64 × Nat) → List Val → Prop_}
    (hk : ∀ m1 m2 env', (∀ p, m1 = some p → m2 = some p) → A.logic.Entails (k1 m1 env') (k2 m2 env')) :
    A.logic.Entails
      (wpOpM A lm envCtx cfg ab onExit mon1 op env k1)
      (wpOpM A lm envCtx cfg ab onExit mon2 op env k2) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  have hExit : ∀ o tr, onExit o tr → onExit o tr := fun _ _ h => h
  cases op with
  | loadExcl w ord addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.loadAtm w ord addr) env
        (fun env' => hk (some ((envGet env addr).as64, w.bytes)) (some ((envGet env addr).as64, w.bytes)) env' (fun _ h => h))
  | storeExcl w ord addr val =>
      simp only [wpOpM]
      refine A.logic.pure_sepConj_elim_left fun hM1 => ?_
      refine A.logic.pure_sepConj_intro_left (hMon _ hM1) ?_
      exact wpOp_mono A lm envCtx cfg ab hExit (.storeExcl w ord addr val) env
        (fun env' => hk none none env' (fun _ h => h))
  | store w addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.store w addr val) env
        (fun env' => hk none none env' (fun _ h => h))
  | storeAtm w ord addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.storeAtm w ord addr val) env
        (fun env' => hk none none env' (fun _ h => h))
  | rmwAtm rop w ord addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.rmwAtm rop w ord addr val) env
        (fun env' => hk none none env' (fun _ h => h))
  | casAtm w os of_ addr expected desired =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.casAtm w os of_ addr expected desired) env
        (fun env' => hk none none env' (fun _ h => h))
  | call sym cc args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.call sym cc args) env
        (fun env' => hk none none env' (fun _ h => h))
  | callInd target cc args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.callInd target cc args) env
        (fun env' => hk none none env' (fun _ h => h))
  | syscall nr args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.syscall nr args) env
        (fun env' => hk none none env' (fun _ h => h))
  | pure pop args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.pure pop args) env
        (fun env' => hk mon1 mon2 env' hMon)
  | undef ty =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.undef ty) env
        (fun env' => hk mon1 mon2 env' hMon)
  | assert cond =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.assert cond) env
        (fun env' => hk mon1 mon2 env' hMon)
  | load w addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.load w addr) env
        (fun env' => hk mon1 mon2 env' hMon)
  | loadAtm w ord addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.loadAtm w ord addr) env
        (fun env' => hk mon1 mon2 env' hMon)
  | isaRaw id args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.isaRaw id args) env
        (fun env' => hk mon1 mon2 env' hMon)

/-- `wpOpsM` is monotone in the monitor reservation (`none ≤ some p`). -/
theorem wpOpsM_mon_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {mon1 mon2 : Option (BitVec 64 × Nat)} (hMon : ∀ p, mon1 = some p → mon2 = some p)
    (ops : List Op) (env : List Val) {k1 k2 : Option (BitVec 64 × Nat) → List Val → Prop_}
    (hk : ∀ m1 m2 env', (∀ p, m1 = some p → m2 = some p) → A.logic.Entails (k1 m1 env') (k2 m2 env')) :
    A.logic.Entails
      (wpOpsM A lm envCtx cfg ab onExit mon1 ops env k1)
      (wpOpsM A lm envCtx cfg ab onExit mon2 ops env k2) := by
  induction ops generalizing mon1 mon2 env with
  | nil => exact hk mon1 mon2 env hMon
  | cons op rest ih =>
      exact wpOpM_mon_mono A lm envCtx cfg ab onExit hMon op env
        (fun m1 m2 env' hM => ih hM env')

/-- `wpTermM` is monotone in the monitor reservation (`none ≤ some p`). -/
theorem wpTermM_mon_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    {jump1 jump2 : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_}
    {mon1 mon2 : Option (BitVec 64 × Nat)} (hMon : ∀ p, mon1 = some p → mon2 = some p)
    (hJump : ∀ m1 m2 b vs, (∀ p, m1 = some p → m2 = some p) →
      A.logic.Entails (jump1 m1 b vs) (jump2 m2 b vs))
    (t : Term) (env : List Val) :
    A.logic.Entails
      (wpTermM A lm envCtx blkId jump1 post tailPost mon1 t env)
      (wpTermM A lm envCtx blkId jump2 post tailPost mon2 t env) :=
  wpTerm_mono A lm envCtx blkId (fun b vs => hJump mon1 mon2 b vs hMon)
    (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) t env

/-- `wpBlockStepM` is monotone in the monitor reservation (`none ≤ some p`). -/
theorem wpBlockStepM_mon_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {jump1 jump2 : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_}
    {mon1 mon2 : Option (BitVec 64 × Nat)} (hMon : ∀ p, mon1 = some p → mon2 = some p)
    (hJump : ∀ m1 m2 b vs, (∀ p, m1 = some p → m2 = some p) →
      A.logic.Entails (jump1 m1 b vs) (jump2 m2 b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit jump1 mon1 blkId args)
      (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit jump2 mon2 blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  simp only [wpBlockStepM]
  cases fn.blocks[blkId]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      refine A.stepLeak_mono lm _ ?_
      exact wpOpsM_mon_mono A lm envCtx cfg ab onExit hMon blk.ops args.reverse fun m1 m2 env' hM =>
        wpTermM_mon_mono A lm envCtx blkId hM hJump blk.term env'

/-- Weakening a `wpBlockStepM` proven for `mon = none` to any `mon` when `jump` is monotone
    (`jump none ⊢ jump m`). -/
theorem wpBlockStepM_mon_weaken {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_)
    (hJump : ∀ m b vs, A.logic.Entails (jump none b vs) (jump m b vs))
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit jump none blkId args)
      (wpBlockStepM A lm envCtx cfg fn ab post tailPost onExit jump mon blkId args) := by
  refine wpBlockStepM_mon_mono A lm envCtx cfg fn ab post tailPost onExit
    (fun _ h => by cases h) ?_ blkId args
  intro m1 m2 b vs hM
  cases m1 with
  | none => exact hJump m2 b vs
  | some p =>
      rw [hM p rfl]
      exact A.logic.entails_refl _

/-- `wpBlockFuelM` is monotone in the monitor reservation (`none ≤ some p`). -/
theorem wpBlockFuelM_mon_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) {mon1 mon2 : Option (BitVec 64 × Nat)} (hMon : ∀ p, mon1 = some p → mon2 = some p)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel mon1 blkId args)
      (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel mon2 blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing mon1 mon2 blkId args with
  | zero => exact A.logic.entails_refl _
  | succ fuel ih =>
      simp only [wpBlockFuelM]
      cases fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          refine A.stepLeak_mono lm _ ?_
          exact wpOpsM_mon_mono A lm envCtx cfg ab onExit hMon blk.ops args.reverse fun m1 m2 env' hM =>
            wpTermM_mon_mono A lm envCtx blkId hM (fun m1' m2' b vs hM' => ih hM' b vs) blk.term env'

/-- Weakening a `wpBlockFuelM` proven for `mon = none` to any `mon`. -/
theorem wpBlockFuelM_mon_weaken {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel none blkId args)
      (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel mon blkId args) :=
  wpBlockFuelM_mon_mono A lm envCtx cfg fn ab post tailPost onExit fuel (fun _ h => by cases h) blkId args

/-- `wpBlockTermM` is monotone in the monitor reservation (`none ≤ some p`). -/
theorem wpBlockTermM_mon_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {mon1 mon2 : Option (BitVec 64 × Nat)} (hMon : ∀ p, mon1 = some p → mon2 = some p)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon1 blkId args)
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon2 blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  let Φ : Option (BitVec 64 × Nat) → BlockId → List Val → Prop_ := fun m b vs =>
    A.logic.sepForallT fun m' : Option (BitVec 64 × Nat) =>
      A.logic.sepImp (A.logic.pure (∀ p, m = some p → m' = some p))
        (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit m' b vs)
  have hInd : A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon1 blkId args)
      (Φ mon1 blkId args) := by
    refine wpBlockTermM_ind A lm envCtx cfg fn ab post tailPost onExit Φ ?_ mon1 blkId args
    intro m b vs
    refine A.logic.sepForallT_intro fun m' => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun hM => ?_
    refine A.logic.entails_trans ?_
      (wpBlockTermM_unfold A lm envCtx cfg fn ab post tailPost onExit m' b vs)
    refine wpBlockStepM_mon_mono A lm envCtx cfg fn ab post tailPost onExit hM ?_ b vs
    intro m1 m2 b' vs' h12
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ m2) ?_
    refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left h12 (A.logic.entails_refl _)) ?_
    exact IpmLogic.sepImp_mp_symm _ _
  refine A.logic.entails_trans hInd ?_
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ mon2) ?_
  refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left hMon (A.logic.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- Automatic monitor weakening for `wpBlockTermM`: a block proven for `mon = none` is
    immediately valid when entered with any `mon` (zero `bupd` required). -/
theorem wpBlockTermM_mon_weaken {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit none blkId args)
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args) :=
  wpBlockTermM_mon_mono A lm envCtx cfg fn ab post tailPost onExit (fun _ h => by cases h) blkId args

/-! ### Zero-Churn Bridge from Non-Monitor WPs (`fnHasNoStoreExcl`) -/

/-- Any non-`Op.storeExcl` operation lifts directly from `wpOp` to `wpOpM` at any monitor state. -/
theorem wpOp_to_wpOpM_of_not_storeExcl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (op : Op) (hNo : opHasStoreExcl op = false)
    (env : List Val) (k : List Val → Prop_) (kM : Option (BitVec 64 × Nat) → List Val → Prop_)
    (hk : ∀ m env', A.logic.Entails (k env') (kM m env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit op env k)
      (wpOpM A lm envCtx cfg ab onExit mon op env kM) := by
  have hExit : ∀ o tr, onExit o tr → onExit o tr := fun _ _ h => h
  cases op with
  | storeExcl _ _ _ _ => simp [opHasStoreExcl] at hNo
  | loadExcl w ord addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.loadAtm w ord addr) env
        (fun env' => hk (some ((envGet env addr).as64, w.bytes)) env')
  | store w addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.store w addr val) env (fun env' => hk none env')
  | storeAtm w ord addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.storeAtm w ord addr val) env (fun env' => hk none env')
  | rmwAtm rop w ord addr val =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.rmwAtm rop w ord addr val) env (fun env' => hk none env')
  | casAtm w os of_ addr expected desired =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.casAtm w os of_ addr expected desired) env (fun env' => hk none env')
  | call sym cc args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.call sym cc args) env (fun env' => hk none env')
  | callInd target cc args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.callInd target cc args) env (fun env' => hk none env')
  | syscall nr args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.syscall nr args) env (fun env' => hk none env')
  | pure pop args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.pure pop args) env (fun env' => hk mon env')
  | undef ty =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.undef ty) env (fun env' => hk mon env')
  | assert cond =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.assert cond) env (fun env' => hk mon env')
  | load w addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.load w addr) env (fun env' => hk mon env')
  | loadAtm w ord addr =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.loadAtm w ord addr) env (fun env' => hk mon env')
  | isaRaw id args =>
      exact wpOp_mono A lm envCtx cfg ab hExit (.isaRaw id args) env (fun env' => hk mon env')

/-- Any `Op.storeExcl`-free operation list lifts directly from `wpOps` to `wpOpsM`. -/
theorem wpOps_to_wpOpsM_of_noStoreExcl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mon : Option (BitVec 64 × Nat)) (ops : List Op) (hNo : opsHaveStoreExcl ops = false)
    (env : List Val) (k : List Val → Prop_) (kM : Option (BitVec 64 × Nat) → List Val → Prop_)
    (hk : ∀ m env', A.logic.Entails (k env') (kM m env')) :
    A.logic.Entails
      (wpOps A lm envCtx cfg ab onExit ops env k)
      (wpOpsM A lm envCtx cfg ab onExit mon ops env kM) := by
  induction ops generalizing mon env with
  | nil => exact hk mon env
  | cons op rest ih =>
      simp only [opsHaveStoreExcl, Bool.or_eq_false_iff] at hNo
      exact wpOp_to_wpOpM_of_not_storeExcl A lm envCtx cfg ab onExit mon op hNo.1 env _ _
        (fun m' env' => ih m' hNo.2 env')

/-- `wpBlockFuel` lifts to `wpBlockFuelM` at any `mon` for any `fnHasNoStoreExcl` function. -/
theorem wpBlockFuel_to_wpBlockFuelM_of_noStoreExcl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hNo : fnHasNoStoreExcl fn = true)
    (fuel : Nat) (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel blkId args)
      (wpBlockFuelM A lm envCtx cfg fn ab post tailPost onExit fuel mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing mon blkId args with
  | zero => exact A.logic.entails_refl _
  | succ fuel ih =>
      simp only [wpBlockFuel, wpBlockFuelM]
      cases hBlk : fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          have hMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
          have hBlkNo : opsHaveStoreExcl blk.ops = false := by
            simp only [fnHasNoStoreExcl, List.all_eq_true, Bool.not_eq_true'] at hNo
            exact hNo blk hMem
          refine A.stepLeak_mono lm _ ?_
          exact wpOps_to_wpOpsM_of_noStoreExcl A lm envCtx cfg ab onExit mon blk.ops hBlkNo
            args.reverse _ _ fun m' env' =>
              wpTerm_mono A lm envCtx blkId (fun b vs => ih m' b vs)
                (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) blk.term env'

/-- Zero-churn bridge: any `fnHasNoStoreExcl` function's `wpFn` entails `wpFnM`. -/
theorem wpFn_to_wpFnM_of_noStoreExcl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hNo : fnHasNoStoreExcl fn = true) (entryArgs : List Val) :
    A.logic.Entails
      (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFnM A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  sepForallT_mono A.logic fun fuel =>
    wpBlockFuel_to_wpBlockFuelM_of_noStoreExcl A lm envCtx cfg fn ab post tailPost onExit
      hNo fuel none fn.entry entryArgs

/-- `wpBlockTerm` lifts to `wpBlockTermM` at any `mon` for any `fnHasNoStoreExcl` function. -/
theorem wpBlockTerm_to_wpBlockTermM_of_noStoreExcl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hNo : fnHasNoStoreExcl fn = true)
    (mon : Option (BitVec 64 × Nat)) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit mon blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  have hAll : A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (A.logic.sepForallT fun m : Option (BitVec 64 × Nat) =>
        wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit m blkId args) := by
    refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit
      (fun b vs => A.logic.sepForallT fun m : Option (BitVec 64 × Nat) =>
        wpBlockTermM A lm envCtx cfg fn ab post tailPost onExit m b vs) ?_ blkId args
    intro b vs
    refine A.logic.sepForallT_intro fun m => ?_
    refine A.logic.entails_trans ?_
      (wpBlockTermM_unfold A lm envCtx cfg fn ab post tailPost onExit m b vs)
    simp only [wpBlockStep, wpBlockStepM]
    cases hBlk : fn.blocks[b]? with
    | none => exact A.logic.entails_refl _
    | some blk =>
        have hMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
        have hBlkNo : opsHaveStoreExcl blk.ops = false := by
          simp only [fnHasNoStoreExcl, List.all_eq_true, Bool.not_eq_true'] at hNo
          exact hNo blk hMem
        refine A.stepLeak_mono lm _ ?_
        exact wpOps_to_wpOpsM_of_noStoreExcl A lm envCtx cfg ab onExit m blk.ops hBlkNo
          vs.reverse _ _ fun m' env' =>
            wpTerm_mono A lm envCtx b (fun b' vs' => A.logic.sepForallT_elim _ m')
              (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) blk.term env'
  exact A.logic.entails_trans hAll (A.logic.sepForallT_elim _ mon)

/-- Zero-churn bridge: any `fnHasNoStoreExcl` function's `wpFnTerm` entails `wpFnTermM`. -/
theorem wpFnTerm_to_wpFnTermM_of_noStoreExcl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hNo : fnHasNoStoreExcl fn = true) (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFnTermM A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockTerm_to_wpBlockTermM_of_noStoreExcl A lm envCtx cfg fn ab post tailPost onExit
    hNo none fn.entry entryArgs

end ProofLib.V4
