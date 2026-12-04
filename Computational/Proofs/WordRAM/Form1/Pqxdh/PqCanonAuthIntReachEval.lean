/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExactV -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Parametric `Lin10` / `VShp` Abstract Evaluator for `Auth.int` (`PqCanonAuthIntReachEval`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort B Comp Env Expr Ops PB Ty
  UniformSamplerTag Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqPrfHmacIface)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (atomicLeafIO_empty)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB pqAuthMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)

/-! ## §1. Parametric Linear Forms `Lin10` & Tagged Shapes `VShp` -/

/-- Runtime counter/wire context `(u0, u1, N0, w1, w2, w3, w4, W0, r0, r1)` where
`w1 + w2 + w3 + w4 ≤ W0`. -/
structure EvalParams where
  u0 : Nat
  u1 : Nat
  N0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  W0 : Nat
  r0 : Nat
  r1 : Nat

/-- Closed linear form over `EvalParams`. -/
structure Lin10 where
  a0  : Nat
  a1  : Nat
  bN  : Nat
  bw1 : Nat
  bw2 : Nat
  bw3 : Nat
  bw4 : Nat
  bW  : Nat
  m0  : Nat
  m1  : Nat
  c   : Nat
  deriving DecidableEq, Repr

namespace Lin10

@[expose] def eval (P : EvalParams) (l : Lin10) : Nat :=
  l.a0 * P.u0 + l.a1 * P.u1 + l.bN * P.N0 +
    l.bw1 * P.w1 + l.bw2 * P.w2 + l.bw3 * P.w3 + l.bw4 * P.w4 + l.bW * P.W0 +
    l.m0 * P.r0 + l.m1 * P.r1 + l.c

@[expose] def zero : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def const (c : Nat) : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, c⟩
@[expose] def ceilN (b : Nat) : Lin10 := ⟨0, 0, b, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def wireW (b : Nat) : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, b, 0, 0, 0⟩
@[expose] def wire1 : Lin10 := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def wire2 : Lin10 := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
@[expose] def wire3 : Lin10 := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
@[expose] def wire4 : Lin10 := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩

@[expose] def add (x y : Lin10) : Lin10 :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.bN + y.bN,
   x.bw1 + y.bw1, x.bw2 + y.bw2, x.bw3 + y.bw3, x.bw4 + y.bw4, x.bW + y.bW,
   x.m0 + y.m0, x.m1 + y.m1, x.c + y.c⟩

/-- Collapse `bw1..bw4` into `bW` using `w1 + w2 + w3 + w4 ≤ W0`:
`bw1*w1 + bw2*w2 + bw3*w3 + bw4*w4 + bW*W0 ≤ (max(bw1..bw4) + bW) * W0`. -/
@[expose] def maxBw (x : Lin10) : Nat :=
  max (max x.bw1 x.bw2) (max x.bw3 x.bw4)

/-- State-persisted shapes do not retain per-query `w1..w4` directly (collapsed into `bW`). -/
@[expose] def collapseW (x : Lin10) : Lin10 :=
  ⟨x.a0, x.a1, x.bN, 0, 0, 0, 0, maxBw x + x.bW, x.m0, x.m1, x.c⟩

@[expose] def join (x y : Lin10) : Lin10 :=
  if (decide (0 < maxBw x) && decide (0 < y.bW)) || (decide (0 < x.bW) && decide (0 < maxBw y)) then
    let x' := collapseW x
    let y' := collapseW y
    ⟨max x'.a0 y'.a0, max x'.a1 y'.a1, max x'.bN y'.bN,
     0, 0, 0, 0, max x'.bW y'.bW,
     max x'.m0 y'.m0, max x'.m1 y'.m1, max x'.c y'.c⟩
  else
    ⟨max x.a0 y.a0, max x.a1 y.a1, max x.bN y.bN,
     max x.bw1 y.bw1, max x.bw2 y.bw2, max x.bw3 y.bw3, max x.bw4 y.bw4, max x.bW y.bW,
     max x.m0 y.m0, max x.m1 y.m1, max x.c y.c⟩

/-- Sound comparison under `w1 + w2 + w3 + w4 ≤ W0`: if `y.bw1..bw4 = 0`, we collapse `x.bw1..bw4`
into `maxBw x` against `y.bW`; otherwise compare componentwise. -/
@[expose] def leB (x y : Lin10) : Bool :=
  decide (x.a0 ≤ y.a0 ∧ x.a1 ≤ y.a1 ∧ x.bN ≤ y.bN ∧ x.m0 ≤ y.m0 ∧ x.m1 ≤ y.m1 ∧ x.c ≤ y.c ∧
    ((x.bw1 ≤ y.bw1 ∧ x.bw2 ≤ y.bw2 ∧ x.bw3 ≤ y.bw3 ∧ x.bw4 ≤ y.bw4 ∧ x.bW ≤ y.bW) ∨
     (maxBw x + x.bW ≤ y.bW)))

@[expose] def shiftU0 (x : Lin10) : Lin10 :=
  ⟨x.a0, x.a1, x.bN, x.bw1, x.bw2, x.bw3, x.bw4, x.bW, x.m0, x.m1, x.c + x.a0⟩
@[expose] def shiftU1 (x : Lin10) : Lin10 :=
  ⟨x.a0, x.a1, x.bN, x.bw1, x.bw2, x.bw3, x.bw4, x.bW, x.m0, x.m1, x.c + x.a1⟩
@[expose] def shiftR0 (x : Lin10) : Lin10 :=
  ⟨x.a0, x.a1, x.bN, x.bw1, x.bw2, x.bw3, x.bw4, x.bW, x.m0, x.m1, x.c + x.m0⟩
@[expose] def shiftR1 (x : Lin10) : Lin10 :=
  ⟨x.a0, x.a1, x.bN, x.bw1, x.bw2, x.bw3, x.bw4, x.bW, x.m0, x.m1, x.c + x.m1⟩

@[expose] def substR0 (L x : Lin10) : Lin10 :=
  ⟨x.a0 + x.m0 * L.a0, x.a1 + x.m0 * L.a1, x.bN + x.m0 * L.bN,
   x.bw1 + x.m0 * L.bw1, x.bw2 + x.m0 * L.bw2, x.bw3 + x.m0 * L.bw3, x.bw4 + x.m0 * L.bw4,
   x.bW + x.m0 * L.bW, 0, 0, x.c + x.m0 * L.c⟩

@[expose] def substR1 (L x : Lin10) : Lin10 :=
  ⟨x.a0 + x.m1 * L.a0, x.a1 + x.m1 * L.a1, x.bN + x.m1 * L.bN,
   x.bw1 + x.m1 * L.bw1, x.bw2 + x.m1 * L.bw2, x.bw3 + x.m1 * L.bw3, x.bw4 + x.m1 * L.bw4,
   x.bW + x.m1 * L.bW, x.m0 + x.m1 * L.m0, 0, x.c + x.m1 * L.c⟩

@[expose] def promoteFold0 (z s1 : Lin10) : Lin10 :=
  ⟨max z.a0 s1.a0, max z.a1 s1.a1, max z.bN s1.bN,
   max z.bw1 s1.bw1, max z.bw2 s1.bw2, max z.bw3 s1.bw3, max z.bw4 s1.bw4, max z.bW s1.bW,
   max z.m0 (max s1.m0 (s1.c - z.c)), 0, z.c⟩

@[expose] def promoteFold1 (z s1 : Lin10) : Lin10 :=
  ⟨max z.a0 s1.a0, max z.a1 s1.a1, max z.bN s1.bN,
   max z.bw1 s1.bw1, max z.bw2 s1.bw2, max z.bw3 s1.bw3, max z.bw4 s1.bw4, max z.bW s1.bW,
   max z.m0 s1.m0, max z.m1 (max s1.m1 (s1.c - z.c)), z.c⟩

@[expose] def refineFold0 (inv1 r2 : Lin10) : Lin10 :=
  ⟨max inv1.a0 r2.a0, max inv1.a1 r2.a1, max inv1.bN r2.bN,
   max inv1.bw1 r2.bw1, max inv1.bw2 r2.bw2, max inv1.bw3 r2.bw3, max inv1.bw4 r2.bw4,
   max inv1.bW r2.bW,
   max inv1.m0 (max r2.m0 (r2.c - (inv1.c + inv1.m0))), 0, inv1.c⟩

@[expose] def refineFold1 (inv1 r2 : Lin10) : Lin10 :=
  ⟨max inv1.a0 r2.a0, max inv1.a1 r2.a1, max inv1.bN r2.bN,
   max inv1.bw1 r2.bw1, max inv1.bw2 r2.bw2, max inv1.bw3 r2.bw3, max inv1.bw4 r2.bw4,
   max inv1.bW r2.bW,
   max inv1.m0 r2.m0, max inv1.m1 (max r2.m1 (r2.c - (inv1.c + inv1.m1))), inv1.c⟩

theorem eval_zero (P : EvalParams) : zero.eval P = 0 := by simp [eval, zero]
theorem eval_const (P : EvalParams) (c : Nat) : (const c).eval P = c := by simp [eval, const]

theorem eval_add (P : EvalParams) (x y : Lin10) :
    (add x y).eval P = x.eval P + y.eval P := by
  simp only [eval, add]; ring

theorem eval_le_collapseW {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0) (x : Lin10) :
    x.eval P ≤ (collapseW x).eval P := by
  simp only [eval, collapseW, maxBw]
  have h1 : x.bw1 ≤ max (max x.bw1 x.bw2) (max x.bw3 x.bw4) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : x.bw2 ≤ max (max x.bw1 x.bw2) (max x.bw3 x.bw4) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : x.bw3 ≤ max (max x.bw1 x.bw2) (max x.bw3 x.bw4) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : x.bw4 ≤ max (max x.bw1 x.bw2) (max x.bw3 x.bw4) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  set M := max (max x.bw1 x.bw2) (max x.bw3 x.bw4)
  have hw : x.bw1 * P.w1 + x.bw2 * P.w2 + x.bw3 * P.w3 + x.bw4 * P.w4 ≤ M * P.W0 := by
    calc x.bw1 * P.w1 + x.bw2 * P.w2 + x.bw3 * P.w3 + x.bw4 * P.w4
      _ ≤ M * P.w1 + M * P.w2 + M * P.w3 + M * P.w4 := by
          have := Nat.mul_le_mul_right P.w1 h1
          have := Nat.mul_le_mul_right P.w2 h2
          have := Nat.mul_le_mul_right P.w3 h3
          have := Nat.mul_le_mul_right P.w4 h4
          omega
      _ = M * (P.w1 + P.w2 + P.w3 + P.w4) := by ring
      _ ≤ M * P.W0 := Nat.mul_le_mul_left M hW
  have hadd : (M + x.bW) * P.W0 = M * P.W0 + x.bW * P.W0 := Nat.add_mul M x.bW P.W0
  omega

theorem eval_le_of_leB {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {x y : Lin10} (h : leB x y = true) :
    x.eval P ≤ y.eval P := by
  simp only [leB, decide_eq_true_eq] at h
  rcases h with ⟨ha0, ha1, hbN, hm0, hm1, hc, hbw⟩
  have := Nat.mul_le_mul_right P.u0 ha0
  have := Nat.mul_le_mul_right P.u1 ha1
  have := Nat.mul_le_mul_right P.N0 hbN
  have := Nat.mul_le_mul_right P.r0 hm0
  have := Nat.mul_le_mul_right P.r1 hm1
  rcases hbw with ⟨h1, h2, h3, h4, h5⟩ | hcol
  · simp only [eval]
    have := Nat.mul_le_mul_right P.w1 h1
    have := Nat.mul_le_mul_right P.w2 h2
    have := Nat.mul_le_mul_right P.w3 h3
    have := Nat.mul_le_mul_right P.w4 h4
    have := Nat.mul_le_mul_right P.W0 h5
    omega
  · refine le_trans (eval_le_collapseW hW x) ?_
    simp only [collapseW, eval]
    have := Nat.mul_le_mul_right P.W0 hcol
    omega

theorem leB_zero_left (y : Lin10) : leB zero y = true := by
  simp [leB, zero, maxBw]

theorem join_zero_left (x : Lin10) : join zero x = x := by
  cases x
  simp [join, zero, maxBw]

theorem leB_join_left (x y : Lin10) : leB x (join x y) = true := by
  unfold join
  split_ifs
  · dsimp only [leB, collapseW]
    rw [decide_eq_true_eq]
    exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
      le_max_left _ _, le_max_left _ _, Or.inr (le_max_left _ _)⟩
  · simp [leB]

theorem leB_join_right (x y : Lin10) : leB y (join x y) = true := by
  unfold join
  split_ifs
  · dsimp only [leB, collapseW]
    rw [decide_eq_true_eq]
    exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
      le_max_right _ _, le_max_right _ _, Or.inr (le_max_right _ _)⟩
  · simp [leB]

theorem eval_shiftU0 (P : EvalParams) (x : Lin10) :
    x.eval { P with u0 := P.u0 + 1 } = (shiftU0 x).eval P := by
  simp only [eval, shiftU0]; ring

theorem eval_shiftU1 (P : EvalParams) (x : Lin10) :
    x.eval { P with u1 := P.u1 + 1 } = (shiftU1 x).eval P := by
  simp only [eval, shiftU1]; ring

theorem eval_shiftR0 (P : EvalParams) (x : Lin10) :
    x.eval { P with r0 := P.r0 + 1 } = (shiftR0 x).eval P := by
  simp only [eval, shiftR0]; ring

theorem eval_shiftR1 (P : EvalParams) (x : Lin10) :
    x.eval { P with r1 := P.r1 + 1 } = (shiftR1 x).eval P := by
  simp only [eval, shiftR1]; ring

theorem eval_mono_r0 {P : EvalParams} {r0' : Nat} (hr : P.r0 ≤ r0') (x : Lin10) :
    x.eval P ≤ x.eval { P with r0 := r0' } := by
  simp only [eval]; have := Nat.mul_le_mul_left x.m0 hr; omega

theorem eval_mono_r1 {P : EvalParams} {r1' : Nat} (hr : P.r1 ≤ r1') (x : Lin10) :
    x.eval P ≤ x.eval { P with r1 := r1' } := by
  simp only [eval]; have := Nat.mul_le_mul_left x.m1 hr; omega

theorem eval_substR0 {L x : Lin10} (hL : L.m0 = 0 ∧ L.m1 = 0) (hx : x.m1 = 0) (P : EvalParams) :
    x.eval { P with r0 := L.eval P, r1 := 0 } = (substR0 L x).eval P := by
  simp only [eval, substR0, hL.1, hL.2, hx]; ring

theorem eval_substR1 {L x : Lin10} (hL : L.m1 = 0) (P : EvalParams) :
    x.eval { P with r1 := L.eval P } = (substR1 L x).eval P := by
  simp only [eval, substR1, hL]; ring

end Lin10

/-- Tagged non-dependent abstract value shape over `Ty pqAtomicSig`. -/
inductive VShp : Type where
  | bytes : Lin10 → VShp
  | fixed : VShp
  | nat : Lin10 → VShp
  | opt : VShp → VShp
  | prod : VShp → VShp → VShp
  | sum : VShp → VShp → VShp
  | list : Lin10 → VShp → VShp
  | tbl : VShp → VShp
  deriving DecidableEq, Repr

@[expose] def isFixedSortB : AtomicSort → Bool
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .idKey | .pk | .plain => true
  | _ => false

@[expose] def wfShp : Ty pqAtomicSig → VShp → Bool
  | .base (.pbytes _), .bytes _ | .base (.bytes _), .bytes _ => true
  | .base b, .fixed => isFixedSortB b
  | .unit, .fixed | .bool, .fixed => true
  | .nat, .nat _ => true
  | .opt t, .opt s => wfShp t s
  | .prod t1 t2, .prod s1 s2 => wfShp t1 s1 && wfShp t2 s2
  | .sum t1 t2, .sum s1 s2 => wfShp t1 s1 && wfShp t2 s2
  | .list t, .list _ s => wfShp t s
  | .tbl t, .tbl s => wfShp t s
  | _, _ => false

@[expose] def botShp : Ty pqAtomicSig → VShp
  | .base (.pbytes _) | .base (.bytes _) => .bytes Lin10.zero
  | .base _ | .unit | .bool => .fixed
  | .nat => .nat Lin10.zero
  | .opt t => .opt (botShp t)
  | .prod t u => .prod (botShp t) (botShp u)
  | .sum t u => .sum (botShp t) (botShp u)
  | .list t => .list Lin10.zero (botShp t)
  | .tbl t => .tbl (botShp t)

@[expose] def mapLinShp (f : Lin10 → Lin10) : VShp → VShp
  | .bytes a => .bytes (f a)
  | .fixed => .fixed
  | .nat a => .nat (f a)
  | .opt a => .opt (mapLinShp f a)
  | .prod a b => .prod (mapLinShp f a) (mapLinShp f b)
  | .sum a b => .sum (mapLinShp f a) (mapLinShp f b)
  | .list l a => .list (f l) (mapLinShp f a)
  | .tbl a => .tbl (mapLinShp f a)

@[expose] def zipLinShp (fL fB : Lin10 → Lin10 → Lin10) : VShp → VShp → VShp
  | .bytes a, .bytes b => .bytes (fB a b)
  | .fixed, .fixed => .fixed
  | .nat a, .nat b => .nat (fL a b)
  | .opt a, .opt b => .opt (zipLinShp fL fB a b)
  | .prod a1 a2, .prod b1 b2 => .prod (zipLinShp fL fB a1 b1) (zipLinShp fL fB a2 b2)
  | .sum a1 a2, .sum b1 b2 => .sum (zipLinShp fL fB a1 b1) (zipLinShp fL fB a2 b2)
  | .list la a, .list lb b => .list (fL la lb) (zipLinShp fL fB a b)
  | .tbl a, .tbl b => .tbl (zipLinShp fL fB a b)
  | a, _ => a

@[expose] def joinShp : VShp → VShp → VShp := zipLinShp Lin10.join Lin10.join
@[expose] def promoteFold0Shp : VShp → VShp → VShp := zipLinShp Lin10.promoteFold0 Lin10.join
@[expose] def promoteFold1Shp : VShp → VShp → VShp := zipLinShp Lin10.promoteFold1 Lin10.join
@[expose] def refineFold0Shp : VShp → VShp → VShp := zipLinShp Lin10.refineFold0 Lin10.join
@[expose] def refineFold1Shp : VShp → VShp → VShp := zipLinShp Lin10.refineFold1 Lin10.join

@[expose] def shiftU0Shp : VShp → VShp := mapLinShp Lin10.shiftU0
@[expose] def shiftU1Shp : VShp → VShp := mapLinShp Lin10.shiftU1
@[expose] def shiftR0Shp : VShp → VShp := mapLinShp Lin10.shiftR0
@[expose] def shiftR1Shp : VShp → VShp := mapLinShp Lin10.shiftR1
@[expose] def substR0Shp (L : Lin10) : VShp → VShp := mapLinShp (Lin10.substR0 L)
@[expose] def substR1Shp (L : Lin10) : VShp → VShp := mapLinShp (Lin10.substR1 L)
@[expose] def leShp : VShp → VShp → Bool
  | .bytes a, .bytes b => Lin10.leB a b
  | .fixed, .fixed => true
  | .nat a, .nat b => Lin10.leB a b
  | .opt a, .opt b => leShp a b
  | .prod a1 a2, .prod b1 b2 => leShp a1 b1 && leShp a2 b2
  | .sum a1 a2, .sum b1 b2 => leShp a1 b1 && leShp a2 b2
  | .list la a, .list lb b => Lin10.leB la lb && leShp a b
  | .tbl a, .tbl b => leShp a b
  | _, _ => false

@[expose] def shpFitsB (B_byte L_list N_nat : Lin10) : VShp → Bool
  | .bytes l => Lin10.leB l B_byte
  | .fixed => true
  | .nat l => Lin10.leB l N_nat
  | .opt s | .tbl s => shpFitsB B_byte L_list N_nat s
  | .prod a b | .sum a b => shpFitsB B_byte L_list N_nat a && shpFitsB B_byte L_list N_nat b
  | .list l s => Lin10.leB l L_list && shpFitsB B_byte L_list N_nat s

@[expose] def predLinShp (p : Lin10 → Bool) : VShp → Bool
  | .bytes l | .nat l => p l
  | .fixed => true
  | .opt s | .tbl s => predLinShp p s
  | .prod a b | .sum a b => predLinShp p a && predLinShp p b
  | .list l s => p l && predLinShp p s

@[expose] def r01FreeB : VShp → Bool := predLinShp (fun l => decide (l.m0 = 0 ∧ l.m1 = 0))
@[expose] def r1FreeB : VShp → Bool := predLinShp (fun l => decide (l.m1 = 0))
@[expose] def w14FreeB : VShp → Bool :=
  predLinShp (fun l => decide (l.bw1 = 0 ∧ l.bw2 = 0 ∧ l.bw3 = 0 ∧ l.bw4 = 0))

@[expose] def envR01FreeB : List VShp → Bool
  | [] => true
  | s :: ss => r01FreeB s && envR01FreeB ss

@[expose] def envR1FreeB : List VShp → Bool
  | [] => true
  | s :: ss => r1FreeB s && envR1FreeB ss

/-- Semantic realization of `VShp` at `P : EvalParams`. -/
@[expose] def VShpOK (P : EvalParams) : (t : Ty pqAtomicSig) → t.denote → VShp → Prop
  | .base (.pbytes _), bs, .bytes l => bs.length ≤ l.eval P
  | .base (.bytes _), bs, .bytes l => bs.length ≤ l.eval P
  | .base b, _, .fixed => isFixedSortB b = true
  | .unit, _, .fixed => True
  | .bool, _, .fixed => True
  | .nat, k, .nat l => k ≤ l.eval P
  | .opt t, o, .opt s =>
      wfShp t s = true ∧ match o with | none => True | some x => VShpOK P t x s
  | .prod t1 t2, v, .prod s1 s2 =>
      VShpOK P t1 v.1 s1 ∧ VShpOK P t2 v.2 s2
  | .sum t1 t2, v, .sum s1 s2 =>
      wfShp t1 s1 = true ∧ wfShp t2 s2 = true ∧
        match v with
        | .inl x => VShpOK P t1 x s1
        | .inr y => VShpOK P t2 y s2
  | .list t, xs, .list l s =>
      wfShp t s = true ∧ xs.length ≤ l.eval P ∧
        ∀ x ∈ xs, VShpOK P t x s
  | .tbl t, f, .tbl s => ∀ i, VShpOK P t (f i) s
  | _, _, _ => False

@[expose, reducible] def EnvShpOK (P : EvalParams) :
    {Γ : List (Ty pqAtomicSig)} → Env Γ → List VShp → Prop
  | [], .nil, [] => True
  | t :: _, .cons v ρ, s :: ss => VShpOK P t v s ∧ EnvShpOK P ρ ss
  | _, _, _ => False

theorem wfShp_mapLin (f : Lin10 → Lin10) (t : Ty pqAtomicSig) :
    ∀ s, wfShp t (mapLinShp f s) = wfShp t s := by
  induction t with
  | base b => intro s; cases b <;> cases s <;> rfl
  | unit | bool | nat => intro s; cases s <;> rfl
  | opt t ih | list t ih | tbl t ih => intro s; cases s <;> simp [mapLinShp, wfShp, ih]
  | prod t1 t2 ih1 ih2 | sum t1 t2 ih1 ih2 =>
    intro s; cases s <;> simp [mapLinShp, wfShp, ih1, ih2]

private theorem leShp_join_side (isRight : Bool)
    (hLin : ∀ a b, Lin10.leB (if isRight then b else a) (Lin10.join a b) = true)
    (t : Ty pqAtomicSig) :
    ∀ {s1 s2}, wfShp t s1 = true → wfShp t s2 = true →
      leShp (if isRight then s2 else s1) (joinShp s1 s2) = true := by
  induction t with
  | base b =>
    intro s1 s2 h1 h2
    cases b <;> (cases s1 <;> try exact Bool.noConfusion h1) <;>
      (cases s2 <;> try exact Bool.noConfusion h2) <;>
      (cases isRight <;> first | rfl | (simpa [joinShp, zipLinShp, leShp] using hLin _ _))
  | unit | bool =>
    intro s1 s2 h1 h2
    cases s1 <;> cases s2 <;> cases isRight <;> simp [wfShp, joinShp, zipLinShp, leShp] at h1 h2 ⊢
  | nat =>
    intro s1 s2 h1 h2
    rcases s1 with _ | _ | l1 | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion h1
    rcases s2 with _ | _ | l2 | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion h2
    cases isRight <;> simpa [joinShp, zipLinShp, leShp] using hLin l1 l2
  | opt t ih =>
    intro s1 s2 h1 h2
    rcases s1 with _ | _ | _ | s1 | _ | _ | _ | _ <;> try exact Bool.noConfusion h1
    rcases s2 with _ | _ | _ | s2 | _ | _ | _ | _ <;> try exact Bool.noConfusion h2
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte, wfShp, joinShp, zipLinShp, leShp] at h1 h2 ⊢ <;> exact ih h1 h2
  | tbl t ih =>
    intro s1 s2 h1 h2
    rcases s1 with _ | _ | _ | _ | _ | _ | _ | s1 <;> try exact Bool.noConfusion h1
    rcases s2 with _ | _ | _ | _ | _ | _ | _ | s2 <;> try exact Bool.noConfusion h2
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte, wfShp, joinShp, zipLinShp, leShp] at h1 h2 ⊢ <;> exact ih h1 h2
  | list t ih =>
    intro s1 s2 h1 h2
    rcases s1 with _ | _ | _ | _ | _ | _ | ⟨l1, s1⟩ | _ <;> try exact Bool.noConfusion h1
    rcases s2 with _ | _ | _ | _ | _ | _ | ⟨l2, s2⟩ | _ <;> try exact Bool.noConfusion h2
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte, wfShp, joinShp, zipLinShp, leShp,
      Bool.and_eq_true] at hLin h1 h2 ⊢ <;> exact ⟨hLin l1 l2, ih h1 h2⟩
  | prod t1 t2 ih1 ih2 =>
    intro s1 s2 h1 h2
    rcases s1 with _ | _ | _ | _ | ⟨a1, a2⟩ | _ | _ | _ <;> try exact Bool.noConfusion h1
    rcases s2 with _ | _ | _ | _ | ⟨b1, b2⟩ | _ | _ | _ <;> try exact Bool.noConfusion h2
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte, wfShp, joinShp, zipLinShp, leShp,
      Bool.and_eq_true] at h1 h2 ⊢ <;> exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  | sum t1 t2 ih1 ih2 =>
    intro s1 s2 h1 h2
    rcases s1 with _ | _ | _ | _ | _ | ⟨a1, a2⟩ | _ | _ <;> try exact Bool.noConfusion h1
    rcases s2 with _ | _ | _ | _ | _ | ⟨b1, b2⟩ | _ | _ <;> try exact Bool.noConfusion h2
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte, wfShp, joinShp, zipLinShp, leShp,
      Bool.and_eq_true] at h1 h2 ⊢ <;> exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩

theorem leShp_join_left (t : Ty pqAtomicSig) {s1 s2 : VShp}
    (h1 : wfShp t s1 = true) (h2 : wfShp t s2 = true) : leShp s1 (joinShp s1 s2) = true :=
  leShp_join_side false Lin10.leB_join_left t h1 h2

theorem leShp_join_right (t : Ty pqAtomicSig) {s1 s2 : VShp}
    (h1 : wfShp t s1 = true) (h2 : wfShp t s2 = true) : leShp s2 (joinShp s1 s2) = true :=
  leShp_join_side true Lin10.leB_join_right t h1 h2

theorem vshpOK_mono {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    (t : Ty pqAtomicSig) :
    ∀ (v : t.denote) {s1 s2 : VShp},
      wfShp t s2 = true → leShp s1 s2 = true →
      VShpOK P t v s1 → VShpOK P t v s2 := by
  induction t with
  | base b =>
    intro v s1 s2 _ hle hv
    dsimp only [pqAtomicSig, _root_.ReductionDsl.atomicSig] at b v ⊢
    cases b <;> cases s1 <;> cases s2 <;> simp only [leShp, VShpOK] at hle hv ⊢
    all_goals (first
      | exact False.elim hv
      | exact Bool.noConfusion hle
      | exact hv
      | exact le_trans hv (Lin10.eval_le_of_leB hW hle))
  | unit | bool =>
    intro v s1 s2 _ hle hv
    cases s1 <;> cases s2 <;> simp [leShp, VShpOK] at hle hv ⊢
  | nat =>
    intro v s1 s2 _ hle hv
    cases s1 <;> cases s2 <;> simp only [leShp, VShpOK] at hle hv ⊢
    all_goals (first
      | exact False.elim hv
      | exact Bool.noConfusion hle
      | exact le_trans hv (Lin10.eval_le_of_leB hW hle))
  | opt t ih =>
    intro v s1 s2 hw hle hv
    cases s1 <;> cases s2 <;> simp only [wfShp, leShp, VShpOK] at hw hle hv ⊢
    all_goals (first | exact False.elim hv | exact Bool.noConfusion hle |
      (refine ⟨hw, ?_⟩; cases v with | none => trivial | some x => exact ih x hw hle hv.2))
  | prod t1 t2 ih1 ih2 =>
    intro v s1 s2 hw hle hv
    cases s1 <;> cases s2 <;>
      simp only [wfShp, leShp, VShpOK, Bool.and_eq_true] at hw hle hv ⊢
    all_goals (first | exact False.elim hv | exact Bool.noConfusion hle |
      exact ⟨ih1 v.1 hw.1 hle.1 hv.1, ih2 v.2 hw.2 hle.2 hv.2⟩)
  | sum t1 t2 ih1 ih2 =>
    intro v s1 s2 hw hle hv
    cases s1 <;> cases s2 <;>
      simp only [wfShp, leShp, VShpOK, Bool.and_eq_true] at hw hle hv ⊢
    all_goals (first | exact False.elim hv | exact Bool.noConfusion hle |
      (refine ⟨hw.1, hw.2, ?_⟩
       cases v with | inl x => exact ih1 x hw.1 hle.1 hv.2.2 | inr y => exact ih2 y hw.2 hle.2 hv.2.2))
  | list t ih =>
    intro xs s1 s2 hw hle hv
    cases s1 <;> cases s2 <;>
      simp only [wfShp, leShp, VShpOK, Bool.and_eq_true] at hw hle hv ⊢
    all_goals (first | exact False.elim hv | exact Bool.noConfusion hle |
      exact ⟨hw, le_trans hv.2.1 (Lin10.eval_le_of_leB hW hle.1),
        fun x hx => ih x hw hle.2 (hv.2.2 x hx)⟩)
  | tbl t ih =>
    intro f s1 s2 hw hle hv
    cases s1 <;> cases s2 <;> simp only [wfShp, leShp, VShpOK] at hw hle hv ⊢
    all_goals (first
      | exact False.elim hv
      | exact Bool.noConfusion hle
      | exact fun i => ih (f i) hw hle (hv i))

theorem vshpOK_mapLin_iff {f : Lin10 → Lin10} {P P' : EvalParams}
    (hf : ∀ x, (f x).eval P = x.eval P') (t : Ty pqAtomicSig) :
    ∀ (v : t.denote) (s : VShp),
      VShpOK P t v (mapLinShp f s) ↔ VShpOK P' t v s := by
  induction t with
  | base b =>
    intro v s
    dsimp only [pqAtomicSig, _root_.ReductionDsl.atomicSig] at b v ⊢
    cases b <;> cases s <;> simp [mapLinShp, VShpOK, hf]
  | unit | bool => intro v s; cases s <;> simp [mapLinShp, VShpOK]
  | nat => intro v s; cases s <;> simp [mapLinShp, VShpOK, hf]
  | opt t ih =>
    intro v s; cases s <;> simp only [mapLinShp, VShpOK, wfShp_mapLin]
    cases v with | none => exact Iff.rfl | some x => exact and_congr_right fun _ => ih x _
  | prod t1 t2 ih1 ih2 =>
    intro v s; cases s <;> simp only [mapLinShp, VShpOK]
    exact and_congr (ih1 v.1 _) (ih2 v.2 _)
  | sum t1 t2 ih1 ih2 =>
    intro v s; cases s <;> simp only [mapLinShp, VShpOK, wfShp_mapLin]
    cases v with
    | inl x => exact and_congr_right fun _ => and_congr_right fun _ => ih1 x _
    | inr y => exact and_congr_right fun _ => and_congr_right fun _ => ih2 y _
  | list t ih =>
    intro xs s; cases s <;> simp only [mapLinShp, VShpOK, wfShp_mapLin, hf]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => ih x _
  | tbl t ih =>
    intro f0 s; cases s <;> simp only [mapLinShp, VShpOK]
    exact forall_congr' fun i => ih (f0 i) _

theorem vshpOK_shiftU0_iff (P : EvalParams) (t : Ty pqAtomicSig) (v : t.denote) (s : VShp) :
    VShpOK P t v (shiftU0Shp s) ↔ VShpOK { P with u0 := P.u0 + 1 } t v s :=
  vshpOK_mapLin_iff (fun x => (Lin10.eval_shiftU0 P x).symm) t v s

theorem vshpOK_shiftU1_iff (P : EvalParams) (t : Ty pqAtomicSig) (v : t.denote) (s : VShp) :
    VShpOK P t v (shiftU1Shp s) ↔ VShpOK { P with u1 := P.u1 + 1 } t v s :=
  vshpOK_mapLin_iff (fun x => (Lin10.eval_shiftU1 P x).symm) t v s

theorem vshpOK_shiftR0_iff (P : EvalParams) (t : Ty pqAtomicSig) (v : t.denote) (s : VShp) :
    VShpOK P t v (shiftR0Shp s) ↔ VShpOK { P with r0 := P.r0 + 1 } t v s :=
  vshpOK_mapLin_iff (fun x => (Lin10.eval_shiftR0 P x).symm) t v s

theorem vshpOK_shiftR1_iff (P : EvalParams) (t : Ty pqAtomicSig) (v : t.denote) (s : VShp) :
    VShpOK P t v (shiftR1Shp s) ↔ VShpOK { P with r1 := P.r1 + 1 } t v s :=
  vshpOK_mapLin_iff (fun x => (Lin10.eval_shiftR1 P x).symm) t v s

private theorem mapLinShp_id : ∀ s : VShp, mapLinShp id s = s
  | .bytes _ | .fixed | .nat _ => rfl
  | .opt s | .tbl s => congrArg _ (mapLinShp_id s)
  | .prod a b => congrArg₂ VShp.prod (mapLinShp_id a) (mapLinShp_id b)
  | .sum a b => congrArg₂ VShp.sum (mapLinShp_id a) (mapLinShp_id b)
  | .list l s => congrArg (VShp.list l) (mapLinShp_id s)

private theorem predLinShp_true : ∀ s : VShp, predLinShp (fun _ => true) s = true
  | .bytes _ | .fixed | .nat _ => rfl
  | .opt s | .tbl s => predLinShp_true s
  | .prod a b | .sum a b => by simp [predLinShp, predLinShp_true a, predLinShp_true b]
  | .list _ s => by simp [predLinShp, predLinShp_true s]

private theorem vshpOK_transport {p : Lin10 → Bool} {f : Lin10 → Lin10} {P P' : EvalParams}
    (hf : ∀ x, p x = true → x.eval P ≤ (f x).eval P') (t : Ty pqAtomicSig) :
    ∀ (v : t.denote) {s : VShp}, predLinShp p s = true → VShpOK P t v s →
      VShpOK P' t v (mapLinShp f s) := by
  induction t with
  | base b =>
    intro v s hr hv
    dsimp only [pqAtomicSig, _root_.ReductionDsl.atomicSig] at b v ⊢
    cases b <;> cases s <;> simp only [predLinShp, mapLinShp, VShpOK] at hr hv ⊢
    all_goals first | exact False.elim hv | exact hv | exact le_trans hv (hf _ hr)
  | unit | bool => intro v s _ hv; cases s <;> exact hv
  | nat =>
    intro v s hr hv; cases s <;> simp only [predLinShp, mapLinShp, VShpOK] at hr hv ⊢
    all_goals first | exact False.elim hv | exact le_trans hv (hf _ hr)
  | opt t ih =>
    intro v s hr hv; cases s <;> simp only [predLinShp, mapLinShp, VShpOK, wfShp_mapLin] at hr hv ⊢
    all_goals first | exact False.elim hv |
      (refine ⟨hv.1, ?_⟩; cases v with | none => trivial | some x => exact ih x hr hv.2)
  | prod t1 t2 ih1 ih2 =>
    intro v s hr hv; cases s <;> simp only [predLinShp, mapLinShp, VShpOK, Bool.and_eq_true] at hr hv ⊢
    all_goals first | exact False.elim hv | exact ⟨ih1 v.1 hr.1 hv.1, ih2 v.2 hr.2 hv.2⟩
  | sum t1 t2 ih1 ih2 =>
    intro v s hr hv; cases s <;> simp only [predLinShp, mapLinShp, VShpOK, wfShp_mapLin, Bool.and_eq_true] at hr hv ⊢
    all_goals first | exact False.elim hv |
      (refine ⟨hv.1, hv.2.1, ?_⟩
       cases v with | inl x => exact ih1 x hr.1 hv.2.2 | inr y => exact ih2 y hr.2 hv.2.2)
  | list t ih =>
    intro xs s hr hv; cases s <;> simp only [predLinShp, mapLinShp, VShpOK, wfShp_mapLin, Bool.and_eq_true] at hr hv ⊢
    all_goals first | exact False.elim hv |
      exact ⟨hv.1, le_trans hv.2.1 (hf _ hr.1), fun x hx => ih x hr.2 (hv.2.2 x hx)⟩
  | tbl t ih =>
    intro g s hr hv; cases s <;> simp only [predLinShp, mapLinShp, VShpOK] at hr hv ⊢
    all_goals first | exact False.elim hv | exact fun i => ih (g i) hr (hv i)

theorem vshpOK_mono_r0 {P : EvalParams} {r0' : Nat} (hr : P.r0 ≤ r0') (t : Ty pqAtomicSig)
    (v : t.denote) (s : VShp) (hv : VShpOK P t v s) : VShpOK { P with r0 := r0' } t v s :=
  mapLinShp_id s ▸ vshpOK_transport (p := fun _ => true) (f := id)
    (fun x _ => Lin10.eval_mono_r0 hr x) t v (predLinShp_true s) hv

theorem vshpOK_mono_r1 {P : EvalParams} {r1' : Nat} (hr : P.r1 ≤ r1') (t : Ty pqAtomicSig)
    (v : t.denote) (s : VShp) (hv : VShpOK P t v s) : VShpOK { P with r1 := r1' } t v s :=
  mapLinShp_id s ▸ vshpOK_transport (p := fun _ => true) (f := id)
    (fun x _ => Lin10.eval_mono_r1 hr x) t v (predLinShp_true s) hv

theorem vshpOK_predEq {p : Lin10 → Bool} {P P' : EvalParams}
    (hp : ∀ x, p x = true → x.eval P = x.eval P') (t : Ty pqAtomicSig)
    (v : t.denote) {s : VShp} (hr : predLinShp p s = true) (hv : VShpOK P t v s) :
    VShpOK P' t v s :=
  mapLinShp_id s ▸ vshpOK_transport (p := p) (f := id) (fun x hx => le_of_eq (hp x hx)) t v hr hv

theorem vshpOK_r01Free (P : EvalParams) (r0' r1' : Nat) (t : Ty pqAtomicSig)
    (v : t.denote) {s : VShp} (hr : r01FreeB s = true) (hv : VShpOK P t v s) :
    VShpOK { P with r0 := r0', r1 := r1' } t v s :=
  vshpOK_predEq (fun x hx => by
    simp only [decide_eq_true_eq] at hx; simp [Lin10.eval, hx.1, hx.2]) t v hr hv

theorem vshpOK_r1Free (P : EvalParams) (r1' : Nat) (t : Ty pqAtomicSig)
    (v : t.denote) {s : VShp} (hr : r1FreeB s = true) (hv : VShpOK P t v s) :
    VShpOK { P with r1 := r1' } t v s :=
  vshpOK_predEq (fun x hx => by
    simp only [decide_eq_true_eq] at hx; simp [Lin10.eval, hx]) t v hr hv

theorem vshpOK_w14Free (P : EvalParams) (w1' w2' w3' w4' : Nat) (t : Ty pqAtomicSig)
    (v : t.denote) {s : VShp} (hr : w14FreeB s = true) (hv : VShpOK P t v s) :
    VShpOK { P with w1 := w1', w2 := w2', w3 := w3', w4 := w4' } t v s :=
  vshpOK_predEq (fun x hx => by
    simp only [decide_eq_true_eq] at hx
    simp [Lin10.eval, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]) t v hr hv

private theorem envShpOK_lift {P P' : EvalParams} (pred : VShp → Bool)
    (hV : ∀ t v s, pred s = true → VShpOK P t v s → VShpOK P' t v s) :
    ∀ {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {ss : List VShp},
      (ss.all pred) = true → EnvShpOK P ρ ss → EnvShpOK P' ρ ss
  | [], .nil, [], _, _ => trivial
  | t :: _, .cons v ρ, s :: ss, hr, hρ => by
      simp only [List.all_cons, Bool.and_eq_true] at hr
      exact ⟨hV t v s hr.1 hρ.1, envShpOK_lift pred hV ρ hr.2 hρ.2⟩
  | [], .nil, _ :: _, _, hρ => False.elim hρ
  | _ :: _, .cons _ _, [], _, hρ => False.elim hρ

private theorem envR01FreeB_eq_all : ∀ ss, envR01FreeB ss = ss.all r01FreeB
  | [] => rfl
  | s :: ss => by simp [envR01FreeB, envR01FreeB_eq_all ss]

private theorem envR1FreeB_eq_all : ∀ ss, envR1FreeB ss = ss.all r1FreeB
  | [] => rfl
  | s :: ss => by simp [envR1FreeB, envR1FreeB_eq_all ss]

theorem envShpOK_r01Free (P : EvalParams) (r0' r1' : Nat)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {ss : List VShp}
    (hr : envR01FreeB ss = true) (hρ : EnvShpOK P ρ ss) :
    EnvShpOK { P with r0 := r0', r1 := r1' } ρ ss :=
  envShpOK_lift r01FreeB (fun t v _ => vshpOK_r01Free P r0' r1' t v) ρ (envR01FreeB_eq_all ss ▸ hr) hρ

theorem envShpOK_r1Free (P : EvalParams) (r1' : Nat)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {ss : List VShp}
    (hr : envR1FreeB ss = true) (hρ : EnvShpOK P ρ ss) :
    EnvShpOK { P with r1 := r1' } ρ ss :=
  envShpOK_lift r1FreeB (fun t v _ => vshpOK_r1Free P r1' t v) ρ (envR1FreeB_eq_all ss ▸ hr) hρ

theorem vshpOK_substR0 {L : Lin10} (hL : L.m0 = 0 ∧ L.m1 = 0)
    (P : EvalParams) (t : Ty pqAtomicSig) (v : t.denote) {s : VShp} (hr : r1FreeB s = true)
    (hv : VShpOK { P with r0 := L.eval P, r1 := 0 } t v s) :
    VShpOK P t v (substR0Shp L s) :=
  vshpOK_transport (p := fun l => decide (l.m1 = 0)) (f := Lin10.substR0 L)
    (fun _ hx => le_of_eq (Lin10.eval_substR0 hL (decide_eq_true_eq.mp hx) P)) t v hr hv

theorem vshpOK_substR1 {L : Lin10} (hL : L.m1 = 0)
    (P : EvalParams) (t : Ty pqAtomicSig) (v : t.denote) (s : VShp) :
    VShpOK P t v (substR1Shp L s) ↔ VShpOK { P with r1 := L.eval P } t v s :=
  vshpOK_mapLin_iff (fun x => (Lin10.eval_substR1 (x := x) hL P).symm) t v s

/-! ### `ValFitsW` and `Ty.io` from `VShpOK` + `shpFitsB` -/

theorem vshpOK_valFitsW {w : Nat} {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10}
    (hB : Fits w (9 * B_byte.eval P + 1536))
    (hL : Fits w (L_list.eval P))
    (hN : Fits w (N_nat.eval P))
    (t : Ty pqAtomicSig) :
    ∀ (v : t.denote) {s : VShp},
      shpFitsB B_byte L_list N_nat s = true →
      VShpOK P t v s → ValFitsW w sEnc t v := by
  induction t with
  | base b =>
    intro v s hf hv
    have hleaf := (atomicLeafIO_empty 0).len_le b v
    cases b with
    | pbytes m =>
      rcases s with l | _ | _ | _ | _ | _ | _ | _
      · simp only [shpFitsB, VShpOK, ValFitsW] at hf hv ⊢
        have hbnd := le_trans hv (Lin10.eval_le_of_leB hW hf)
        have hlen : (sEnc (S := pqAtomicSig) (AtomicSort.pbytes m) v).length = 9 * v.length + 1 :=
          bytes_encode_length v
        exact fits_mono (by omega) hB
      all_goals simp [VShpOK, isFixedSortB] at hv
    | bytes m =>
      rcases s with l | _ | _ | _ | _ | _ | _ | _
      · simp only [shpFitsB, VShpOK, ValFitsW] at hf hv ⊢
        have hbnd := le_trans hv (Lin10.eval_le_of_leB hW hf)
        have hlen : (sEnc (S := pqAtomicSig) (AtomicSort.bytes m) v).length = v.length * 9 + 1 :=
          Computational.Proofs.WordRAM.Compile.MacroWordAtomic.bytes_len v
        exact fits_mono (by omega) hB
      all_goals simp [VShpOK, isFixedSortB] at hv
    | fin _ | pt | ghostSt | binSt =>
      cases s <;> simp [VShpOK, isFixedSortB] at hv
    | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 | pk | idKey | plain =>
      dsimp only [ValFitsW, sEnc, _root_.ReductionDsl.AtomicSort.io] at hleaf ⊢
      exact fits_mono (le_trans hleaf (by omega)) hB
  | unit | bool => intros; trivial
  | nat =>
    intro k s hf hv
    rcases s with _ | _ | l | _ | _ | _ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK, ValFitsW] at hf hv ⊢
    exact fits_mono (le_trans hv (Lin10.eval_le_of_leB hW hf)) hN
  | opt t ih =>
    intro o s hf hv
    rcases s with _ | _ | _ | s | _ | _ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK] at hf hv
    cases o with | none => trivial | some x => exact ih x hf hv.2
  | prod t1 t2 ih1 ih2 =>
    intro v s hf hv
    rcases s with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK, Bool.and_eq_true] at hf hv
    exact ⟨ih1 v.1 hf.1 hv.1, ih2 v.2 hf.2 hv.2⟩
  | sum t1 t2 ih1 ih2 =>
    intro v s hf hv
    rcases s with _ | _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK, Bool.and_eq_true] at hf hv
    cases v with | inl x => exact ih1 x hf.1 hv.2.2 | inr y => exact ih2 y hf.2 hv.2.2
  | list t ih =>
    intro xs s hf hv
    rcases s with _ | _ | _ | _ | _ | _ | ⟨l, s⟩ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK, Bool.and_eq_true] at hf hv
    exact ⟨fits_mono (le_trans hv.2.1 (Lin10.eval_le_of_leB hW hf.1)) hL,
      fun x hx => ih x hf.2 (hv.2.2 x hx)⟩
  | tbl t ih =>
    intro f s hf hv
    rcases s with _ | _ | _ | _ | _ | _ | _ | s <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK] at hf hv
    exact fun i _ => ih (f i) hf (hv i)

@[expose] def NoListTblB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => NoListTblB t
  | .prod t1 t2 | .sum t1 t2 => NoListTblB t1 && NoListTblB t2
  | .list _ | .tbl _ => false

private theorem vshpOK_io_bound {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10} (hN192 : N_nat.eval P < 2 ^ 192)
    (f : Ty pqAtomicSig → Nat)
    (hBytes : ∀ m : ℕ+, B_byte.eval P / 32 + 2 ≤ f (.base (AtomicSort.pbytes m)) ∧
      B_byte.eval P / 32 + 2 ≤ f (.base (AtomicSort.bytes m)))
    (hFix : ∀ (s : AtomicSort), isFixedSortB s = true →
      ∀ v : (Ty.base (S := pqAtomicSig) s).denote, (Ty.base (S := pqAtomicSig) s).io v ≤ f (.base s))
    (hUB : 1 ≤ f .unit ∧ 1 ≤ f .bool)
    (hNat : ∀ k : ℕ, bits k ≤ 192 → (Ty.nat : Ty pqAtomicSig).io k ≤ f .nat)
    (hOpt : ∀ t, f t + 1 ≤ f (.opt t))
    (hProd : ∀ t1 t2, f t1 + f t2 + 1 ≤ f (.prod t1 t2))
    (hSum : ∀ t1 t2, f t1 + f t2 + 1 ≤ f (.sum t1 t2))
    (t : Ty pqAtomicSig) (hno : NoListTblB t = true) :
    ∀ (v : t.denote) {s : VShp}, shpFitsB B_byte L_list N_nat s = true → VShpOK P t v s →
      t.io v ≤ f t := by
  induction t with
  | base b =>
    intro v s hf hv
    cases b with
    | pbytes m =>
      rcases s with l | _ | _ | _ | _ | _ | _ | _
      · simp only [shpFitsB, VShpOK] at hf hv
        have hbnd := le_trans hv (Lin10.eval_le_of_leB hW hf)
        have hbf := (hBytes m).1
        dsimp [Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, _root_.ReductionDsl.AtomicSort.io]; omega
      all_goals simp [VShpOK, isFixedSortB] at hv
    | bytes m =>
      rcases s with l | _ | _ | _ | _ | _ | _ | _
      · simp only [shpFitsB, VShpOK] at hf hv
        have hbnd := le_trans hv (Lin10.eval_le_of_leB hW hf)
        have hbf := (hBytes m).2
        dsimp [Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, _root_.ReductionDsl.AtomicSort.io]; omega
      all_goals simp [VShpOK, isFixedSortB] at hv
    | fin _ | pt | ghostSt | binSt => cases s <;> simp [VShpOK, isFixedSortB] at hv
    | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 | pk | idKey | plain =>
      exact hFix _ rfl v
  | unit => intro _ _ _ _; exact hUB.1
  | bool => intro _ _ _ _; exact hUB.2
  | nat =>
    intro k s hf hv
    rcases s with _ | _ | l | _ | _ | _ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK] at hf hv
    exact hNat k (bits_le_of_lt_two_pow (by decide) (lt_of_le_of_lt (le_trans hv (Lin10.eval_le_of_leB hW hf)) hN192))
  | opt t ih =>
    intro o s hf hv
    rcases s with _ | _ | _ | s | _ | _ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, VShpOK] at hf hv
    have := hOpt t
    cases o with
    | none => dsimp [Ty.io]; omega
    | some x => have := ih hno x hf hv.2; dsimp [Ty.io]; omega
  | prod t1 t2 ih1 ih2 =>
    intro v s hf hv
    simp only [NoListTblB, Bool.and_eq_true] at hno
    rcases s with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, Bool.and_eq_true] at hf
    have := hProd t1 t2; have := ih1 hno.1 v.1 hf.1 hv.1; have := ih2 hno.2 v.2 hf.2 hv.2
    dsimp [Ty.io]; omega
  | sum t1 t2 ih1 ih2 =>
    intro v s hf hv
    simp only [NoListTblB, Bool.and_eq_true] at hno
    rcases s with _ | _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ <;> try exact False.elim hv
    simp only [shpFitsB, Bool.and_eq_true] at hf
    have := hSum t1 t2
    cases v with
    | inl x => have := ih1 hno.1 x hf.1 hv.2.2; dsimp [Ty.io]; omega
    | inr y => have := ih2 hno.2 y hf.2 hv.2.2; dsimp [Ty.io]; omega
  | list _ _ | tbl _ _ => simp [NoListTblB] at hno

theorem vshpOK_io_le {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10} (hN192 : N_nat.eval P < 2 ^ 192)
    (t : Ty pqAtomicSig) (hno : NoListTblB t = true)
    (v : t.denote) {s : VShp} (hf : shpFitsB B_byte L_list N_nat s = true) (hv : VShpOK P t v s) :
    t.io v ≤ tyNodes t * (B_byte.eval P / 32 + 2) :=
  vshpOK_io_bound hW hN192 (fun u => tyNodes u * (B_byte.eval P / 32 + 2))
    (fun _ => ⟨by dsimp [tyNodes]; omega, by dsimp [tyNodes]; omega⟩)
    (fun s hs v => by cases s <;> first | exact Bool.noConfusion hs | (dsimp [Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, _root_.ReductionDsl.AtomicSort.io, tyNodes]; omega))
    ⟨by dsimp [tyNodes]; omega, by dsimp [tyNodes]; omega⟩
    (fun _ hbits => by dsimp [Ty.io, tyNodes]; omega)
    (fun u => by dsimp [tyNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega)
    (fun u1 u2 => by dsimp [tyNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega)
    (fun u1 u2 => by dsimp [tyNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega)
    t hno v hf hv

@[expose] def tyMaxWords (B : Nat) : Ty pqAtomicSig → Nat
  | .base (.pbytes _) | .base (.bytes _) => B / 32 + 2
  | .base _ => 20
  | .unit | .bool => 1
  | .nat => 8
  | .opt t => tyMaxWords B t + 1
  | .prod t1 t2 | .sum t1 t2 => tyMaxWords B t1 + tyMaxWords B t2 + 1
  | .list _ | .tbl _ => 1

theorem vshpOK_io_le_maxWords {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10} (hN192 : N_nat.eval P < 2 ^ 192)
    (t : Ty pqAtomicSig) (hno : NoListTblB t = true)
    (v : t.denote) {s : VShp} (hf : shpFitsB B_byte L_list N_nat s = true) (hv : VShpOK P t v s) :
    t.io v ≤ tyMaxWords (B_byte.eval P) t :=
  vshpOK_io_bound hW hN192 (tyMaxWords (B_byte.eval P))
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun s hs v => by cases s <;> first | exact Bool.noConfusion hs | (dsimp [Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, _root_.ReductionDsl.AtomicSort.io, tyMaxWords]; omega))
    ⟨le_rfl, le_rfl⟩ (fun _ hbits => by dsimp [Ty.io, tyMaxWords]; omega)
    (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    t hno v hf hv

/-! ## §2. Abstract Shape Evaluator `evalOpShp`, `evalExprShp`, `evalCompShp` & Soundness -/

@[expose] def B_byte0 : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1950000⟩
@[expose] def B_ro32 : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 15000⟩
@[expose] def B_ro192 : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 100000⟩
@[expose] def B_ad_worst : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 965000⟩
@[expose] def B_cat_med : Lin10 := ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 965000⟩
@[expose] def isTightByteCap (B_byte : Lin10) : Bool := Lin10.leB B_byte B_byte0

/-- Tight per-operator `opCharge` ceiling at wire byte cap `W0` and byte cap `B` (`pqAuthEMF w`, `64 ≤ w`). -/
@[expose] def cwTightB (tight : Bool) (W0 B : Nat) (o : AtomicPureOp) : Nat :=
  match o with
  | .bytesLtOp m n =>
      if m.val == 32 && n.val == 32 then 63 * (W0 + 15000) + 86
      else if m.val == 192 && n.val == 192 then 63 * (W0 + 100000) + 86
      else 63 * B + 86
  | .bytesEq m n =>
      if m.val == 32 && n.val == 32 then 139 * ((W0 + 15000) / 64 + 1)
      else if m.val == 192 && n.val == 192 then 139 * ((W0 + 100000) / 64 + 1)
      else 139 * (B / 64 + 1)
  | .pbytesEq m n =>
      if m.val == 32 && n.val == 32 then
        if tight then 139 * ((W0 + 15000) / 64 + 1) else 139 * (B / 64 + 1)
      else if m.val == 192 && n.val == 192 then 139 * ((W0 + 100000) / 64 + 1)
      else 139 * (B / 64 + 1)
  | .pbytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _ => 6
  | .pbytesLen _ => 13
  | .bv256ToPbytes32 => 1436
  | .pbytesLit m v | .bytesLit m v =>
      1377 * (m.val + v.length) + 1377 * ((v.length + 31) / 32 + 4)
  | .pbytesCat m n =>
      if tight && decide (m.val + n.val ≤ 17000) then 38 * (2 * W0 + 965000) + 66
      else 38 * B + 66
  | .pbytesTake m | .pbytesTakeK m _ | .pbytesDrop m | .pbytesCons _ m =>
      if tight && decide (m.val ≤ 70000) then 38 * (2 * W0 + 965000) + 66 else 38 * B + 66
  | .splitWhisperWire => 38 * B + 66
  | .spqrParsePreamble => 38 * B + 1350
  | .wireInnerBytes => 40 * B + 3500
  | .parsePreKeyWire => 40 * B + 66000
  | .bytesToBv128 | .bytesToBv256 | .pbytesToBv256 | .idKeyOfPbytes | .pkOfPbytes
  | .pkDeserialize | .bytesToU64Le | .checkShortCiphertext | .isValidSignalWire
  | .plainToBytes | .bytesToPlain | .spqrAssembleMsg | .u64LeBytes | .bv128ToBytes16
  | .bv256ToBytes32 | .idKeySerialize | .pkSerialize | .bv512ToBytes64
  | .bv512ToPbytes64 => 10000
  | .pu32Eq | .u8Eq | .u8Lt | .u32Eq | .u32Lt | .u32Add | .u32Sub
  | .pu32OfNat | .u32OfNat | .u8OfNat | .pu32ToU32 | .u32ToPu32
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ => 10000
  | .u32BeBytes => 15000
  | .pbVarint => 35000
  | _ =>
      1377 * pqAtomicOps.cost o +
        1377 * (tyMaxWords B (pqAtomicOps.dom o) + tyMaxWords B (pqAtomicOps.cod o) + 2)

@[expose] def hdrShp : VShp :=
  .prod (.bytes (Lin10.const 32))
    (.prod (.bytes (Lin10.const 32))
      (.prod .fixed (.prod (.opt .fixed) (.prod .fixed (.bytes (Lin10.const 1568))))))

@[expose] def evalOpShpRaw (B_byte N_nat : Lin10) (o : AtomicPureOp) (sa : VShp) : Bool × VShp :=
  let fail := (false, botShp (pqAtomicOps.cod o))
  match o with
  | .pbytesLit _ v | .bytesLit _ v =>
      let l := Lin10.const v.length
      (Lin10.leB l B_byte, .bytes l)
  | .pbytesCat m n =>
      match sa with
      | .prod (.bytes l1) (.bytes l2) =>
          let l := Lin10.add l1 l2
          let cap :=
            if isTightByteCap B_byte && decide (m.val + n.val ≤ 17000) then B_cat_med
            else B_byte
          (Lin10.leB l cap && Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .bytesCat _ _ =>
      match sa with
      | .prod (.bytes l1) (.bytes l2) =>
          let l := Lin10.add l1 l2
          (Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .bytesAppend8 =>
      match sa with
      | .prod (.bytes l1) _ =>
          let l := Lin10.add l1 (Lin10.const 8)
          (Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .bytesAppend16 =>
      match sa with
      | .prod (.bytes l1) _ =>
          let l := Lin10.add l1 (Lin10.const 16)
          (Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .pbytesCons _ m =>
      match sa with
      | .bytes l1 =>
          let cap := if isTightByteCap B_byte && decide (m.val ≤ 70000) then B_cat_med else B_byte
          let l := Lin10.add l1 (Lin10.const 1)
          (Lin10.leB l1 cap && Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .bytesCons _ _ =>
      match sa with
      | .bytes l1 =>
          let l := Lin10.add l1 (Lin10.const 1)
          (Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _ =>
      match sa with
      | .bytes l1 => (Lin10.leB l1 B_byte, .bytes l1)
      | _ => fail
  | .pbytesTakeK m k =>
      match sa with
      | .bytes l1 =>
          let cap := if isTightByteCap B_byte && decide (m.val ≤ 70000) then B_cat_med else B_byte
          let l := Lin10.const k
          (Lin10.leB l1 cap && Lin10.leB l B_byte, .bytes l)
      | _ => fail
  | .bytesTakeK _ k =>
      let l := Lin10.const k
      (Lin10.leB l B_byte, .bytes l)
  | .pbytesTake m =>
      match sa with
      | .prod (.nat l1) (.bytes l2) =>
          let cap := if isTightByteCap B_byte && decide (m.val ≤ 70000) then B_cat_med else B_byte
          let out := if Lin10.leB l1 B_byte then l1 else l2
          (Lin10.leB l2 cap && Lin10.leB out B_byte, .bytes out)
      | .prod _ (.bytes l2) =>
          let cap := if isTightByteCap B_byte && decide (m.val ≤ 70000) then B_cat_med else B_byte
          (Lin10.leB l2 cap && Lin10.leB l2 B_byte, .bytes l2)
      | _ => fail
  | .bytesTake _ =>
      match sa with
      | .prod (.nat l1) (.bytes l2) =>
          if Lin10.leB l1 B_byte then (true, .bytes l1) else (Lin10.leB l2 B_byte, .bytes l2)
      | .prod _ (.bytes l2) => (Lin10.leB l2 B_byte, .bytes l2)
      | _ => fail
  | .pbytesDrop m =>
      match sa with
      | .prod _ (.bytes l2) =>
          let cap := if isTightByteCap B_byte && decide (m.val ≤ 70000) then B_cat_med else B_byte
          (Lin10.leB l2 cap && Lin10.leB l2 B_byte, .bytes l2)
      | _ => fail
  | .bytesDrop _ =>
      match sa with
      | .prod _ (.bytes l2) => (Lin10.leB l2 B_byte, .bytes l2)
      | _ => fail
  | .pbVarint =>
      let l := Lin10.const 256
      (Lin10.leB l B_byte, .bytes l)
  | .pbytesLen _ | .bytesLen _ =>
      match sa with
      | .bytes l1 => (Lin10.leB l1 N_nat, .nat l1)
      | _ => fail
  | .pu32ToNat | .u8ToNat | .u32ToNat | .finVal _ =>
      let l := Lin10.const (2 ^ 32)
      (Lin10.leB l N_nat, .nat l)
  | .u64ToNat =>
      let l := Lin10.const (2 ^ 64 - 1)
      (Lin10.leB l N_nat, .nat l)
  | .u32BeBytes => (Lin10.leB (Lin10.const 4) B_byte, .bytes (Lin10.const 4))
  | .u64LeBytes => (Lin10.leB (Lin10.const 8) B_byte, .bytes (Lin10.const 8))
  | .bv128ToBytes16 => (Lin10.leB (Lin10.const 16) B_byte, .bytes (Lin10.const 16))
  | .bv256ToPbytes32 | .bv256ToBytes32 =>
      (Lin10.leB (Lin10.const 32) B_byte, .bytes (Lin10.const 32))
  | .idKeySerialize | .pkSerialize =>
      (Lin10.leB (Lin10.const 33) B_byte, .bytes (Lin10.const 33))
  | .bv512ToBytes64 | .bv512ToPbytes64 =>
      (Lin10.leB (Lin10.const 64) B_byte, .bytes (Lin10.const 64))
  | .plainToBytes => (true, .bytes Lin10.zero)
  | .pkDeserialize | .bytesToPlain => (true, .opt .fixed)
  | .parsePreKeyWire =>
      match sa with
      | .bytes l => (Lin10.leB (Lin10.const 1568) B_byte && Lin10.leB l B_byte,
          .opt (.prod .fixed (.prod hdrShp (.bytes l))))
      | _ => fail
  | .partneredInnerBytes =>
      match sa with
      | .prod _ (.prod _ (.prod _ (.bytes l))) => (Lin10.leB l B_byte, .opt (.bytes l))
      | _ => fail
  | .wireInnerBytes | .splitWhisperWire =>
      match sa with
      | .bytes l => (Lin10.leB l B_byte, .opt (.bytes l))
      | _ => fail
  | .wrapWhisperWire => (Lin10.leB (Lin10.const 832) B_byte, .bytes (Lin10.const 832))
  | .wrapPreKeyWire => (Lin10.leB (Lin10.const 2688) B_byte, .bytes (Lin10.const 2688))
  | .spqrParsePreamble =>
      match sa with
      | .bytes l =>
          (Lin10.leB l B_byte, .opt (.prod .fixed (.prod .fixed (.prod .fixed (.bytes l)))))
      | _ => fail
  | .spqrAssembleMsg => (Lin10.leB (Lin10.const 96) B_byte, .bytes (Lin10.const 96))
  | .bytesLtOp m n | .bytesEq m n =>
      if m.val == 32 && n.val == 32 then
        match sa with
        | .prod (.bytes l1) (.bytes l2) => (Lin10.leB l1 B_ro32 && Lin10.leB l2 B_ro32, .fixed)
        | _ => fail
      else if m.val == 192 && n.val == 192 then
        match sa with
        | .prod (.bytes l1) (.bytes l2) => (Lin10.leB l1 B_ro192 && Lin10.leB l2 B_ro192, .fixed)
        | _ => fail
      else (true, .fixed)
  | .pbytesEq m n =>
      if m.val == 32 && n.val == 32 then
        match sa with
        | .prod (.bytes l1) (.bytes l2) =>
            (if isTightByteCap B_byte then Lin10.leB l1 B_ro32 || Lin10.leB l2 B_ro32
             else true, .fixed)
        | _ => fail
      else if m.val == 192 && n.val == 192 then
        match sa with
        | .prod (.bytes l1) (.bytes l2) => (Lin10.leB l1 B_ro192 && Lin10.leB l2 B_ro192, .fixed)
        | _ => fail
      else (true, .fixed)
  | .pu32Lit _ | .pu32OfNat | .pu32ToU32 | .u32ToPu32 | .u8Lit _ | .u8OfNat | .u64Trunc8
  | .u32Lit _ | .u32OfNat | .u32Add | .u32Sub | .u64Lit _ | .u64OfNat | .u64Add | .u64Sub
  | .bytesToU64Le | .bv128Lit _ | .bv128Xor | .bytesToBv128 | .bv256Lit _ | .pbytesToBv256
  | .bytesToBv256 | .bv512Lit _ | .idKeyOfPbytes | .pkOfPbytes | .plainDefault | .fitPlain
  | .pu32Eq | .u8Eq | .u8Lt | .u32Eq | .u32Lt
  | .u64Eq | .u64Lt | .finEq _ | .bv128Eq | .bv256Eq | .idKeyEq | .pkEq | .plainEq
  | .checkShortCiphertext | .isValidSignalWire => (true, .fixed)
  | _ => fail

@[expose] def evalOpShp (B_byte L_list N_nat : Lin10) (o : AtomicPureOp) (sa : VShp) :
    Bool × VShp :=
  if !(pqAuthMFOpB o && shpFitsB B_byte L_list N_nat sa) then (false, botShp (pqAtomicOps.cod o))
  else
    let raw := evalOpShpRaw B_byte N_nat o sa
    (raw.1 && wfShp (pqAtomicOps.cod o) raw.2 && shpFitsB B_byte L_list N_nat raw.2, raw.2)

private def opNoListTblNodes32B (o : AtomicPureOp) : Bool :=
  (NoListTblB (pqAtomicOps.dom o) && NoListTblB (pqAtomicOps.cod o) &&
    Nat.ble (tyNodes (pqAtomicOps.dom o) + tyNodes (pqAtomicOps.cod o)) 32) ||
  !pqAuthMFOpB o

private theorem opNoListTblNodes32B_true (o : AtomicPureOp) : opNoListTblNodes32B o = true := by
  cases o <;> rfl

private theorem pqAuthMFOpB_noListTbl (o : AtomicPureOp) (ho : pqAuthMFOpB o = true) :
    NoListTblB (pqAtomicOps.dom o) = true ∧ NoListTblB (pqAtomicOps.cod o) = true ∧
      tyNodes (pqAtomicOps.dom o) + tyNodes (pqAtomicOps.cod o) ≤ 32 := by
  have h := opNoListTblNodes32B_true o
  simp only [opNoListTblNodes32B, ho, Bool.not_true, Bool.or_false, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, Nat.le_of_ble_eq_true h.2⟩

private theorem e2eWireInnerBytes_len_le (c y : List (BitVec 8))
    (hy : _root_.ReductionDsl.e2eWireInnerBytes c = some y) : y.length ≤ c.length := by
  unfold _root_.ReductionDsl.e2eWireInnerBytes at hy
  rcases hm : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m
  · rw [hm] at hy
    rcases c with _ | ⟨t, body⟩
    · simp at hy
    · dsimp only at hy
      split at hy
      · injection hy with hy'; subst hy'; simp
      · simp at hy
  · rw [hm] at hy
    injection hy with hy'; subst hy'
    exact List.length_take_le c.length m.inner

private theorem e2ePartneredInnerBytes_len_le (b : Bool) (r : BitVec 32)
    (h : SignalPqxdh.HandshakeHdr) (c y : List (BitVec 8))
    (hy : _root_.ReductionDsl.e2ePartneredInnerBytes b r h c = some y) : y.length ≤ c.length := by
  unfold _root_.ReductionDsl.e2ePartneredInnerBytes at hy
  split at hy
  · rcases hm : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m
    · rw [hm] at hy; simp at hy
    · rw [hm] at hy; dsimp only at hy
      split at hy
      · injection hy with hy'; subst hy'; exact List.length_take_le c.length m.inner
      · simp at hy
  · rcases hm : _root_.ReductionDsl.e2eDecodePreKeyMsg c with _ | m
    · rw [hm] at hy
      rcases c with _ | ⟨t, body⟩
      · simp at hy
      · dsimp only at hy
        split at hy
        · injection hy with hy'; subst hy'; simp
        · simp at hy
    · rw [hm] at hy; dsimp only at hy
      split at hy
      · injection hy with hy'; subst hy'; exact List.length_take_le c.length m.inner
      · simp at hy

theorem evalOpShp_props {B_byte L_list N_nat : Lin10} {o : AtomicPureOp} {sa : VShp}
    (h : (evalOpShp B_byte L_list N_nat o sa).1 = true) :
    pqAuthMFOpB o = true ∧ shpFitsB B_byte L_list N_nat sa = true ∧
      (evalOpShpRaw B_byte N_nat o sa).1 = true ∧
      (evalOpShp B_byte L_list N_nat o sa).2 = (evalOpShpRaw B_byte N_nat o sa).2 ∧
      wfShp (pqAtomicOps.cod o) (evalOpShp B_byte L_list N_nat o sa).2 = true ∧
      shpFitsB B_byte L_list N_nat (evalOpShp B_byte L_list N_nat o sa).2 = true := by
  unfold evalOpShp at h ⊢
  cases h1 : pqAuthMFOpB o
  · simp [h1] at h
  · cases h2 : shpFitsB B_byte L_list N_nat sa
    · simp [h1, h2] at h
    · simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at h ⊢
      exact ⟨trivial, trivial, h.1.1, trivial, h.1.2, h.2⟩

private theorem evalOpShp_vshpOK {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10} (hN192 : N_nat.eval P < 2 ^ 192)
    (o : AtomicPureOp) (sa : VShp) (x : (pqAtomicOps.dom o).denote)
    (hsaFit : shpFitsB B_byte L_list N_nat sa = true)
    (hraw : (evalOpShpRaw B_byte N_nat o sa).1 = true)
    (hwOut : wfShp (pqAtomicOps.cod o) (evalOpShpRaw B_byte N_nat o sa).2 = true)
    (hx : VShpOK P (pqAtomicOps.dom o) x sa) :
    VShpOK P (pqAtomicOps.cod o) (pqAtomicOps.eval o x) (evalOpShpRaw B_byte N_nat o sa).2 := by
  cases o
  case pbytesLit v | bytesLit v =>
    simp [evalOpShpRaw, VShpOK, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.eval, Lin10.eval_const]
  case pbytesCat | bytesCat =>
    rcases sa with _ | _ | _ | _ | ⟨l1 | _, l2 | _⟩ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [evalOpShpRaw, VShpOK] at hx ⊢
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    rw [List.length_append, Lin10.eval_add]; exact Nat.add_le_add hx.1 hx.2
  case bytesAppend8 | bytesAppend16 =>
    rcases sa with _ | _ | _ | _ | ⟨l1 | _, _⟩ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [evalOpShpRaw, VShpOK] at hx ⊢
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    rw [List.length_append, Lin10.eval_add, Lin10.eval_const]
    exact Nat.add_le_add hx.1 (List.length_take_le _ x.2)
  case pbytesCons | bytesCons =>
    rcases sa with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [evalOpShpRaw, VShpOK] at hx ⊢
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    rw [Lin10.eval_add, Lin10.eval_const]; omega
  case pbytesWiden | bytesWiden | pbytesLen | bytesLen =>
    rcases sa with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    exact hx
  case pbytesToBytes | bytesToPbytes =>
    rcases sa with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [evalOpShpRaw, VShpOK] at hx ⊢
    simpa [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval,
      CryptoVerification.E2E.ofU8, CryptoVerification.E2E.toU8] using hx
  case pbytesTakeK k =>
    rcases sa with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]; exact List.length_take_le k x
  case bytesTakeK k =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]; exact List.length_take_le k x
  case pbytesTake | bytesTake =>
    dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.B, _root_.ReductionDsl.PB] at hx
    rcases sa with _ | _ | _ | _ | ⟨_ | _ | l1 | _ | _ | _ | _ | _, l2 | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ <;>
      (try exact Bool.noConfusion hraw) <;>
      (simp only [evalOpShpRaw, VShpOK] at hx ⊢; try exact hx.1.elim)
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    split_ifs
    · exact le_trans (List.length_take_le _ _) hx.1
    · exact le_trans (List.length_take_le' _ _) hx.2
  case pbytesDrop | bytesDrop =>
    dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.B, _root_.ReductionDsl.PB] at hx
    rcases sa with _ | _ | _ | _ | ⟨_, l2 | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ <;>
      try exact Bool.noConfusion hraw
    simp only [evalOpShpRaw, VShpOK] at hx ⊢
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    exact le_trans (by simp : (x.2.drop x.1).length ≤ x.2.length) hx.2
  case pbVarint =>
    rcases sa with _ | _ | l1 | _ | _ | _ | _ | _ <;> simp only [VShpOK] at hx
    simp only [shpFitsB] at hsaFit
    have hb192 : bits x ≤ 192 :=
      bits_le_of_lt_two_pow (by decide) (lt_of_le_of_lt (le_trans hx (Lin10.eval_le_of_leB hW hsaFit)) hN192)
    have hv := pbVarint_length_le_bits x
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]; omega
  case pu32ToNat =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    exact le_of_lt x.toNat_lt
  case u8ToNat =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    exact le_trans (le_of_lt x.isLt) (by decide)
  case u32ToNat =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    exact le_of_lt x.isLt
  case finVal n => cases sa <;> simp [VShpOK, isFixedSortB] at hx
  case u64ToNat =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    exact Nat.le_sub_one_of_lt x.isLt
  case u32BeBytes | u64LeBytes | bv128ToBytes16 | bv256ToPbytes32 | bv256ToBytes32
    | idKeySerialize | pkSerialize | bv512ToBytes64 | bv512ToPbytes64 | plainToBytes =>
    simp [evalOpShpRaw, VShpOK, Lin10.eval_const, Lin10.eval_zero, pqAtomicOps,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval,
      CryptoGames.HMAC.toBEBytes, _root_.ReductionDsl.toLEBytes, SignalPqxdh.word256ToBytes,
      CryptoGames.HMAC.keyToBytes32, CryptoGames.LibsignalSession.IdentityKey.serialize,
      CryptoGames.LibsignalSession.PublicKey.serialize, CryptoVerification.E2E.toU8,
      CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case pkDeserialize =>
    refine ⟨rfl, ?_⟩; dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    cases (CryptoGames.LibsignalSession.PublicKey.deserialize x).toOption <;> trivial
  case bytesToPlain =>
    refine ⟨rfl, ?_⟩; dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    split_ifs <;> trivial
  case parsePreKeyWire =>
    rcases sa with l | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [VShpOK] at hx; refine ⟨rfl, ?_⟩
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    cases _root_.ReductionDsl.e2eDecodePreKeyMsg x with
    | none => trivial
    | some m =>
      dsimp [hdrShp, VShpOK, _root_.ReductionDsl.hdrV, _root_.ReductionDsl.e2eHdrOfPreKeyMsg, Lin10.eval_const]
      refine ⟨rfl, ⟨?_, ?_, rfl, ⟨rfl, by cases m.opkId <;> trivial⟩, rfl, ?_⟩,
        le_trans (List.length_take_le _ _) hx⟩ <;>
        simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, Lin10.eval_const]
  case partneredInnerBytes =>
    rcases sa with _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | ⟨_, _ | _ | _ | _ | ⟨_, l | _⟩ | _ | _ | _⟩ | _ | _ | _⟩ | _ | _ | _ <;>
      try exact Bool.noConfusion hraw
    simp only [VShpOK] at hx; refine ⟨rfl, ?_⟩
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    rcases heq : _root_.ReductionDsl.e2ePartneredInnerBytes x.1 x.2.1
        (_root_.ReductionDsl.hdrOfV x.2.2.1) x.2.2.2 with _ | y
    · trivial
    · exact le_trans (e2ePartneredInnerBytes_len_le _ _ _ _ _ heq) hx.2.2.2
  case wireInnerBytes =>
    rcases sa with l | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [VShpOK] at hx; refine ⟨rfl, ?_⟩
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    rcases heq : _root_.ReductionDsl.e2eWireInnerBytes x with _ | y
    · trivial
    · exact le_trans (e2eWireInnerBytes_len_le _ _ heq) hx
  case splitWhisperWire =>
    rcases sa with l | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [VShpOK] at hx; refine ⟨rfl, ?_⟩
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    cases x with
    | nil => trivial
    | cons _ _ => dsimp; split_ifs <;> [exact le_trans (Nat.le_succ _) (by simpa [List.length_cons] using hx); trivial]
  case wrapWhisperWire | wrapPreKeyWire =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    split_ifs <;> [simp; (simp only [List.length_cons]; exact Nat.succ_le_succ (List.length_take_le _ _))]
  case spqrParsePreamble =>
    rcases sa with l | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hraw
    simp only [VShpOK] at hx; refine ⟨rfl, ?_⟩
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    cases CryptoVerification.LibsignalSpqrV1.msgPreamble x with
    | error _ => trivial
    | ok _ => exact ⟨rfl, rfl, rfl, le_trans (List.length_take_le _ _) hx⟩
  case spqrAssembleMsg =>
    simp only [evalOpShpRaw, VShpOK, Lin10.eval_const]
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval]
    exact List.length_take_le 96 _
  case bytesLtOp | pbytesEq | bytesEq =>
    cases h2 : (evalOpShpRaw B_byte N_nat _ sa).2 <;> simp [h2, wfShp, VShpOK] at hwOut ⊢
  case pu32Lit | pu32OfNat | pu32ToU32 | u32ToPu32 | u8Lit | u8OfNat | u64Trunc8
    | u32Lit | u32OfNat | u32Add | u32Sub | u64Lit | u64OfNat | u64Add | u64Sub
    | bytesToU64Le | bv128Lit | bv128Xor | bytesToBv128 | bv256Lit | pbytesToBv256
    | bytesToBv256 | bv512Lit | idKeyOfPbytes | pkOfPbytes | plainDefault | fitPlain
    | pu32Eq | u8Eq | u8Lt | u32Eq | u32Lt | u64Eq | u64Lt | finEq | bv128Eq | bv256Eq
    | idKeyEq | pkEq | plainEq | checkShortCiphertext | isValidSignalWire => trivial
  all_goals exact False.elim (Bool.noConfusion hraw)

private theorem evalOpShp_opX_gen {w0 : Nat} {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10} (hw64 : 64 ≤ w0) (hN192 : N_nat.eval P < 2 ^ 192)
    (o : AtomicPureOp) (sa : VShp) (x : (pqAtomicOps.dom o).denote)
    (hoB : pqAuthMFOpB o = true)
    (hsaFit : shpFitsB B_byte L_list N_nat sa = true)
    (hfOut : shpFitsB B_byte L_list N_nat (evalOpShp B_byte L_list N_nat o sa).2 = true)
    (hx : VShpOK P (pqAtomicOps.dom o) x sa)
    (hvOut : VShpOK P (pqAtomicOps.cod o) (pqAtomicOps.eval o x)
      (evalOpShp B_byte L_list N_nat o sa).2) :
    (pqAuthEMF w0).opX o x ≤
      1377 * pqAtomicOps.cost o +
        1377 * (tyMaxWords (B_byte.eval P) (pqAtomicOps.dom o) +
          tyMaxWords (B_byte.eval P) (pqAtomicOps.cod o) + 2) := by
  obtain ⟨hnoD, hnoC, _⟩ := pqAuthMFOpB_noListTbl o hoB
  have hmwD := vshpOK_io_le_maxWords hW hN192 (pqAtomicOps.dom o) hnoD x hsaFit hx
  have hmwC := vshpOK_io_le_maxWords hW hN192 (pqAtomicOps.cod o) hnoC (pqAtomicOps.eval o x)
    hfOut hvOut
  have hioMW : pqAtomicOps.ioW o x ≤
      tyMaxWords (B_byte.eval P) (pqAtomicOps.dom o) +
        tyMaxWords (B_byte.eval P) (pqAtomicOps.cod o) := by
    unfold Ops.ioW; exact Nat.add_le_add hmwD hmwC
  have hsz := Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthEMF_opTableOKSize w0 hw64
    o (pqAuthMFOpB_covers w0 hw64 o hoB) x
  refine le_trans hsz ?_
  have hpqSz : pqSz w0 o x ≤ pqAtomicOps.ioW o x + 2 := by
    cases o <;> simp only [pqSz]
    case bytesEq =>
      dsimp [Ops.ioW, Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig,
        _root_.ReductionDsl.AtomicSort.io]
      have : min x.1.length x.2.length / w0 ≤ x.1.length / 64 :=
        le_trans (Nat.div_le_div_left hw64 (by omega)) (Nat.div_le_div_right (Nat.min_le_left _ _))
      omega
    case pbytesEq =>
      dsimp [Ops.ioW, Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig,
        _root_.ReductionDsl.AtomicSort.io]
      have : min x.1.length x.2.length / w0 ≤ x.1.length / 64 :=
        le_trans (Nat.div_le_div_left hw64 (by omega)) (Nat.div_le_div_right (Nat.min_le_left _ _))
      omega
    all_goals omega
  omega

private theorem eq139_of_min_le {w0 n1 n2 K : Nat} (hw64 : 64 ≤ w0) (h : min n1 n2 ≤ K) :
    139 * (min n1 n2 / w0 + 1) ≤ 139 * (K / 64 + 1) :=
  Nat.mul_le_mul_left 139 (Nat.add_le_add_right
    (le_trans (Nat.div_le_div_left hw64 (by omega)) (Nat.div_le_div_right h)) 1)

private theorem pbytes38_cap_le {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte l : Lin10} {len : Nat} {cnd : Bool}
    (hlen : len ≤ l.eval P) (hfit : Lin10.leB l B_byte = true)
    (hmed : cnd = true → Lin10.leB l B_cat_med = true) :
    38 * len + 66 ≤ if cnd then 38 * (2 * P.W0 + 965000) + 66 else 38 * B_byte.eval P + 66 := by
  cases cnd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := Nat.mul_le_mul_left 38 (le_trans hlen (Lin10.eval_le_of_leB hW hfit)); omega
  · simp only [↓reduceIte]
    have h1 : len ≤ 2 * P.W0 + 965000 := by
      simpa [B_cat_med, Lin10.eval] using le_trans hlen (Lin10.eval_le_of_leB hW (hmed rfl))
    have := Nat.mul_le_mul_left 38 h1; omega

private theorem vshpOK_bytes_inv {P b} {x : (Ty.base b).denote} {sa : VShp}
    (hb : isFixedSortB b = false) (hx : VShpOK P (.base b) x sa) :
    ∃ l, sa = .bytes l := by
  cases b <;> (try exact Bool.noConfusion hb) <;> cases sa <;>
    first | exact ⟨_, rfl⟩ | exact hx.elim | (simp only [VShpOK, hb] at hx; cases hx)

private theorem vshpOK_prod_bytes_inv {P b1 b2} {x : (Ty.prod (.base b1) (.base b2)).denote} {sa : VShp}
    (h1 : isFixedSortB b1 = false) (h2 : isFixedSortB b2 = false)
    (hx : VShpOK P (.prod (.base b1) (.base b2)) x sa) :
    ∃ l1 l2, sa = .prod (.bytes l1) (.bytes l2) := by
  rcases sa with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try exact hx.elim
  obtain ⟨l1, rfl⟩ := vshpOK_bytes_inv h1 hx.1
  obtain ⟨l2, rfl⟩ := vshpOK_bytes_inv h2 hx.2
  exact ⟨l1, l2, rfl⟩

private theorem evalOpShp_opX {w0 : Nat} {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10} (hw64 : 64 ≤ w0) (hN192 : N_nat.eval P < 2 ^ 192)
    (o : AtomicPureOp) (sa : VShp) :
    ∀ (x : (pqAtomicOps.dom o).denote),
      pqAuthMFOpB o = true →
      shpFitsB B_byte L_list N_nat sa = true →
      (evalOpShpRaw B_byte N_nat o sa).1 = true →
      shpFitsB B_byte L_list N_nat (evalOpShp B_byte L_list N_nat o sa).2 = true →
      VShpOK P (pqAtomicOps.dom o) x sa →
      VShpOK P (pqAtomicOps.cod o) (pqAtomicOps.eval o x)
        (evalOpShp B_byte L_list N_nat o sa).2 →
      (pqAuthEMF w0).opX o x ≤ cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P) o := by
  cases o with
  | bytesLtOp m n =>
    intro ⟨x1, x2⟩ _ hsaFit hraw _ hx _
    obtain ⟨l1, l2, rfl⟩ := vshpOK_prod_bytes_inv rfl rfl hx
    simp only [VShpOK] at hx; simp only [shpFitsB, Bool.and_eq_true] at hsaFit
    have hlt : (pqAuthEMF w0).opX (.bytesLtOp m n) (x1, x2) ≤ 63 * min x1.length x2.length + 86 :=
      PqSigDdhQueryXTight.pqEMF_opX_bytesLtOp_le w0 m n x1 x2
    dsimp only [cwTightB, evalOpShpRaw] at hraw ⊢
    cases hc32 : (m.val == 32 && n.val == 32)
    · cases hc192 : (m.val == 192 && n.val == 192)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := Nat.mul_le_mul_left 63 (le_trans (Nat.min_le_left x1.length x2.length) (le_trans hx.1 (Lin10.eval_le_of_leB hW hsaFit.1))); omega
      · simp only [hc32, hc192, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hraw ⊢
        have h192' : x1.length ≤ P.W0 + 100000 := by simpa [B_ro192, Lin10.eval] using le_trans hx.1 (Lin10.eval_le_of_leB hW hraw.1)
        have := Nat.mul_le_mul_left 63 (le_trans (Nat.min_le_left x1.length x2.length) h192'); omega
    · simp only [hc32, ↓reduceIte, Bool.and_eq_true] at hraw ⊢
      have h32' : x1.length ≤ P.W0 + 15000 := by simpa [B_ro32, Lin10.eval] using le_trans hx.1 (Lin10.eval_le_of_leB hW hraw.1)
      have := Nat.mul_le_mul_left 63 (le_trans (Nat.min_le_left x1.length x2.length) h32'); omega
  | pbytesEq m n =>
    intro ⟨x1, x2⟩ _ hsaFit hraw _ hx _
    obtain ⟨l1, l2, rfl⟩ := vshpOK_prod_bytes_inv rfl rfl hx
    simp only [VShpOK] at hx; simp only [shpFitsB, Bool.and_eq_true] at hsaFit
    have hlt : (pqAuthEMF w0).opX (.pbytesEq m n) (x1, x2) ≤ 139 * (min x1.length x2.length / w0 + 1) :=
      PqSigDdhQueryXTight.pqEMF_opX_pbytesEq_le w0 m n x1 x2
    dsimp only [cwTightB, evalOpShpRaw] at hraw ⊢
    cases hc32 : (m.val == 32 && n.val == 32)
    · cases hc192 : (m.val == 192 && n.val == 192)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) (le_trans hx.1 (Lin10.eval_le_of_leB hW hsaFit.1))))
      · simp only [hc32, hc192, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hraw ⊢
        have h192' : x1.length ≤ P.W0 + 100000 := by simpa [B_ro192, Lin10.eval] using le_trans hx.1 (Lin10.eval_le_of_leB hW hraw.1)
        exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) h192'))
    · cases ht : isTightByteCap B_byte
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) (le_trans hx.1 (Lin10.eval_le_of_leB hW hsaFit.1))))
      · simp only [hc32, ht, ↓reduceIte, Bool.or_eq_true] at hraw ⊢
        rcases hraw with hr1 | hr2
        · have hro : x1.length ≤ P.W0 + 15000 := by simpa [B_ro32, Lin10.eval] using le_trans hx.1 (Lin10.eval_le_of_leB hW hr1)
          exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) hro))
        · have hro : x2.length ≤ P.W0 + 15000 := by simpa [B_ro32, Lin10.eval] using le_trans hx.2 (Lin10.eval_le_of_leB hW hr2)
          exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_right _ _) hro))
  | bytesEq m n =>
    intro ⟨x1, x2⟩ _ hsaFit hraw _ hx _
    obtain ⟨l1, l2, rfl⟩ := vshpOK_prod_bytes_inv rfl rfl hx
    simp only [VShpOK] at hx; simp only [shpFitsB, Bool.and_eq_true] at hsaFit
    have hlt : (pqAuthEMF w0).opX (.bytesEq m n) (x1, x2) ≤ 139 * (min x1.length x2.length / w0 + 1) :=
      PqSigDdhQueryXTight.pqEMF_opX_bytesEq_le w0 m n x1 x2
    dsimp only [cwTightB, evalOpShpRaw] at hraw ⊢
    cases hc32 : (m.val == 32 && n.val == 32)
    · cases hc192 : (m.val == 192 && n.val == 192)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) (le_trans hx.1 (Lin10.eval_le_of_leB hW hsaFit.1))))
      · simp only [hc32, hc192, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hraw ⊢
        have h192' : x1.length ≤ P.W0 + 100000 := by simpa [B_ro192, Lin10.eval] using le_trans hx.1 (Lin10.eval_le_of_leB hW hraw.1)
        exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) h192'))
    · simp only [hc32, ↓reduceIte, Bool.and_eq_true] at hraw ⊢
      have h32' : x1.length ≤ P.W0 + 15000 := by simpa [B_ro32, Lin10.eval] using le_trans hx.1 (Lin10.eval_le_of_leB hW hraw.1)
      exact le_trans hlt (eq139_of_min_le hw64 (le_trans (Nat.min_le_left _ _) h32'))
  | pbytesWiden _ _ | pbytesToBytes _ | bytesToPbytes _ | pbytesLen _ | bv256ToPbytes32 =>
    intro _ _ _ _ _ _ _; exact le_refl _
  | pbytesLit m v | bytesLit m v =>
    intro x hoB _ _ _ _ _
    have hsz := Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthEMF_opTableOKSize w0 hw64
      _ (pqAuthMFOpB_covers w0 hw64 _ hoB) x
    refine le_trans hsz ?_
    change 1377 * (m.val + v.length) + 1377 * (1 + ((v.length + 31) / 32 + 1)) ≤ _; dsimp only [cwTightB]; omega
  | pbytesTake m | pbytesDrop m =>
    intro ⟨x1, x2⟩ _ hsaFit hraw _ hx _
    rcases sa with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try exact hx.elim
    obtain ⟨l2, rfl⟩ := vshpOK_bytes_inv rfl hx.2
    simp only [VShpOK] at hx; simp only [shpFitsB, Bool.and_eq_true] at hsaFit
    dsimp only [cwTightB]
    change 38 * (x2.map UInt8.toBitVec).length + 66 ≤ _; rw [List.length_map]
    exact pbytes38_cap_le hW hx.2 hsaFit.2 fun hcnd => by
      rcases s1 with _ | _ | l1 | _ | _ | _ | _ | _ <;>
        (simp only [evalOpShpRaw, hcnd, ↓reduceIte, Bool.and_eq_true] at hraw; exact hraw.1)
  | pbytesTakeK m k | pbytesCons _ m =>
    intro x _ hsaFit hraw _ hx _
    obtain ⟨l1, rfl⟩ := vshpOK_bytes_inv rfl hx
    simp only [VShpOK] at hx; simp only [shpFitsB] at hsaFit
    dsimp only [cwTightB]
    change 38 * (x.map UInt8.toBitVec).length + 66 ≤ _; rw [List.length_map]
    exact pbytes38_cap_le hW hx hsaFit fun hcnd => by
      simp only [evalOpShpRaw, hcnd, ↓reduceIte, Bool.and_eq_true] at hraw; exact hraw.1
  | pbytesCat m n =>
    intro ⟨x1, x2⟩ _ _ hraw _ hx _
    obtain ⟨l1, l2, rfl⟩ := vshpOK_prod_bytes_inv rfl rfl hx
    simp only [VShpOK] at hx
    have heq : (pqAuthEMF w0).opX (.pbytesCat m n) (x1, x2) = 38 * (x1.length + x2.length) + 66 :=
      PqSigDdhQueryXTight.pqEMF_opX_pbytesCat w0 m n x1 x2
    rw [heq]; dsimp only [cwTightB]
    have hsum := Nat.add_le_add hx.1 hx.2; rw [← Lin10.eval_add] at hsum
    exact pbytes38_cap_le hW hsum
      (by simp only [evalOpShpRaw, Bool.and_eq_true] at hraw; exact hraw.2)
      (fun hc2 => by simp only [evalOpShpRaw, hc2, ↓reduceIte, Bool.and_eq_true] at hraw; exact hraw.1)
  | splitWhisperWire | spqrParsePreamble | wireInnerBytes | parsePreKeyWire =>
    intro x _ hsaFit _ _ hx _
    obtain ⟨l1, rfl⟩ := vshpOK_bytes_inv rfl hx
    simp only [VShpOK] at hx; simp only [shpFitsB] at hsaFit
    have hl1 := le_trans hx (Lin10.eval_le_of_leB hW hsaFit)
    first
      | (change 38 * x.length + _ ≤ 38 * B_byte.eval P + _; have := Nat.mul_le_mul_left 38 hl1; omega)
      | (change 40 * x.length + _ ≤ 40 * B_byte.eval P + _; have := Nat.mul_le_mul_left 40 hl1; omega)
  | isValidSignalWire => intro _ hoB _ _ _ _ _; exact Bool.noConfusion hoB
  | bytesToPlain =>
    intro x _ _ _ _ _ _; dsimp only [cwTightB]
    change Computational.Proofs.WordRAM.Compile.InlinePlainOps.btpExtra 0 x ≤ 10000
    unfold Computational.Proofs.WordRAM.Compile.InlinePlainOps.btpExtra; split_ifs <;> decide
  | bytesToBv128 | bytesToBv256 | pbytesToBv256 | idKeyOfPbytes | pkOfPbytes
  | pkDeserialize | bytesToU64Le | checkShortCiphertext | plainToBytes
  | spqrAssembleMsg | u64LeBytes | bv128ToBytes16 | bv256ToBytes32
  | idKeySerialize | pkSerialize | bv512ToBytes64 | bv512ToPbytes64
  | u32BeBytes | pu32OfNat | u32OfNat | u8OfNat | pu32ToU32 | u32ToPu32 =>
    intro _ _ _ _ _ _ _; exact Nat.le_of_ble_eq_true rfl
  | pbVarint =>
    intro x _ hsaFit _ _ hx _
    rcases sa with _ | _ | l1 | _ | _ | _ | _ | _ <;> try exact False.elim hx
    simp only [VShpOK] at hx; simp only [shpFitsB] at hsaFit
    have hb : bits x ≤ 192 :=
      bits_le_of_lt_two_pow (by decide) (lt_of_le_of_lt (le_trans hx (Lin10.eval_le_of_leB hW hsaFit)) hN192)
    have hvlen := pbVarint_length_le_bits x
    change 32 * (SignalPqxdh.pbVarint x).length + 23 ≤ 35000; omega
  | pu32Eq | u8Eq | u8Lt | u32Eq | u32Lt | u32Add | u32Sub | pu32Lit _ | u8Lit _ | u32Lit _ =>
    intro x hoB _ _ _ _ _
    have hsz := Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthEMF_opTableOKSize w0 hw64
      _ (pqAuthMFOpB_covers w0 hw64 _ hoB) x
    refine le_trans hsz ?_
    dsimp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
      pqSz, Ops.ioW, Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig,
      _root_.ReductionDsl.AtomicSort.io, cwTightB]; omega
  | _ =>
    intro x hoB hsaFit _ hfOut hx hvOut
    exact evalOpShp_opX_gen hW hw64 hN192 _ sa x hoB hsaFit hfOut hx hvOut

theorem evalOpShp_sound {w : Nat} {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    {B_byte L_list N_nat : Lin10}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hBhead : Fits w (16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) + 9 * B_byte.eval P + 1536))
    (hL : Fits w (L_list.eval P))
    (hN : Fits w (N_nat.eval P))
    (o : AtomicPureOp) (sa : VShp) (x : (pqAtomicOps.dom o).denote)
    (hok : (evalOpShp B_byte L_list N_nat o sa).1 = true)
    (hx : VShpOK P (pqAtomicOps.dom o) x sa) :
    let sOut := (evalOpShp B_byte L_list N_nat o sa).2
    VShpOK P (pqAtomicOps.cod o) (pqAtomicOps.eval o x) sOut ∧
      ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o x) ∧
      Fits w (opFitsK * w * (pqAtomicOps.ioW o x + 1)) ∧
      (pqAuthEMF w).opX o x ≤ cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P) o := by
  obtain ⟨hoB, hsaFit, hraw, hsOut, hwOut, hfOut⟩ := evalOpShp_props hok
  have hN192 : N_nat.eval P < 2 ^ 192 :=
    lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) hw192)
  have hBfit : Fits w (9 * B_byte.eval P + 1536) := fits_mono (by omega) hBhead
  have hvOut : VShpOK P (pqAtomicOps.cod o) (pqAtomicOps.eval o x)
      (evalOpShp B_byte L_list N_nat o sa).2 := by
    rw [hsOut]
    exact evalOpShp_vshpOK hW hN192 o sa x hsaFit hraw (by rwa [← hsOut]) hx
  have hValOut := vshpOK_valFitsW hW hBfit hL hN (pqAtomicOps.cod o) (pqAtomicOps.eval o x)
    hfOut hvOut
  obtain ⟨hnoD, hnoC, hnodes⟩ := pqAuthMFOpB_noListTbl o hoB
  have hioD := vshpOK_io_le hW hN192 (pqAtomicOps.dom o) hnoD x hsaFit hx
  have hioC := vshpOK_io_le hW hN192 (pqAtomicOps.cod o) hnoC (pqAtomicOps.eval o x) hfOut hvOut
  have hioW : pqAtomicOps.ioW o x ≤
      (tyNodes (pqAtomicOps.dom o) + tyNodes (pqAtomicOps.cod o)) * (B_byte.eval P / 32 + 2) := by
    unfold Ops.ioW; rw [Nat.add_mul]; exact Nat.add_le_add hioD hioC
  have hHead : Fits w (opFitsK * w * (pqAtomicOps.ioW o x + 1)) := by
    have hio32 : pqAtomicOps.ioW o x ≤ 32 * (B_byte.eval P / 32 + 2) :=
      le_trans hioW (Nat.mul_le_mul_right _ hnodes)
    have hmul : opFitsK * w * (pqAtomicOps.ioW o x + 1) ≤
        16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) := by
      unfold opFitsK; exact Nat.mul_le_mul_left (16 * w) (by omega)
    exact fits_mono (by omega) hBhead
  exact ⟨hvOut, hValOut, hHead,
    evalOpShp_opX hW hw64 hN192 o sa x hoB hsaFit hraw hfOut hx hvOut⟩

/-! ### `evalExprShp` & `evalCompShp` -/

@[expose] def mkShpOut (t : Ty pqAtomicSig) (B_byte L_list N_nat : Lin10)
    (ok : Bool) (s : VShp) : Bool × VShp :=
  (ok && wfShp t s && shpFitsB B_byte L_list N_nat s, s)

@[expose] def varGet {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} :
    List VShp → Var Γ t → Bool × VShp
  | s :: _, .zero => (true, s)
  | _ :: ss, .succ v => varGet ss v
  | [], _ => (false, botShp t)

@[expose] def evalExprShp (depth : Bool) (B_byte L_list N_nat : Lin10) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List VShp → Expr pqAtomicOps Γ t → Bool × VShp
  | _, t, ctx, .var v =>
      let r := varGet ctx v
      mkShpOut t B_byte L_list N_nat r.1 r.2
  | _, .unit, _, .unit => mkShpOut .unit B_byte L_list N_nat true .fixed
  | _, .bool, _, .bool _ => mkShpOut .bool B_byte L_list N_nat true .fixed
  | _, .nat, _, .nat n => mkShpOut .nat B_byte L_list N_nat true (.nat (Lin10.const n))
  | _, .nat, ctx, .add a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      match ra.2, rb.2 with
      | .nat la, .nat lb =>
          mkShpOut .nat B_byte L_list N_nat (ra.1 && rb.1) (.nat (Lin10.add la lb))
      | _, _ => (false, botShp .nat)
  | _, .nat, ctx, .sub a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      mkShpOut .nat B_byte L_list N_nat (ra.1 && rb.1) ra.2
  | _, .nat, _, .mulK _ _ => (false, botShp .nat)
  | _, .nat, _, .divK _ _ => (false, botShp .nat)
  | _, .nat, _, .modK _ _ => (false, botShp .nat)
  | _, .bool, ctx, .lt a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      mkShpOut .bool B_byte L_list N_nat (ra.1 && rb.1) .fixed
  | _, .bool, ctx, .eqN a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      mkShpOut .bool B_byte L_list N_nat (ra.1 && rb.1) .fixed
  | _, .bool, ctx, .and a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      mkShpOut .bool B_byte L_list N_nat (ra.1 && rb.1) .fixed
  | _, .bool, ctx, .not a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      mkShpOut .bool B_byte L_list N_nat ra.1 .fixed
  | _, t, ctx, .ite c a b =>
      let rc := evalExprShp depth B_byte L_list N_nat ctx c
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      mkShpOut t B_byte L_list N_nat (rc.1 && ra.1 && rb.1) (joinShp ra.2 rb.2)
  | _, .prod t1 t2, ctx, .pair a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      mkShpOut (.prod t1 t2) B_byte L_list N_nat (ra.1 && rb.1) (.prod ra.2 rb.2)
  | _, t, ctx, .fst a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      match ra.2 with
      | .prod s1 _ => mkShpOut t B_byte L_list N_nat ra.1 s1
      | _ => (false, botShp t)
  | _, t, ctx, .snd a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      match ra.2 with
      | .prod _ s2 => mkShpOut t B_byte L_list N_nat ra.1 s2
      | _ => (false, botShp t)
  | _, .sum t1 t2, ctx, .inl a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      mkShpOut (.sum t1 t2) B_byte L_list N_nat ra.1 (.sum ra.2 (botShp t2))
  | _, .sum t1 t2, ctx, .inr a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      mkShpOut (.sum t1 t2) B_byte L_list N_nat ra.1 (.sum (botShp t1) ra.2)
  | _, .opt t, _, .none =>
      mkShpOut (.opt t) B_byte L_list N_nat true (.opt (botShp t))
  | _, .opt t, ctx, .some a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      mkShpOut (.opt t) B_byte L_list N_nat ra.1 (.opt ra.2)
  | _, t, ctx, .caseOpt e n s =>
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      match re.2 with
      | .opt sx =>
          let rn := evalExprShp depth B_byte L_list N_nat ctx n
          let rs := evalExprShp depth B_byte L_list N_nat (sx :: ctx) s
          mkShpOut t B_byte L_list N_nat (re.1 && rn.1 && rs.1) (joinShp rn.2 rs.2)
      | _ => (false, botShp t)
  | _, t, ctx, .caseSum e l r =>
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      match re.2 with
      | .sum sl sr =>
          let rl := evalExprShp depth B_byte L_list N_nat (sl :: ctx) l
          let rr := evalExprShp depth B_byte L_list N_nat (sr :: ctx) r
          mkShpOut t B_byte L_list N_nat (re.1 && rl.1 && rr.1) (joinShp rl.2 rr.2)
      | _ => (false, botShp t)
  | _, t, ctx, .letE e b =>
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      let rb := evalExprShp depth B_byte L_list N_nat (re.2 :: ctx) b
      mkShpOut t B_byte L_list N_nat (re.1 && rb.1) rb.2
  | _, _, ctx, .op o a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let ro := evalOpShp B_byte L_list N_nat o ra.2
      mkShpOut (pqAtomicOps.cod o) B_byte L_list N_nat (ra.1 && ro.1) ro.2
  | _, .list t, _, .nil =>
      mkShpOut (.list t) B_byte L_list N_nat true (.list Lin10.zero (botShp t))
  | _, .list t, ctx, .cons x l =>
      let rx := evalExprShp depth B_byte L_list N_nat ctx x
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list ll sl =>
          let ll' := Lin10.add ll (Lin10.const 1)
          mkShpOut (.list t) B_byte L_list N_nat (rx.1 && rl.1) (.list ll' (joinShp rx.2 sl))
      | _ => (false, botShp (.list t))
  | _, .nat, ctx, .len l =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list ll _ => mkShpOut .nat B_byte L_list N_nat rl.1 (.nat ll)
      | _ => (false, botShp .nat)
  | _, .list t, ctx, .take n l =>
      let rn := evalExprShp depth B_byte L_list N_nat ctx n
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      mkShpOut (.list t) B_byte L_list N_nat (rn.1 && rl.1) rl.2
  | _, .list t, ctx, .appendL _ a b =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      match ra.2, rb.2 with
      | .list la sa, .list lb sb =>
          mkShpOut (.list t) B_byte L_list N_nat (ra.1 && rb.1)
            (.list (Lin10.add la lb) (joinShp sa sb))
      | _, _ => (false, botShp (.list t))
  | _, .opt t, ctx, .findB _ l p =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list _ sx =>
          let rp := evalExprShp depth B_byte L_list N_nat (sx :: ctx) p
          mkShpOut (.opt t) B_byte L_list N_nat (rl.1 && rp.1) (.opt sx)
      | _ => (false, botShp (.opt t))
  | _, .bool, ctx, .anyB _ l p =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list _ sx =>
          let rp := evalExprShp depth B_byte L_list N_nat (sx :: ctx) p
          mkShpOut .bool B_byte L_list N_nat (rl.1 && rp.1) .fixed
      | _ => (false, botShp .bool)
  | _, .list t, ctx, .mapB _ l f =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list ll sx =>
          let rf := evalExprShp depth B_byte L_list N_nat (sx :: ctx) f
          mkShpOut (.list t) B_byte L_list N_nat (rl.1 && rf.1) (.list ll rf.2)
      | _ => (false, botShp (.list t))
  | _, t, ctx, .foldrB _ l z f =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      let rz := evalExprShp depth B_byte L_list N_nat ctx z
      match rl.2 with
      | .list ll sx =>
          if !depth then
            let r1 := evalExprShp true B_byte L_list N_nat (sx :: rz.2 :: ctx) f
            let inv := promoteFold0Shp rz.2 r1.2
            let rf := evalExprShp true B_byte L_list N_nat (sx :: inv :: ctx) f
            let out := substR0Shp ll inv
            mkShpOut t B_byte L_list N_nat
              (rl.1 && rz.1 && r1.1 && rf.1 &&
                envR01FreeB ctx && r01FreeB sx && r01FreeB rz.2 &&
                decide (ll.m0 = 0 ∧ ll.m1 = 0) && r1FreeB inv &&
                wfShp t inv && shpFitsB B_byte L_list N_nat inv &&
                leShp rz.2 inv && leShp rf.2 (shiftR0Shp inv))
              out
          else
            let r1 := evalExprShp true B_byte L_list N_nat (sx :: rz.2 :: ctx) f
            let inv := promoteFold1Shp rz.2 r1.2
            let rf := evalExprShp true B_byte L_list N_nat (sx :: inv :: ctx) f
            let out := substR1Shp ll inv
            mkShpOut t B_byte L_list N_nat
              (rl.1 && rz.1 && r1.1 && rf.1 &&
                envR1FreeB ctx && r1FreeB sx && r1FreeB rz.2 &&
                decide (ll.m1 = 0) &&
                wfShp t inv && shpFitsB B_byte L_list N_nat inv &&
                leShp rz.2 inv && leShp rf.2 (shiftR1Shp inv))
              out
      | _ => (false, botShp t)
  | _, .tbl t, ctx, .tconst a =>
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      mkShpOut (.tbl t) B_byte L_list N_nat ra.1 (.tbl ra.2)
  | _, t, ctx, .tget m i =>
      let rm := evalExprShp depth B_byte L_list N_nat ctx m
      let ri := evalExprShp depth B_byte L_list N_nat ctx i
      match rm.2 with
      | .tbl sv => mkShpOut t B_byte L_list N_nat (rm.1 && ri.1) sv
      | _ => (false, botShp t)
  | _, .tbl t, ctx, .tset m i a =>
      let rm := evalExprShp depth B_byte L_list N_nat ctx m
      let ri := evalExprShp depth B_byte L_list N_nat ctx i
      let ra := evalExprShp depth B_byte L_list N_nat ctx a
      match rm.2 with
      | .tbl sv =>
          mkShpOut (.tbl t) B_byte L_list N_nat (rm.1 && ri.1 && ra.1) (.tbl (joinShp sv ra.2))
      | _ => (false, botShp (.tbl t))

/-- Answer regimes supported by `evalCompShp`. -/
inductive AnsMode : Type where
  | worst
  | worstParam
  | short
  | shortParam
  | honest
  deriving DecidableEq, Repr

@[expose] def layAnsShp (B_ans : Lin10) : {t : Ty pqAtomicSig} → Lay t → VShp
  | _, .unit | _, .bool => .fixed
  | .base (.pbytes _), .base _ _ | .base (.bytes _), .base _ _ => .bytes B_ans
  | .base _, .base _ _ => .fixed
  | _, .opt L => .opt (layAnsShp B_ans L)
  | _, .prod L M => .prod (layAnsShp B_ans L) (layAnsShp B_ans M)
  | _, .sum L M => .sum (layAnsShp B_ans L) (layAnsShp B_ans M)
  | t, _ => botShp t

@[expose] def checkQueryArgShp (B_mk B_dom B_ad B_arg : Lin10) : pqPrfHmacIface.Tag → VShp → Bool
  | .inl (.inl (.sigSign _)), .prod (.bytes l1) (.prod (.bytes l2) (.bytes l3)) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l1 B_fix && Lin10.leB l2 B_fix && Lin10.leB l2 B_arg && Lin10.leB l3 B_fix
  | .inl (.inl (.sigVerify _)), .prod (.bytes l1) (.prod (.bytes l2) (.bytes l3)) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l1 B_fix && Lin10.leB l2 B_fix && Lin10.leB l2 B_arg && Lin10.leB l3 B_fix
  | .inl (.inl (.hkdfDerive96 _)), .bytes l =>
      let B_fix80 := Lin10.add B_dom (Lin10.const 100000)
      Lin10.leB l B_fix80 && Lin10.leB l B_arg
  | .inl (.inl .x25519), .prod (.bytes l1) (.bytes l2) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l1 (Lin10.const 32) && Lin10.leB l2 B_fix
  | .inl (.inl .kemEncaps), .prod (.bytes l1) (.bytes l2) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l1 B_fix && Lin10.leB l2 (Lin10.const 32)
  | .inl (.inl .kemDecaps), .prod (.bytes l1) (.bytes l2) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l1 B_fix && Lin10.leB l2 B_fix
  | .inl (.inl .x25519Base), .bytes l
  | .inl (.inl .isCanonical), .bytes l
  | .inl (.inl .pow8), .bytes l
  | .inl (.inl .sigPkGen), .bytes l
  | .inl (.inl .kemKeyGen), .bytes l =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l B_fix
  | .inl (.inr (.spqrInitSend _ _)), .prod (.bytes lk) (.bytes lr) =>
      Lin10.leB lk (Lin10.const 32) && Lin10.leB lr (Lin10.const 32)
  | .inl (.inr (.spqrInitRecv _ _)), .prod (.bytes lk) (.bytes lm) =>
      Lin10.leB lk (Lin10.const 32) && Lin10.leB lm B_dom && Lin10.leB lm B_arg
  | .inl (.inr (.deriveMsgKeys _)), .prod (.bytes lk) (.opt (.bytes ls)) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      let B_salt := Lin10.add B_dom (Lin10.const 965000)
      Lin10.leB lk B_fix && (Lin10.leB ls B_ad || Lin10.leB ls B_salt) && Lin10.leB ls B_arg
  | .inl (.inr (.aeadEnc _ _ _)),
      .prod (.prod (.bytes mk1) (.prod (.bytes mk2) (.bytes mk3))) (.prod (.bytes la) (.bytes lp)) =>
      Lin10.leB mk1 B_mk && Lin10.leB mk2 B_mk && Lin10.leB mk3 B_mk &&
        Lin10.leB la B_ad && Lin10.leB la B_arg && Lin10.leB lp B_dom && Lin10.leB lp B_arg
  | .inl (.inr (.aeadDec _ _ _)),
      .prod (.prod (.bytes mk1) (.prod (.bytes mk2) (.bytes mk3))) (.prod (.bytes la) (.bytes lc)) =>
      Lin10.leB mk1 B_mk && Lin10.leB mk2 B_mk && Lin10.leB mk3 B_mk &&
        Lin10.leB la B_ad && Lin10.leB la B_arg && Lin10.leB lc B_dom && Lin10.leB lc B_arg
  | .inl (.inr .rootCreateChain), .prod (.bytes l1) (.bytes l2) =>
      let B_fix := Lin10.add B_dom (Lin10.const 30000)
      Lin10.leB l1 B_fix && Lin10.leB l2 B_fix
  | .inl (.inr .chainKdfSeed), .bytes l
  | .inl (.inr .chainKdfNext), .bytes l =>
      Lin10.leB l (Lin10.const 15000)
  | .inr _, .bytes l => Lin10.leB l B_arg
  | _, _ => false

@[expose] def evalQueryAnsShp (mode : AnsMode) (g : pqPrfHmacIface.Tag) (sa : VShp) : VShp :=
  match mode with
  | .worst =>
      match g with
      | .inl (.inr (.spqrInitSend _ _)) | .inl (.inr (.spqrInitRecv _ _))
      | .inl (.inr (.aeadEnc _ _ _)) | .inl (.inr (.aeadDec _ _ _)) =>
          layAnsShp (Lin10.const 932067) (pqPrfHmacAnsBridge.codLay g)
      | .inl (.inl .kemKeyGen) | .inl (.inl .kemEncaps) =>
          layAnsShp (Lin10.const 29127) (pqPrfHmacAnsBridge.codLay g)
      | _ => layAnsShp (Lin10.const 14563) (pqPrfHmacAnsBridge.codLay g)
  | .worstParam =>
      match g with
      | .inl (.inr (.spqrInitSend _ _)) | .inl (.inr (.spqrInitRecv _ _))
      | .inl (.inr (.aeadEnc _ _ _)) | .inl (.inr (.aeadDec _ _ _)) =>
          layAnsShp ⟨0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 932067⟩ (pqPrfHmacAnsBridge.codLay g)
      | _ => layAnsShp (Lin10.const 14563) (pqPrfHmacAnsBridge.codLay g)
  | .short =>
      match g with
      | .inl (.inr (.spqrInitSend _ _)) =>
          layAnsShp (Lin10.const 29300) (pqPrfHmacAnsBridge.codLay g)
      | .inl (.inr (.spqrInitRecv _ _)) | .inl (.inr (.aeadEnc _ _ _))
      | .inl (.inr (.aeadDec _ _ _)) =>
          layAnsShp (Lin10.const 932067) (pqPrfHmacAnsBridge.codLay g)
      | _ => layAnsShp (Lin10.const 14563) (pqPrfHmacAnsBridge.codLay g)
  | .shortParam =>
      match g with
      | .inl (.inr (.spqrInitSend _ _)) =>
          layAnsShp (Lin10.const 29300) (pqPrfHmacAnsBridge.codLay g)
      | .inl (.inr (.spqrInitRecv _ _)) | .inl (.inr (.aeadEnc _ _ _))
      | .inl (.inr (.aeadDec _ _ _)) =>
          layAnsShp ⟨0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 932067⟩ (pqPrfHmacAnsBridge.codLay g)
      | _ => layAnsShp (Lin10.const 14563) (pqPrfHmacAnsBridge.codLay g)
  | .honest =>
      match g with
      | .inl (.inl (.sigSign _)) => .bytes (Lin10.const 64)
      | .inl (.inl .kemKeyGen) =>
          .prod (.bytes (Lin10.const 1568)) (.bytes (Lin10.const 3168))
      | .inl (.inl .kemEncaps) =>
          .opt (.prod (.bytes (Lin10.const 32)) (.bytes (Lin10.const 1568)))
      | .inl (.inr (.spqrInitSend _ _)) =>
          .opt (.prod (.bytes (Lin10.const 8192))
            (.prod (.opt (.bytes (Lin10.const 32))) (.bytes (Lin10.const 8192))))
      | .inl (.inr (.spqrInitRecv _ _)) =>
          match sa with
          | .prod _ (.bytes lm) =>
              .opt (.prod (.bytes (Lin10.add lm (Lin10.const 8192)))
                (.opt (.bytes (Lin10.const 32))))
          | _ => botShp (pqPrfHmacIface.cod g)
      | .inl (.inr (.deriveMsgKeys _)) =>
          .prod (.bytes (Lin10.const 32))
            (.prod (.bytes (Lin10.const 32)) (.bytes (Lin10.const 16)))
      | .inl (.inr (.aeadEnc _ _ _)) =>
          match sa with
          | .prod _ (.prod _ (.bytes lp)) => .bytes (Lin10.add lp (Lin10.const 24))
          | _ => botShp (pqPrfHmacIface.cod g)
      | .inl (.inr (.aeadDec _ _ _)) =>
          match sa with
          | .prod _ (.prod _ (.bytes lc)) => .opt (.bytes lc)
          | _ => botShp (pqPrfHmacIface.cod g)
      | _ => layAnsShp (Lin10.const 32) (pqPrfHmacAnsBridge.codLay g)

@[expose] def evalSampShp : UniformSamplerTag AtomicBaseUnif → VShp
  | .bool => .fixed
  | .index _ => .nat (Lin10.ceilN 2)
  | .base _ => .fixed

@[expose] def sampCapsOK (N0 : Nat) : UniformSamplerTag AtomicBaseUnif → Prop
  | .index M => M ≤ 2 * N0
  | _ => True

@[expose] def exprCapsOK (K_max : Nat) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      exprCapsOK K_max a ∧ exprCapsOK K_max b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => exprCapsOK K_max a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprCapsOK K_max c ∧ exprCapsOK K_max a ∧ exprCapsOK K_max b
  | _, _, .appendL K a b => K ≤ K_max ∧ exprCapsOK K_max a ∧ exprCapsOK K_max b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K ≤ K_max ∧ exprCapsOK K_max l ∧ exprCapsOK K_max p
  | _, _, .foldrB K l z f =>
      K ≤ K_max ∧ exprCapsOK K_max l ∧ exprCapsOK K_max z ∧ exprCapsOK K_max f

@[expose] def compCapsOK (K_max N0 : Nat) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrfHmacIface Γ t → Prop
  | _, _, .ret e => exprCapsOK K_max e
  | _, _, .bind c k => compCapsOK K_max N0 c ∧ compCapsOK K_max N0 k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprCapsOK K_max b ∧ compCapsOK K_max N0 c ∧ compCapsOK K_max N0 d
  | _, _, .sample s e => sampCapsOK N0 s ∧ exprCapsOK K_max e
  | _, _, .query _ e => exprCapsOK K_max e
  | _, _, .iter n e body => n ≤ 400 ∧ exprCapsOK K_max e ∧ compCapsOK K_max N0 body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      K ≤ K_max ∧ exprCapsOK K_max l ∧ compCapsOK K_max N0 p
  | _, _, .consumeFirstM K l p mk =>
      K ≤ K_max ∧ exprCapsOK K_max l ∧ compCapsOK K_max N0 p ∧ exprCapsOK K_max mk
  | _, _, .foldM K l z f =>
      K ≤ K_max ∧ exprCapsOK K_max l ∧ exprCapsOK K_max z ∧ compCapsOK K_max N0 f

@[expose] def evalCompShp (depth : Bool) (mode : AnsMode)
    (B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List VShp → Comp pqAtomicOps pqPrfHmacIface Γ t → Bool × VShp
  | _, _, ctx, .ret e => evalExprShp depth B_byte L_list N_nat ctx e
  | _, t, ctx, .bind c k =>
      let rc := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c
      let rk := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (rc.2 :: ctx) k
      mkShpOut t B_byte L_list N_nat (rc.1 && rk.1) rk.2
  | _, t, ctx, .ite b c d =>
      let rb := evalExprShp depth B_byte L_list N_nat ctx b
      let rc := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c
      let rd := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx d
      mkShpOut t B_byte L_list N_nat (rb.1 && rc.1 && rd.1) (joinShp rc.2 rd.2)
  | _, t, ctx, .caseOpt e n s =>
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      match re.2 with
      | .opt sx =>
          let rn := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx n
          let rs := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: ctx) s
          mkShpOut t B_byte L_list N_nat (re.1 && rn.1 && rs.1) (joinShp rn.2 rs.2)
      | _ => (false, botShp t)
  | _, t, ctx, .caseSum e l r =>
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      match re.2 with
      | .sum sl sr =>
          let rl := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sl :: ctx) l
          let rr := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sr :: ctx) r
          mkShpOut t B_byte L_list N_nat (re.1 && rl.1 && rr.1) (joinShp rl.2 rr.2)
      | _ => (false, botShp t)
  | _, _, ctx, .sample s e =>
      let t := pqPrfHmacIface.smp.sTy s
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      let rs := evalSampShp s
      mkShpOut t B_byte L_list N_nat re.1 rs
  | _, _, ctx, .query g e =>
      let t := pqPrfHmacIface.cod g
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      let rq := evalQueryAnsShp mode g re.2
      mkShpOut t B_byte L_list N_nat (re.1 && checkQueryArgShp B_mk B_dom B_ad B_arg g re.2) rq
  | _, t, ctx, .iter _ e body =>
      let re := evalExprShp depth B_byte L_list N_nat ctx e
      let ll := Lin10.const 400
      if !depth then
        let r1 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (re.2 :: ctx) body
        let inv1 := promoteFold0Shp re.2 r1.2
        let r2 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv1 :: ctx) body
        let inv := refineFold0Shp inv1 r2.2
        let rb := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv :: ctx) body
        let out := substR0Shp ll inv
        mkShpOut t B_byte L_list N_nat
          (re.1 && r1.1 && r2.1 && rb.1 &&
            envR01FreeB ctx && r01FreeB re.2 && r1FreeB inv &&
            wfShp t inv && shpFitsB B_byte L_list N_nat inv &&
            leShp re.2 inv && leShp rb.2 (shiftR0Shp inv))
          out
      else
        let r1 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (re.2 :: ctx) body
        let inv1 := promoteFold1Shp re.2 r1.2
        let r2 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv1 :: ctx) body
        let inv := refineFold1Shp inv1 r2.2
        let rb := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv :: ctx) body
        let out := substR1Shp ll inv
        mkShpOut t B_byte L_list N_nat
          (re.1 && r1.1 && r2.1 && rb.1 &&
            envR1FreeB ctx && r1FreeB re.2 &&
            wfShp t inv && shpFitsB B_byte L_list N_nat inv &&
            leShp re.2 inv && leShp rb.2 (shiftR1Shp inv))
          out
  | _, .opt t, ctx, .findM _ l p =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list _ sx =>
          let rp := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: ctx) p
          mkShpOut (.opt t) B_byte L_list N_nat (rl.1 && rp.1) (.opt sx)
      | _ => (false, botShp (.opt t))
  | _, .bool, ctx, .anyM _ l p =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list _ sx =>
          let rp := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: ctx) p
          mkShpOut .bool B_byte L_list N_nat (rl.1 && rp.1) .fixed
      | _ => (false, botShp .bool)
  | _, .list t, ctx, .mapM _ l f =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list ll sx =>
          let rf := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: ctx) f
          mkShpOut (.list t) B_byte L_list N_nat (rl.1 && rf.1) (.list ll rf.2)
      | _ => (false, botShp (.list t))
  | _, .prod .bool (.list t), ctx, .consumeFirstM _ l p mk =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      match rl.2 with
      | .list ll sx =>
          let rp := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: ctx) p
          let rm := evalExprShp depth B_byte L_list N_nat (sx :: ctx) mk
          mkShpOut (.prod .bool (.list t)) B_byte L_list N_nat
            (rl.1 && rp.1 && rm.1) (.prod .fixed (.list ll (joinShp sx rm.2)))
      | _ => (false, botShp (.prod .bool (.list t)))
  | _, t, ctx, .foldM _ l z f =>
      let rl := evalExprShp depth B_byte L_list N_nat ctx l
      let rz := evalExprShp depth B_byte L_list N_nat ctx z
      match rl.2 with
      | .list ll sx =>
          if !depth then
            let r1 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
              (sx :: rz.2 :: ctx) f
            let inv1 := promoteFold0Shp rz.2 r1.2
            let r2 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
              (sx :: inv1 :: ctx) f
            let inv := refineFold0Shp inv1 r2.2
            let rf := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
              (sx :: inv :: ctx) f
            let out := substR0Shp ll inv
            mkShpOut t B_byte L_list N_nat
              (rl.1 && rz.1 && r1.1 && r2.1 && rf.1 &&
                envR01FreeB ctx && r01FreeB sx && r01FreeB rz.2 &&
                decide (ll.m0 = 0 ∧ ll.m1 = 0) && r1FreeB inv &&
                wfShp t inv && shpFitsB B_byte L_list N_nat inv &&
                leShp rz.2 inv && leShp rf.2 (shiftR0Shp inv))
              out
          else
            let r1 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
              (sx :: rz.2 :: ctx) f
            let inv1 := promoteFold1Shp rz.2 r1.2
            let r2 := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
              (sx :: inv1 :: ctx) f
            let inv := refineFold1Shp inv1 r2.2
            let rf := evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
              (sx :: inv :: ctx) f
            let out := substR1Shp ll inv
            mkShpOut t B_byte L_list N_nat
              (rl.1 && rz.1 && r1.1 && r2.1 && rf.1 &&
                envR1FreeB ctx && r1FreeB sx && r1FreeB rz.2 &&
                decide (ll.m1 = 0) &&
                wfShp t inv && shpFitsB B_byte L_list N_nat inv &&
                leShp rz.2 inv && leShp rf.2 (shiftR1Shp inv))
              out
      | _ => (false, botShp t)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval
