/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.NatRangeDispatch  -- proof-setup: allow-public-import

/-!
# `tlAuthSigDdh` lemmas for the Auth `SOK` arms

Untrusted. `mapQuery`/`mapSampCast` unfolding lemmas for the `tlAuthSigDdh` tag lift,
`compRename_query_eq` (pushes a renaming through a query whose tag lives at
`aiAuthSigDdh.toIface`, which `simp` rejects because `ℕ+ ⊕ Unit` and `sigAndDdhOracle.Tag` only
agree at default transparency; use it with `erw`), and `bits_hint`, which records
syntax-directed upper bounds on every `fitB .nat s` / `bits s` in the goal so that `omega` can
close `fitB .nat` leaves.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeAuthTl

open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAtomicOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthSigDdh aiAuthSigDdh mapSamp mapSampCast mapAuthPrimQuery)

theorem tlAuthSig_mapQuery_inl {Γ : List (Ty pqAtomicSig)} (t : SignalPqxdh.LegacyCosted.PTag) (e) :
    tlAuthSigDdh.mapQuery (Γ := Γ) (Sum.inl t) e =
      mapAuthPrimQuery (fun t' e' => _root_.ReductionDsl.Comp.query (I := aiAuthSigDdh.toIface) (Sum.inl t') e') t e := rfl

theorem tlAuthSig_mapQuery_inr_inl {Γ : List (Ty pqAtomicSig)} (m : ℕ+) (e) :
    tlAuthSigDdh.mapQuery (Γ := Γ)
      (@Sum.inr SignalPqxdh.LegacyCosted.PTag SignalPqxdh.LegacyCosted.sigAndDdhOracle.Tag (@Sum.inl ℕ+ Unit m)) e =
      _root_.ReductionDsl.Comp.query (I := aiAuthSigDdh.toIface) (Sum.inr (Sum.inl m)) e := rfl

theorem tlAuthSig_mapQuery_inr_inr {Γ : List (Ty pqAtomicSig)} (u) (e) :
    tlAuthSigDdh.mapQuery (Γ := Γ)
      (@Sum.inr SignalPqxdh.LegacyCosted.PTag SignalPqxdh.LegacyCosted.sigAndDdhOracle.Tag (@Sum.inr ℕ+ Unit u)) e =
      _root_.ReductionDsl.Comp.query (I := aiAuthSigDdh.toIface) (Sum.inr (Sum.inr ())) e := rfl

theorem mapSampCast_authSigDdh {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) :
    mapSampCast (Γ := Γ) tlAuthSigDdh s = mapSamp aiAuthSigDdh s := rfl

theorem bits_succ_le (n : Nat) : _root_.ReductionDsl.bits (n + 1) ≤ _root_.ReductionDsl.bits n + 1 := by
  unfold _root_.ReductionDsl.bits
  have h1 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rw [Nat.pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h1
  omega

theorem bits_add_le (a b : Nat) : _root_.ReductionDsl.bits (a + b) ≤ _root_.ReductionDsl.bits a + b := by
  induction b with
  | zero => simp
  | succ k ih => have := bits_succ_le (a + k); rw [← Nat.add_assoc]; omega

theorem compRename_query_eq {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, _root_.ReductionDsl.Var Γ a → _root_.ReductionDsl.Var Δ a)
    (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ (Comp.query (I := I) g e) =
      Comp.query g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := rfl

theorem bits_le_succ (a : Nat) : _root_.ReductionDsl.bits a ≤ a + 1 := by
  unfold _root_.ReductionDsl.bits; have := Nat.log_le_self 2 a; omega

theorem bits_mul_le (c x : Nat) :
    _root_.ReductionDsl.bits (c * x) ≤ _root_.ReductionDsl.bits c + _root_.ReductionDsl.bits x := by
  unfold _root_.ReductionDsl.bits
  rcases Nat.eq_zero_or_pos (c * x) with h0 | hpos
  · rw [h0, Nat.log_zero_right]; omega
  · have hc := Nat.lt_pow_succ_log_self (b := 2) (by decide) c
    have hx := Nat.lt_pow_succ_log_self (b := 2) (by decide) x
    have h1 : c * x < 2 ^ (Nat.log 2 c + 1 + (Nat.log 2 x + 1)) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hc hx
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h1
    omega

open Lean Meta Elab Tactic in
/-- Bound hypotheses for `bits s`, by the syntax of `s`: `a + b` gives `bits_add_le`, `c * x`
gives `bits_mul_le`, `Shp.unif _ _ n _` recurses into `n` (its `.nat` reading), anything else
gives `bits_le_succ`. -/
@[expose] meta partial def bitsHints (s : Expr) : StateT (Array Expr) MetaM Unit := do
  if s.isAppOfArity ``HAdd.hAdd 6 then
    modify (·.push (← mkAppM ``Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_add_le #[s.getArg! 4, s.getArg! 5]))
    bitsHints (s.getArg! 4)
  else if s.isAppOfArity ``HMul.hMul 6 then
    modify (·.push (← mkAppM ``Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_mul_le #[s.getArg! 4, s.getArg! 5]))
    bitsHints (s.getArg! 4); bitsHints (s.getArg! 5)
  else if s.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif 5 then
    bitsHints (s.getArg! 3)
  else if !s.isRawNatLit && !(s.isAppOfArity ``OfNat.ofNat 3) then
    modify (·.push (← mkAppM ``Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_le_succ #[s]))

open Lean Meta Elab Tactic in
/-- For every `fitB .nat s` and `bits s` in the goal, add `bitsHints s`, so that `omega` can
close `fitB .nat` leaves after `dsimp`. -/
elab "bits_hint" : tactic => do
  if (← getGoals).isEmpty then return
  withMainContext do
    let ty ← instantiateMVars (← getMainTarget)
    let r ← IO.mkRef (#[] : Array Expr)
    forEachExpr ty fun e => do
      let arg? : Option Expr :=
        if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.fitB 3 &&
            (e.getArg! 1).isAppOfArity ``_root_.ReductionDsl.Ty.nat 1 then some (e.getArg! 2)
        else if e.isAppOfArity ``_root_.ReductionDsl.bits 1 then some (e.getArg! 0)
        else if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif 5 then
          some (e.getArg! 3)
        else none
      if let some a := arg? then
        unless (← r.get).contains a do r.modify (·.push a)
    let mut pfs : Array Expr := #[]
    for a in ← r.get do
      let ((), ps) ← (bitsHints a).run #[]
      pfs := pfs ++ ps
    let mut g ← getMainGoal
    for pf in pfs do
      let (_, g') ← (← g.assert (← mkFreshUserName `hbits) (← inferType pf) pf).intro1P
      g := g'
    replaceMainGoal [g]

end Computational.Proofs.WordRAM.Compile.NatRangeAuthTl
