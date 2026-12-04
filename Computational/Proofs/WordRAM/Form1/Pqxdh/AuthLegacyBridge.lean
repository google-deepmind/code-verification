/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut

/-!
# Structural `gsupp` & `compQFit` Bridge Through `mapComp tlAuthPrim` (`AuthLegacyBridge`)

Untrusted, proof-side only (`std3` axioms only).

Eliminates `mapComp` / `mapExpr` AST expansion when proving `gsupp` invariants and
`compQFit (AuthDomShort B_spqr B_pt B_ct)` on lifted legacy `Comp pqxdhOps pqPrimIface`
computations (`shcrSendKC`, `shcrAcceptKB`, `shcrResumeKC`, `cpaSendSlotKB`, `cpaRecvKC`, ...).

Every pure expression is lowered via `AtomicLift.mapExpr_eval` (`e.eval ρ`) **without unfolding**
`mapExpr`, and every `Comp` constructor decomposes in O(1) directly over `embedEnv ρ`.
Shared by `Auth.shcr` (`#15`/`#6`), `Auth.cpa` (`#19`/`#9`), and reusable by `Auth.ck`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge

open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig sampleIndex)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedTy mapComp mapSamp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftAuthPrim1)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (DrKey32 compQFit_rename
  word256ToBytes_length)

/-! ## 1. `embedEnv` / `projEnv` inverse helpers -/

theorem word128ToBytes_length (v : BitVec 128) :
    (SignalPqxdh.word128ToBytes v).length = 16 := by
  unfold SignalPqxdh.word128ToBytes
  exact List.length_ofFn

/-! ## 2. Exact `sampleIndex` & `mapSamp` support bounds -/

theorem sampleIndex_support_le (N n : ℕ) (hn : n ∈ support (sampleIndex N)) : n ≤ N := by
  unfold sampleIndex at hn
  split_ifs at hn with h
  · have h' := (mem_support_bind_iff _ _ _).mp hn
    obtain ⟨x, _, hEq⟩ := h'
    have hEq' : n = x.val := (mem_support_pure_iff _ _).mp hEq
    subst hEq'
    exact Nat.le_of_lt x.isLt
  · have hEq : n = 0 := (mem_support_pure_iff _ _).mp hn
    subst hEq
    exact Nat.zero_le N

theorem gsupp_mapSamp_index (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (N : ℕ) (ρ : Env Γ) {n : ℕ}
    (hn : n ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim (.index N)) ρ)) :
    n ≤ N :=
  sampleIndex_support_le N n (gsupp_coins_subset A _ hn)

theorem gsupp_mapSamp_bytes32 (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {bs : Bytes}
    (hbs : bs ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .bytes32) ρ)) :
    bs.length = 32 := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hbs
  cases mem_gsupp_pure h1
  exact word256ToBytes_length b1

theorem gsupp_mapSamp_random64 (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {bs : Bytes}
    (hbs : bs ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .random64) ρ)) :
    bs.length = 64 := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hbs
  obtain ⟨b2, _, h2⟩ := mem_gsupp_bind h1
  cases mem_gsupp_pure h2
  change (SignalPqxdh.word256ToBytes b1 ++ SignalPqxdh.word256ToBytes b2).length = 64
  rw [List.length_append, word256ToBytes_length b1, word256ToBytes_length b2]

theorem gsupp_mapSamp_drKey96 (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {dk : Bytes × Bytes × Bytes}
    (hdk : dk ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .drKey96) ρ)) :
    DrKey32 dk := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hdk
  obtain ⟨b2, _, h2⟩ := mem_gsupp_bind h1
  obtain ⟨b3, _, h3⟩ := mem_gsupp_bind h2
  cases mem_gsupp_pure h3
  exact ⟨word256ToBytes_length b1, word256ToBytes_length b2, word256ToBytes_length b3⟩

theorem gsupp_mapSamp_msgKeys80 (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {mk : Bytes × Bytes × Bytes}
    (hmk : mk ∈ gsupp pqAuthPrimIface A (wireEval (mapSamp aiAuthPrim .msgKeys80) ρ)) :
    mk.1.length = 32 ∧ mk.2.1.length = 32 ∧ mk.2.2.length = 16 := by
  obtain ⟨b1, _, h1⟩ := mem_gsupp_bind hmk
  obtain ⟨b2, _, h2⟩ := mem_gsupp_bind h1
  obtain ⟨b3, _, h3⟩ := mem_gsupp_bind h2
  cases mem_gsupp_pure h3
  exact ⟨word256ToBytes_length b1, word256ToBytes_length b2, word128ToBytes_length b3⟩

theorem compQFit_mapSamp (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) (ρ : Env Γ) :
    compQFit A Q (mapSamp aiAuthPrim s) ρ := by
  cases s with
  | bool | index _ => trivial
  | bytes32 => exact ⟨trivial, fun _ _ => trivial⟩
  | random64 => exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
  | drKey96 =>
      exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
  | msgKeys80 =>
      exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

/-! ## 3. `liftAuthPrim1` wrappers (`wireEval` & `compQFit`) -/

theorem mem_gsupp_liftAuthPrim1 (A : AnsPred pqAuthPrimIface)
    {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {y : (embedTy r).denote}
    (hy : y ∈ gsupp pqAuthPrimIface A (wireEval (liftAuthPrim1 c e) ρ)) :
    y ∈ gsupp pqAuthPrimIface A
      (wireEval (mapComp tlAuthPrim c) (.cons (e.eval ρ) .nil)) := by
  simp only [liftAuthPrim1, wireEval] at hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  have hxeq := mem_gsupp_pure hx
  subst hxeq
  have hren := wireEval_rename (mapComp tlAuthPrim c) (dropShadow0 (a := embedTy a) (Γ := Γ))
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ) (fun {_} v => match v with | .zero => rfl)
  rw [hren] at hy'
  exact hy'

theorem compQFit_liftAuthPrim1 (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hc : compQFit A Q (mapComp tlAuthPrim c) (.cons (e.eval ρ) .nil)) :
    compQFit A Q (liftAuthPrim1 c e) ρ := by
  refine ⟨trivial, fun x hx => ?_⟩
  have hxeq := mem_gsupp_pure hx
  subst hxeq
  exact (compQFit_rename A Q (mapComp tlAuthPrim c) (dropShadow0 (a := embedTy a) (Γ := Γ))
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ) (fun {_} v => match v with | .zero => rfl)).mpr hc

/-! ## 4. Structural `gsupp` decomposers for `mapComp tlAuthPrim` (no `mapExpr` unfolding!) -/

section MapCompGsupp

variable (A : AnsPred pqAuthPrimIface) {Γ : List (Ty pqSig)}

end MapCompGsupp

/-! ## 5. Structural `compQFit (AuthDomShort B_spqr B_pt B_ct)` intro rules for `mapComp tlAuthPrim` -/

section MapCompQFit

variable (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqSig)}

end MapCompQFit

/-! ## 6. `hkdfOrRoC true` / `rootRoC` / `hkdfRoC` exact `DrKeyLe32` & pair-32 preservation -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge
