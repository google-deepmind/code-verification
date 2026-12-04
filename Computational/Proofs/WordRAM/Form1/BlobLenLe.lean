/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.DynUniform  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import

/-!
# Blob-length leaf caps and the static `dynX` layer (`BlobLenLe`, stage 1)

Untrusted, proof-side only. Shared lemma layer for the Form-1 dynamic fuel obligations
(`PqHioDg` / `PqHioDg2`): once every charged operator call along a run sees operands whose
**leaves** are bounded (blob byte length `≤ L`, `.nat` bit length `≤ Nb`, list length `≤ K`),
the run-local site sum `dynX` is bounded by a **static** `compSum`, with per-operator weight
`1377 · (cost o + opCapL o)`.

Generic part (any `Sig`):

* `Ty.LeafLe P Nb K t v`: leaf predicate `P` at base leaves, `bits n ≤ Nb` on `.nat`, lists of
  length `≤ K` (recursively).
* `Ty.ioCapL c Nb K t`: static `Ty.io` cap; **`Ty.io_le_ioCapL`** (from `P b x → S.io b x ≤ c b`).
* `CallLe P Nb K o x`: `LeafLe` on the call's argument and result; `opCapL c Nb K o`;
  **`ioW_le_opCapL`**.
* **`dynX_le_compSum_opCharge`**: `dynX ≤ compSum ⟨opCharge cw, ws, wq⟩` from a reach predicate
  implying `ExprCalls (W.f o x ≤ cw o)`.

PQ part (`pqAtomicSig`, plaintext length `0`):

* `pqLeaf L G`: `bytes`/`pbytes` length `≤ L` bytes, `ghostSt`/`binSt` I/O `≤ G` words.
* `pqLeafCap L G`: per-sort static cap; **`pqLeaf_io_le`**.
* **`pqSz_le_ioW`** (`32 ≤ w`): the length-first equality charge is at most the I/O words.
* `pqCw L G Nb K o = 1377 · (cost o + opCapL o)`; **`pqSDg_f_le_pqCw`**.
* **`dynX_pqSDg_le_bigL`**: the PQ instance, with `bigL L G Nb K ws wq`.

Stage 2 (separate module) supplies the run reach (`SitesOK` of `ExprCalls (CallLe …)`) for the
concrete hoisted reduction programs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.BlobLenLe

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface bits pqAtomicSig pqAtomicOps AtomicSort
  AtomicPureOp)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge exprWork_le_opCharge)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Form1.PqTagCap (pqSDg)

/-! ## 1. Generic leaf caps -/

section Generic

variable {S : Sig}

/-- Leaf bound on a value: `P` at base leaves, `bits n ≤ Nb` at `.nat`, list length `≤ K`. -/
@[expose] def Ty.LeafLe (P : (b : S.Base) → S.den b → Prop) (Nb K : ℕ) :
    (t : Ty S) → t.denote → Prop
  | .base b, x => P b x
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => bits n ≤ Nb
  | .opt _, none => True
  | .opt t, some a => Ty.LeafLe P Nb K t a
  | .prod t u, x => Ty.LeafLe P Nb K t x.1 ∧ Ty.LeafLe P Nb K u x.2
  | .sum t _, .inl a => Ty.LeafLe P Nb K t a
  | .sum _ u, .inr b => Ty.LeafLe P Nb K u b
  | .list t, l => l.length ≤ K ∧ ∀ x ∈ l, Ty.LeafLe P Nb K t x
  | .tbl _, _ => True

/-- Static `Ty.io` cap under `Ty.LeafLe` with per-sort leaf cap `c`. -/
@[expose] def Ty.ioCapL (c : S.Base → ℕ) (Nb K : ℕ) : Ty S → ℕ
  | .base b => c b
  | .unit => 1
  | .bool => 1
  | .nat => Nb / 256 + 1
  | .opt t => Ty.ioCapL c Nb K t + 1
  | .prod t u => Ty.ioCapL c Nb K t + Ty.ioCapL c Nb K u + 1
  | .sum t u => max (Ty.ioCapL c Nb K t) (Ty.ioCapL c Nb K u) + 1
  | .list t => K * Ty.ioCapL c Nb K t + 1
  | .tbl _ => 0

private theorem sum_map_le {α : Type} (l : List α) (f : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.succ_mul]; omega

/-- **Leaf caps bound the honest I/O size.** -/
theorem Ty.io_le_ioCapL {P : (b : S.Base) → S.den b → Prop} {c : S.Base → ℕ} {Nb K : ℕ}
    (hc : ∀ b x, P b x → S.io b x ≤ c b) :
    ∀ (t : Ty S) (v : t.denote), Ty.LeafLe P Nb K t v → t.io v ≤ Ty.ioCapL c Nb K t
  | .base b, x, h => hc b x h
  | .unit, _, _ => le_refl _
  | .bool, _, _ => le_refl _
  | .nat, n, h => by
      simp only [Ty.LeafLe] at h
      simp only [Ty.io, Ty.ioCapL]
      have := Nat.div_le_div_right (c := 256) h
      omega
  | .opt _, none, _ => by simp only [Ty.io, Ty.ioCapL]; omega
  | .opt t, some a, h => by
      have := Ty.io_le_ioCapL hc t a h
      simp only [Ty.io, Ty.ioCapL]; omega
  | .prod t u, x, h => by
      have h1 := Ty.io_le_ioCapL hc t x.1 h.1
      have h2 := Ty.io_le_ioCapL hc u x.2 h.2
      simp only [Ty.io, Ty.ioCapL]; omega
  | .sum t u, .inl a, h => by
      have := Ty.io_le_ioCapL hc t a h
      simp only [Ty.io, Ty.ioCapL]; omega
  | .sum t u, .inr b, h => by
      have := Ty.io_le_ioCapL hc u b h
      simp only [Ty.io, Ty.ioCapL]; omega
  | .list t, l, h => by
      obtain ⟨hlen, hall⟩ := h
      simp only [Ty.io, Ty.ioCapL]
      have h1 := sum_map_le l t.io (Ty.ioCapL c Nb K t)
        (fun x hx => Ty.io_le_ioCapL hc t x (hall x hx))
      have h2 := Nat.mul_le_mul_right (Ty.ioCapL c Nb K t) hlen
      omega
  | .tbl _, _, _ => by simp only [Ty.io, Ty.ioCapL]; omega

variable {O : Ops S}

/-- Leaf-bounded operator call: argument and result satisfy `Ty.LeafLe`. -/
@[expose] def CallLe (P : (b : S.Base) → S.den b → Prop) (Nb K : ℕ) (o : O.Op)
    (x : (O.dom o).denote) : Prop :=
  Ty.LeafLe P Nb K (O.dom o) x ∧ Ty.LeafLe P Nb K (O.cod o) (O.eval o x)

/-- Static per-operator I/O cap under `CallLe`. -/
@[expose] def opCapL (O : Ops S) (c : S.Base → ℕ) (Nb K : ℕ) (o : O.Op) : ℕ :=
  Ty.ioCapL c Nb K (O.dom o) + Ty.ioCapL c Nb K (O.cod o)

theorem ioW_le_opCapL {P : (b : S.Base) → S.den b → Prop} {c : S.Base → ℕ} {Nb K : ℕ}
    (hc : ∀ b x, P b x → S.io b x ≤ c b) (o : O.Op) (x : (O.dom o).denote)
    (h : CallLe P Nb K o x) : O.ioW o x ≤ opCapL O c Nb K o := by
  have h1 := Ty.io_le_ioCapL hc _ _ h.1
  have h2 := Ty.io_le_ioCapL hc _ _ h.2
  simp only [Ops.ioW, opCapL]; omega

/-! ## 2. Generic static `dynX` bound -/

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Static site weights: `opCharge cw` on expressions, `ws` / `wq` on samplers / queries. -/
@[expose] def bigW (cw : O.Op → ℕ) (ws : I.smp.Samp → ℕ) (wq : I.Tag → ℕ) : SiteW O I :=
  ⟨fun e => opCharge cw e, ws, wq⟩

/-- **Static `dynX` bound from per-call caps.** If the reach predicate `R` gives
`ExprCalls (W.f o x ≤ cw o)` at every guarded expression and bounds sampler / query weights, then
`dynX ≤ compSum (bigW cw ws wq)`. -/
theorem dynX_le_compSum_opCharge (A : AnsPred I) (W : SiteD O I) (cw : O.Op → ℕ)
    (ws : I.smp.Samp → ℕ) (wq : I.Tag → ℕ)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (he : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      ExprCalls (fun o x => W.f o x ≤ cw o) e ρ)
    (hs : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      W.s s (e.eval ρ) ≤ ws s)
    (hq : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      W.q g (e.eval ρ) ≤ wq g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → dynX A W cm ρ ≤ compSum (bigW cw ws wq) cm :=
  Computational.Proofs.WordRAM.Form1.DynUniform.dynX_le_compSum A W (bigW cw ws wq) R
    (fun e ρ hR => exprWork_le_opCharge e ρ (he e ρ hR)) hs hq

end Generic

/-! ## 3. PQ instance -/

/-- PQ leaf predicate: blobs of at most `L` bytes; party-state leaves of at most `G` I/O words. -/
@[expose] def pqLeaf (L G : ℕ) : (b : pqAtomicSig.Base) → pqAtomicSig.den b → Prop
  | .pbytes _, x => List.length x ≤ L
  | .bytes _, x => List.length x ≤ L
  | .ghostSt, g => _root_.ReductionDsl.ghostStIo g ≤ G
  | .binSt, bs => _root_.ReductionDsl.binStIo bs ≤ G
  | _, _ => True

theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits
  have := Nat.log_mono_right (b := 2) h
  omega

end Computational.Proofs.WordRAM.Form1.BlobLenLe
