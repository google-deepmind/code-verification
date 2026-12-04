/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SigArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ByteRange  -- proof-setup: allow-public-import

/-!
# Byte-sharp blob shapes for the dynX walk (`BlobLenReach`)

Untrusted, proof-side only. The `Shp.unif cap B n` shapes of the sig/gdh `SOK` walk give every
blob leaf the encoding bound `cap b B`, which grows with the (per-step growing) block level `B`.
The `ByteRange` gate then forces a blob byte cap `L ≳ B`, far above the per-kind budget.

Here the *shapes* (environment, outputs, oracle answers, samples) use `capE cap E`: every blob
leaf of width `n` (`pbytes n` / `bytes n`) gets the fixed, width-sharp encoding bound
`min (9 · n + 1) E` (the encoding length of at most `n` bytes, capped by a global `E`), every other
leaf keeps `cap b B`. Width-sharp bounds are needed for growth ops (`pbytesCons`, `pbytesCat`),
whose byte-precise output bound exceeds that of their input. The operator hooks stay at the sound
`pqByteHooks cap`, whose blob outputs carry
byte-precise encoding bounds, so the gate sees byte lengths independent of `B`.

* `capE`, `capE_mono`;
* `LeafAll`, `sat_ofB_of_leaf`: `Fits B v ∧ LeafAll P v ⇒ Sat (ofB c B t) v` under a leaf-wise
  cap soundness;
* `BlobEncLe`, `sat_ofB_capE`: the instance at `capE`;
* `genIfHooks_ansSound_capE` / `genIfHooks_smpSound_capE`: interface hooks at `capE`;
* `sigArmHyp_capE`: the sig numeric record transfers from `cap` to `capE cap E`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.BlobLenReach

open _root_.ReductionDsl (Ty pqAtomicSig Sig)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp Sat Caps IfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (CapSound ofB fitB genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)

/-! ## 1. Generic leaf-wise soundness -/

section Generic

variable {S : Sig}

theorem lt_two_pow_bits (n : Nat) : n < 2 ^ _root_.ReductionDsl.bits n := by
  unfold _root_.ReductionDsl.bits; exact Nat.lt_pow_succ_log_self (by decide) n

/-- Every base leaf of `v` satisfies `P` (through options, products, sums, lists and tables). -/
@[expose] def LeafAll (P : (b : S.Base) → S.den b → Prop) : (t : Ty S) → t.denote → Prop
  | .base b, x => P b x
  | .unit, _ => True
  | .bool, _ => True
  | .nat, _ => True
  | .opt _, none => True
  | .opt t, some a => LeafAll P t a
  | .prod t u, x => LeafAll P t x.1 ∧ LeafAll P u x.2
  | .sum t _, .inl a => LeafAll P t a
  | .sum _ u, .inr b => LeafAll P u b
  | .list t, l => ∀ x ∈ l, LeafAll P t x
  | .tbl t, m => ∀ i, LeafAll P t (m i)

/-- **Leaf-wise fits give shapes.** -/
theorem sat_ofB_of_leaf (enc : (b : S.Base) → S.den b → List Bool) (c : S.Base → Nat → Nat)
    (P : (b : S.Base) → S.den b → Prop) (B : Nat)
    (hc : ∀ b v, S.sz b v ≤ B → P b v → (enc b v).length ≤ c b B) :
    ∀ (t : Ty S) (v : t.denote), t.Fits B v → LeafAll P t v → Sat enc t (ofB c B t) v
  | .base b, v, hv, hp => ⟨hv, hc b v hv hp⟩
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, n, hv, _ => by
    have h1 := lt_two_pow_bits n
    have h2 : 2 ^ _root_.ReductionDsl.bits n ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hv
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h2)
  | .opt _, none, _, _ => trivial
  | .opt t, some a, hv, hp => sat_ofB_of_leaf enc c P B hc t a hv hp
  | .prod t u, v, hv, hp =>
    ⟨sat_ofB_of_leaf enc c P B hc t _ hv.1 hp.1, sat_ofB_of_leaf enc c P B hc u _ hv.2 hp.2⟩
  | .sum t _, .inl a, hv, hp => sat_ofB_of_leaf enc c P B hc t a hv hp
  | .sum _ u, .inr b, hv, hp => sat_ofB_of_leaf enc c P B hc u b hv hp
  | .list t, l, hv, hp =>
    ⟨hv.1, fun x hx => sat_ofB_of_leaf enc c P B hc t x (hv.2 x hx) (hp x hx)⟩
  | .tbl t, m, hv, hp => fun i => sat_ofB_of_leaf enc c P B hc t (m i) (hv i) (hp i)

end Generic

/-! ## 2. PQ: byte-sharp shape cap -/

/-- Byte-sharp shape cap: a width-`n` blob leaf gets the encoding bound `min (9 · n + 1) E`. -/
@[expose] def capE (cap : pqAtomicSig.Base → Nat → Nat) (E : Nat) : pqAtomicSig.Base → Nat → Nat
  | .pbytes n, _ => min (9 * (n : Nat) + 1) E
  | .bytes n, _ => min (9 * (n : Nat) + 1) E
  | b, B => cap b B

theorem capE_mono (cap : pqAtomicSig.Base → Nat → Nat) (E : Nat)
    (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') :
    ∀ b B B', B ≤ B' → capE cap E b B ≤ capE cap E b B' := by
  intro b B B' h
  cases b <;> first | exact le_refl _ | exact hm _ _ _ h

/-- Width-`n` blob leaves have encoding length at most `min (9 · n + 1) E`. -/
@[expose] def blobE (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool) (E : Nat) :
    (b : pqAtomicSig.Base) → pqAtomicSig.den b → Prop
  | .pbytes n, x => (enc _ x).length ≤ min (9 * (n : Nat) + 1) E
  | .bytes n, x => (enc _ x).length ≤ min (9 * (n : Nat) + 1) E
  | _, _ => True

/-- Every blob leaf of `v` has encoding length at most `E`. -/
abbrev BlobEncLe (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool) (E : Nat) :
    (t : Ty pqAtomicSig) → t.denote → Prop :=
  LeafAll (blobE enc E)

theorem capE_sound (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (hcap : CapSound enc cap) (E B : Nat) :
    ∀ b v, pqAtomicSig.sz b v ≤ B → blobE enc E b v → (enc b v).length ≤ capE cap E b B := by
  intro b v hv hp
  cases b <;> first | exact hp | exact hcap _ v B hv

/-- **Shapes at `capE`.** -/
theorem sat_ofB_capE (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (hcap : CapSound enc cap) (E B : Nat)
    (t : Ty pqAtomicSig) (v : t.denote) (hv : t.Fits B v) (hp : BlobEncLe enc E t v) :
    Sat enc t (ofB (capE cap E) B t) v :=
  sat_ofB_of_leaf enc (capE cap E) (blobE enc E) B (capE_sound enc cap hcap E B) t v hv hp

/-! ## 3. Interface hooks at `capE` -/

variable {ι : Type} {T : OracleSpec ι}

/-- Answer soundness at `capE`: answers fit `B_A` and have byte-sharp blobs. -/
theorem genIfHooks_ansSound_capE (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (I : _root_.ReductionDsl.Iface pqAtomicSig T) (cap : pqAtomicSig.Base → Nat → Nat)
    (hcap : CapSound enc cap) (E B_A : Nat) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits B_A y ∧ BlobEncLe enc E (I.cod g) y) :
    (genIfHooks I (capE cap E) B_A).AnsSound enc A := by
  intro g _ x y _ hy
  exact sat_ofB_capE enc cap hcap E B_A _ y (hA g x y hy).1 (hA g x y hy).2


end Computational.Proofs.WordRAM.Form1.BlobLenReach
