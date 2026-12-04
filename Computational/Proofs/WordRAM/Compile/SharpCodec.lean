/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqCodecFits  -- proof-setup: allow-public-import

/-!
# Size-proportional codec fuel (`SharpCodec`)

**Not trusted.** Fuel caps for `PqCodecFits.listPhaseCodec` (flat `desCode` deserializer,
list-capable `serCodeL` serializer) that are proportional to the **actual** word length
`|t.wordEnc w v|` of the value crossing the boundary, with a per-word slope `β` and a static
additive constant `α_t(β)` that does **not** scale with the node count squared.

Every node of a flat value that the codec visits, except `.prod` and `.unit`, contributes at least
one word to `wordEnc` (a length word, a tag word, or a payload word). So its navigation and
dispatch overhead (`≤ 2 · depth + c`) is charged to that word at slope `β`. Only the overhead that
no word pays for (`.prod`, `.unit`, and the overhead in excess of `β` per word) is left in the
static constant. That constant is computed by the `Int`-valued recursions below; they take
**maxima** over `.sum`/`.opt` branches (only the taken branch runs) and **credit** the unused part
of `β` to the parent.

* §1 `dA β t d`: additive constant of `desTime` at slope `β` and depth `d`;
  `desTime_le_dA : desTime w t v ρ b ≤ dA β t |ρ| + β · |wordEnc w v|` (for `7 ≤ β`).
* §2 `sA`, `lA` (flat `serTime`, `serLen`) and `sAL`, `lAL` (list-level `serTimeL`, `serLenL`),
  with `serTimeL_le_sAL`, `serLenL_le_lAL`. A list arm is charged per element against the element's
  own words, so it costs nothing extra once the element constant is non-positive (`lOK`).
* §3 Phase contracts: `listPhaseCodec_desOK_sz` (guard `|wordEnc| ≤ k`, input-length variant
  `listPhaseCodec_desOK_bits`) and `listPhaseCodec_serOKP_sz` (generic guard `P` with
  `P v → |wordEnc| ≤ k`; output-bit variant `listPhaseCodec_serOKP_bits`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.SharpCodec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram wordsFor)
open _root_.ReductionDsl (Sig Ty SigCodec)
open OracleSpec
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length encode_length)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serLen serTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desAlloc desTime)
open Computational.Proofs.WordRAM.Compile.QueryCodec (desValFlat valFlat_of_tyFlat)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (DesIP.toDesOK InWord
  inWord_loose OutWord)
open Computational.Proofs.WordRAM.Compile.MacroWordListCodec (tyLF serLenL serTimeL
  serPhaseWrap_serOKP_list sum_map_le_aux)
open Computational.Proofs.WordRAM.Compile.PqCodecFits (listPhaseCodec)

variable {S : Sig}

/-! ## 1. Deserializer -/

/-- Additive constant of the deserializer time at slope `β`, for a node at depth `d`
(navigation `≤ 2 d + 1`). -/
@[expose] def dA (β : Int) : Ty S → Nat → Int
  | .unit, d => 2 * d + 3
  | .bool, d => 2 * d + 5 - β
  | .nat, d => 2 * d + 8 - β
  | .base _, d => 2 * d + 21 - β
  | .opt t, d => max (2 * d + 7 - β) (2 * d + 8 - β + dA β t (d + 1))
  | .sum t u, d => 2 * d + 11 - β + max (dA β t (d + 1)) (dA β u (d + 1))
  | .prod t u, d => 2 * d + 5 + dA β t (d + 1) + dA β u (d + 1)
  | .list _, _ => 0
  | .tbl _, _ => 0

theorem navCode_len (ρ : List Bool) :
    ((Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode ρ).length
      : Int) ≤ 2 * ρ.length + 1 := by
  have := Computational.Proofs.WordRAM.Compile.MacroWord.Ser.navCode_length_le ρ
  omega

section Des

variable [SigCodec S]

theorem wordEnc_base_length {w : Nat} (hw : 0 < w) (b : S.Base) (v : S.den b) :
    ((Ty.base b).wordEnc w v).length = 1 + wordsFor w (sEnc b v).length := by
  simp [ReductionDsl.Ty.wordEnc, packBits_length hw, sEnc]; omega

/-- **Sharp deserializer time.** -/
theorem desTime_le_dA {w : Nat} (hw : 0 < w) {β : Nat} (hβ : 7 ≤ β) :
    ∀ (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool),
      (desTime w t v ρ b : Int) ≤ dA β t ρ.length + β * (t.wordEnc w v).length
  | .unit, _, ρ, _ => by have := navCode_len ρ; simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_nil]; push_cast; omega
  | .bool, _, ρ, _ => by have := navCode_len ρ; simp only [desTime, dA, ReductionDsl.Ty.wordEnc]; simp; omega
  | .nat, n, ρ, _ => by
      have := navCode_len ρ; simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have : (0 : Int) ≤ β * (MainSecurity.packBits w (MainSecurity.natToBits n)).length := by positivity
      push_cast; nlinarith
  | .base b, v, ρ, _ => by
      have := navCode_len ρ; rw [wordEnc_base_length hw]; simp only [desTime, dA]
      have : (7 : Int) * wordsFor w (sEnc b v).length ≤ β * wordsFor w (sEnc b v).length :=
        Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hβ) (by positivity)
      push_cast; nlinarith
  | .opt t, none, ρ, _ => by
      have := navCode_len ρ; simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_singleton]
      have := le_max_left (2 * (ρ.length : Int) + 7 - β) (2 * ρ.length + 8 - β + dA β t (ρ.length + 1))
      push_cast; omega
  | .opt t, some a, ρ, b => by
      have := navCode_len ρ; have ih := desTime_le_dA hw hβ t a (ρ ++ [b]) false
      simp only [List.length_append, List.length_singleton] at ih
      simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (2 * (ρ.length : Int) + 7 - β) (2 * ρ.length + 8 - β + dA β t (ρ.length + 1))
      push_cast at ih ⊢; nlinarith
  | .sum t u, .inl a, ρ, b => by
      have := navCode_len ρ; have ih := desTime_le_dA hw hβ t a (ρ ++ [b]) true
      simp only [List.length_append, List.length_singleton] at ih
      simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_left (dA β t (ρ.length + 1)) (dA β u (ρ.length + 1)); push_cast at ih ⊢; nlinarith
  | .sum t u, .inr c, ρ, b => by
      have := navCode_len ρ; have ih := desTime_le_dA hw hβ u c (ρ ++ [b]) true
      simp only [List.length_append, List.length_singleton] at ih
      simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (dA β t (ρ.length + 1)) (dA β u (ρ.length + 1)); push_cast at ih ⊢; nlinarith
  | .prod t u, v, ρ, b => by
      have := navCode_len ρ; have ih1 := desTime_le_dA hw hβ t v.1 (ρ ++ [b]) false
      have ih2 := desTime_le_dA hw hβ u v.2 (ρ ++ [b]) true
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [desTime, dA, ReductionDsl.Ty.wordEnc, List.length_append]; push_cast at ih1 ih2 ⊢; nlinarith
  | .list _, _, _, _ | .tbl _, _, _, _ => by simp only [desTime, dA]; push_cast; positivity

/-- The deserializer allocates no more words than it takes steps. -/
theorem desAlloc_le_desTime (w : Nat) :
    ∀ (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool), desAlloc w t v ≤ desTime w t v ρ b
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .opt _, none, _, _ | .list _, _, _, _
  | .tbl _, _, _, _ => by simp [desAlloc, desTime]
  | .base _, _, _, _ => by simp only [desAlloc, desTime]; omega
  | .opt t, some a, ρ, b => by have := desAlloc_le_desTime w t a (ρ ++ [b]) false; simp only [desAlloc, desTime]; omega
  | .sum t _, .inl a, ρ, b => by have := desAlloc_le_desTime w t a (ρ ++ [b]) true; simp only [desAlloc, desTime]; omega
  | .sum _ u, .inr c, ρ, b => by have := desAlloc_le_desTime w u c (ρ ++ [b]) true; simp only [desAlloc, desTime]; omega
  | .prod t u, v, ρ, b => by
      have := desAlloc_le_desTime w t v.1 (ρ ++ [b]) false
      have := desAlloc_le_desTime w u v.2 (ρ ++ [b]) true
      simp only [desAlloc, desTime]; omega

/-- Root-level Nat form: `desTime ≤ A + β · k` for `dA β t 0 ≤ A`, `|wordEnc| ≤ k`. -/
theorem desTime_le_sz {w : Nat} (hw : 0 < w) {β A k : Nat} (hβ : 7 ≤ β) (t : Ty S)
    (hA : dA β t 0 ≤ A) (v : t.denote) (hk : (t.wordEnc w v).length ≤ k) :
    desTime w t v [] false ≤ A + β * k := by
  have h := desTime_le_dA hw hβ t v [] false
  have h2 : (β : Int) * (t.wordEnc w v).length ≤ β * k :=
    Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  simp only [List.length_nil] at h
  have : (desTime w t v [] false : Int) ≤ A + β * k := by omega
  exact_mod_cast this

end Des

/-! ## 2. Serializer -/

/-- Additive constant of the flat serializer time `serTime` at slope `β`, depth `d`. -/
@[expose] def sA (β : Int) : Ty S → Nat → Int
  | .unit, _ => 0
  | .bool, d => 2 * d + 3 - β
  | .nat, d => 2 * d + 5 - β
  | .base _, d => 2 * d + 15 - β
  | .opt t, d => max (2 * d + 5 - β) (2 * d + 5 - β + sA β t (d + 1))
  | .sum t u, d => 2 * d + 6 - β + max (sA β t (d + 1)) (sA β u (d + 1))
  | .prod t u, d => sA β t (d + 1) + sA β u (d + 1)
  | .list _, _ => 0
  | .tbl _, _ => 0

/-- Additive constant of the flat word count `serLen` at slope `βL`. -/
@[expose] def lA (βL : Int) : Ty S → Int
  | .unit => 0
  | .bool => 1 - βL
  | .nat => 2 - βL
  | .base _ => 0
  | .opt t => max (1 - βL) (1 - βL + lA βL t)
  | .sum t u => 1 - βL + max (lA βL t) (lA βL u)
  | .prod t u => lA βL t + lA βL u
  | .list _ => 0
  | .tbl _ => 0

/-- Additive constant of the list serializer time `serTimeL` at slope `β`, depth `d`. A list of
element type `t` costs its header only; elements are paid by their own words (`lOK`). -/
@[expose] def sAL (β : Int) : Ty S → Nat → Int
  | .opt t, d => max (2 * d + 5 - β) (2 * d + 5 - β + sAL β t (d + 1))
  | .sum t u, d => 2 * d + 6 - β + max (sAL β t (d + 1)) (sAL β u (d + 1))
  | .prod t u, d => sAL β t (d + 1) + sAL β u (d + 1)
  | .list _, d => 2 * d + 9 - β
  | t, d => sA β t d

/-- Additive constant of the list word count `serLenL` at slope `βL`. -/
@[expose] def lAL (βL : Int) : Ty S → Int
  | .opt t => max (1 - βL) (1 - βL + lAL βL t)
  | .sum t u => 1 - βL + max (lAL βL t) (lAL βL u)
  | .prod t u => lAL βL t + lAL βL u
  | .list _ => 1 - βL
  | t => lA βL t

/-- Every list element type has a non-positive element constant: `sA β t 0 + 6 ≤ 0` (the loop
body overhead `6` is paid by the element's words) and `lA βL t ≤ 0`. -/
@[expose] def lOK (β βL : Int) : Ty S → Bool
  | .opt t => lOK β βL t
  | .sum t u | .prod t u => lOK β βL t && lOK β βL u
  | .list t => decide (sA β t 0 + 6 ≤ 0) && decide (lA βL t ≤ 0)
  | _ => true

section Ser

variable [SigCodec S]

theorem serTime_le_sA {w : Nat} (hw : 0 < w) {β : Nat} (hβ : 7 ≤ β) :
    ∀ (t : Ty S) (v : t.denote) (π : List Bool),
      (serTime w t v π : Int) ≤ sA β t π.length + β * (t.wordEnc w v).length
  | .unit, _, _ => by simp only [serTime, sA, ReductionDsl.Ty.wordEnc]; simp
  | .bool, _, π => by have := navCode_len π; simp only [serTime, sA, ReductionDsl.Ty.wordEnc]; simp; omega
  | .nat, n, π => by
      have := navCode_len π; simp only [serTime, sA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have : (0 : Int) ≤ β * (MainSecurity.packBits w (MainSecurity.natToBits n)).length := by positivity
      push_cast; nlinarith
  | .base b, v, π => by
      have := navCode_len π; rw [wordEnc_base_length hw]; simp only [serTime, sA]
      have : (7 : Int) * wordsFor w (sEnc b v).length ≤ β * wordsFor w (sEnc b v).length :=
        Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hβ) (by positivity)
      push_cast; nlinarith
  | .opt t, none, π => by
      have := navCode_len π; simp only [serTime, sA, ReductionDsl.Ty.wordEnc, List.length_singleton]
      have := le_max_left (2 * (π.length : Int) + 5 - β) (2 * π.length + 5 - β + sA β t (π.length + 1))
      push_cast; omega
  | .opt t, some a, π => by
      have := navCode_len π; have ih := serTime_le_sA hw hβ t a (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [serTime, sA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (2 * (π.length : Int) + 5 - β) (2 * π.length + 5 - β + sA β t (π.length + 1))
      push_cast at ih ⊢; nlinarith
  | .sum t u, .inl a, π => by
      have := navCode_len π; have ih := serTime_le_sA hw hβ t a (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [serTime, sA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_left (sA β t (π.length + 1)) (sA β u (π.length + 1)); push_cast at ih ⊢; nlinarith
  | .sum t u, .inr c, π => by
      have := navCode_len π; have ih := serTime_le_sA hw hβ u c (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [serTime, sA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (sA β t (π.length + 1)) (sA β u (π.length + 1)); push_cast at ih ⊢; nlinarith
  | .prod t u, v, π => by
      have ih1 := serTime_le_sA hw hβ t v.1 (π ++ [false]); have ih2 := serTime_le_sA hw hβ u v.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [serTime, sA, ReductionDsl.Ty.wordEnc, List.length_append]; push_cast at ih1 ih2 ⊢; nlinarith
  | .list _, _, _ | .tbl _, _, _ => by simp only [serTime, sA]; push_cast; positivity

theorem serLen_le_lA {w : Nat} (hw : 0 < w) {βL : Nat} (hβL : 1 ≤ βL) :
    ∀ (t : Ty S) (v : t.denote), (serLen w t v : Int) ≤ lA βL t + βL * (t.wordEnc w v).length
  | .unit, _ | .bool, _ => by simp only [serLen, lA, ReductionDsl.Ty.wordEnc]; simp
  | .nat, n => by
      simp only [serLen, lA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have : (0 : Int) ≤ βL * (MainSecurity.packBits w (MainSecurity.natToBits n)).length := by positivity
      push_cast; nlinarith
  | .base b, v => by
      rw [wordEnc_base_length hw]; simp only [serLen, lA]
      have h1 : (1 : Int) * (1 + wordsFor w (sEnc b v).length) ≤ βL * (1 + wordsFor w (sEnc b v).length) :=
        Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hβL) (by positivity)
      push_cast at h1 ⊢; nlinarith
  | .opt t, none => by
      simp only [serLen, lA, ReductionDsl.Ty.wordEnc, List.length_singleton]
      have := le_max_left (1 - (βL : Int)) (1 - βL + lA βL t); push_cast; omega
  | .opt t, some a => by
      have ih := serLen_le_lA hw hβL t a; simp only [serLen, lA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (1 - (βL : Int)) (1 - βL + lA βL t); push_cast at ih ⊢; nlinarith
  | .sum t u, .inl a => by
      have ih := serLen_le_lA hw hβL t a; simp only [serLen, lA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_left (lA βL t) (lA βL u); push_cast at ih ⊢; nlinarith
  | .sum t u, .inr c => by
      have ih := serLen_le_lA hw hβL u c; simp only [serLen, lA, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (lA βL t) (lA βL u); push_cast at ih ⊢; nlinarith
  | .prod t u, v => by
      have ih1 := serLen_le_lA hw hβL t v.1; have ih2 := serLen_le_lA hw hβL u v.2
      simp only [serLen, lA, ReductionDsl.Ty.wordEnc, List.length_append]; push_cast at ih1 ih2 ⊢; nlinarith
  | .list _, _ | .tbl _, _ => by simp only [serLen, lA]; push_cast; positivity

/-- Sum over list elements of a per-element bound `f a ≤ β · |g a|`. -/
theorem sum_le_flatMap {α : Type} (f : α → Nat) (g : α → List Nat) (β : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ β * (g a).length) →
      (l.map f).sum ≤ β * (l.flatMap g).length
  | [], _ => by simp
  | a :: l, h => by
      have h1 := h a (by simp); have ih := sum_le_flatMap f g β l (fun b hb => h b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.mul_add]; omega

theorem serTimeL_le_sAL {w : Nat} (hw : 0 < w) {β βL : Nat} (hβ : 7 ≤ β) :
    ∀ (t : Ty S) (v : t.denote) (π : List Bool), lOK β βL t = true →
      (serTimeL w t v π : Int) ≤ sAL β t π.length + β * (t.wordEnc w v).length
  | .unit, v, π, _ | .bool, v, π, _ | .nat, v, π, _ | .base _, v, π, _ | .tbl _, v, π, _ => by
      simpa only [serTimeL, sAL] using serTime_le_sA hw hβ _ v π
  | .opt t, none, π, _ => by
      have := navCode_len π; simp only [serTimeL, sAL, ReductionDsl.Ty.wordEnc, List.length_singleton]
      have := le_max_left (2 * (π.length : Int) + 5 - β) (2 * π.length + 5 - β + sAL β t (π.length + 1))
      push_cast; omega
  | .opt t, some a, π, hok => by
      have := navCode_len π; have ih := serTimeL_le_sAL hw hβ t a (π ++ [false]) hok
      simp only [List.length_append, List.length_singleton] at ih
      simp only [serTimeL, sAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (2 * (π.length : Int) + 5 - β) (2 * π.length + 5 - β + sAL β t (π.length + 1))
      push_cast at ih ⊢; nlinarith
  | .sum t u, .inl a, π, hok => by
      simp only [lOK, Bool.and_eq_true] at hok; have := navCode_len π
      have ih := serTimeL_le_sAL hw hβ t a (π ++ [true]) hok.1
      simp only [List.length_append, List.length_singleton] at ih
      simp only [serTimeL, sAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_left (sAL β t (π.length + 1)) (sAL β u (π.length + 1)); push_cast at ih ⊢; nlinarith
  | .sum t u, .inr c, π, hok => by
      simp only [lOK, Bool.and_eq_true] at hok; have := navCode_len π
      have ih := serTimeL_le_sAL hw hβ u c (π ++ [true]) hok.2
      simp only [List.length_append, List.length_singleton] at ih
      simp only [serTimeL, sAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (sAL β t (π.length + 1)) (sAL β u (π.length + 1)); push_cast at ih ⊢; nlinarith
  | .prod t u, v, π, hok => by
      simp only [lOK, Bool.and_eq_true] at hok
      have ih1 := serTimeL_le_sAL hw hβ t v.1 (π ++ [false]) hok.1
      have ih2 := serTimeL_le_sAL hw hβ u v.2 (π ++ [true]) hok.2
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [serTimeL, sAL, ReductionDsl.Ty.wordEnc, List.length_append]; push_cast at ih1 ih2 ⊢; nlinarith
  | .list t, l, π, hok => by
      simp only [lOK, Bool.and_eq_true, decide_eq_true_eq] at hok; have := navCode_len π
      have hs := sum_le_flatMap (fun a => serTime w t a [] + 6) (t.wordEnc w) β l fun a _ => by
        have h := serTime_le_sA hw hβ t a []; simp only [List.length_nil] at h; omega
      simp only [serTimeL, sAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have hs' : (((l.map fun a => serTime w t a [] + 6).sum : Nat) : Int) ≤
          β * ((l.flatMap (t.wordEnc w)).length : Nat) := by exact_mod_cast hs
      push_cast at hs' ⊢; nlinarith

theorem serLenL_le_lAL {w : Nat} (hw : 0 < w) {β βL : Nat} (hβL : 1 ≤ βL) :
    ∀ (t : Ty S) (v : t.denote), lOK β βL t = true →
      (serLenL w t v : Int) ≤ lAL βL t + βL * (t.wordEnc w v).length
  | .unit, v, _ | .bool, v, _ | .nat, v, _ | .base _, v, _ | .tbl _, v, _ => by
      simpa only [serLenL, lAL] using serLen_le_lA hw hβL _ v
  | .opt t, none, _ => by
      simp only [serLenL, lAL, ReductionDsl.Ty.wordEnc, List.length_singleton]
      have := le_max_left (1 - (βL : Int)) (1 - βL + lAL βL t); push_cast; omega
  | .opt t, some a, hok => by
      have ih := serLenL_le_lAL hw hβL t a hok; simp only [serLenL, lAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (1 - (βL : Int)) (1 - βL + lAL βL t); push_cast at ih ⊢; nlinarith
  | .sum t u, .inl a, hok => by
      simp only [lOK, Bool.and_eq_true] at hok; have ih := serLenL_le_lAL hw hβL t a hok.1
      simp only [serLenL, lAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_left (lAL βL t) (lAL βL u); push_cast at ih ⊢; nlinarith
  | .sum t u, .inr c, hok => by
      simp only [lOK, Bool.and_eq_true] at hok; have ih := serLenL_le_lAL hw hβL u c hok.2
      simp only [serLenL, lAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have := le_max_right (lAL βL t) (lAL βL u); push_cast at ih ⊢; nlinarith
  | .prod t u, v, hok => by
      simp only [lOK, Bool.and_eq_true] at hok
      have ih1 := serLenL_le_lAL hw hβL t v.1 hok.1; have ih2 := serLenL_le_lAL hw hβL u v.2 hok.2
      simp only [serLenL, lAL, ReductionDsl.Ty.wordEnc, List.length_append]; push_cast at ih1 ih2 ⊢; nlinarith
  | .list t, l, hok => by
      simp only [lOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hs := sum_le_flatMap (serLen w t) (t.wordEnc w) βL l fun a _ => by
        have h := serLen_le_lA hw hβL t a; omega
      simp only [serLenL, lAL, ReductionDsl.Ty.wordEnc, List.length_cons]
      have hs' : (((l.map (serLen w t)).sum : Nat) : Int) ≤
          βL * ((l.flatMap (t.wordEnc w)).length : Nat) := by exact_mod_cast hs
      push_cast at hs' ⊢; nlinarith

end Ser

/-! ## 3. Phase contracts -/

section Contracts

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Size-proportional deserializer fuel: `A + β · k + 7` (`A ≥ dA β t 0`, `k` = word bound). -/
@[expose] def szTD (A β k : Nat) : Nat := A + β * k + 7

/-- Size-proportional serializer fuel: `AT + AL + (β + βL) · k + 5`. -/
@[expose] def szTS (AT AL β βL k : Nat) : Nat := AT + AL + (β + βL) * k + 5

/-- **Deserializer contract**, guard `|wordEnc w v| ≤ k`. -/
theorem listPhaseCodec_desOK_sz {w tD tS : Nat} (hw : 0 < w) {t : Ty S} (hf : tyFlat t)
    (hno : t.NoTbl) {β A k : Nat} (hβ : 7 ≤ β) (hA : dA β t 0 ≤ A) (htD : szTD A β k ≤ tD)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((listPhaseCodec (S := S) w tD tS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((listPhaseCodec (S := S) w tD tS).desLen t) HB tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ (t.wordEnc w v).length ≤ k) := by
  refine DesIP.toDesOK (desValFlat w hw t) M p o HB tD hblk _ (fun bs v ⟨hin, hk⟩ => ?_)
  obtain ⟨he, hvf0, _⟩ := hin
  obtain ⟨hvflat, hvf, hl⟩ :=
    inWord_loose hw hno (P := Computational.Proofs.WordRAM.Compile.QueryCodec.ValFlat t)
      ⟨he, hvf0, valFlat_of_tyFlat t hf v⟩
  have htime := desTime_le_sz hw hβ t hA v hk
  have halloc := desAlloc_le_desTime w t v [] false
  unfold szTD at htD
  refine ⟨hvflat, hvf, hl, ?_, ?_⟩ <;> (dsimp only [desValFlat]; omega)

/-- `|wordEnc| ≤ K / w` from a bit-length bound `|wordCodec encoding| ≤ K`. -/
theorem wordEnc_length_le_div {w : Nat} (hw : 0 < w) (t : Ty S) (v : t.denote) {K : Nat}
    (hK : (@BitCodec.encode _ (t.wordCodec w) v).length ≤ K) :
    (t.wordEnc w v).length ≤ K / w := by
  have hmax : max w 1 = w := Nat.max_eq_left hw
  rw [encode_length, hmax] at hK
  exact (Nat.le_div_iff_mul_le hw).2 hK

/-- **Deserializer contract**, guard on the input bit length `|bs| ≤ K` (fuel at `K / w` words). -/
theorem listPhaseCodec_desOK_bits {w tD tS : Nat} (hw : 0 < w) {t : Ty S} (hf : tyFlat t)
    (hno : t.NoTbl) {β A K : Nat} (hβ : 7 ≤ β) (hA : dA β t 0 ≤ A)
    (htD : szTD A β (K / w) ≤ tD)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((listPhaseCodec (S := S) w tD tS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((listPhaseCodec (S := S) w tD tS).desLen t) HB tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ bs.length ≤ K) := by
  intro bs v ⟨hin, hK⟩
  have hk : (t.wordEnc w v).length ≤ K / w := by
    refine wordEnc_length_le_div hw t v ?_
    rw [← hin.1]; exact hK
  exact listPhaseCodec_desOK_sz hw hf hno hβ hA htD M p o HB hblk bs v ⟨hin, hk⟩

/-- **Serializer contract**, generic guard `P` with `P v → |wordEnc w v| ≤ k`. -/
theorem listPhaseCodec_serOKP_sz {w tD tS : Nat} (hw : 0 < w) {t : Ty S} (htl : tyLF t)
    {β βL AT AL k : Nat} (hβ : 7 ≤ β) (hβL : 1 ≤ βL) (hok : lOK β βL t = true)
    (hAT : sAL β t 0 ≤ AT) (hAL : lAL βL t ≤ AL) (htS : szTS AT AL β βL k ≤ tS)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat) (P : t.denote → Prop)
    (hk : ∀ v, P v → (t.wordEnc w v).length ≤ k)
    (hblk : BlockAt p o ((listPhaseCodec (S := S) w tD tS).ser t o)) :
    CompileSim.SerOKP (spec := spec) w M sEnc p o ((listPhaseCodec (S := S) w tD tS).serLen t)
      HB Hmax tS t P (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) := by
  refine serPhaseWrap_serOKP_list (spec := spec) hw t htl M p o HB Hmax tS hblk P
    (AT + β * k + 5) (AL + βL * k) (by unfold szTS at htS; rw [Nat.add_mul] at htS; omega) ?_
  intro v _ hP _
  have hkv := hk v hP
  have h1 := serTimeL_le_sAL hw hβ t v [] hok
  have h2 := serLenL_le_lAL (β := β) hw hβL t v hok
  simp only [List.length_nil] at h1
  have e1 : (β : Int) * (t.wordEnc w v).length ≤ β * k :=
    Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hkv) (by positivity)
  have e2 : (βL : Int) * (t.wordEnc w v).length ≤ βL * k :=
    Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hkv) (by positivity)
  constructor
  · have : (serLenL w t v : Int) ≤ AL + βL * k := by omega
    exact_mod_cast this
  · have : (serTimeL w t v [] : Int) + 5 ≤ AT + β * k + 5 := by omega
    exact_mod_cast this

/-- **Serializer contract**, guard on the output bit length `|wordCodec encoding| ≤ K`. -/
theorem listPhaseCodec_serOKP_bits {w tD tS : Nat} (hw : 0 < w) {t : Ty S} (htl : tyLF t)
    {β βL AT AL K : Nat} (hβ : 7 ≤ β) (hβL : 1 ≤ βL) (hok : lOK β βL t = true)
    (hAT : sAL β t 0 ≤ AT) (hAL : lAL βL t ≤ AL) (htS : szTS AT AL β βL (K / w) ≤ tS)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (hblk : BlockAt p o ((listPhaseCodec (S := S) w tD tS).ser t o)) :
    CompileSim.SerOKP (spec := spec) w M sEnc p o ((listPhaseCodec (S := S) w tD tS).serLen t)
      HB Hmax tS t (fun v => (@BitCodec.encode _ (t.wordCodec w) v).length ≤ K)
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  listPhaseCodec_serOKP_sz hw htl hβ hβL hok hAT hAL htS M p o HB Hmax _
    (fun v hv => wordEnc_length_le_div hw t v hv) hblk

end Contracts

end Computational.Proofs.WordRAM.Compile.SharpCodec
