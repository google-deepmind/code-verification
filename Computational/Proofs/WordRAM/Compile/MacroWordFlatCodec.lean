/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# The flat `CodecCode` (`MacroWordFlatCodec`)

Untrusted. This file packages H7's flat blocks (`desCode t o [] false`, `serCode t o []`) as a
`CodecCode`, with uniform times `tD`, `tS` given as parameters.

* `flatCodec tD tS`: the codec code. `flatCodec_small` gives `CodecSmall` (via `codecSmall_flat`).
* `desAlloc_le_enc`, `serLen_le_enc`: allocated / written words are `≤ 2 · tyNodes t + |enc v|`,
  where `enc` is the structural codec `Ty.bitCodec` (word width `w ≥ 1`).
* `desTime_le_enc`, `serTime_le_enc`: so per-value times are `≤ nd (2 nd + c) + 7 (2 nd + n)` for
  `|enc v| ≤ n`, `tyNodes t ≤ nd`. `flatTD nd n`, `flatTS nd n` are these uniform caps, linear in
  `n` for fixed `nd` (the largest `tyNodes` among the wire types of the reduction).
* §4: analogous bounds against `Ty.wordEnc` / `Ty.wordCodec` (`desAlloc_le_wordEnc`,
  `serLen_le_wordEnc`, `desTime_le_wordCodec`, `serTime_le_wordCodec`) and carrier-free heap-window
  bounds (`serLen_le_repr`, `serTime_le_repr`, `flatReprTS`) from `Interface.Repr`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec

open _root_.MainSecurity (BitCodec wordsFor)
open _root_.ReductionDsl (Sig Ty SigCodec)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length encode_length)
open Computational.Proofs.WordRAM.Compile.Interface (Repr)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord (sp_desCode sp_serCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (serCode serSz serCode_length sEnc
  serLen serTime serTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode desAlloc desTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length
  desTime_le)

variable {S : Sig}

/-! ## 1. The codec code -/

/-! ## 2. Words from the wire length -/

theorem wordsFor_le {w : Nat} (hw : 0 < w) (n : Nat) : wordsFor w n ≤ n := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  simp only [wordsFor, Nat.add_one_ne_zero, ite_false]
  rcases n with _ | n'
  · simp
  · have e : (w' + 1) * (n' + 1) = w' * n' + w' + n' + 1 := by ring
    exact Nat.div_le_of_le_mul (by omega)

variable [SigCodec S]

/-! ## 3. Uniform time caps -/

/-- Uniform deserializer time cap for types with `≤ nd` nodes and wire length `≤ n`. -/
@[expose] def flatTD (nd n : Nat) : Nat := nd * (2 * nd + 14) + 7 * (2 * nd + n)

/-- Uniform serializer time cap for types with `≤ nd` nodes and wire length `≤ n`. -/
@[expose] def flatTS (nd n : Nat) : Nat := nd * (2 * nd + 8) + 7 * (2 * nd + n)

/-! ## 4. Word-codec (`wordEnc` / `wordCodec`) and heap-window (`Repr`) bounds -/

/-- Allocated words of `desCode` are bounded by `2 · tyNodes t + |wordEnc w v|`. -/
theorem desAlloc_le_wordEnc {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S) (v : t.denote), desAlloc w t v ≤ 2 * tyNodes t + (t.wordEnc w v).length
  | .base b, v => by
      simp [desAlloc, tyNodes, sEnc, ReductionDsl.Ty.wordEnc, packBits_length hw]
      omega
  | .unit, _ | .bool, _ | .nat, _ | .list _, _ | .tbl _, _ => by simp [desAlloc, tyNodes]
  | .opt _, none => by simp [desAlloc, tyNodes]
  | .opt t, some a => by
      have ih := desAlloc_le_wordEnc hw t a
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at ih ⊢
      omega
  | .prod t u, v => by
      have ih1 := desAlloc_le_wordEnc hw t v.1
      have ih2 := desAlloc_le_wordEnc hw u v.2
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_append] at ih1 ih2 ⊢
      omega
  | .sum t _, .inl a => by
      have ih := desAlloc_le_wordEnc hw t a
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at ih ⊢
      omega
  | .sum _ u, .inr c => by
      have ih := desAlloc_le_wordEnc hw u c
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at ih ⊢
      omega

theorem desAlloc_le_wordCodec {w : Nat} (hw : 0 < w) (t : Ty S) (v : t.denote) :
    desAlloc w t v ≤ 2 * tyNodes t + (@BitCodec.encode _ (t.wordCodec w) v).length := by
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have helen : (@BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc w v).length * w := by
    simpa [hmax] using encode_length w t v
  have hmul : (t.wordEnc w v).length ≤ (t.wordEnc w v).length * w :=
    Nat.le_mul_of_pos_right _ hw
  have h1 := desAlloc_le_wordEnc hw t v
  omega

theorem desTime_le_wordCodec {w : Nat} (hw : 0 < w) (t : Ty S) (v : t.denote)
    {nd n : Nat} (hnd : tyNodes t ≤ nd)
    (hn : (@BitCodec.encode _ (t.wordCodec w) v).length ≤ n) :
    desTime w t v [] false ≤ flatTD nd n := by
  have h1 := desTime_le w t v [] false
  have h2 := desAlloc_le_wordCodec hw t v
  have h3 : tyNodes t * (2 * tyNodes t + 14) ≤ nd * (2 * nd + 14) :=
    Nat.mul_le_mul hnd (by omega)
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h1
  unfold flatTD
  omega

/-- Carrier-free word bound from `Interface.Repr`: any represented value in `[hb, hp)` writes at
most `tyNodes t * (2 + (hp - hb))` words under `serCode` (handling arbitrary DAG sharing and
unbounded base carriers such as `List UInt8` or `.nat`). -/
theorem serLen_le_repr {w hb hp : Nat} {mem : Nat → Nat} :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w sEnc hb hp mem t v x → serLen w t v ≤ tyNodes t * (2 + (hp - hb))
  | .base b, v, x, hr => by
      have h1 : hb ≤ x := hr.2.2.2.1
      have h2 : x + 1 + wordsFor w (sEnc b v).length ≤ hp := hr.2.2.2.2.1
      simp only [serLen, tyNodes, Nat.one_mul]
      omega
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => by
      simp only [serLen, tyNodes]
      omega
  | .list t, _, _, _ | .tbl t, _, _, _ => by
      simp only [serLen]
      exact Nat.zero_le _
  | .opt t, none, _, _ => by
      simp only [serLen, tyNodes]
      nlinarith
  | .opt t, some a, x, hr => by
      have ih := serLen_le_repr t a (mem x) hr.2.2.2
      simp only [serLen, tyNodes]
      nlinarith
  | .prod t u, v, x, hr => by
      have ih1 := serLen_le_repr t v.1 (mem x) hr.2.2.2.1
      have ih2 := serLen_le_repr u v.2 (mem (x + 1)) hr.2.2.2.2
      simp only [serLen, tyNodes]
      nlinarith
  | .sum t u, .inl a, x, hr => by
      have ih := serLen_le_repr t a (mem (x + 1)) hr.2.2.2.2
      simp only [serLen, tyNodes]
      nlinarith
  | .sum t u, .inr c, x, hr => by
      have ih := serLen_le_repr u c (mem (x + 1)) hr.2.2.2.2
      simp only [serLen, tyNodes]
      nlinarith

/-- Uniform serializer time cap for types with `≤ nd` nodes on a heap window of `≤ m` words
(`m = Hmax - HB`), requiring no carrier wire-length bound on `t`. -/
@[expose] def flatReprTS (nd m : Nat) : Nat := nd * (2 * nd + 22) + 7 * nd * m

theorem serTime_le_repr {w hb hp : Nat} {mem : Nat → Nat} (t : Ty S) (v : t.denote) (x : Nat)
    (hr : Repr w sEnc hb hp mem t v x) {nd m : Nat} (hnd : tyNodes t ≤ nd) (hm : hp - hb ≤ m) :
    serTime w t v [] ≤ flatReprTS nd m := by
  have h1 := serTime_le w t v []
  have h2 := serLen_le_repr t v x hr
  have h3 : tyNodes t * (2 * tyNodes t + 8) ≤ nd * (2 * nd + 8) :=
    Nat.mul_le_mul hnd (by omega)
  have h4 : tyNodes t * (2 + (hp - hb)) ≤ nd * (2 + m) :=
    Nat.mul_le_mul hnd (by omega)
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h1
  unfold flatReprTS
  nlinarith

/-! ## 5. `Ty.Fits`-based word caps

Per-sort codec length `≤ K * (sz + 1)` (`SortLenLe K`) and `K ≤ k * w` give `≤ k * (B + 1)` words
per leaf of a value fitting `B`, hence `≤ tyNodes t * (2 + k * (B + 1))` words overall. -/

open Computational.Proofs.WordRAM.DslBitCodecProofs (tyAllBase SortLenLe)

/-- `wordsFor w n ≤ k * (B + 1)` for `n ≤ K * (B + 1)` and `K ≤ k * w`. -/
theorem wordsFor_le_fits {w K k n B : Nat} (hw : 0 < w) (hk : K ≤ k * w)
    (hn : n ≤ K * (B + 1)) : wordsFor w n ≤ k * (B + 1) := by
  have h1 : n ≤ k * (B + 1) * w :=
    hn.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hk) (by ring))
  have h2 : (n + w - 1) / w < k * (B + 1) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.add_mul, Nat.one_mul]
    omega
  simp only [wordsFor, Nat.pos_iff_ne_zero.mp hw, ite_false]
  omega

/-- Leaf words of a base value fitting `B`. -/
theorem leafWords_le_fits {w K k B : Nat} (hw : 0 < w) (hk : K ≤ k * w) {b : S.Base}
    (hK : SortLenLe K b) (v : S.den b) (hv : S.sz b v ≤ B) :
    wordsFor w (sEnc b v).length ≤ k * (B + 1) :=
  wordsFor_le_fits hw hk ((hK v).trans (Nat.mul_le_mul_left _ (by omega)))

/-- Written words of `serCode` for a value fitting `B`. -/
theorem serLen_le_fits {w K k B : Nat} (hw : 0 < w) (hk : K ≤ k * w) :
    ∀ (t : Ty S) (v : t.denote), tyAllBase (SortLenLe K) t → t.Fits B v →
      serLen w t v ≤ tyNodes t * (2 + k * (B + 1))
  | .base b, v, hK, hv => by
      have := leafWords_le_fits hw hk hK v hv
      simp only [serLen, tyNodes, Nat.one_mul]
      omega
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => by
      simp only [serLen, tyNodes]
      omega
  | .list t, _, _, _ | .tbl t, _, _, _ => by
      simp only [serLen]
      exact Nat.zero_le _
  | .opt t, none, _, _ => by
      simp only [serLen, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .opt t, some a, hK, hv => by
      have ih := serLen_le_fits hw hk t a hK hv
      simp only [serLen, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .prod t u, v, hK, hv => by
      have ih1 := serLen_le_fits hw hk t v.1 hK.1 hv.1
      have ih2 := serLen_le_fits hw hk u v.2 hK.2 hv.2
      simp only [serLen, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .sum t u, .inl a, hK, hv => by
      have ih := serLen_le_fits hw hk t a hK.1 hv
      simp only [serLen, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .sum t u, .inr c, hK, hv => by
      have ih := serLen_le_fits hw hk u c hK.2 hv
      simp only [serLen, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega

/-- Allocated words of `desCode` for a value fitting `B`. -/
theorem desAlloc_le_fits {w K k B : Nat} (hw : 0 < w) (hk : K ≤ k * w) :
    ∀ (t : Ty S) (v : t.denote), tyAllBase (SortLenLe K) t → t.Fits B v →
      desAlloc w t v ≤ tyNodes t * (2 + k * (B + 1))
  | .base b, v, hK, hv => by
      have := leafWords_le_fits hw hk hK v hv
      simp only [desAlloc, tyNodes, Nat.one_mul]
      omega
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .list _, _, _, _ | .tbl _, _, _, _ => by
      simp only [desAlloc]
      exact Nat.zero_le _
  | .opt t, none, _, _ => by
      simp only [desAlloc]
      exact Nat.zero_le _
  | .opt t, some a, hK, hv => by
      have ih := desAlloc_le_fits hw hk t a hK hv
      simp only [desAlloc, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .prod t u, v, hK, hv => by
      have ih1 := desAlloc_le_fits hw hk t v.1 hK.1 hv.1
      have ih2 := desAlloc_le_fits hw hk u v.2 hK.2 hv.2
      simp only [desAlloc, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .sum t u, .inl a, hK, hv => by
      have ih := desAlloc_le_fits hw hk t a hK.1 hv
      simp only [desAlloc, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
  | .sum t u, .inr c, hK, hv => by
      have ih := desAlloc_le_fits hw hk u c hK.2 hv
      simp only [desAlloc, tyNodes]
      have hD : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _
      generalize 2 + k * (B + 1) = D at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega

/-- Uniform deserializer time cap for types with `≤ nd` nodes and `≤ m` words per leaf. -/
@[expose] def flatFitsTD (nd m : Nat) : Nat := nd * (2 * nd + 14) + 7 * (nd * (2 + m))

/-- Deserializer time for a value fitting `B`: `≤ flatFitsTD nd (k * (B + 1))`. -/
theorem desTime_le_fits {w K k B nd : Nat} (hw : 0 < w) (hk : K ≤ k * w) (t : Ty S)
    (hK : tyAllBase (SortLenLe K) t) (v : t.denote) (hv : t.Fits B v) (hnd : tyNodes t ≤ nd) :
    desTime w t v [] false ≤ flatFitsTD nd (k * (B + 1)) := by
  have h1 := desTime_le w t v [] false
  have h2 := desAlloc_le_fits hw hk t v hK hv
  have h3 : tyNodes t * (2 * tyNodes t + 14) ≤ nd * (2 * nd + 14) :=
    Nat.mul_le_mul hnd (by omega)
  have h4 : tyNodes t * (2 + k * (B + 1)) ≤ nd * (2 + k * (B + 1)) := Nat.mul_le_mul_right _ hnd
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h1
  unfold flatFitsTD
  omega

end Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec
