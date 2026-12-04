/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import

/-!
# `MacroSpec` instance for the word-codec macro table `opMacros`

**Not trusted.**

For any `O : Ops S` over a signature with a lawful `[SigCodec S]`, table-free op types, and an
injective op-id map `idE` / `decE`, every op `o` gets a concrete `MacroSpec w (opMacros w O idE
decE) sEnc o` (`wordMacroSpec`):

* serializer / deserializer: the salvaged total word (de)serializers `serNoTbl` / `desNoTbl` of
  `MacroWord.OpNonFlat`, adapted to the generic `MacroExtIface` contract (`SerI.toExt`,
  `DesI.toExt`, both definitional) with images `ImgD = ImgC = Ty.LooseWordEnc w`;
* macro id `idE o`, result bits `(O.cod o).wordCodec w`'s encoding.

Leaf hypothesis (`LeafIO S`): every leaf encoding has at most `768 * S.io b v` bits and
`1 ≤ S.io b v`. With `64 ≤ w` (`macroW0`) a leaf then takes at most `12 * io` payload words.

Linear bounds (`n = tyNodes t`, `io = t.io v`):
* `serNoTbl_words_le`: `words ≤ 13 * io`; `wordEnc_le`: `(t.wordEnc w v).length ≤ 13 * io`;
* `serNoTbl_time_le`: `time ≤ FS n * io`, `FS n = 2 n² + 30 n + 91`;
* `desNoTbl_time_alloc_le`: `time + alloc ≤ FD n * io`, `FD n = 2 n² + 34 n + 104`.

**Headline** (`wordMacroSpec_opX_le`): if every op type has at most `Kn` nodes,
`macroOpX ≤ (4 Kn² + 68 Kn + 245) * (O.honestCost o x + 1)`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros wordsFor packBits natToBits wordBits)
open ReductionDsl (Sig Ty Ops SigCodec bits opMacros)

namespace Computational.Proofs.WordRAM.Compile.MacroWordSpec

open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes natToBits_length_le
  SigCodec.Lawful)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_encode
  looseWordEnc_wordEnc wFits_of_valFitsW opMacros_run opMacros_cost)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serLen)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desAlloc)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (serFlat desFlat)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (serProd serOpt serSum serOptWords
  serOptTime serSumWords serSumTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (serList serListWords serListTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProd desOpt desSum desProdAlloc
  desProdTime desOptAlloc desOptTime desSumAlloc desSumTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesList (desList desListAlloc desListTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat (serNoTbl desNoTbl serNoTbl_stk_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb (wordsFor_mono wordsFor_mul_small
  length_flatMap_eq_sum_map serB_flat desB_flat)
open Computational.Proofs.WordRAM.Compile.MacroExt (MacroSpec macroW0 macroOpX
  macroOpX_le_honestCost)

variable {S : Sig}

/-! ## 1. Adapters to the generic interface -/

/-- A salvaged word serializer is a generic `MacroExtIface.SerI` with image `Ty.LooseWordEnc w`. -/
@[expose] def SerI.toExt [SigCodec S] {w : Nat} {t : Ty S} (s : MacroWord.OpIface.SerI w t) :
    MacroExtIface.SerI w sEnc t (t.LooseWordEnc w) where
  code := s.code
  len := s.len
  code_length := s.code_length
  qfree := s.qfree
  stk := s.stk
  words := s.words
  time := s.time
  ok := s.ok

/-- A salvaged word deserializer is a generic `MacroExtIface.DesI` with image
`Ty.LooseWordEnc w`. -/
@[expose] def DesI.toExt [SigCodec S] {w : Nat} {t : Ty S} (d : MacroWord.OpIface.DesI w t) :
    MacroExtIface.DesI w sEnc t (t.LooseWordEnc w) where
  code := d.code
  len := d.len
  code_length := d.code_length
  qfree := d.qfree
  alloc := d.alloc
  time := d.time
  ok := d.ok

/-! ## 2. Arithmetic helpers -/

theorem sum_map_le_mul {α : Type} (f g : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ c * g x) → (l.map f).sum ≤ c * (l.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_mul f g c xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega

theorem sum_map_add_le_mul {α : Type} (f g h : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x + g x ≤ c * h x) →
      (l.map f).sum + (l.map g).sum ≤ c * (l.map h).sum
  | [], _ => by simp
  | x :: xs, H => by
      have hx := H x List.mem_cons_self
      have hxs := sum_map_add_le_mul f g h c xs (fun y hy => H y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega

theorem comb1 {F T c x : Nat} (hc : c ≤ F) (hT : T ≤ F * x) : c + T ≤ F * (1 + x) := by
  rw [Nat.mul_add, Nat.mul_one]; omega

theorem comb2 {F T1 T2 c x y : Nat} (hc : c ≤ F) (h1 : T1 ≤ F * x) (h2 : T2 ≤ F * y) :
    c + T1 + T2 ≤ F * (1 + x + y) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega

theorem lift {F F' T x : Nat} (hF : F ≤ F') (h : T ≤ F * x) : T ≤ F' * x :=
  h.trans (Nat.mul_le_mul_right x hF)

/-- Serializer time coefficient: `FS n = 2 n² + 30 n + 91`. -/
@[expose] def FS (n : Nat) : Nat := 2 * (n * n) + 30 * n + 91

/-- Deserializer time + allocation coefficient: `FD n = 2 n² + 34 n + 104`. -/
@[expose] def FD (n : Nat) : Nat := 2 * (n * n) + 34 * n + 104

theorem FS_mono {a b : Nat} (h : a ≤ b) : FS a ≤ FS b := by
  unfold FS; have := Nat.mul_le_mul h h; omega

theorem FD_mono {a b : Nat} (h : a ≤ b) : FD a ≤ FD b := by
  unfold FD; have := Nat.mul_le_mul h h; omega

theorem FS_ge (n : Nat) : 91 ≤ FS n := by unfold FS; omega

theorem FD_ge (n : Nat) : 104 ≤ FD n := by unfold FD; omega

theorem FS_succ (n : Nat) : FS n + 32 ≤ FS (n + 1) := by
  unfold FS; have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
  omega

theorem FD_succ (n : Nat) : FD n + 36 ≤ FD (n + 1) := by
  unfold FD; have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
  omega

theorem FS_add_le_FD (n : Nat) : FS n + 2 * n ≤ FD n := by unfold FS FD; omega

/-! ## 3. Leaf hypothesis and linear word bounds -/

/-- **Leaf hypothesis**: every leaf encoding has at most `768 * io` bits (three bits per I/O bit,
in 256-bit units) and every leaf has I/O size at least `1`. -/
structure LeafIO (S : Sig) [SigCodec S] : Prop where
  len_le : ∀ (b : S.Base) (v : S.den b), ((SigCodec.codec b).encode v).length ≤ 768 * S.io b v
  pos : ∀ (b : S.Base) (v : S.den b), 1 ≤ S.io b v

section Bounds

variable [SigCodec S] {w : Nat}

theorem io_pos (hL : LeafIO S) : ∀ (t : Ty S), t.NoTbl → ∀ v : t.denote, 1 ≤ t.io v
  | .base b, _, v => hL.pos b v
  | .unit, _, _ => le_rfl
  | .bool, _, _ => le_rfl
  | .nat, _, _ => by simp only [Ty.io]; omega
  | .opt _, _, none => le_rfl
  | .opt _, _, some _ => by simp only [Ty.io]; omega
  | .prod _ _, _, _ => by simp only [Ty.io]; omega
  | .sum _ _, _, .inl _ => by simp only [Ty.io]; omega
  | .sum _ _, _, .inr _ => by simp only [Ty.io]; omega
  | .list _, _, _ => by simp only [Ty.io]; omega
  | .tbl _, h, _ => h.elim

theorem leaf_words_le (hw : 64 ≤ w) (hL : LeafIO S) (b : S.Base) (v : S.den b) :
    wordsFor w ((SigCodec.codec b).encode v).length ≤ 12 * S.io b v := by
  have h := hL.len_le b v
  exact (wordsFor_mono (by omega :
    ((SigCodec.codec b).encode v).length ≤ 64 * (12 * S.io b v))).trans (wordsFor_mul_small hw)

theorem serLen_le (hw : 64 ≤ w) (hL : LeafIO S) :
    ∀ (t : Ty S) (v : t.denote), serLen w t v ≤ 13 * t.io v
  | .base b, v => by
      have := leaf_words_le hw hL b v; have := hL.pos b v
      simp only [serLen, sEnc, Ty.io]; omega
  | .unit, _ => by simp [serLen]
  | .bool, _ => by simp only [serLen, Ty.io]; omega
  | .nat, _ => by simp only [serLen, Ty.io]; omega
  | .opt _, none => by simp only [serLen, Ty.io]; omega
  | .opt t, some a => by
      have := serLen_le hw hL t a; simp only [serLen, Ty.io]; omega
  | .prod t u, v => by
      have := serLen_le hw hL t v.1; have := serLen_le hw hL u v.2
      simp only [serLen, Ty.io]; omega
  | .sum t _, .inl a => by
      have := serLen_le hw hL t a; simp only [serLen, Ty.io]; omega
  | .sum _ u, .inr b => by
      have := serLen_le hw hL u b; simp only [serLen, Ty.io]; omega
  | .list _, _ => by simp [serLen]
  | .tbl _, _ => by simp [serLen]

theorem desAlloc_le (hw : 64 ≤ w) (hL : LeafIO S) :
    ∀ (t : Ty S) (v : t.denote), desAlloc w t v ≤ 13 * t.io v
  | .base b, v => by
      have := leaf_words_le hw hL b v; have := hL.pos b v
      simp only [desAlloc, sEnc, Ty.io]; omega
  | .unit, _ => by simp [desAlloc]
  | .bool, _ => by simp [desAlloc]
  | .nat, _ => by simp [desAlloc]
  | .opt _, none => by simp [desAlloc]
  | .opt t, some a => by
      have := desAlloc_le hw hL t a; simp only [desAlloc, Ty.io]; omega
  | .prod t u, v => by
      have := desAlloc_le hw hL t v.1; have := desAlloc_le hw hL u v.2
      simp only [desAlloc, Ty.io]; omega
  | .sum t _, .inl a => by
      have := desAlloc_le hw hL t a; simp only [desAlloc, Ty.io]; omega
  | .sum _ u, .inr b => by
      have := desAlloc_le hw hL u b; simp only [desAlloc, Ty.io]; omega
  | .list _, _ => by simp [desAlloc]
  | .tbl _, _ => by simp [desAlloc]

/-- **Word-encoding length is linear in `io`** (`64 ≤ w`). -/
theorem wordEnc_le (hw : 64 ≤ w) (hL : LeafIO S) :
    ∀ (t : Ty S) (v : t.denote), (t.wordEnc w v).length ≤ 13 * t.io v
  | .base b, v => by
      have := leaf_words_le hw hL b v; have := hL.pos b v
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length (by omega : 0 < w),
        Ty.io]
      omega
  | .unit, _ => by simp [ReductionDsl.Ty.wordEnc]
  | .bool, _ => by simp only [ReductionDsl.Ty.wordEnc, Ty.io, List.length_singleton]; omega
  | .nat, n => by
      have h1 := natToBits_length_le n
      have h2 : wordsFor w (natToBits n).length ≤ 4 * (bits n / 256 + 1) :=
        (wordsFor_mono (by omega :
          (natToBits n).length ≤ 64 * (4 * (bits n / 256 + 1)))).trans (wordsFor_mul_small hw)
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length (by omega : 0 < w),
        Ty.io]
      omega
  | .opt _, none => by simp only [ReductionDsl.Ty.wordEnc, Ty.io, List.length_singleton]; omega
  | .opt t, some a => by
      have := wordEnc_le hw hL t a
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, Ty.io]; omega
  | .prod t u, v => by
      have := wordEnc_le hw hL t v.1; have := wordEnc_le hw hL u v.2
      simp only [ReductionDsl.Ty.wordEnc, List.length_append, Ty.io]; omega
  | .sum t _, .inl a => by
      have := wordEnc_le hw hL t a
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, Ty.io]; omega
  | .sum _ u, .inr b => by
      have := wordEnc_le hw hL u b
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, Ty.io]; omega
  | .list t, l => by
      have hs := sum_map_le_mul (fun a => (t.wordEnc w a).length) t.io 13 l
        (fun a _ => wordEnc_le hw hL t a)
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, length_flatMap_eq_sum_map, Ty.io]
      omega
  | .tbl _, _ => by simp [ReductionDsl.Ty.wordEnc]

/-- Output words of the macro on a fitting result: at most `13 * io`. -/
theorem outW_le (hw : 64 ≤ w) (hL : LeafIO S) (t : Ty S) (y : t.denote)
    (hy : ValFitsW w sEnc t y) :
    (packBits w (@BitCodec.encode _ (t.wordCodec w) y)).length ≤ 13 * t.io y := by
  have hm : max w 1 = w := by omega
  have hf : t.WFits w y := wFits_of_valFitsW (by omega) t y hy
  have he := packBits_encode w t y (by rw [hm]; exact hf)
  rw [hm] at he
  rw [he]
  exact wordEnc_le hw hL t y

/-- Output words of the macro on **any** result (no fit premise): the bit encoding is word-aligned
(`|wordEnc| * w` bits), so `packBits` returns exactly `|wordEnc|` words. -/
theorem outW_le_any (hw : 64 ≤ w) (hL : LeafIO S) (t : Ty S) (y : t.denote) :
    (packBits w (@BitCodec.encode _ (t.wordCodec w) y)).length ≤ 13 * t.io y := by
  have hm : max w 1 = w := by omega
  rw [packBits_length (by omega)]
  show wordsFor w ((t.wordEnc (max w 1) y).flatMap (wordBits (max w 1))).length ≤ _
  rw [hm, Computational.Proofs.WordRAM.DslWordCodecProofs.flatMap_wordBits_length, Nat.mul_comm]
  exact (wordsFor_mul_small le_rfl).trans (wordEnc_le hw hL t y)

/-! ## 4. Linear bounds of `serNoTbl` / `desNoTbl` -/

theorem serNoTbl_words_le (hw : 64 ≤ w) (hL : LeafIO S) (hw0 : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl) (v : t.denote),
      (serNoTbl w hw0 t ht).words v ≤ 13 * t.io v
  | .base _, _, v => serLen_le hw hL _ v
  | .unit, _, v => serLen_le hw hL _ v
  | .bool, _, v => serLen_le hw hL _ v
  | .nat, _, v => serLen_le hw hL _ v
  | .opt t, ht, v => by
      by_cases hf : tyFlat (Ty.opt t)
      · simp only [serNoTbl, hf, ↓reduceDIte]; exact serLen_le hw hL _ v
      · simp only [serNoTbl, hf, ↓reduceDIte]
        cases v with
        | none => simp only [serOpt, serOptWords, Ty.io]; omega
        | some a =>
            have := serNoTbl_words_le hw hL hw0 t ht a
            simp only [serOpt, serOptWords, Ty.io]; omega
  | .prod t u, ht, v => by
      by_cases hf : tyFlat (Ty.prod t u)
      · simp only [serNoTbl, hf, ↓reduceDIte]; exact serLen_le hw hL _ v
      · simp only [serNoTbl, hf, ↓reduceDIte]
        have := serNoTbl_words_le hw hL hw0 t ht.1 v.1
        have := serNoTbl_words_le hw hL hw0 u ht.2 v.2
        simp only [serProd, Ty.io]; omega
  | .sum t u, ht, v => by
      by_cases hf : tyFlat (Ty.sum t u)
      · simp only [serNoTbl, hf, ↓reduceDIte]; exact serLen_le hw hL _ v
      · simp only [serNoTbl, hf, ↓reduceDIte]
        cases v with
        | inl a =>
            have := serNoTbl_words_le hw hL hw0 t ht.1 a
            simp only [serSum, serSumWords, Ty.io]; omega
        | inr b =>
            have := serNoTbl_words_le hw hL hw0 u ht.2 b
            simp only [serSum, serSumWords, Ty.io]; omega
  | .list t, ht, l => by
      have hs := sum_map_le_mul (serNoTbl w hw0 t ht).words t.io 13 l
        (fun a _ => serNoTbl_words_le hw hL hw0 t ht a)
      simp only [serNoTbl, serList, serListWords, Ty.io]
      omega
  | .tbl _, ht, _ => ht.elim

theorem serFlat_time_le (hw : 64 ≤ w) (hL : LeafIO S) (hw0 : 0 < w) (t : Ty S) (ht : tyFlat t)
    (v : t.denote) (hio : 1 ≤ t.io v) :
    (serFlat w hw0 t ht).time v ≤ FS (tyNodes t) * t.io v := by
  have hT := (serB_flat hw0 t ht v le_rfl).2
  have hL13 := serLen_le hw hL t v
  have hP : tyNodes t * (2 * tyNodes t + 8) = 2 * (tyNodes t * tyNodes t) + 8 * tyNodes t := by
    ring
  have h1 : tyNodes t * (2 * tyNodes t + 8) + 91 ≤ FS (tyNodes t) := by unfold FS; omega
  have h2 := Nat.mul_le_mul_right (t.io v) h1
  have h3 : tyNodes t * (2 * tyNodes t + 8) ≤ tyNodes t * (2 * tyNodes t + 8) * t.io v :=
    Nat.le_mul_of_pos_right _ hio
  rw [Nat.add_mul] at h2
  omega

theorem desFlat_time_alloc_le (hw : 64 ≤ w) (hL : LeafIO S) (hw0 : 0 < w) (t : Ty S)
    (ht : tyFlat t) (v : t.denote) (hio : 1 ≤ t.io v) :
    (desFlat w hw0 t ht).time v + (desFlat w hw0 t ht).alloc v ≤ FD (tyNodes t) * t.io v := by
  have hT := (desB_flat hw0 t ht v le_rfl le_rfl).2.2
  have hA : (desFlat w hw0 t ht).alloc v = desAlloc w t v := rfl
  have hA13 := desAlloc_le hw hL t v
  have hP : tyNodes t * (2 * tyNodes t + 14) = 2 * (tyNodes t * tyNodes t) + 14 * tyNodes t := by
    ring
  have h1 : tyNodes t * (2 * tyNodes t + 14) + 104 ≤ FD (tyNodes t) := by unfold FD; omega
  have h2 := Nat.mul_le_mul_right (t.io v) h1
  have h3 : tyNodes t * (2 * tyNodes t + 14) ≤ tyNodes t * (2 * tyNodes t + 14) * t.io v :=
    Nat.le_mul_of_pos_right _ hio
  rw [Nat.add_mul] at h2
  omega

/-- **Serializer time is linear in `io`**: `time ≤ FS (tyNodes t) * io`. -/
theorem serNoTbl_time_le (hw : 64 ≤ w) (hL : LeafIO S) (hw0 : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl) (v : t.denote),
      (serNoTbl w hw0 t ht).time v ≤ FS (tyNodes t) * t.io v
  | .base b, ht, v => serFlat_time_le hw hL hw0 (Ty.base b) trivial v (io_pos hL (.base b) ht v)
  | .unit, ht, v => serFlat_time_le hw hL hw0 (Ty.unit : Ty S) trivial v (io_pos hL .unit ht v)
  | .bool, ht, v => serFlat_time_le hw hL hw0 (Ty.bool : Ty S) trivial v (io_pos hL .bool ht v)
  | .nat, ht, v => serFlat_time_le hw hL hw0 (Ty.nat : Ty S) trivial v (io_pos hL .nat ht v)
  | .opt t, ht, v => by
      by_cases hf : tyFlat (Ty.opt t)
      · simp only [serNoTbl, hf, ↓reduceDIte]
        exact serFlat_time_le hw hL hw0 _ hf v (io_pos hL (.opt t) ht v)
      · simp only [serNoTbl, hf, ↓reduceDIte]
        have h91 := FS_ge (tyNodes (Ty.opt t))
        cases v with
        | none => simp only [serOpt, serOptTime, Ty.io, tyNodes] at h91 ⊢; omega
        | some a =>
            have ih := serNoTbl_time_le hw hL hw0 t ht a
            have := comb1 (c := 6) (F := FS (tyNodes (Ty.opt t))) (by omega)
              (lift (FS_mono (by simp only [tyNodes]; omega)) ih)
            simp only [serOpt, serOptTime, Ty.io] at this ⊢; omega
  | .prod t u, ht, v => by
      by_cases hf : tyFlat (Ty.prod t u)
      · simp only [serNoTbl, hf, ↓reduceDIte]
        exact serFlat_time_le hw hL hw0 _ hf v (io_pos hL (.prod t u) ht v)
      · simp only [serNoTbl, hf, ↓reduceDIte]
        have h91 := FS_ge (tyNodes (Ty.prod t u))
        have ih1 := serNoTbl_time_le hw hL hw0 t ht.1 v.1
        have ih2 := serNoTbl_time_le hw hL hw0 u ht.2 v.2
        have := comb2 (c := 7) (F := FS (tyNodes (Ty.prod t u))) (by omega)
          (lift (FS_mono (by simp only [tyNodes]; omega)) ih1)
          (lift (FS_mono (by simp only [tyNodes]; omega)) ih2)
        simp only [serProd, Ty.io] at this ⊢; omega
  | .sum t u, ht, v => by
      by_cases hf : tyFlat (Ty.sum t u)
      · simp only [serNoTbl, hf, ↓reduceDIte]
        exact serFlat_time_le hw hL hw0 _ hf v (io_pos hL (.sum t u) ht v)
      · simp only [serNoTbl, hf, ↓reduceDIte]
        have h91 := FS_ge (tyNodes (Ty.sum t u))
        cases v with
        | inl a =>
            have ih := serNoTbl_time_le hw hL hw0 t ht.1 a
            have := comb1 (c := 7) (F := FS (tyNodes (Ty.sum t u))) (by omega)
              (lift (FS_mono (by simp only [tyNodes]; omega)) ih)
            simp only [serSum, serSumTime, Ty.io] at this ⊢; omega
        | inr b =>
            have ih := serNoTbl_time_le hw hL hw0 u ht.2 b
            have := comb1 (c := 7) (F := FS (tyNodes (Ty.sum t u))) (by omega)
              (lift (FS_mono (by simp only [tyNodes]; omega)) ih)
            simp only [serSum, serSumTime, Ty.io] at this ⊢; omega
  | .list t, ht, l => by
      have hs := sum_map_le_mul (fun a => (serNoTbl w hw0 t ht).time a + 14) t.io
        (FS (tyNodes t) + 14) l (fun a _ => by
          have ih := serNoTbl_time_le hw hL hw0 t ht a
          have hp := io_pos hL t ht a
          rw [Nat.add_mul]; omega)
      have := comb1 (c := 6) (x := (l.map t.io).sum) (FS_ge (tyNodes t + 1) |>.trans' (by omega))
        (lift (F := FS (tyNodes t) + 14) (by have := FS_succ (tyNodes t); omega) le_rfl)
      simp only [serNoTbl, serList, serListTime, Ty.io, tyNodes]
      omega

/-- **Deserializer time + allocation is linear in `io`**: `≤ FD (tyNodes t) * io`. -/
theorem desNoTbl_time_alloc_le (hw : 64 ≤ w) (hL : LeafIO S) (hw0 : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl) (v : t.denote),
      (desNoTbl w hw0 t ht).time v + (desNoTbl w hw0 t ht).alloc v ≤ FD (tyNodes t) * t.io v
  | .base b, ht, v => desFlat_time_alloc_le hw hL hw0 (Ty.base b) trivial v (io_pos hL (.base b) ht v)
  | .unit, ht, v => desFlat_time_alloc_le hw hL hw0 (Ty.unit : Ty S) trivial v (io_pos hL .unit ht v)
  | .bool, ht, v => desFlat_time_alloc_le hw hL hw0 (Ty.bool : Ty S) trivial v (io_pos hL .bool ht v)
  | .nat, ht, v => desFlat_time_alloc_le hw hL hw0 (Ty.nat : Ty S) trivial v (io_pos hL .nat ht v)
  | .opt t, ht, v => by
      by_cases hf : tyFlat (Ty.opt t)
      · simp only [desNoTbl, hf, ↓reduceDIte]
        exact desFlat_time_alloc_le hw hL hw0 _ hf v (io_pos hL (.opt t) ht v)
      · simp only [desNoTbl, hf, ↓reduceDIte]
        have h104 := FD_ge (tyNodes (Ty.opt t))
        cases v with
        | none => simp only [desOpt, desOptTime, desOptAlloc, Ty.io, tyNodes] at h104 ⊢; omega
        | some a =>
            have ih := desNoTbl_time_alloc_le hw hL hw0 t ht a
            have := comb1 (c := 13) (F := FD (tyNodes (Ty.opt t))) (by omega)
              (lift (FD_mono (by simp only [tyNodes]; omega)) ih)
            simp only [desOpt, desOptTime, desOptAlloc, Ty.io] at this ⊢; omega
  | .prod t u, ht, v => by
      by_cases hf : tyFlat (Ty.prod t u)
      · simp only [desNoTbl, hf, ↓reduceDIte]
        exact desFlat_time_alloc_le hw hL hw0 _ hf v (io_pos hL (.prod t u) ht v)
      · simp only [desNoTbl, hf, ↓reduceDIte]
        have h104 := FD_ge (tyNodes (Ty.prod t u))
        have ih1 := desNoTbl_time_alloc_le hw hL hw0 t ht.1 v.1
        have ih2 := desNoTbl_time_alloc_le hw hL hw0 u ht.2 v.2
        have := comb2 (c := 12) (F := FD (tyNodes (Ty.prod t u))) (by omega)
          (lift (FD_mono (by simp only [tyNodes]; omega)) ih1)
          (lift (FD_mono (by simp only [tyNodes]; omega)) ih2)
        simp only [desProd, desProdTime, desProdAlloc, Ty.io] at this ⊢; omega
  | .sum t u, ht, v => by
      by_cases hf : tyFlat (Ty.sum t u)
      · simp only [desNoTbl, hf, ↓reduceDIte]
        exact desFlat_time_alloc_le hw hL hw0 _ hf v (io_pos hL (.sum t u) ht v)
      · simp only [desNoTbl, hf, ↓reduceDIte]
        have h104 := FD_ge (tyNodes (Ty.sum t u))
        cases v with
        | inl a =>
            have ih := desNoTbl_time_alloc_le hw hL hw0 t ht.1 a
            have := comb1 (c := 16) (F := FD (tyNodes (Ty.sum t u))) (by omega)
              (lift (FD_mono (by simp only [tyNodes]; omega)) ih)
            simp only [desSum, desSumTime, desSumAlloc, Ty.io] at this ⊢; omega
        | inr b =>
            have ih := desNoTbl_time_alloc_le hw hL hw0 u ht.2 b
            have := comb1 (c := 16) (F := FD (tyNodes (Ty.sum t u))) (by omega)
              (lift (FD_mono (by simp only [tyNodes]; omega)) ih)
            simp only [desSum, desSumTime, desSumAlloc, Ty.io] at this ⊢; omega
  | .list t, ht, l => by
      have hs := sum_map_add_le_mul (fun a => (desNoTbl w hw0 t ht).time a + 16)
        (fun a => 4 + (desNoTbl w hw0 t ht).alloc a) t.io (FD (tyNodes t) + 20) l (fun a _ => by
          have ih := desNoTbl_time_alloc_le hw hL hw0 t ht a
          have hp := io_pos hL t ht a
          rw [Nat.add_mul]; omega)
      have := comb1 (c := 9) (x := (l.map t.io).sum) (FD_ge (tyNodes t + 1) |>.trans' (by omega))
        (lift (F := FD (tyNodes t) + 20) (by have := FD_succ (tyNodes t); omega) le_rfl)
      simp only [desNoTbl, desList, desListTime, desListAlloc, Ty.io, tyNodes]
      omega

end Bounds

/-! ## 5. The `MacroSpec` instance -/

section Inst

variable [SigCodec S] {O : Ops S}

/-- **`MacroSpec` for the word-codec macro table** `opMacros w O idE decE`. -/
@[expose] def wordMacroSpec (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (idE : O.Op → Nat) (decE : Nat → Option O.Op) (hdec : ∀ o, decE (idE o) = some o)
    (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl) (o : O.Op) :
    MacroSpec w (opMacros w O idE decE) sEnc o where
  ImgD := (O.dom o).LooseWordEnc w
  ImgC := (O.cod o).LooseWordEnc w
  ser := SerI.toExt (serNoTbl w (by unfold macroW0 at hw; omega) (O.dom o) (hno o).1)
  des := DesI.toExt (desNoTbl w (by unfold macroW0 at hw; omega) (O.cod o) (hno o).2)
  id := idE o
  resBits y := @BitCodec.encode _ ((O.cod o).wordCodec w) y
  cost_le := (opMacros_cost w O idE decE o (hdec o)).le
  run x ws hx hl := by
    have h64 : 64 ≤ w := hw
    have hm : max w 1 = w := by omega
    have hf : (O.dom o).WFits w x := wFits_of_valFitsW (by omega) _ x hx
    have h := opMacros_run w hS O idE decE o (hdec o) (hno o).1 x ws []
      (by rw [hm]; exact hf) (by rw [hm]; exact hl)
    rw [hm, List.append_nil] at h
    exact h
  img y hy := by
    have h64 : 64 ≤ w := hw
    have hm : max w 1 = w := by omega
    have hf : (O.cod o).WFits w y := wFits_of_valFitsW (by omega) _ y hy
    have he := packBits_encode w (O.cod o) y (by rw [hm]; exact hf)
    rw [hm] at he
    show (O.cod o).LooseWordEnc w y (packBits w (@BitCodec.encode _ ((O.cod o).wordCodec w) y))
    rw [he]
    exact looseWordEnc_wordEnc (by omega) _ (hno o).2 y
  words_le x hx hy := by
    have h64 : 64 ≤ w := hw
    have h1 := serNoTbl_words_le h64 hL (by omega) (O.dom o) (hno o).1 x
    have h2 := outW_le h64 hL (O.cod o) (O.eval o x) hy
    have e : O.ioW o x = (O.dom o).io x + (O.cod o).io (O.eval o x) := rfl
    have hK : opFitsK = 16 := rfl
    show (serNoTbl w _ (O.dom o) (hno o).1).words x +
      (packBits w (@BitCodec.encode _ ((O.cod o).wordCodec w) (O.eval o x))).length + 1 ≤
        opFitsK * (O.ioW o x + 1)
    rw [hK, e]
    omega
  w0_le := hw

/-- **Headline time bound** of the word-codec macro-call `.op`: if every op type has at most
`Kn` nodes, the extra time of one `.op o x` node is at most
`(4 Kn² + 68 Kn + 245) * (O.honestCost o x + 1)`. -/
theorem wordMacroSpec_opX_le (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S)
    (hL : LeafIO S) (idE : O.Op → Nat) (decE : Nat → Option O.Op)
    (hdec : ∀ o, decE (idE o) = some o) (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl)
    (Kn : Nat) (hKn : ∀ o, tyNodes (O.dom o) ≤ Kn ∧ tyNodes (O.cod o) ≤ Kn)
    (o : O.Op) (x : (O.dom o).denote) (hx : ValFitsW w sEnc (O.dom o) x)
    (hy : ValFitsW w sEnc (O.cod o) (O.eval o x)) :
    macroOpX (wordMacroSpec w hw hS hL idE decE hdec hno o) x ≤
      (4 * (Kn * Kn) + 68 * Kn + 245) * (O.honestCost o x + 1) := by
  have h64 : 64 ≤ w := hw
  have hw0 : 0 < w := by omega
  have e : O.ioW o x = (O.dom o).io x + (O.cod o).io (O.eval o x) := rfl
  have hiod := io_pos hL (O.dom o) (hno o).1 x
  -- serializer: time + stk ≤ FD Kn * (ioW + 1)
  have hser : (serNoTbl w hw0 (O.dom o) (hno o).1).time x +
      (serNoTbl w hw0 (O.dom o) (hno o).1).stk ≤ FD Kn * (O.ioW o x + 1) := by
    have ht := serNoTbl_time_le h64 hL hw0 (O.dom o) (hno o).1 x
    have hs := serNoTbl_stk_le w hw0 (O.dom o) (hno o).1
    have hn := (hKn o).1
    have h1 : 2 * tyNodes (O.dom o) ≤ 2 * tyNodes (O.dom o) * (O.dom o).io x :=
      Nat.le_mul_of_pos_right _ hiod
    have h2 : FS (tyNodes (O.dom o)) * (O.dom o).io x + 2 * tyNodes (O.dom o) * (O.dom o).io x ≤
        FD Kn * (O.dom o).io x := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ ((FS_add_le_FD _).trans (FD_mono hn))
    have h3 : FD Kn * (O.dom o).io x ≤ FD Kn * (O.ioW o x + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hdes : (desNoTbl w hw0 (O.cod o) (hno o).2).time (O.eval o x) +
      (desNoTbl w hw0 (O.cod o) (hno o).2).alloc (O.eval o x) ≤ FD Kn * (O.ioW o x + 1) := by
    have ht := desNoTbl_time_alloc_le h64 hL hw0 (O.cod o) (hno o).2 (O.eval o x)
    have h2 := lift (FD_mono (hKn o).2) ht
    have h3 : FD Kn * (O.cod o).io (O.eval o x) ≤ FD Kn * (O.ioW o x + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h := macroOpX_le_honestCost (wordMacroSpec w hw hS hL idE decE hdec hno o) x hx hy
    (FD Kn) hser hdes
  have hc : 2 * FD Kn + opFitsK + 21 = 4 * (Kn * Kn) + 68 * Kn + 245 := by
    unfold FD; show _ + 16 + 21 = _; omega
  rw [hc] at h
  exact h

/-- **Unconditional headline time bound** of the word-codec macro-call `.op`: the same factor as
`wordMacroSpec_opX_le`, with **no** `ValFitsW` premise on the operand or the result. The fit
premises of `MacroSpec.words_le` are only used for `outW`, and `outW_le_any` bounds it on every
result (the word codec is word-aligned). -/
theorem wordMacroSpec_opX_le_any (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S)
    (hL : LeafIO S) (idE : O.Op → Nat) (decE : Nat → Option O.Op)
    (hdec : ∀ o, decE (idE o) = some o) (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl)
    (Kn : Nat) (hKn : ∀ o, tyNodes (O.dom o) ≤ Kn ∧ tyNodes (O.cod o) ≤ Kn)
    (o : O.Op) (x : (O.dom o).denote) :
    macroOpX (wordMacroSpec w hw hS hL idE decE hdec hno o) x ≤
      (4 * (Kn * Kn) + 68 * Kn + 245) * (O.honestCost o x + 1) := by
  have h64 : 64 ≤ w := hw
  have hw0 : 0 < w := by omega
  have e : O.ioW o x = (O.dom o).io x + (O.cod o).io (O.eval o x) := rfl
  have hiod := io_pos hL (O.dom o) (hno o).1 x
  have hser : (serNoTbl w hw0 (O.dom o) (hno o).1).time x +
      (serNoTbl w hw0 (O.dom o) (hno o).1).stk ≤ FD Kn * (O.ioW o x + 1) := by
    have ht := serNoTbl_time_le h64 hL hw0 (O.dom o) (hno o).1 x
    have hs := serNoTbl_stk_le w hw0 (O.dom o) (hno o).1
    have hn := (hKn o).1
    have h1 : 2 * tyNodes (O.dom o) ≤ 2 * tyNodes (O.dom o) * (O.dom o).io x :=
      Nat.le_mul_of_pos_right _ hiod
    have h2 : FS (tyNodes (O.dom o)) * (O.dom o).io x + 2 * tyNodes (O.dom o) * (O.dom o).io x ≤
        FD Kn * (O.dom o).io x := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ ((FS_add_le_FD _).trans (FD_mono hn))
    have h3 : FD Kn * (O.dom o).io x ≤ FD Kn * (O.ioW o x + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hdes : (desNoTbl w hw0 (O.cod o) (hno o).2).time (O.eval o x) +
      (desNoTbl w hw0 (O.cod o) (hno o).2).alloc (O.eval o x) ≤ FD Kn * (O.ioW o x + 1) := by
    have ht := desNoTbl_time_alloc_le h64 hL hw0 (O.cod o) (hno o).2 (O.eval o x)
    have h2 := lift (FD_mono (hKn o).2) ht
    have h3 : FD Kn * (O.cod o).io (O.eval o x) ≤ FD Kn * (O.ioW o x + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 := serNoTbl_words_le h64 hL hw0 (O.dom o) (hno o).1 x
  have h2 := outW_le_any h64 hL (O.cod o) (O.eval o x)
  have hl : macroOpX (wordMacroSpec w hw hS hL idE decE hdec hno o) x =
      21 + (serNoTbl w hw0 (O.dom o) (hno o).1).time x +
        (desNoTbl w hw0 (O.cod o) (hno o).2).time (O.eval o x) +
        (serNoTbl w hw0 (O.dom o) (hno o).1).stk + (serNoTbl w hw0 (O.dom o) (hno o).1).words x +
        (packBits w (@BitCodec.encode _ ((O.cod o).wordCodec w) (O.eval o x))).length +
        (desNoTbl w hw0 (O.cod o) (hno o).2).alloc (O.eval o x) := rfl
  have hc : 4 * (Kn * Kn) + 68 * Kn + 245 = 2 * FD Kn + 37 := by unfold FD; omega
  have hio : O.ioW o x + 1 ≤ O.honestCost o x + 1 := by unfold Ops.honestCost; omega
  have key : macroOpX (wordMacroSpec w hw hS hL idE decE hdec hno o) x ≤
      2 * (FD Kn * (O.ioW o x + 1)) + 37 * (O.ioW o x + 1) := by
    rw [hl]; omega
  have e2 : (2 * FD Kn + 37) * (O.ioW o x + 1) =
      2 * (FD Kn * (O.ioW o x + 1)) + 37 * (O.ioW o x + 1) := by ring
  rw [hc]
  exact (key.trans e2.symm.le).trans (Nat.mul_le_mul_left _ hio)

end Inst

end Computational.Proofs.WordRAM.Compile.MacroWordSpec
