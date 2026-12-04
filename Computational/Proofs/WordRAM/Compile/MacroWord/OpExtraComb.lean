/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.SerList  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesList  -- proof-setup: allow-public-import

/-!
# Compositional (de)serializer bound combinators (`OpExtraComb`)

**Not trusted.** Salvaged from `bf4b7760759` (`Compile/Templates/OpCall/OpExtraComb.lean`, without
the `OpCall.opExtra` master bound). Monotonicity, `wordsFor` scaling, and compositional upper-bound
predicates (`SerB`, `DesB`) across flat and non-flat serializers and deserializers.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec wordsFor packBits natToBits)
open ReductionDsl (Sig Ty Ops SigCodec bits)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb

open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes natToBits_length_le)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serLen serTime serTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desAlloc desTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desTime_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI DesI serFlat desFlat)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (serProd serOpt serSum
  serOptWords serOptTime serSumWords serSumTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (serList serListWords
  serListTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProd desOpt desSum
  desProdAlloc desProdTime desOptAlloc desOptTime desSumAlloc desSumTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesList (desList desListAlloc
  desListTime)

/-! ## 1. `wordsFor` and list-sum helpers -/

theorem sum_map_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le f c xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

theorem sum_map_le_of_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_of_le f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem wordsFor_zero_right (w : Nat) : wordsFor w 0 = 0 := by
  unfold wordsFor
  split
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem wordsFor_mono {w m n : Nat} (h : m ≤ n) : wordsFor w m ≤ wordsFor w n := by
  unfold wordsFor
  split
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

/-- `wordsFor w n` is antitone in the word width `w` for `0 < w₀ ≤ w`. -/
theorem wordsFor_anti {w0 w : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) (n : Nat) :
    wordsFor w n ≤ wordsFor w0 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wordsFor_zero_right]
  · unfold wordsFor
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
    let k := (n + w0 - 1) / w0
    have hmod : w0 * k + (n + w0 - 1) % w0 = n + w0 - 1 := Nat.div_add_mod (n + w0 - 1) w0
    have hlt : (n + w0 - 1) % w0 < w0 := Nat.mod_lt (n + w0 - 1) hw0
    have h1 : n ≤ w0 * k := by omega
    have h2 : w0 * k ≤ w * k := Nat.mul_le_mul_right k hw
    have h3 : (k + 1) * w = w * k + w := by ring
    change n + w - 1 < (k + 1) * w
    omega

/-- `wordsFor w (a + b) ≤ wordsFor w a + wordsFor w b`. -/
theorem wordsFor_add_le (w a b : Nat) : wordsFor w (a + b) ≤ wordsFor w a + wordsFor w b := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [wordsFor]
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [wordsFor_zero_right]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [wordsFor_zero_right]
      · unfold wordsFor
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
        let ka := (a + w - 1) / w
        let kb := (b + w - 1) / w
        have hma : w * ka + (a + w - 1) % w = a + w - 1 := Nat.div_add_mod (a + w - 1) w
        have hla : (a + w - 1) % w < w := Nat.mod_lt (a + w - 1) hw
        have hmb : w * kb + (b + w - 1) % w = b + w - 1 := Nat.div_add_mod (b + w - 1) w
        have hlb : (b + w - 1) % w < w := Nat.mod_lt (b + w - 1) hw
        have h1 : a ≤ w * ka := by omega
        have h2 : b ≤ w * kb := by omega
        have h3 : (ka + kb + 1) * w = w * ka + w * kb + w := by ring
        change a + b + w - 1 < (ka + kb + 1) * w
        omega

/-- If `c ≤ w`, then `c * k` bits fit in at most `k` words. -/
theorem wordsFor_mul_small {w c k : Nat} (hc : c ≤ w) : wordsFor w (c * k) ≤ k := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [wordsFor]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [wordsFor_zero_right]
    · unfold wordsFor
      rw [ite_eq_right (by omega)]
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
      have hck : c * k ≤ w * k := Nat.mul_le_mul_right k hc
      have h3 : (k + 1) * w = w * k + w := by ring
      change c * k + w - 1 < (k + 1) * w
      omega

/-- Overcharge identity: `wordsFor w n * w ≤ n + w`. -/
theorem wordsFor_mul_le (w n : Nat) : wordsFor w n * w ≤ n + w := by
  unfold wordsFor
  split
  · simp
  · exact (Nat.div_mul_le_self (n + w - 1) w).trans (by omega)

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-! ## 2. Antitonicity in word width `w` (`0 < w₀ ≤ w`) -/

section Antitone

variable {S : Sig} [SigCodec S]

theorem length_flatMap_eq_sum_map {α β : Type} (f : α → List β) :
    ∀ l : List α, (l.flatMap f).length = (l.map fun x => (f x).length).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        length_flatMap_eq_sum_map f xs]

theorem wordEnc_length_anti {w0 w : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) :
    ∀ (t : Ty S) (v : t.denote), (t.wordEnc w v).length ≤ (t.wordEnc w0 v).length
  | .base b, v => by
      dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
      rw [List.length_cons, List.length_cons, packBits_length (lt_of_lt_of_le hw0 hw),
        packBits_length hw0]
      exact Nat.add_le_add_right (wordsFor_anti hw0 hw _) 1
  | .unit, _ => le_rfl
  | .bool, _ => le_rfl
  | .nat, n => by
      dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
      rw [List.length_cons, List.length_cons, packBits_length (lt_of_lt_of_le hw0 hw),
        packBits_length hw0]
      exact Nat.add_le_add_right (wordsFor_anti hw0 hw _) 1
  | .opt _, none => le_rfl
  | .opt t, some a => by
      dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
      rw [List.length_cons, List.length_cons]
      exact Nat.add_le_add_right (wordEnc_length_anti hw0 hw t a) 1
  | .prod t u, v => by
      simp only [ReductionDsl.Ty.wordEnc, List.length_append]
      exact Nat.add_le_add (wordEnc_length_anti hw0 hw t v.1) (wordEnc_length_anti hw0 hw u v.2)
  | .sum t _, .inl a => by
      dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
      rw [List.length_cons, List.length_cons]
      exact Nat.add_le_add_right (wordEnc_length_anti hw0 hw t a) 1
  | .sum _ u, .inr b => by
      dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
      rw [List.length_cons, List.length_cons]
      exact Nat.add_le_add_right (wordEnc_length_anti hw0 hw u b) 1
  | .list t, l => by
      simp only [ReductionDsl.Ty.wordEnc, List.length_cons, length_flatMap_eq_sum_map]
      exact Nat.add_le_add_right
        (sum_map_le_of_le _ _ l (fun a _ => wordEnc_length_anti hw0 hw t a)) 1
  | .tbl _, _ => le_rfl

theorem serLen_anti {w0 w : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) :
    ∀ (t : Ty S) (v : t.denote), serLen w t v ≤ serLen w0 t v
  | .base b, v => by
      simp only [serLen]
      have := wordsFor_anti hw0 hw (sEnc b v).length
      omega
  | .unit, _ | .bool, _ | .nat, _ | .opt _, none | .list _, _ | .tbl _, _ => le_rfl
  | .opt t, some a => Nat.add_le_add_left (serLen_anti hw0 hw t a) 1
  | .prod t u, v => Nat.add_le_add (serLen_anti hw0 hw t v.1) (serLen_anti hw0 hw u v.2)
  | .sum t _, .inl a => Nat.add_le_add_left (serLen_anti hw0 hw t a) 1
  | .sum _ u, .inr b => Nat.add_le_add_left (serLen_anti hw0 hw u b) 1

theorem desAlloc_anti {w0 w : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) :
    ∀ (t : Ty S) (v : t.denote), desAlloc w t v ≤ desAlloc w0 t v
  | .base b, v => by
      simp only [desAlloc]
      have := wordsFor_anti hw0 hw (sEnc b v).length
      omega
  | .unit, _ | .bool, _ | .nat, _ | .opt _, none | .list _, _ | .tbl _, _ => le_rfl
  | .opt t, some a => Nat.add_le_add_left (desAlloc_anti hw0 hw t a) 1
  | .prod t u, v => by
      simp only [desAlloc]
      have h1 := desAlloc_anti hw0 hw t v.1
      have h2 := desAlloc_anti hw0 hw u v.2
      omega
  | .sum t _, .inl a => Nat.add_le_add_left (desAlloc_anti hw0 hw t a) 2
  | .sum _ u, .inr b => Nat.add_le_add_left (desAlloc_anti hw0 hw u b) 2

end Antitone

/-! ## 3. Compositional `SerB` / `DesB` bound predicates -/

section Combinators

variable {S : Sig} [SigCodec S]

/-- Upper bound on a serializer run on `v`: at most `N` words written and at most `TS` steps. -/
@[expose] def SerB {w : Nat} {t : Ty S} (ser : SerI w t) (v : t.denote) (N TS : Nat) : Prop :=
  ser.words v ≤ N ∧ ser.time v ≤ TS

/-- Upper bound on a codomain value `v`: `wordEnc` has at most `M` words, and `des` allocates at
most `AD` words in at most `TD` steps. -/
@[expose] def DesB (w : Nat) {t : Ty S} (des : DesI w t) (v : t.denote) (M AD TD : Nat) : Prop :=
  (t.wordEnc w v).length ≤ M ∧ des.alloc v ≤ AD ∧ des.time v ≤ TD

theorem SerB.mono {w : Nat} {t : Ty S} {ser : SerI w t} {v : t.denote} {N N' TS TS' : Nat}
    (h : SerB ser v N TS) (hN : N ≤ N') (hT : TS ≤ TS') : SerB ser v N' TS' :=
  ⟨h.1.trans hN, h.2.trans hT⟩

theorem DesB.mono {w : Nat} {t : Ty S} {des : DesI w t} {v : t.denote}
    {M M' AD AD' TD TD' : Nat} (h : DesB w des v M AD TD)
    (hM : M ≤ M') (hA : AD ≤ AD') (hT : TD ≤ TD') : DesB w des v M' AD' TD' :=
  ⟨h.1.trans hM, h.2.1.trans hA, h.2.2.trans hT⟩

/-! ### `Ty.wordEnc` structural bounds -/

theorem wordEnc_base_le {w B : Nat} (hw : 0 < w) (b : S.Base) (v : S.den b)
    (hB : ((SigCodec.codec b).encode v).length ≤ B) :
    ((Ty.base b).wordEnc w v).length ≤ 1 + wordsFor w B := by
  dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
  rw [List.length_cons, packBits_length hw]
  have := wordsFor_mono (w := w) hB
  omega

theorem wordEnc_nat_le_bits {w q : Nat} (hw : 0 < w) {n : Nat} (hn : n ≤ q) :
    ((Ty.nat : Ty S).wordEnc w n).length ≤ 1 + wordsFor w (bits q) := by
  dsimp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc]
  rw [List.length_cons, packBits_length hw]
  have h1 := natToBits_length_le n
  have h2 := bits_mono hn
  have h3 := wordsFor_mono (w := w) (h1.trans h2)
  omega

theorem wordEnc_opt_le {w M : Nat} {t : Ty S} (v : Option t.denote)
    (h : ∀ a, v = some a → (t.wordEnc w a).length ≤ M) :
    ((Ty.opt t).wordEnc w v).length ≤ 1 + M := by
  cases v with
  | none => simp [ReductionDsl.Ty.wordEnc]
  | some a =>
      have ha := h a rfl
      simp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons] at ha ⊢
      omega

theorem wordEnc_prod_le {w M1 M2 : Nat} {t u : Ty S} (v : t.denote × u.denote)
    (h1 : (t.wordEnc w v.1).length ≤ M1) (h2 : (u.wordEnc w v.2).length ≤ M2) :
    ((Ty.prod t u).wordEnc w v).length ≤ M1 + M2 := by
  simp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_append] at h1 h2 ⊢
  omega

theorem wordEnc_sum_le {w M : Nat} {t u : Ty S} (v : t.denote ⊕ u.denote)
    (hl : ∀ a, v = .inl a → (t.wordEnc w a).length ≤ M)
    (hr : ∀ b, v = .inr b → (u.wordEnc w b).length ≤ M) :
    ((Ty.sum t u).wordEnc w v).length ≤ 1 + M := by
  cases v with
  | inl a =>
      have ha := hl a rfl
      simp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons] at ha ⊢
      omega
  | inr b =>
      have hb := hr b rfl
      simp only [ReductionDsl.Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons] at hb ⊢
      omega

theorem wordEnc_list_le {w K M : Nat} {t : Ty S} (l : List t.denote)
    (hl : l.length ≤ K) (he : ∀ a ∈ l, (t.wordEnc w a).length ≤ M) :
    ((Ty.list t).wordEnc w l).length ≤ 1 + K * M := by
  simp only [ReductionDsl.Ty.wordEnc, List.length_cons, length_flatMap_eq_sum_map]
  have hs := sum_map_le (fun a => (ReductionDsl.Ty.wordEnc w t a).length) M l he
  have hm := Nat.mul_le_mul_right M hl
  omega

/-! ### Flat `SerB` / `DesB` rules -/

theorem serB_flat {w : Nat} (hw : 0 < w) (t : Ty S) (ht : tyFlat t) (v : t.denote)
    {N : Nat} (hN : serLen w t v ≤ N) :
    SerB (serFlat w hw t ht) v N (tyNodes t * (2 * tyNodes t + 8) + 7 * N) := by
  refine ⟨hN, ?_⟩
  have ht0 := serTime_le w t v []
  simp only [serFlat, List.length_nil, Nat.mul_zero, Nat.zero_add] at ht0 ⊢
  omega

theorem serB_flat_anti {w0 w : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) (t : Ty S) (ht : tyFlat t)
    (v : t.denote) {N : Nat} (hN : serLen w0 t v ≤ N) :
    SerB (serFlat w (lt_of_lt_of_le hw0 hw) t ht) v N
      (tyNodes t * (2 * tyNodes t + 8) + 7 * N) :=
  serB_flat (lt_of_lt_of_le hw0 hw) t ht v ((serLen_anti hw0 hw t v).trans hN)

theorem desB_flat {w : Nat} (hw : 0 < w) (t : Ty S) (ht : tyFlat t) (v : t.denote)
    {M AD : Nat} (hM : (t.wordEnc w v).length ≤ M) (hA : desAlloc w t v ≤ AD) :
    DesB w (desFlat w hw t ht) v M AD (tyNodes t * (2 * tyNodes t + 14) + 7 * AD) := by
  refine ⟨hM, hA, ?_⟩
  have ht0 := desTime_le w t v [] false
  simp only [desFlat, List.length_nil, Nat.mul_zero, Nat.zero_add] at ht0 ⊢
  omega

theorem desB_flat_anti {w0 w : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) (t : Ty S) (ht : tyFlat t)
    (v : t.denote) {M AD : Nat}
    (hM : (t.wordEnc w0 v).length ≤ M) (hA : desAlloc w0 t v ≤ AD) :
    DesB w (desFlat w (lt_of_lt_of_le hw0 hw) t ht) v M AD
      (tyNodes t * (2 * tyNodes t + 14) + 7 * AD) :=
  desB_flat (lt_of_lt_of_le hw0 hw) t ht v
    ((wordEnc_length_anti hw0 hw t v).trans hM)
    ((desAlloc_anti hw0 hw t v).trans hA)

theorem serB_base {w B : Nat} (hw : 0 < w) (b : S.Base) (v : S.den b)
    (hB : ((SigCodec.codec b).encode v).length ≤ B) :
    SerB (serFlat w hw (.base b) trivial) v (1 + wordsFor w B)
      (10 + 7 * (1 + wordsFor w B)) := by
  have hN : serLen w (.base b) v ≤ 1 + wordsFor w B := by
    simp only [serLen, sEnc]
    have := wordsFor_mono (w := w) hB
    omega
  simpa [tyNodes] using serB_flat hw (.base b) trivial v hN

theorem desB_base {w B : Nat} (hw : 0 < w) (b : S.Base) (v : S.den b)
    (hB : ((SigCodec.codec b).encode v).length ≤ B) :
    DesB w (desFlat w hw (.base b) trivial) v (1 + wordsFor w B) (1 + wordsFor w B)
      (16 + 7 * (1 + wordsFor w B)) := by
  have hM := wordEnc_base_le hw b v hB
  have hA : desAlloc w (.base b) v ≤ 1 + wordsFor w B := by
    simp only [desAlloc, sEnc]
    have := wordsFor_mono (w := w) hB
    omega
  simpa [tyNodes] using desB_flat hw (.base b) trivial v hM hA

theorem serB_base_anti {w0 w B : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) (b : S.Base) (v : S.den b)
    (hB : ((SigCodec.codec b).encode v).length ≤ B) :
    SerB (serFlat w (lt_of_lt_of_le hw0 hw) (.base b) trivial) v (1 + wordsFor w0 B)
      (10 + 7 * (1 + wordsFor w0 B)) := by
  have h0 := wordsFor_anti hw0 hw B
  exact (serB_base (lt_of_lt_of_le hw0 hw) b v hB).mono (by omega) (by omega)

theorem desB_base_anti {w0 w B : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) (b : S.Base) (v : S.den b)
    (hB : ((SigCodec.codec b).encode v).length ≤ B) :
    DesB w (desFlat w (lt_of_lt_of_le hw0 hw) (.base b) trivial) v
      (1 + wordsFor w0 B) (1 + wordsFor w0 B) (16 + 7 * (1 + wordsFor w0 B)) := by
  have h0 := wordsFor_anti hw0 hw B
  exact (desB_base (lt_of_lt_of_le hw0 hw) b v hB).mono (by omega) (by omega) (by omega)

theorem serB_bool {w : Nat} (hw : 0 < w) (v : Bool) :
    SerB (serFlat (S := S) w hw .bool trivial) v 1 17 := by
  simpa [tyNodes, serLen] using serB_flat (S := S) hw .bool trivial v le_rfl

theorem desB_bool {w : Nat} (hw : 0 < w) (v : Bool) :
    DesB w (desFlat (S := S) w hw .bool trivial) v 1 0 16 := by
  simpa [tyNodes, ReductionDsl.Ty.wordEnc, desAlloc] using
    desB_flat (S := S) hw .bool trivial v le_rfl le_rfl

theorem serB_nat {w : Nat} (hw : 0 < w) (v : Nat) :
    SerB (serFlat (S := S) w hw .nat trivial) v 2 24 := by
  simpa [tyNodes, serLen] using serB_flat (S := S) hw .nat trivial v le_rfl

theorem desB_nat {w q : Nat} (hw : 0 < w) {v : Nat} (hv : v ≤ q) :
    DesB w (desFlat (S := S) w hw .nat trivial) v (1 + wordsFor w (bits q)) 0 16 := by
  simpa [tyNodes, desAlloc] using
    desB_flat (S := S) hw .nat trivial v (wordEnc_nat_le_bits hw hv) le_rfl

theorem desB_nat_anti {w0 w q : Nat} (hw0 : 0 < w0) (hw : w0 ≤ w) {v : Nat} (hv : v ≤ q) :
    DesB w (desFlat (S := S) w (lt_of_lt_of_le hw0 hw) .nat trivial) v
      (1 + wordsFor w0 (bits q)) 0 16 := by
  have h0 := wordsFor_anti hw0 hw (bits q)
  exact (desB_nat (S := S) (lt_of_lt_of_le hw0 hw) hv).mono (by omega) le_rfl le_rfl

/-! ### Composite `SerB` / `DesB` rules -/

theorem serB_prod {w : Nat} {t u : Ty S} {A : SerI w t} {B : SerI w u}
    {v : t.denote × u.denote} {N1 T1 N2 T2 : Nat}
    (h1 : SerB A v.1 N1 T1) (h2 : SerB B v.2 N2 T2) :
    SerB (serProd A B) v (N1 + N2) (7 + T1 + T2) := by
  obtain ⟨w1, t1⟩ := h1
  obtain ⟨w2, t2⟩ := h2
  refine ⟨?_, ?_⟩ <;> simp only [serProd] <;> omega

theorem serB_opt {w : Nat} {t : Ty S} {A : SerI w t} {v : Option t.denote} {N T : Nat}
    (h : ∀ a, v = some a → SerB A a N T) :
    SerB (serOpt A) v (1 + N) (T + 6) := by
  cases v with
  | none =>
      refine ⟨?_, ?_⟩ <;> simp only [serOpt, serOptWords, serOptTime] <;> omega
  | some a =>
      obtain ⟨wa, ta⟩ := h a rfl
      refine ⟨?_, ?_⟩ <;> simp only [serOpt, serOptWords, serOptTime] <;> omega

theorem serB_sum {w : Nat} {t u : Ty S} {A : SerI w t} {B : SerI w u}
    {v : t.denote ⊕ u.denote} {N T : Nat}
    (hl : ∀ a, v = .inl a → SerB A a N T) (hr : ∀ b, v = .inr b → SerB B b N T) :
    SerB (serSum A B) v (1 + N) (T + 7) := by
  cases v with
  | inl a =>
      obtain ⟨wa, ta⟩ := hl a rfl
      refine ⟨?_, ?_⟩ <;> simp only [serSum, serSumWords, serSumTime] <;> omega
  | inr b =>
      obtain ⟨wb, tb⟩ := hr b rfl
      refine ⟨?_, ?_⟩ <;> simp only [serSum, serSumWords, serSumTime] <;> omega

theorem serB_list {w : Nat} {t : Ty S} {A : SerI w t} {l : List t.denote} {K N T : Nat}
    (hl : l.length ≤ K) (he : ∀ a ∈ l, SerB A a N T) :
    SerB (serList A) l (1 + K * N) (6 + K * (T + 14)) := by
  have hw := sum_map_le A.words N l (fun a ha => (he a ha).1)
  have ht := sum_map_le (fun a => A.time a + 14) (T + 14) l (fun a ha => by
    have := (he a ha).2; omega)
  have hw' := Nat.mul_le_mul_right N hl
  have ht' := Nat.mul_le_mul_right (T + 14) hl
  refine ⟨?_, ?_⟩ <;> simp only [serList, serListWords, serListTime] <;> omega

theorem desB_prod {w : Nat} {t u : Ty S} {A : DesI w t} {B : DesI w u}
    {v : t.denote × u.denote} {M1 A1 T1 M2 A2 T2 : Nat}
    (h1 : DesB w A v.1 M1 A1 T1) (h2 : DesB w B v.2 M2 A2 T2) :
    DesB w (desProd A B) v (M1 + M2) (3 + A1 + A2) (9 + T1 + T2) := by
  obtain ⟨m1, a1, t1⟩ := h1
  obtain ⟨m2, a2, t2⟩ := h2
  refine ⟨wordEnc_prod_le v m1 m2, ?_, ?_⟩ <;>
    simp only [desProd, desProdAlloc, desProdTime] <;> omega

theorem desB_opt {w : Nat} {t : Ty S} {A : DesI w t} {v : Option t.denote} {M AD TD : Nat}
    (h : ∀ a, v = some a → DesB w A a M AD TD) :
    DesB w (desOpt A) v (1 + M) (2 + AD) (11 + TD) := by
  refine ⟨wordEnc_opt_le v (fun a ha => (h a ha).1), ?_⟩
  cases v with
  | none =>
      refine ⟨?_, ?_⟩ <;> simp only [desOpt, desOptAlloc, desOptTime] <;> omega
  | some a =>
      obtain ⟨-, aa, ta⟩ := h a rfl
      refine ⟨?_, ?_⟩ <;> simp only [desOpt, desOptAlloc, desOptTime] <;> omega

theorem desB_sum {w : Nat} {t u : Ty S} {A : DesI w t} {B : DesI w u}
    {v : t.denote ⊕ u.denote} {M AD TD : Nat}
    (hl : ∀ a, v = .inl a → DesB w A a M AD TD)
    (hr : ∀ b, v = .inr b → DesB w B b M AD TD) :
    DesB w (desSum A B) v (1 + M) (3 + AD) (13 + TD) := by
  refine ⟨wordEnc_sum_le v (fun a ha => (hl a ha).1) (fun b hb => (hr b hb).1), ?_⟩
  cases v with
  | inl a =>
      obtain ⟨-, aa, ta⟩ := hl a rfl
      refine ⟨?_, ?_⟩ <;> simp only [desSum, desSumAlloc, desSumTime] <;> omega
  | inr b =>
      obtain ⟨-, ab, tb⟩ := hr b rfl
      refine ⟨?_, ?_⟩ <;> simp only [desSum, desSumAlloc, desSumTime] <;> omega

theorem desB_list {w : Nat} {t : Ty S} {A : DesI w t} {l : List t.denote} {K M AD TD : Nat}
    (hl : l.length ≤ K) (he : ∀ a ∈ l, DesB w A a M AD TD) :
    DesB w (desList A) l (1 + K * M) (2 + K * (4 + AD)) (7 + K * (TD + 16)) := by
  refine ⟨wordEnc_list_le l hl (fun a ha => (he a ha).1), ?_, ?_⟩
  · have ha := sum_map_le (fun a => 4 + A.alloc a) (4 + AD) l (fun a ha => by
      have := (he a ha).2.1; omega)
    have ha' := Nat.mul_le_mul_right (4 + AD) hl
    simp only [desList, desListAlloc]
    omega
  · have ht := sum_map_le (fun a => A.time a + 16) (TD + 16) l (fun a ha => by
      have := (he a ha).2.2; omega)
    have ht' := Nat.mul_le_mul_right (TD + 16) hl
    simp only [desList, desListTime]
    omega

end Combinators

end Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb
