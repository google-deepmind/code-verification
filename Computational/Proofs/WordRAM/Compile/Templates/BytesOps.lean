/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesFin -- proof-setup: allow-public-import

/-! # Byte-string finishers `cons` / `takeK` / `take` / `drop` on encoded byte lists (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BytesOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr Fits)
open RamLib.Spec (BlockAt)
open Interface (numRegs BlobAt)
open Prims (execs)
open MacroWord.Nav (fits_mono)
open Templates.BitStream (sb unpackWords_eq_iff_sb)
open Templates.BlobCopy (fl fl_cons fl_length encode_eq_fl fl_take fl_drop enc8_length wordsFor_eq setupCode_length)
open Templates.BytesFin (litCode proCons proTakeK proDrop proTake proTake_detBT4 shape ProPre ProPost PassSt TailPost
  shape_detBT4 lit_detBT4 proCons_detBT4 proTakeK_detBT4 proDrop_detBT4)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex maxFields detBT4_nil)

local notation "Instr" => RAMInstr numRegs

theorem gD_app_l {l₁ l₂ : List Bool} {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by simp [List.getD, List.getElem?_append_left h]
theorem gD_app_r {l₁ l₂ : List Bool} {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by simp [List.getD, List.getElem?_append_right h]
theorem enc_len (xs : List (BitVec 8)) : (BitCodec.encode xs).length = 9 * xs.length + 1 := by
  rw [encode_eq_fl, List.length_append, fl_length]; rfl
theorem enc_gD_fl (xs : List (BitVec 8)) {i : Nat} (h : i < 9 * xs.length) :
    (BitCodec.encode xs).getD i false = (fl xs).getD i false := by
  rw [encode_eq_fl]; exact gD_app_l (by rw [fl_length]; exact h)
theorem enc_gD_last (xs : List (BitVec 8)) : (BitCodec.encode xs).getD (9 * xs.length) false = false := by
  rw [encode_eq_fl, gD_app_r (by rw [fl_length]), fl_length, Nat.sub_self]; rfl
theorem gD_take {l : List Bool} {n i : Nat} (h : i < n) : (l.take n).getD i false = l.getD i false := by simp [List.getD, h]
theorem gD_drop {l : List Bool} {n i : Nat} : (l.drop n).getD i false = l.getD (n + i) false := by simp [List.getD, List.getElem?_drop]

theorem sb_blob_fl {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {hb hp q : Nat} {xs : List (BitVec 8)}
    (h : BlobAt w mem hb hp q (BitCodec.encode xs)) (i : Nat) (hi : i < 9 * xs.length) :
    sb w mem (q + 1) i = (fl xs).getD i false := by
  have hi' : i < (BitCodec.encode xs).length := by rw [enc_len]; omega
  rw [(unpackWords_eq_iff_sb hw mem (q + 1) _).mp h.2.2.2 i hi',
    show (BitCodec.encode xs)[i] = (BitCodec.encode xs).getD i false by simp [List.getD, List.getElem?_eq_getElem hi'],
    enc_gD_fl xs hi]

theorem cons_lit (c : BitVec 8) (xs : List (BitVec 8)) (i : Nat) (hi : i < 9) :
    (1 + 2 * c.toNat).testBit i = (BitCodec.encode (c :: xs)).getD i false := by
  rw [encode_eq_fl, fl_cons, List.append_assoc]
  rcases i with _ | j
  · simp [Nat.testBit_zero, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_succ, show (1 + 2 * c.toNat) / 2 = c.toNat by omega]
    simp only [List.cons_append, List.getD_cons_succ]
    rw [gD_app_l (by rw [enc8_length]; omega)]; simp [BitCodec.encode, List.getD, show j < 8 by omega]
    have hj : j < 8 := by omega
    interval_cases j <;> simp [BitVec.getElem_eq_testBit_toNat]

theorem blob_facts {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {hb hp q : Nat} {xs : List (BitVec 8)}
    (h : BlobAt w mem hb hp q (BitCodec.encode xs)) :
    mem q = 9 * xs.length + 1 ∧ hb ≤ q ∧ q + 1 + 9 * xs.length / w + 1 ≤ hp := by
  obtain ⟨h1, h2, h3, -⟩ := h; rw [enc_len] at h1 h3; rw [wordsFor_eq hw (by omega), Nat.add_sub_cancel] at h3
  exact ⟨h1, h2, by omega⟩

@[expose] def consFin (w : Nat) (c : BitVec 8) (dst o : Nat) : List Instr :=
  shape w (proCons dst) (fun _ => litCode (1 + 2 * c.toNat)) 3 dst o
@[expose] def takeKFin (w K dst o : Nat) : List Instr := shape w (proTakeK dst K) (fun _ => []) 0 dst o
@[expose] def takeFin (w dst o : Nat) : List Instr := shape w (proTake dst) (fun _ => []) 0 dst o
@[expose] def dropFin (w dst o : Nat) : List Instr := shape w (proDrop dst) (fun _ => []) 0 dst o

@[simp] theorem consFin_length (w : Nat) (c : BitVec 8) (dst o : Nat) : (consFin w c dst o).length = 74 := rfl
@[simp] theorem takeKFin_length (w K dst o : Nat) : (takeKFin w K dst o).length = 77 := rfl
@[simp] theorem takeFin_length (w dst o : Nat) : (takeFin w dst o).length = 79 := rfl
@[simp] theorem dropFin_length (w dst o : Nat) : (dropFin w dst o).length = 79 := rfl

section Fins

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

theorem shape_pro {pro : List Instr} {mid : Nat → List Instr} {ml dst o : Nat}
    (hb : BlockAt p o (shape w pro mid ml dst o)) : BlockAt p o pro := hb.left.left.left
theorem shape_mid {pro : List Instr} {mid : Nat → List Instr} {ml dst o : Nat}
    (hb : BlockAt p o (shape w pro mid ml dst o)) :
    BlockAt p (o + pro.length + 13) (mid (o + pro.length + 13)) := by
  simpa only [List.length_append, setupCode_length, ← Nat.add_assoc] using hb.left.right

theorem cons_detBT4 (dst o B : Nat) (c8 : BitVec 8) (hb : BlockAt p o (consFin w c8 dst o))
    (fp hp hb0 v : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp) (hfL : Fits w (9 * xs.length + 10))
    (hfh : Fits w (hp + (9 * xs.length + 9) / w + 1 + 1)) (hB : hp + 1 + (9 + 9 * xs.length) / w + 1 < B) :
    D4E o (consFin w c8 dst o) (maxFields (consFin w c8 dst o)) (ProPre fp hp m0 q0 f0)
      (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * xs.length + 10) (BitCodec.encode (c8 :: xs)))
      (xs.length * 38 + 37) (fun _ => B) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, hbv, hvh⟩ := blob_facts hw0 hblob; set n := xs.length
  have _ := Nat.zero_le ((9 * n + 9) / w); have _ := Nat.zero_le (9 * n / w); have _ := Nat.zero_le ((9 + 9 * n) / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proCons_detBT4 (spec := spec) (M := M) o dst B (shape_pro hb) fp hp v (9 * n + 1) f0 m0 q0 hw hv hLv
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (by simpa [Nat.add_assoc] using hfL) (by omega) (by omega)
  have hmid := ((lit_detBT4 (spec := spec) (M := M) (o + (proCons dst).length + 13) (1 + 2 * c8.toNat) B (shape_mid hb)
    fp hp (9 * n + 1 + 9) m0 q0 (v + 1) 0 (0 + 9 * n) f0 hw (by have := c8.isLt; omega) (by omega)).mono'
    (Pre' := PassSt w fp hp (9 * n + 1 + 9) m0 q0 (fun _ => false) 0 (v + 1) 0 (9 * n + 1 - 1) f0)
    (fun _ h => by rwa [show 9 * n + 1 - 1 = 0 + 9 * n by omega] at h) (fun _ _ _ h => h) le_rfl).toEx
  have hg' := shape_detBT4 (spec := spec) (M := M) dst o B (proCons dst) (fun _ => litCode (1 + 2 * c8.toNat)) 3 rfl hb
    (ProPre fp hp m0 q0 f0) fp hp (9 * n + 1 + 9) hb0 m0 q0 (v + 1) 0 (9 * n + 1 - 1) f0
    (fun i => (1 + 2 * c8.toNat).testBit i) 9 (v + 1) 0 n f0 (BitCodec.encode (c8 :: xs)) 10 3 hpro hmid hw
    (by rw [enc_len, List.length_cons]; omega) (by omega) (cons_lit c8 xs)
    (fun t ht => by
      rw [Nat.zero_add, sb_blob_fl hw0 hblob t (by omega), encode_eq_fl, fl_cons, List.append_assoc,
        gD_app_r (by rw [List.length_cons, enc8_length]; omega), List.length_cons, enc8_length,
        show 9 + t - (8 + 1) = t by omega, gD_app_l (by rw [fl_length]; omega)])
    (by simpa [List.length_cons, show 9 * n + 1 + 9 - 1 = 9 * (n + 1) by omega] using enc_gD_last (c8 :: xs))
    (by omega) hhb (fits_mono hfL (by omega)) (fits_mono hfp (by rw [Nat.zero_add]; omega))
    (by simpa [Nat.add_assoc] using hfL) (by rwa [show 9 * n + 1 + 9 - 1 = 9 * n + 9 by omega])
    (fits_mono hfp (by omega)) (fun i hi => by have := Nat.div_le_div_right (c := w) (show i ≤ 9 * n by omega); omega) hB
  exact (show 9 * n + 1 + 9 = 9 * n + 10 by omega) ▸
    hg'.mono (fun _ h => h) (fun _ _ _ _ h => h) (by omega) (fun _ _ _ => le_rfl) le_rfl

private theorem slice_detBT4 {dst o B pl : Nat} {pro : List Instr} (hpl : pro.length = pl)
    (hb : BlockAt p o (shape w pro (fun _ => []) 0 dst o))
    {fp hp hb0 pa L S E N : Nat} {m0 : Nat → Nat} {q0 f0 : Nat} {xs ys : List (BitVec 8)}
    (hw : 16 ≤ w) (hblob : BlobAt w m0 hb0 hp pa (BitCodec.encode xs)) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 1)) (hfh : Fits w (hp + 9 * xs.length / w + 1 + 1))
    (hpro : D4 o pro (maxFields pro) (ProPre fp hp m0 q0 f0) (execs pro) (fun _ => ProPost fp hp m0 q0 L (pa + 1) S E f0) pl (fun _ => B))
    (hys : ys.length = N) (hL : L = 9 * N + 1) (hE : E = S + 9 * N) (hSN : S + 9 * N ≤ 9 * xs.length)
    (hfl : ∀ t, t < 9 * N → (fl xs).getD (S + t) false = (fl ys).getD t false)
    (hB : hp + 1 + (9 * xs.length) / w + 1 < B) :
    D4E o (shape w pro (fun _ => []) 0 dst o) (maxFields (shape w pro (fun _ => []) 0 dst o))
      (ProPre fp hp m0 q0 f0) (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * ys.length + 1) (BitCodec.encode ys))
      (xs.length * 38 + (pl + 24)) (fun _ => B) := by
  subst hpl; have hw0 : 0 < w := by omega
  obtain ⟨_, _, hvh⟩ := blob_facts hw0 hblob
  have _ := Nat.zero_le (9 * xs.length / w); have hfp : Fits w hp := fits_mono hfh (by omega)
  have hdv : (0 + 9 * N) / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
  have hmid := ((detBT4_nil (spec := spec) (w := w) (M := M) (p := p) (o + pro.length + 13) 0
    (PassSt w fp hp L m0 q0 (fun _ => false) 0 (pa + 1) S E f0) (fun _ => B)).mono'
    (Q' := fun _ => PassSt w fp hp L m0 q0 (fun _ => false) 0 (pa + 1) S (S + 9 * N) f0)
    (fun _ h => h) (fun _ _ hc _ => by rwa [← hE]) le_rfl).toEx
  have hg' := shape_detBT4 (spec := spec) (M := M) dst o B pro (fun _ => []) 0 rfl hb (ProPre fp hp m0 q0 f0)
    fp hp L hb0 m0 q0 (pa + 1) S E f0 (fun _ => false) 0 (pa + 1) S N f0 (BitCodec.encode ys) pro.length 0 hpro hmid hw
    (by rw [enc_len, hys]; omega) (by omega) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun t ht => by rw [Nat.zero_add, sb_blob_fl hw0 hblob _ (by omega), enc_gD_fl _ (by rw [hys]; omega), hfl t ht])
    (by simpa [hys, show L - 1 = 9 * N by omega] using enc_gD_last ys) hdst hhb (fits_mono hfL (by omega))
    (fits_mono hfp (by have := Nat.div_le_div_right (c := w) hSN; omega)) (fits_mono hfL (by omega))
    (fits_mono hfh (by have := Nat.div_le_div_right (c := w) (show L - 1 ≤ 9 * xs.length by omega); omega))
    (fits_mono hfp (by omega)) (fun i hi => by have := Nat.div_le_div_right (c := w) (show i ≤ 9 * xs.length by omega); omega) (by omega)
  rw [show L = 9 * ys.length + 1 by omega] at hg'
  exact hg'.mono (fun _ h => h) (fun _ _ _ _ h => h) (by omega) (fun _ _ _ => le_rfl) le_rfl

theorem takeK_detBT4 (dst o K B : Nat) (hb : BlockAt p o (takeKFin w K dst o)) (fp hp hb0 v : Nat)
    (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8)) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs)) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 1)) (hK : Fits w K) (hfh : Fits w (hp + 9 * xs.length / w + 1 + 1))
    (hB : hp + 1 + (9 * xs.length) / w + 1 < B) :
    D4E o (takeKFin w K dst o) (maxFields (takeKFin w K dst o)) (ProPre fp hp m0 q0 f0)
      (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * (xs.take K).length + 1) (BitCodec.encode (xs.take K)))
      (xs.length * 38 + 40) (fun _ => B) := by
  obtain ⟨hLv, _, hvh⟩ := blob_facts (by omega) hblob
  have _ := Nat.zero_le (9 * xs.length / w); have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proTakeK_detBT4 (spec := spec) (M := M) o dst K B (shape_pro hb) fp hp v (9 * xs.length + 1) f0 m0 q0 hw hv hLv
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) hfL hK (by omega) (by omega) (by omega)
  rw [show (9 * xs.length + 1 - 1) / 9 = xs.length by omega] at hpro
  exact slice_detBT4 (pl := 16) rfl hb hw hblob hdst hhb hfL hfh hpro List.length_take (by omega) (by omega) (by omega)
    (fun t ht => by rw [Nat.zero_add, fl_take, gD_take (by omega)]) hB

theorem sliceNB_detBT4 (isDrop : Bool) (dst o B : Nat)
    (hb : BlockAt p o (if isDrop then dropFin w dst o else takeFin w dst o))
    (fp hp hb0 v nv pa : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv) (hpa : m0 (v + 1) = pa) (hvp : v + 2 ≤ hp)
    (hblob : BlobAt w m0 hb0 hp pa (BitCodec.encode xs)) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 1)) (hfn : Fits w nv) (hfh : Fits w (hp + 9 * xs.length / w + 1 + 1))
    (hB : hp + 1 + (9 * xs.length) / w + 1 < B) :
    let ys := if isDrop then xs.drop nv else xs.take nv
    D4E o (if isDrop then dropFin w dst o else takeFin w dst o) (maxFields (if isDrop then dropFin w dst o else takeFin w dst o))
      (ProPre fp hp m0 q0 f0) (fun _ => TailPost w fp hp hb0 dst m0 q0 (9 * ys.length + 1) (BitCodec.encode ys))
      (xs.length * 38 + 42) (fun _ => B) := by
  obtain ⟨hLv, _, hvh⟩ := blob_facts (by omega) hblob
  have _ := Nat.zero_le (9 * xs.length / w); have hfp : Fits w hp := fits_mono hfh (by omega)
  cases isDrop with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have hpro := proTake_detBT4 (spec := spec) (M := M) o dst B (shape_pro hb) fp hp v nv pa (9 * xs.length + 1) f0 m0 q0 hw hv hnv hpa hLv
      (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) hfL hfn (by omega) (by omega) (by omega) (by omega)
    rw [show (9 * xs.length + 1 - 1) / 9 = xs.length by omega] at hpro
    exact slice_detBT4 (pl := 18) rfl hb hw hblob hdst hhb hfL hfh hpro List.length_take (by omega) (by omega) (by omega)
      (fun t ht => by rw [Nat.zero_add, fl_take, gD_take (by omega)]) hB
  | true =>
    simp only [↓reduceIte] at hb ⊢
    have hpro := proDrop_detBT4 (spec := spec) (M := M) o dst B (shape_pro hb) fp hp v nv pa (9 * xs.length + 1) f0 m0 q0 hw hv hnv hpa hLv
      (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) hfL hfn (by omega) (by omega) (by omega) (by omega)
    rw [show (9 * xs.length + 1 - 1) / 9 = xs.length by omega] at hpro
    exact slice_detBT4 (pl := 18) rfl hb hw hblob hdst hhb hfL hfh hpro List.length_drop (by omega) (by omega) (by omega)
      (fun t ht => by rw [show nv - (nv - xs.length) = nv by omega, fl_drop, gD_drop, Nat.mul_comm]) hB

end Fins
end Computational.Proofs.WordRAM.Compile.Templates.BytesOps
