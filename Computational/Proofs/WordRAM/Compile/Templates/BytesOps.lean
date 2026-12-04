/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesFin -- proof-setup: allow-public-import

/-!
# Byte-string finishers `cons` / `takeK` / `drop` / `cat` on encoded byte lists (lane L1c)

Untrusted. RAM-level finishers over `BytesFin.shape`, stated on byte lists `xs : List (BitVec 8)`
whose blobs hold `BitCodec.encode xs` (`9 |xs| + 1` bits): from the prologue precondition
`ProPre` to `TailPost` with the encoding of `c :: xs`, `xs.take k`, `xs.drop n`, `xs ++ ys`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BytesOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_length encode_eq_fl
  fl_append fl_take fl_drop enc8_length wordsFor_eq setupCode setupCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (litCode proCons proTakeK proDrop
  proTake proTake_det proTake_length proCat catMid shape ProPre ProPost PassSt TailPost
  shape_det lit_det proCons_det proTakeK_det proDrop_det proCat_det catMid_det litCode_length
  proCons_length proTakeK_length proDrop_length
  proCat_length catMid_length)

/-! ## 1. Bit-list facts -/

theorem gD_app_l {l₁ l₂ : List Bool} {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem gD_app_r {l₁ l₂ : List Bool} {i : Nat} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  simp [List.getD, List.getElem?_append_right h]

theorem enc_len (xs : List (BitVec 8)) : (BitCodec.encode xs).length = 9 * xs.length + 1 := by
  rw [encode_eq_fl, List.length_append, fl_length]; rfl

theorem enc_gD_fl (xs : List (BitVec 8)) {i : Nat} (h : i < 9 * xs.length) :
    (BitCodec.encode xs).getD i false = (fl xs).getD i false := by
  rw [encode_eq_fl]; exact gD_app_l (by rw [fl_length]; exact h)

theorem enc_gD_last (xs : List (BitVec 8)) :
    (BitCodec.encode xs).getD (9 * xs.length) false = false := by
  rw [encode_eq_fl, gD_app_r (by rw [fl_length]), fl_length, Nat.sub_self]; rfl

theorem sb_blob {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {hb hp q : Nat} {bs : List Bool}
    (h : BlobAt w mem hb hp q bs) (i : Nat) (hi : i < bs.length) :
    sb w mem (q + 1) i = bs.getD i false := by
  rw [(unpackWords_eq_iff_sb hw mem (q + 1) bs).mp h.2.2.2 i hi]
  simp [List.getD, List.getElem?_eq_getElem hi]

/-- Source bit `i < 9 |xs|` of a blob holding `encode xs` is field-stream bit `i`. -/
theorem sb_blob_fl {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {hb hp q : Nat}
    {xs : List (BitVec 8)} (h : BlobAt w mem hb hp q (BitCodec.encode xs)) (i : Nat)
    (hi : i < 9 * xs.length) : sb w mem (q + 1) i = (fl xs).getD i false := by
  rw [sb_blob hw h i (by rw [enc_len]; omega), enc_gD_fl xs hi]

/-- The `cons` literal field `1 + 2 c` spells the first 9 bits of `encode (c :: xs)`. -/
theorem cons_lit (c : BitVec 8) (xs : List (BitVec 8)) (i : Nat) (hi : i < 9) :
    (1 + 2 * c.toNat).testBit i = (BitCodec.encode (c :: xs)).getD i false := by
  rw [encode_eq_fl, fl_cons, List.append_assoc]
  rcases i with _ | j
  · simp [Nat.testBit_zero, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_succ, show (1 + 2 * c.toNat) / 2 = c.toNat by omega]
    simp only [List.cons_append, List.getD_cons_succ]
    rw [gD_app_l (by rw [enc8_length]; omega)]
    simp [BitCodec.encode, List.getD, show j < 8 by omega]
    have hj : j < 8 := by omega
    interval_cases j <;> simp [BitVec.getElem_eq_testBit_toNat]

theorem gD_take {l : List Bool} {n i : Nat} (h : i < n) :
    (l.take n).getD i false = l.getD i false := by
  simp [List.getD, h]

theorem gD_drop {l : List Bool} {n i : Nat} :
    (l.drop n).getD i false = l.getD (n + i) false := by
  simp [List.getD, List.getElem?_drop]

/-- Blob facts in field form. -/
theorem blob_facts {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {hb hp q : Nat}
    {xs : List (BitVec 8)} (h : BlobAt w mem hb hp q (BitCodec.encode xs)) :
    mem q = 9 * xs.length + 1 ∧ hb ≤ q ∧ q + 1 + 9 * xs.length / w + 1 ≤ hp := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [enc_len] at h1 h3
  rw [wordsFor_eq hw (by omega), Nat.add_sub_cancel] at h3
  exact ⟨h1, h2, by omega⟩

/-! ## 2. Finisher code -/

/-- `cons c` finisher (74 instructions). -/
@[expose] def consFin (w : Nat) (c : BitVec 8) (dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proCons dst) (fun _ => litCode (1 + 2 * c.toNat)) 3 dst o

/-- `takeK K` finisher (77 instructions). -/
@[expose] def takeKFin (w K dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proTakeK dst K) (fun _ => []) 0 dst o

/-- `take` (dynamic `n`) finisher (79 instructions). -/
@[expose] def takeFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proTake dst) (fun _ => []) 0 dst o

/-- `drop` finisher (79 instructions). -/
@[expose] def dropFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proDrop dst) (fun _ => []) 0 dst o

/-- `cat` finisher (117 instructions). -/
@[expose] def catFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  shape w (proCat dst) catMid 43 dst o

@[simp] theorem consFin_length (w : Nat) (c : BitVec 8) (dst o : Nat) :
    (consFin w c dst o).length = 74 := by simp [consFin, shape]
@[simp] theorem takeKFin_length (w K dst o : Nat) : (takeKFin w K dst o).length = 77 := by
  simp [takeKFin, shape]
@[simp] theorem takeFin_length (w dst o : Nat) : (takeFin w dst o).length = 79 := by
  simp [takeFin, shape]
@[simp] theorem dropFin_length (w dst o : Nat) : (dropFin w dst o).length = 79 := by
  simp [dropFin, shape]
@[simp] theorem catFin_length (w dst o : Nat) : (catFin w dst o).length = 117 := by
  simp [catFin, shape]

/-! ## 3. Finishers -/

section Fins

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem blockAt_nil (o : Nat) : BlockAt p o [] := fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem shape_pro {pro : List (RAMInstr numRegs)} {mid : Nat → List (RAMInstr numRegs)}
    {ml dst o : Nat} (hb : BlockAt p o (shape w pro mid ml dst o)) : BlockAt p o pro :=
  hb.left.left.left

theorem shape_mid {pro : List (RAMInstr numRegs)} {mid : Nat → List (RAMInstr numRegs)}
    {ml dst o : Nat} (hb : BlockAt p o (shape w pro mid ml dst o)) :
    BlockAt p (o + pro.length + 13) (mid (o + pro.length + 13)) := by
  have h := hb.left.right
  simp only [List.length_append, setupCode_length, ← Nat.add_assoc] at h
  exact h

/-- **`cons c`**: blob `encode xs` at `v = mem[fp + dst + 1]` ↦ fresh blob `encode (c :: xs)`. -/
theorem cons_det (dst o : Nat) (c8 : BitVec 8) (hb : BlockAt p o (consFin w c8 dst o))
    (fp hp hb0 v : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 10))
    (hfh : Fits w (hp + (9 * xs.length + 9) / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 74 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * xs.length + 10)
        (BitCodec.encode (c8 :: xs)) c') (xs.length * 38 + 37) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, hbv, hvh⟩ := blob_facts hw0 hblob
  set n := xs.length with hn
  have hz1 := Nat.zero_le ((9 * n + 9) / w)
  have hz2 := Nat.zero_le (9 * n / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hg : 1 + 2 * c8.toNat < 512 := by have := c8.isLt; omega
  have hpro := proCons_det (spec := spec) (M := M) (p := p) o dst (shape_pro hb) fp hp v
    (9 * n + 1) f0 m0 q0 hw hv hLv (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
    (by rw [show 9 * n + 1 + 9 = 9 * n + 10 by omega]; exact hfL)
  have hmid := (lit_det (spec := spec) (M := M) (p := p) (o + (proCons dst).length + 13)
    (1 + 2 * c8.toNat) (shape_mid hb) fp hp (9 * n + 1 + 9) m0 q0 (v + 1) 0 (0 + 9 * n) f0 hw
    hg).mono' (Pre' := PassSt w fp hp (9 * n + 1 + 9) m0 q0 (fun _ => false) 0 (v + 1) 0
      (9 * n + 1 - 1) f0)
    (fun c h => by rw [show 9 * n + 1 - 1 = 0 + 9 * n by omega] at h; exact h)
    (fun _ _ _ h => h) le_rfl
  obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proCons dst)
    (fun _ => litCode (1 + 2 * c8.toNat)) 3 rfl hb (ProPre fp hp m0 q0 f0) fp hp
    (9 * n + 1 + 9) hb0 m0 q0 (v + 1) 0 (9 * n + 1 - 1) f0
    (fun i => (1 + 2 * c8.toNat).testBit i) 9 (v + 1) 0 n f0 (BitCodec.encode (c8 :: xs)) 10 3
    (execs (litCode (1 + 2 * c8.toNat))) hpro hmid hw
    (by rw [enc_len, List.length_cons]; omega) (by omega)
    (fun i hi => cons_lit c8 xs i hi)
    (fun t ht => by
      rw [Nat.zero_add, sb_blob_fl hw0 hblob t (by omega), encode_eq_fl, fl_cons,
        List.append_assoc, gD_app_r (by rw [List.length_cons, enc8_length]; omega),
        List.length_cons, enc8_length, show 9 + t - (8 + 1) = t by omega,
        gD_app_l (by rw [fl_length]; omega)])
    (by
      have := enc_gD_last (c8 :: xs)
      rw [List.length_cons] at this
      rw [show 9 * n + 1 + 9 - 1 = 9 * (xs.length + 1) by omega]; exact this)
    hdst hhb (by rw [Nat.zero_add]; exact fits_mono hfL (by omega))
    (fits_mono hfp (by rw [Nat.zero_add]; omega))
    (by rw [show 9 * n + 1 + 9 = 9 * n + 10 by omega]; exact hfL)
    (by rw [show 9 * n + 1 + 9 - 1 = 9 * n + 9 by omega]; exact hfh)
    (fits_mono hfp (by omega))
    (fun i hi => by
      have : i / w ≤ 9 * n / w := Nat.div_le_div_right (by omega)
      omega)
  rw [show 9 * n + 1 + 9 = 9 * n + 10 by omega] at hg'
  exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- An empty middle: carry the pass state, with the window end in `S + 9 N` form. -/
theorem nil_mid (o : Nat) (fp hp L : Nat) (m0 : Nat → Nat) (q0 a S E f N : Nat)
    (hE : E = S + 9 * N) :
    DetB (spec := spec) w M p o 0 (PassSt w fp hp L m0 q0 (fun _ => false) 0 a S E f) (execs [])
      (fun _ c' => PassSt w fp hp L m0 q0 (fun _ => false) 0 a S (S + 9 * N) f c') 0 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (blockAt_nil o)).mono'
    (fun _ _ => trivial) (fun c _ hc _ => by rw [execs_nil, ← hE]; exact hc) le_rfl

/-- **`takeK K`**: blob `encode xs` at `v = mem[fp + dst + 1]` ↦ fresh blob
`encode (xs.take K)`. -/
theorem takeK_det (dst o K : Nat) (hb : BlockAt p o (takeKFin w K dst o))
    (fp hp hb0 v : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 1)) (hK : Fits w K)
    (hfh : Fits w (hp + 9 * xs.length / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 77 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (xs.take K).length + 1)
        (BitCodec.encode (xs.take K)) c') (xs.length * 38 + 40) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, hbv, hvh⟩ := blob_facts hw0 hblob
  have hz2 := Nat.zero_le (9 * xs.length / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proTakeK_det (spec := spec) (M := M) (p := p) o dst K (shape_pro hb) fp hp v
    (9 * xs.length + 1) f0 m0 q0 hw hv hLv (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
    hfL hK (by omega)
  rw [show (9 * xs.length + 1 - 1) / 9 = xs.length by omega] at hpro
  have hlt : (xs.take K).length = K - (K - xs.length) := by rw [List.length_take]; omega
  have hmid := nil_mid (spec := spec) (w := w) (M := M) (p := p)
    (o + (proTakeK dst K).length + 13) fp hp ((K - (K - xs.length)) * 9 + 1) m0 q0 (v + 1) 0
    ((K - (K - xs.length)) * 9) f0 (K - (K - xs.length)) (by omega)
  have hdiv : 9 * (K - (K - xs.length)) / w ≤ 9 * xs.length / w :=
    Nat.div_le_div_right (by omega)
  obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proTakeK dst K)
    (fun _ => []) 0 rfl hb (ProPre fp hp m0 q0 f0) fp hp ((K - (K - xs.length)) * 9 + 1) hb0 m0
    q0 (v + 1) 0 ((K - (K - xs.length)) * 9) f0 (fun _ => false) 0 (v + 1) 0
    (K - (K - xs.length)) f0 (BitCodec.encode (xs.take K)) 16 0 (execs []) hpro hmid hw
    (by rw [enc_len, hlt]; omega) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun t ht => by
      rw [Nat.zero_add, sb_blob_fl hw0 hblob t (by omega),
        enc_gD_fl _ (by rw [hlt]; omega), fl_take, gD_take (by omega)])
    (by
      have := enc_gD_last (xs.take K)
      rw [hlt] at this
      rw [show (K - (K - xs.length)) * 9 + 1 - 1 = 9 * (K - (K - xs.length)) by omega]
      exact this)
    hdst hhb (fits_mono hfL (by omega)) (fits_mono hfp (by rw [Nat.zero_add]; omega))
    (fits_mono hfL (by omega))
    (fits_mono hfh (by
      rw [show (K - (K - xs.length)) * 9 + 1 - 1 = 9 * (K - (K - xs.length)) by omega]; omega))
    (fits_mono hfp (by omega))
    (fun i hi => by
      have : i / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
      omega)
  rw [show (K - (K - xs.length)) * 9 + 1 = 9 * (xs.take K).length + 1 by rw [hlt]; omega] at hg'
  exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- **`take`** (dynamic): pair `(nv, pa)` at `v = mem[fp + dst + 1]` with blob `encode xs` at
`pa` ↦ fresh blob `encode (xs.take nv)`. -/
theorem take_det (dst o : Nat) (hb : BlockAt p o (takeFin w dst o))
    (fp hp hb0 v nv pa : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv) (hpa : m0 (v + 1) = pa)
    (hvp : v + 2 ≤ hp)
    (hblob : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 1)) (hfn : Fits w nv)
    (hfh : Fits w (hp + 9 * xs.length / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 79 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (xs.take nv).length + 1)
        (BitCodec.encode (xs.take nv)) c') (xs.length * 38 + 42) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, hbv, hvh⟩ := blob_facts hw0 hblob
  have hz2 := Nat.zero_le (9 * xs.length / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proTake_det (spec := spec) (M := M) (p := p) o dst (shape_pro hb) fp hp v nv pa
    (9 * xs.length + 1) f0 m0 q0 hw hv hnv hpa hLv (fits_mono hfp (by omega))
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) hfL hfn (by omega)
  rw [show (9 * xs.length + 1 - 1) / 9 = xs.length by omega] at hpro
  have hlt : (xs.take nv).length = nv - (nv - xs.length) := by rw [List.length_take]; omega
  have hmid := nil_mid (spec := spec) (w := w) (M := M) (p := p)
    (o + (proTake dst).length + 13) fp hp ((nv - (nv - xs.length)) * 9 + 1) m0 q0 (pa + 1) 0
    ((nv - (nv - xs.length)) * 9) f0 (nv - (nv - xs.length)) (by omega)
  have hdiv : 9 * (nv - (nv - xs.length)) / w ≤ 9 * xs.length / w :=
    Nat.div_le_div_right (by omega)
  obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proTake dst)
    (fun _ => []) 0 rfl hb (ProPre fp hp m0 q0 f0) fp hp ((nv - (nv - xs.length)) * 9 + 1) hb0 m0
    q0 (pa + 1) 0 ((nv - (nv - xs.length)) * 9) f0 (fun _ => false) 0 (pa + 1) 0
    (nv - (nv - xs.length)) f0 (BitCodec.encode (xs.take nv)) 18 0 (execs []) hpro hmid hw
    (by rw [enc_len, hlt]; omega) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun t ht => by
      rw [Nat.zero_add, sb_blob_fl hw0 hblob t (by omega),
        enc_gD_fl _ (by rw [hlt]; omega), fl_take, gD_take (by omega)])
    (by
      have := enc_gD_last (xs.take nv)
      rw [hlt] at this
      rw [show (nv - (nv - xs.length)) * 9 + 1 - 1 = 9 * (nv - (nv - xs.length)) by omega]
      exact this)
    hdst hhb (fits_mono hfL (by omega)) (fits_mono hfp (by rw [Nat.zero_add]; omega))
    (fits_mono hfL (by omega))
    (fits_mono hfh (by
      rw [show (nv - (nv - xs.length)) * 9 + 1 - 1 = 9 * (nv - (nv - xs.length)) by omega]; omega))
    (fits_mono hfp (by omega))
    (fun i hi => by
      have : i / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
      omega)
  rw [show (nv - (nv - xs.length)) * 9 + 1 = 9 * (xs.take nv).length + 1 by rw [hlt]; omega] at hg'
  exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- **`drop`**: pair `(nv, pa)` at `v = mem[fp + dst + 1]` with blob `encode xs` at `pa` ↦ fresh
blob `encode (xs.drop nv)`. -/
theorem drop_det (dst o : Nat) (hb : BlockAt p o (dropFin w dst o))
    (fp hp hb0 v nv pa : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv) (hpa : m0 (v + 1) = pa)
    (hvp : v + 2 ≤ hp)
    (hblob : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 1)) (hfn : Fits w nv)
    (hfh : Fits w (hp + 9 * xs.length / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 79 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (xs.drop nv).length + 1)
        (BitCodec.encode (xs.drop nv)) c') (xs.length * 38 + 42) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, hbv, hvh⟩ := blob_facts hw0 hblob
  have hz2 := Nat.zero_le (9 * xs.length / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proDrop_det (spec := spec) (M := M) (p := p) o dst (shape_pro hb) fp hp v nv pa
    (9 * xs.length + 1) f0 m0 q0 hw hv hnv hpa hLv (fits_mono hfp (by omega))
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) hfL hfn (by omega)
  rw [show (9 * xs.length + 1 - 1) / 9 = xs.length by omega] at hpro
  have hld : (xs.drop nv).length = xs.length - nv := List.length_drop
  have hmid := nil_mid (spec := spec) (w := w) (M := M) (p := p)
    (o + (proDrop dst).length + 13) fp hp
    (9 * xs.length + 1 - 1 - (nv - (nv - xs.length)) * 9 + 1) m0 q0 (pa + 1)
    ((nv - (nv - xs.length)) * 9) (9 * xs.length + 1 - 1) f0 (xs.length - nv) (by omega)
  obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proDrop dst)
    (fun _ => []) 0 rfl hb (ProPre fp hp m0 q0 f0) fp hp
    (9 * xs.length + 1 - 1 - (nv - (nv - xs.length)) * 9 + 1) hb0 m0 q0 (pa + 1)
    ((nv - (nv - xs.length)) * 9) (9 * xs.length + 1 - 1) f0 (fun _ => false) 0 (pa + 1)
    ((nv - (nv - xs.length)) * 9) (xs.length - nv) f0 (BitCodec.encode (xs.drop nv)) 18 0
    (execs []) hpro hmid hw
    (by rw [enc_len, hld]; omega) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun t ht => by
      have hT : nv - (nv - xs.length) = nv := by omega
      rw [hT, Nat.zero_add, sb_blob_fl hw0 hblob _ (by omega),
        enc_gD_fl _ (by rw [hld]; omega), fl_drop, gD_drop, Nat.mul_comm])
    (by
      have := enc_gD_last (xs.drop nv)
      rw [hld] at this
      rw [show 9 * xs.length + 1 - 1 - (nv - (nv - xs.length)) * 9 + 1 - 1 =
        9 * (xs.length - nv) by omega]
      exact this)
    hdst hhb (fits_mono hfL (by omega)) (fits_mono hfp (by
      have : ((nv - (nv - xs.length)) * 9 + 9 * (xs.length - nv)) / w ≤ 9 * xs.length / w :=
        Nat.div_le_div_right (by omega)
      omega)) (fits_mono hfL (by omega))
    (fits_mono hfh (by
      have : (9 * xs.length + 1 - 1 - (nv - (nv - xs.length)) * 9 + 1 - 1) / w ≤
          9 * xs.length / w := Nat.div_le_div_right (by omega)
      omega))
    (fits_mono hfp (by omega))
    (fun i hi => by
      have : i / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
      omega)
  rw [show 9 * xs.length + 1 - 1 - (nv - (nv - xs.length)) * 9 + 1 =
    9 * (xs.drop nv).length + 1 by rw [hld]; omega] at hg'
  exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- **`cat`**: pair `(pa, pb)` at `v = mem[fp + dst + 1]` with blobs `encode xs`, `encode ys` ↦
fresh blob `encode (xs ++ ys)`. -/
theorem cat_det (dst o : Nat) (hb : BlockAt p o (catFin w dst o))
    (fp hp hb0 v pa pb : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs ys : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb)
    (hvp : v + 2 ≤ hp)
    (hbx : BlobAt w m0 hb0 hp pa (BitCodec.encode xs))
    (hby : BlobAt w m0 hb0 hp pb (BitCodec.encode ys))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * (xs.length + ys.length) + 1))
    (hfh : Fits w (hp + 9 * (xs.length + ys.length) / w + 1 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 117 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (xs ++ ys).length + 1)
        (BitCodec.encode (xs ++ ys)) c') ((xs.length + ys.length) * 38 + 43) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, hbx', hxh⟩ := blob_facts hw0 hbx
  obtain ⟨hLy, hby', hyh⟩ := blob_facts hw0 hby
  have hz1 := Nat.zero_le (9 * xs.length / w)
  have hz2 := Nat.zero_le (9 * ys.length / w)
  have hz3 := Nat.zero_le (9 * (xs.length + ys.length) / w)
  have hdx : 9 * xs.length / w ≤ 9 * (xs.length + ys.length) / w :=
    Nat.div_le_div_right (by omega)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hpro := proCat_det (spec := spec) (M := M) (p := p) o dst (shape_pro hb) fp hp v pa pb
    (9 * xs.length + 1) (9 * ys.length + 1) f0 m0 q0 hw hv hpa hpb hLx hLy
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
    (fits_mono hfL (by omega))
  rw [show 9 * xs.length + 1 - 1 = 0 + 9 * xs.length by omega] at hpro
  have hmid0 := catMid_det (spec := spec) (M := M) (p := p) (o + (proCat dst).length + 13)
    (shape_mid hb) fp hp (0 + 9 * xs.length + (9 * ys.length + 1)) m0 q0 pa pb xs.length
    (9 * ys.length + 1) ys.length hw (by omega) hLy (by omega) (fits_mono hfp (by omega))
    (fits_mono hfL (by omega)) (fits_mono hfL (by omega))
      (fits_mono hfp (by rw [Nat.zero_add]; omega))
    (fits_mono hfh (by rw [Nat.zero_add]; omega))
    (fun i hi => by
      have : i / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by omega)
      omega)
  obtain ⟨gm, hmid⟩ := hmid0
  have hla : (xs ++ ys).length = xs.length + ys.length := List.length_append
  obtain ⟨g, hg'⟩ := shape_det (spec := spec) (M := M) (p := p) dst o (proCat dst)
    catMid 43 rfl hb (ProPre fp hp m0 q0 f0) fp hp
    (0 + 9 * xs.length + (9 * ys.length + 1)) hb0 m0 q0 (pa + 1) 0 (0 + 9 * xs.length) pb
    (fun i => if i < 0 then (fun _ => false) i else sb w m0 (pa + 1) (0 + (i - 0)))
    (0 + 9 * xs.length) (pb + 1) 0 ys.length pb (BitCodec.encode (xs ++ ys)) 13
    (xs.length * 38 + 1 + 5) gm hpro hmid hw
    (by rw [enc_len, hla]; omega) (by omega)
    (fun i hi => by
      simp only [Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero]
      rw [sb_blob_fl hw0 hbx i (by omega), enc_gD_fl _ (by rw [hla]; omega), fl_append,
        gD_app_l (by rw [fl_length]; omega)])
    (fun t ht => by
      rw [Nat.zero_add, sb_blob_fl hw0 hby t (by omega), enc_gD_fl _ (by rw [hla]; omega),
        fl_append, gD_app_r (by rw [fl_length]; omega), fl_length,
        show 0 + 9 * xs.length + t - 9 * xs.length = t by omega])
    (by
      have := enc_gD_last (xs ++ ys)
      rw [hla] at this
      rw [show 0 + 9 * xs.length + (9 * ys.length + 1) - 1 =
        9 * (xs.length + ys.length) by omega]
      exact this)
    hdst hhb (fits_mono hfL (by omega)) (fits_mono hfp (by rw [Nat.zero_add]; omega))
    (fits_mono hfL (by omega))
    (fits_mono hfh (by
      rw [show 0 + 9 * xs.length + (9 * ys.length + 1) - 1 =
        9 * (xs.length + ys.length) by omega]))
    (fits_mono hfp (by omega))
    (fun i hi => by
      have : i / w ≤ 9 * ys.length / w := Nat.div_le_div_right (by omega)
      omega)
  rw [show 0 + 9 * xs.length + (9 * ys.length + 1) = 9 * (xs ++ ys).length + 1 by
    rw [hla]; omega] at hg'
  exact ⟨g, hg'.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

end Fins

end Computational.Proofs.WordRAM.Compile.Templates.BytesOps
