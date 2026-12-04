/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.BitsWr  -- proof-setup: allow-public-import WrPre, WrPost, wrConstOK, wrNatOK, wrBlobOK appear in statements
public import Computational.Proofs.WordRAM.Native.DesI  -- proof-setup: allow-public-import NScratch appears in SerKeepN
public import Computational.Proofs.WordRAM.Compile.Codec  -- proof-setup: allow-public-import SerFOK appears in statements
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface  -- proof-setup: allow-public-import QFree helpers appear in statements
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Native.DesCost

/-!
# Native bit-stream serializer interface, combinators, and `SerFOK` wrapper (`Native/SerI`)

**Not trusted.**

Dual of `Native/DesI.lean` + `Native/DesFOKN.lean`, built on top of the proved bit-writer leaves
of `Native/BitsWr.lean` (`wrConstOK`, `wrNatOK`, `wrBlobOK`, `wrBit_det`):

* `NSerI w enc lenR t π`: a query-free, stack-free, allocation-free serializer of `v : t.denote`
  at navigation path `π` from root `rR` (`Repr w enc hb H mem t v (navFrom mem R π)`), appending
  the exact native bit string `bits v` to the packed stream at `rC` (`WrPre` → `WrPost`, bit count
  in `lenR` with `13 ≤ lenR.val`, e.g. `regQ = r14`).
* `wrConstSeq` / `nserPrefixed`: appends any static bit prefix `pre : List Bool` (e.g. constructor
  indices `BitCodec.encode (idx : Nat)` and sum tags) in `12 * pre.length` instructions and
  `16 * pre.length` steps.
* Leaves and combinators: `nserUnit`, `nserBool`, `nserNat`, `nserBase`, `nserProd`, `nserOpt`,
  `nserSum`.
* `nwSerCode` and **`nwSer_serFOK`**: wraps any root serializer `S0 : NSerI w enc lenR t []` into a
  block meeting `Codec.SerFOK` (`src → rC / lenR`, keeping `regHp`, `regFp`, `regOut`, `regSt` at
  `lenR = regQ`) with exact native output relation:
  `Out n ws v := (ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor packBits
  writeWords)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.SerI

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Phase (regC regOut regSt)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ writeWords_below)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre SerFPost SerFOK)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false QFree QFree.append noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono navFrom NavIn navFrom_append navIn_append nav_stable navCode navCode_data navCode_safe
  writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq iteC iteC_parts
  wordsFor_split)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_navCode qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Code (putBit wrConst wrNat wrBlob putBit_length
  wrConst_length wrNat_length wrBlob_length)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPre WrPost)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne packBits_length_mono wrInv_init
  wrPost_of_inv wrBit_det wrConstOK wrNatOK wrBlobOK)

/-! ## 1. `WrPre` / `WrPost` composition and `goto` invariance -/

section WrHelpers

variable {w : Nat} {lenR : Fin numRegs}

theorem wrPre_mono {acc : List Bool} {m m' : Nat} {c : RAMCfg numRegs}
    (h : WrPre w lenR acc m c) (hm : m' ≤ m) : WrPre w lenR acc m' c :=
  { h with fit := fits_mono h.fit (by omega) }

theorem wrPre_goto {acc : List Bool} {m : Nat} {c : RAMCfg numRegs} (pc : Nat)
    (h : WrPre w lenR acc m c) : WrPre w lenR acc m (goto c pc) :=
  ⟨h.wpos, h.one, h.zero, h.wr, h.words, h.len, h.fit⟩

theorem wrPost_data {acc new : List Bool} {c d c' d' : RAMCfg numRegs}
    (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : WrPost w lenR acc new d d') : WrPost w lenR acc new c c' := by
  simp only [WrPost, hc, hc']
  exact h

theorem wrPost_nil {acc : List Bool} (c : RAMCfg numRegs) (h : WrPre w lenR acc 0 c) :
    WrPost w lenR acc [] c c :=
  (wrPost_of_inv (wrInv_init h) : WrPost w lenR acc [] c c)

/-- After `WrPost w lenR acc bs₁ c c₁`, the stream state is ready to append `bs₂` whenever the
entry `WrPre` had room for `bs₁.length + bs₂.length` bits. -/
theorem wrPre_after_post (h13 : 13 ≤ lenR.val) {acc bs₁ : List Bool} {m₂ : Nat}
    {c c₁ : RAMCfg numRegs} (hpre : WrPre w lenR acc (bs₁.length + m₂) c)
    (hp₁ : WrPost w lenR acc bs₁ c c₁) :
    WrPre w lenR (acc ++ bs₁) m₂ c₁ := by
  obtain ⟨hlen, hmem, hregs⟩ := hp₁
  have hr1 := hregs rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrZ := hregs rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrW := hregs rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrC := hregs rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨hpre.wpos, hr1.trans hpre.one, hrZ.trans hpre.zero, hrW.trans hpre.wr, ?_, hlen, ?_⟩
  · rw [hmem, hrC]
    exact wordsAt_writeWords _ _ _
  · rw [hrC, List.length_append]
    exact fits_mono hpre.fit (by omega)

/-- Transitivity of `WrPost`: appending `bs₁` then `bs₂` yields `WrPost w lenR acc (bs₁ ++ bs₂)`. -/
theorem wrPost_trans (h13 : 13 ≤ lenR.val) {acc bs₁ bs₂ : List Bool} {c c₁ c₂ : RAMCfg numRegs}
    (hw : 0 < w) (hp₁ : WrPost w lenR acc bs₁ c c₁)
    (hp₂ : WrPost w lenR (acc ++ bs₁) bs₂ c₁ c₂) :
    WrPost w lenR acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, hmem₁, hregs₁⟩ := hp₁
  obtain ⟨hlen₂, hmem₂, hregs₂⟩ := hp₂
  have hrC := hregs₁ rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨by rw [hlen₂, List.append_assoc], ?_, fun i h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · rw [hmem₂, hrC, hmem₁, List.append_assoc]
    exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp))
  · rw [hregs₂ i h1 h2 h3 h4 h5 h6 h7, hregs₁ i h1 h2 h3 h4 h5 h6 h7]

end WrHelpers

/-! ## 2. Static bit-sequence emitter `wrConstSeq` -/

/-- Emit a static list of bits `bs` via consecutive `wrConst` blocks. -/
@[expose] def wrConstSeq (lenR : Fin numRegs) : List Bool → Nat → List (RAMInstr numRegs)
  | [], _ => []
  | b :: bs, o => wrConst lenR b o ++ wrConstSeq lenR bs (o + 12)

theorem wrConstSeq_length (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), (wrConstSeq lenR bs o).length = 12 * bs.length
  | [], _ => rfl
  | b :: bs, o => by
      simp only [wrConstSeq, List.length_append, wrConst_length, wrConstSeq_length lenR bs,
        List.length_cons]
      omega

theorem qfree_wrConst (lenR : Fin numRegs) (b : Bool) (o : Nat) : QFree (wrConst lenR b o) := by
  cases b <;> exact qfree_lit rfl

theorem qfree_wrConstSeq (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), QFree (wrConstSeq lenR bs o)
  | [], _ => QFree.nil
  | b :: bs, o => (qfree_wrConst lenR b o).append (qfree_wrConstSeq lenR bs (o + 12))

theorem wrConstSeq_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : Nat), BlockAt p o (wrConstSeq lenR bs o) →
      ∃ g, DetB (spec := spec) w M p o (12 * bs.length) (WrPre w lenR acc bs.length) g
        (WrPost w lenR acc bs) (16 * bs.length)
  | [], acc, o, _ => by
      have h0 := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
        (fun i hi => by simp at hi)
      exact ⟨id, DetB.len_eq (h0.mono' (fun _ _ => trivial)
        (fun c _ hc _ => wrPost_nil c hc) (by simp)) (by simp)⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConst_length lenR b o)
      obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR b acc o h13 hb1
      have h1' := (DetB.len_eq h1 (wrConst_length lenR b o)).mono'
        (Pre' := WrPre w lenR acc ((b :: bs).length))
        (fun c hc' => wrPre_mono hc' (by simp)) (fun _ _ _ hq => hq) le_rfl
      obtain ⟨g2, h2⟩ := wrConstSeq_ok (spec := spec) lenR h13 bs (acc ++ [b]) (o + 12) hb2
      have h12 := det_seq h1' h2 (fun c _ hc' hq1 => by
        have hlen : (b :: bs).length = [b].length + bs.length := by simp; omega
        exact wrPre_after_post h13 (hlen ▸ hc') hq1)
      refine ⟨_, DetB.len_eq (h12.mono' (fun _ h => h) (fun c _ hc' ⟨hq1, hq2⟩ => ?_)
        (by simp [List.length_cons]; omega)) (by simp [List.length_cons]; omega)⟩
      simpa using wrPost_trans h13 hc'.wpos hq1 hq2

/-! ## 3. Path-based native serializer interface `NSerI` -/

/-- Entry precondition of a native serializer node for `v : t` at path `π` from root `R` in heap
window `[hb, H)`, appending `m` bits after `acc`. -/
structure NSerPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (hb H R : Nat) (t : Ty S) (v : t.denote) (π : List Bool)
    (acc : List Bool) (m : Nat) (c : RAMCfg numRegs) : Prop where
  wrPre : WrPre w lenR acc m c
  root : c.data.regs rR = R
  hpLeC : H ≤ c.data.regs rC
  navIn : NavIn c.data.mem H R π
  repr : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π)

section NSerPreLemmas

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

theorem NSerPre.fitsH {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (h : NSerPre w enc lenR hb H R t v π acc m c) : Fits w H :=
  fits_mono h.wrPre.fit (have := h.hpLeC; by omega)

theorem NSerPre.mono {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m m' : Nat}
    {c : RAMCfg numRegs} (h : NSerPre w enc lenR hb H R t v π acc m c) (hm : m' ≤ m) :
    NSerPre w enc lenR hb H R t v π acc m' c :=
  { h with wrPre := wrPre_mono h.wrPre hm }

theorem NSerPre.goto_pc {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (pc : Nat) (h : NSerPre w enc lenR hb H R t v π acc m c) :
    NSerPre w enc lenR hb H R t v π acc m (goto c pc) :=
  ⟨wrPre_goto pc h.wrPre, h.root, h.hpLeC, h.navIn, h.repr⟩

/-- Memory below `H` is untouched by `WrPost` when `H ≤ c.data.regs rC`. -/
theorem mem_below_of_wrPost {H : Nat} {acc bs : List Bool} {c c' : RAMCfg numRegs}
    (hHC : H ≤ c.data.regs rC) (hp : WrPost w lenR acc bs c c') :
    ∀ a, a < H → c'.data.mem a = c.data.mem a := by
  intro a ha
  rw [hp.2.1]
  exact writeWords_below _ _ _ (by omega)

/-- Any `NavIn` and `Repr` in `[hb, H)` survive a `WrPost` step at `rC ≥ H`. -/
theorem nserPre_after_post (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc bs₁ : List Bool} {m₂ : Nat} {c c₁ : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hp₁ : WrPost w lenR acc bs₁ c c₁) :
    NSerPre w enc lenR hb H R t v π (acc ++ bs₁) m₂ c₁ := by
  have hm := mem_below_of_wrPost hHC hp₁
  obtain ⟨eNav, hnav'⟩ := nav_stable hm R π hnav
  have hag : AgreeOn hb H c.data.mem c₁.data.mem := fun a _ ha => hm a ha
  have hrR := hp₁.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrC := hp₁.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨wrPre_after_post h13 hpre hp₁, hrR.trans hR, hrC ▸ hHC, hnav', ?_⟩
  rw [eNav]
  exact Repr_stable (w := w) (enc := enc) hag t v _ hrep

/-- `navCode π` preserves `NSerPre` and leaves `rX = navFrom c.data.mem R π`. -/
theorem nserPre_after_nav (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m : Nat} {c : RAMCfg numRegs}
    (h : NSerPre w enc lenR hb H R t v π acc m c) :
    NSerPre w enc lenR hb H R t v π acc m (execs (navCode π) c) ∧
      (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.wrPre.one
  have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨⟨⟨h.wrPre.wpos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hd, h.wrPre.one]
  · simp [hd, h.wrPre.zero]
  · simp [hd, h.wrPre.wr]
  · simp [hd]; exact h.wrPre.words
  · simp [hd, hneL, h.wrPre.len]
  · simp [hd]; exact h.wrPre.fit
  · simp [hd, h.root]
  · simp [hd]; exact h.hpLeC
  · simp [hd]; exact h.navIn
  · simp [hd]; exact h.repr
  · simp [hd, h.root]

theorem wrPost_after_nav {π acc new : List Bool} {c c' : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hp : WrPost w lenR acc new (execs (navCode π) c) c') :
    WrPost w lenR acc new c c' := by
  have hd := navCode_data π c h1
  obtain ⟨hl, hm, hr⟩ := hp
  refine ⟨hl, ?_, fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
  · simpa [hd] using hm
  · rw [hr i i1 i2 i3 i4 i5 i6 i7]
    simp [hd, i1]

/-- Execute `navCode π`, then run a block starting with `rX = navFrom mem R π`. -/
theorem det_after_navSer {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc new : List Bool}
    {m o L T : Nat} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (WrPost w lenR acc new) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre w enc lenR hb H R t v π acc m)
      (fun c => g (execs (navCode π) c))
      (WrPost w lenR acc new) ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCode_safe w H hc.fitsH π c hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ hq => hq) le_rfl
  exact (det_seq hA hrest (fun _ _ hc _ => nserPre_after_nav h13 hc)).mono'
    (fun _ h => h) (fun _ _ hc hq => wrPost_after_nav hc.wrPre.one hq.2) le_rfl

end NSerPreLemmas

/-- **Path-based native bit-stream serializer** of `t` at path `π`. -/
structure NSerI {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : t.denote → List Bool
  time : t.denote → Nat
  bits_le_time : ∀ v, (bits v).length ≤ time v
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (NSerPre w enc lenR hb H R t v π acc (bits v).length) g
      (WrPost w lenR acc (bits v)) (time v)

/-! ## 4. Leaves and combinators -/

section Combinators

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

/-- Prepend a static bit list `pre` before `A`. -/
@[expose] def nserPrefixed {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : NSerI w enc lenR t π) : NSerI w enc lenR t π where
  code o := wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length)
  len := 12 * pre.length + A.len
  code_length o := by simp [wrConstSeq_length, A.code_length]
  qfree o := (qfree_wrConstSeq lenR pre o).append (A.qfree _)
  bits v := pre ++ A.bits v
  time v := 16 * pre.length + A.time v
  bits_le_time v := by have := A.bits_le_time v; simp [List.length_append]; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
    obtain ⟨g1, h1⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o
      hb1
    have h1' := h1.mono'
      (Pre' := NSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
      (fun c hc' => wrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => hq) le_rfl
    obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
    have h12 := det_seq h1' h2 (fun c _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => wrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl⟩

/-- **`Unit`**: emits `[]` (`0` instructions, `0` steps). -/
@[expose] def nserUnit (π : List Bool) : NSerI (S := S) w enc lenR .unit π where
  code _ := []
  len := 0
  code_length _ := rfl
  qfree _ := QFree.nil
  bits _ := []
  time _ := 0
  bits_le_time _ := le_rfl
  ok {ι spec _ _} M p o _ _ _ _ acc _ := by
    have h0 := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
      (fun i hi => by simp at hi)
    exact ⟨id, DetB.len_eq (h0.mono' (fun _ _ => trivial)
      (fun c _ hc _ => wrPost_nil c hc.wrPre) le_rfl) (by simp)⟩

/-- **`Bool`**: navigates to `π`, copies `rT := rX`, and appends one bit (`[v]`). -/
@[expose] def nserBool (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerI (S := S) w enc lenR .bool π where
  code o := navCode π ++ (.copy rT rX :: putBit rC lenR false (o + (navCode π).length + 1))
  len := (navCode π).length + 12
  code_length _ := by simp [putBit_length]
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  bits v := [v]
  time _ := (navCode π).length + 12
  bits_le_time _ := by simp
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hc1, hc2⟩ := blockAt_app
      (show BlockAt p (o + (navCode π).length)
        ([RAMInstr.copy rT rX] ++ putBit rC lenR false (o + (navCode π).length + 1)) from hrest)
      rfl
    rw [Nat.add_assoc] at hc2
    have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rT rX] _ hc1) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPre w enc lenR hb H R .bool v π acc 1 c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    obtain ⟨gB, hB⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
    have hB' := DetB.len_eq hB (by simp [putBit_length] : (putBit rC lenR false _).length = 11)
    have hset : ∀ c, NSerPre w enc lenR hb H R .bool v π acc 1 c →
        c.data.regs rX = navFrom c.data.mem R π →
        Computational.Proofs.WordRAM.Native.BitsWr.WrInv w lenR c.data.mem c.data.regs acc [] 1
          (execs [RAMInstr.copy rT rX] c) ∧
        (execs [RAMInstr.copy rT rX] c).data.regs rT = if v then 1 else 0 := by
      intro c hc' hX
      have hrep : navFrom c.data.mem R π = if v then 1 else 0 := hc'.repr
      refine ⟨(wrInv_init hc'.wrPre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl, ?_⟩
      simp [exec, hX, hrep]
    have hAB := det_seq hA hB' (fun c _ ⟨hc', hX⟩ _ =>
      ⟨c.data.mem, c.data.regs, acc, [], 0, v, hset c hc' hX⟩)
    have hAB' : DetB (spec := spec) w M p (o + (navCode π).length) 12
        (fun c => NSerPre w enc lenR hb H R .bool v π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        _ (WrPost w lenR acc [v]) 12 :=
      DetB.len_eq (hAB.mono' (Q' := WrPost w lenR acc [v]) (t' := 12)
        (fun _ h => h) (fun c _ ⟨hc', hX⟩ hq => by
          have hs := hset c hc' hX
          have h2 := (hq.2 c.data.mem c.data.regs acc [] 0 v hs.1 hs.2).1
          exact wrPost_of_inv h2) (by decide)) (by decide)
    exact ⟨_, det_after_navSer h13 hnav hAB'⟩

private theorem wrPre_copy_rN {w k : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {acc : List Bool} {c : RAMCfg numRegs} (h : WrPre w lenR acc k c) :
    WrPre w lenR acc k (execs [RAMInstr.copy rN rX] c) :=
  ⟨h.wpos, by simp [exec, h.one], by simp [exec, h.zero], by simp [exec, h.wr],
   by simpa [exec] using h.words, by simp [exec, lenR_ne (i := rN) h13 (by decide), h.len],
   by simpa [exec] using h.fit⟩

private theorem nser_copyN_ok {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {t : Ty S} (π : List Bool)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o hb H R lB tB : Nat} {v : t.denote} {acc outB : List Bool}
    {PreB : RAMCfg numRegs → Prop} {gB : RAMCfg numRegs → RAMCfg numRegs}
    (hnav : BlockAt p o (navCode π))
    (hc1 : BlockAt p (o + (navCode π).length) [RAMInstr.copy rN rX])
    (hB : DetB (spec := spec) w M p (o + (navCode π).length + 1) lB PreB gB (WrPost w lenR acc outB) tB)
    (hPreB : ∀ c, NSerPre w enc lenR hb H R t v π acc outB.length c →
      c.data.regs rX = navFrom c.data.mem R π → PreB (execs [RAMInstr.copy rN rX] c)) :
    ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + lB))
      (NSerPre w enc lenR hb H R t v π acc outB.length) g (WrPost w lenR acc outB)
      ((navCode π).length + 1 + tB) := by
  have hA := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rN rX] _ hc1) (rfl : _ = 1)).mono'
    (Pre' := fun c => NSerPre w enc lenR hb H R t v π acc outB.length c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
  have hAB := (det_seq hA hB (fun c _ ⟨hc', hX⟩ _ => hPreB c hc' hX)).mono'
    (Q' := WrPost w lenR acc outB) (t' := 1 + tB) (fun _ h => h)
    (fun _ _ _ hq => ⟨hq.2.1, by simpa [exec] using hq.2.2.1, fun i i1 i2 i3 i4 i5 i6 i7 => by
      rw [hq.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i5]⟩) le_rfl
  exact ⟨_, (det_after_navSer h13 hnav hAB).mono' (t' := (navCode π).length + 1 + tB)
    (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

/-- **Framed `ℕ`**: navigates to `π`, copies `rN := rX`, and runs `wrNat` (`BitCodec.encode v`). -/
@[expose] def nserNat (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerI (S := S) w enc lenR .nat π where
  code o := navCode π ++ (.copy rN rX :: wrNat lenR (o + (navCode π).length + 1))
  len := (navCode π).length + 52
  code_length _ := by simp [wrNat_length]
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  bits v := BitCodec.encode (v : Nat)
  time v := (navCode π).length + 1 + (32 * (BitCodec.encode (v : Nat)).length + 40)
  bits_le_time _ := by omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
    rw [Nat.add_assoc] at hc2
    obtain ⟨gB, hB⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
      (o := o + (navCode π).length + 1) (len := 51) (t := 32 * (BitCodec.encode (v : Nat)).length + 40)
      (fun d => Fits w (v : Nat) ∧ WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
      (fun _ => ()) (fun _ d => Fits w (v : Nat) ∧ WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
      (WrPost w lenR acc (BitCodec.encode (v : Nat))) (fun _ h => h) fun _ => by
        by_cases hfv : Fits w (v : Nat)
        · obtain ⟨g, hg⟩ := wrNatOK (spec := spec) (w := w) (M := M) (p := p) lenR v acc _ h13 hfv hc2
          exact ⟨g, (DetB.len_eq hg (wrNat_length _ _)).mono' (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩
        · exact ⟨id, (Computational.Proofs.WordRAM.Compile.MacroExtDet.det_vac (spec := spec)
            (w := w) (M := M) (p := p) _ 51 _ id (fun _ _ => False)).mono'
            (fun _ h => absurd h.1 hfv) (fun _ _ h _ => absurd h.1 hfv) le_rfl⟩
    exact nser_copyN_ok h13 π hnav hc1 hB fun c hc' hX =>
      ⟨hc'.repr.2, wrPre_copy_rN h13 hc'.wrPre, by simp [exec, hX, hc'.repr.1]⟩

/-- **Base sort blob (`enc b v`)**: navigates to `π`, copies `rN := rX`, and runs `wrBlob`. -/
@[expose] def nserBase (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    NSerI (S := S) w enc lenR (.base b) π where
  code o := navCode π ++ (.copy rN rX :: wrBlob lenR (o + (navCode π).length + 1))
  len := (navCode π).length + 28
  code_length _ := by simp [wrBlob_length]
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_lit rfl))
  bits v := enc b v
  time v := (navCode π).length + 1 + (24 * (enc b v).length + 16)
  bits_le_time _ := by omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
    rw [Nat.add_assoc] at hc2
    obtain ⟨gB, hB⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
      (o := o + (navCode π).length + 1) (len := 27) (t := 24 * (enc b v).length + 16)
      (fun d => ∃ x, WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        Computational.Proofs.WordRAM.Compile.Interface.BlobAt w d.data.mem hb H x (enc b v) ∧
        H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      (fun d => d.data.regs rN)
      (fun x d => WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        Computational.Proofs.WordRAM.Compile.Interface.BlobAt w d.data.mem hb H x (enc b v) ∧
        H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      (WrPost w lenR acc (enc b v))
      (fun _ ⟨_, h1, h2, h3, h4, h5⟩ => by subst h2; exact ⟨h1, rfl, h3, h4, h5⟩) fun x => by
        obtain ⟨g, hg⟩ := wrBlobOK (spec := spec) (w := w) (M := M) (p := p) lenR hb H x (enc b v) acc _ h13 hc2
        exact ⟨g, (DetB.len_eq hg (wrBlob_length _ _)).mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩
    exact nser_copyN_ok h13 π hnav hc1 hB fun c hc' hX => by
      obtain ⟨_, _, hBl⟩ := hc'.repr; have := hBl.2.2.1; have := hc'.hpLeC
      exact ⟨navFrom c.data.mem R π, wrPre_copy_rN h13 hc'.wrPre, by simp [exec, hX],
        by simpa [exec] using hBl, by simpa [exec] using hc'.hpLeC, fits_mono hc'.wrPre.fit (by omega)⟩

/-- **Product (`A.bits v.1 ++ B.bits v.2`)**: runs `A` at `π ++ [false]`, then `B` at `π ++ [true]`. -/
@[expose] def nserProd {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : NSerI w enc lenR u (π ++ [true])) :
    NSerI w enc lenR (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by
    have h1 := A.bits_le_time v.1
    have h2 := B.bits_le_time v.2
    simp only [List.length_append]
    omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
    obtain ⟨g1, h1⟩ := A.ok (spec := spec) M p o hb H R v.1 acc hb1
    have h1' := h1.mono'
      (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
      (fun c hc' => by
        obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
        refine ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
          navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
        rw [navFrom_append]
        simpa using hr1)
      (fun _ _ _ hq => hq) le_rfl
    obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
    have h12 := det_seq h1' h2 (fun c _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    exact ⟨_, h12.mono' (fun _ h => h)
      (fun _ _ hc' ⟨hq1, hq2⟩ => wrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl⟩

private theorem nser_tag_child_det {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {tp tc : Ty S} {π : List Bool} {dir : Bool}
    (C : NSerI w enc lenR tc (π ++ [dir])) (tag : Bool)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o hb H R : Nat} {vp : tp.denote} {vc : tc.denote} {acc : List Bool}
    (hblk : BlockAt p o (wrConst lenR tag o ++ C.code (o + 12)))
    (hstep : ∀ c, NSerPre w enc lenR hb H R tp vp π acc (1 + (C.bits vc).length) c →
      navFrom c.data.mem R π + (if dir then 1 else 0) < H ∧
      Repr w enc hb H c.data.mem tc vc (c.data.mem (navFrom c.data.mem R π + if dir then 1 else 0))) :
    ∃ g, DetB (spec := spec) w M p o (wrConst lenR tag o ++ C.code (o + 12)).length
      (NSerPre w enc lenR hb H R tp vp π acc (1 + (C.bits vc).length)) g
      (WrPost w lenR acc (tag :: C.bits vc)) (16 + C.time vc) := by
  obtain ⟨h1b, h2b⟩ := blockAt_app hblk (wrConst_length lenR tag _)
  obtain ⟨g1, h1⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR tag acc _ h13 h1b
  have h1' := (DetB.len_eq h1 (wrConst_length _ _ _)).mono'
    (Pre' := NSerPre w enc lenR hb H R tp vp π acc (1 + (C.bits vc).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by omega)) (fun _ _ _ hq => hq) le_rfl
  obtain ⟨g2, h2⟩ := C.ok (spec := spec) M p _ hb H R vc (acc ++ [tag]) h2b
  have h12 := det_seq h1' h2 fun c _ hc' hq1 => by
    obtain ⟨hxH, hr⟩ := hstep c hc'
    exact nserPre_after_post h13
      (show WrPre w lenR acc ([tag].length + (C.bits vc).length) c from hc'.wrPre)
      hc'.root hc'.hpLeC (navIn_append _ _ _ _ dir hc'.navIn hxH)
      (by rw [navFrom_append]; exact hr) hq1
  exact ⟨_, DetB.len_eq (h12.mono' (fun _ h => h)
    (fun _ _ hc' ⟨hq1, hq2⟩ => wrPost_trans h13 hc'.wrPre.wpos hq1 hq2) le_rfl)
    (by simp [wrConst_length, C.code_length])⟩

/-- **`Option t`**: `none ↦ [false]`, `some a ↦ true :: A.bits a` (`instBitCodecOption`). -/
@[expose] def nserOpt {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) : NSerI w enc lenR (.opt t) π where
  code o :=
    navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => wrConst lenR true o' ++ A.code (o' + 12))
      (fun o' => wrConst lenR false o')
  len := (navCode π).length + ((12 + A.len) + 2 + 12)
  code_length _ := by simp [iteC, wrConst_length, A.code_length]; omega
  qfree _ := (qfree_navCode π).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (A.qfree _))
    (fun _ => qfree_wrConst lenR false _))
  bits
    | none => [false]
    | some a => true :: A.bits a
  time
    | none => (navCode π).length + 18
    | some a => (navCode π).length + 18 + A.time a
  bits_le_time
    | none => by simp
    | some a => by have := A.bits_le_time a; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    cases v with
    | none =>
        obtain ⟨g0, h0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
        have hI := det_ite_true (.eq rX rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
          hbr hj (DetB.len_eq h0 (wrConst_length _ _ _))
          (fun _ _ ⟨hc', hX⟩ => by have hrep : navFrom _ R π = 0 := hc'.repr; simp [condHolds, hX, hrep, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre)
        exact ⟨_, det_after_navSer h13 hnav (DetB.len_eq (hI.mono' (Q' := WrPost w lenR acc [false]) (t' := 18)
          (fun _ h => h) (fun c _ _ hq => wrPost_data (goto_data c _).symm rfl hq) (by decide))
          (by simp [wrConst_length, A.code_length]))⟩
    | some a =>
        obtain ⟨_, h12'⟩ := nser_tag_child_det (spec := spec) (M := M) (tp := .opt t) (vp := some a) h13 A true hE fun _ hc' => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.repr; exact ⟨by simp; omega, by simpa using hr⟩
        have hI := det_ite_false (.eq rX rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
            c.data.regs rX = navFrom c.data.mem R π)
          hbr hj h12'
          (fun _ _ ⟨hc', hX⟩ => by have := hc'.repr.1; simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        exact ⟨_, (det_after_navSer h13 hnav (DetB.len_eq (hI.mono' (Q' := WrPost w lenR acc (true :: A.bits a))
          (t' := 18 + A.time a) (fun _ h => h)
          (fun c _ _ hq => wrPost_data (goto_data c _).symm (goto_data _ _) hq) (by omega))
          (by simp [wrConst_length, A.code_length]))).mono'
          (t' := (navCode π).length + 18 + A.time a) (fun _ h => h.mono (by simp; omega)) (fun _ _ _ hq => hq) (by omega)⟩

/-- **`Sum t u`**: `.inl a ↦ false :: A.bits a`, `.inr b ↦ true :: B.bits b` (`instBitCodecSum`). -/
@[expose] def nserSum {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true])) :
    NSerI w enc lenR (.sum t u) π where
  code o :=
    navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
      (fun o' => wrConst lenR false o' ++ A.code (o' + 12)))
  len := (navCode π).length + (1 + ((12 + B.len) + 2 + (12 + A.len)))
  code_length _ := by simp [iteC, wrConst_length, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (B.qfree _))
    (fun _ => (qfree_wrConst lenR false _).append (A.qfree _))))
  bits
    | .inl a => false :: A.bits a
    | .inr b => true :: B.bits b
  time
    | .inl a => (navCode π).length + 19 + A.time a
    | .inr b => (navCode π).length + 19 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; simp; omega
    | .inr b => by have := B.bits_le_time b; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app (b₁ := [RAMInstr.load rT rX])
      (b₂ := iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
        (fun o' => wrConst lenR false o' ++ A.code (o' + 12))) hrest rfl
    dsimp only [List.length_singleton] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    set mBits : Nat := match v with | .inl a => 1 + (A.bits a).length | .inr b => 1 + (B.bits b).length
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    have hLoadPre : ∀ c, NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
        c.data.regs rX = navFrom c.data.mem R π →
        NSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
        (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := fun c hc' hX =>
      ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
        by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
        by simp [exec, lenR_ne (i := rT) h13 (by decide), hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩
    have finish : ∀ {lI tI} {outB : List Bool} {gI},
        lI = (12 + B.len) + 2 + (12 + A.len) →
        DetB (spec := spec) w M p (o + (navCode π).length + 1) lI
          (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          gI (fun c c' => WrPost w lenR acc outB c c') tI →
        outB.length = mBits →
        ∃ g, DetB (spec := spec) w M p o ((navCode π).length + (1 + ((12 + B.len) + 2 + (12 + A.len))))
          (NSerPre w enc lenR hb H R (.sum t u) v π acc outB.length) g (WrPost w lenR acc outB)
          ((navCode π).length + 1 + tI) := fun {lI tI outB gI} hlI hI hlen => by
      have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      have hLI' := DetB.len_eq (len' := 1 + ((12 + B.len) + 2 + (12 + A.len)))
        (hLI.mono' (Q' := WrPost w lenR acc outB) (t' := 1 + tI) (fun _ h => h)
          (fun _ _ _ hq => ⟨hq.2.1, by simpa [exec] using hq.2.2.1, fun i i1 i2 i3 i4 i5 i6 i7 => by
            rw [hq.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i2]⟩) le_rfl) (by omega)
      exact ⟨_, (det_after_navSer h13 hnav hLI').mono'
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) v π acc outB.length)
        (t' := (navCode π).length + 1 + tI)
        (fun _ h => h.mono (by omega)) (fun _ _ _ hq => hq) (by omega)⟩
    cases v with
    | inl a =>
        obtain ⟨_, h12'⟩ := nser_tag_child_det (spec := spec) (M := M) (tp := .sum t u) (vp := .inl a) h13 A false hT fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr; exact ⟨by simp; omega, by simpa using hr⟩
        have hI := (det_ite_true (.eq rT rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length) c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj h12'
          (fun _ _ ⟨hc', hT0⟩ => by have htag : _ = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)).mono' (t' := 18 + A.time a) (fun _ h => h)
          (fun _ _ _ hq => wrPost_data (goto_data _ _).symm rfl hq) (by omega)
        obtain ⟨g, hg⟩ := finish (by simp [wrConst_length, A.code_length, B.code_length]) hI (by simp [mBits]; omega)
        exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by dsimp; omega)⟩
    | inr b =>
        obtain ⟨_, h12'⟩ := nser_tag_child_det (spec := spec) (M := M) (tp := .sum t u) (vp := .inr b) h13 B true hE fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr; exact ⟨by simp; omega, by simpa using hr⟩
        have hI := (det_ite_false (.eq rT rZ)
          (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length) c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj h12'
          (fun _ _ ⟨hc', hT0⟩ => by have htag : _ = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)).mono' (t' := 18 + B.time b) (fun _ h => h)
          (fun _ _ _ hq => wrPost_data (goto_data _ _).symm (goto_data _ _) hq) (by omega)
        obtain ⟨g, hg⟩ := finish (by simp [wrConst_length, A.code_length, B.code_length]) hI (by simp [mBits]; omega)
        exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ h => h) (by dsimp; omega)⟩

end Combinators

/-! ## 5. `nwSerCode` wrapper meeting `Codec.SerFOK` -/

/-- Setup segment (5 instructions): `rR := src`, constants `rONE = 1`, `rZ = 0`, `rWR = w`,
`lenR := 0`. -/
@[expose] def nwSerPre (w : Nat) (src lenR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.copy rR src, .const rONE 1, .const rZ 0, .const rWR w, .const lenR 0]

/-- Epilogue segment (5 instructions): `rC := rC + wordsFor w lenR` (`lenR / w + (lenR % w) /
(lenR % w)`). -/
@[expose] def nwSerPost (lenR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.bin .div rI lenR rWR, .bin .mod rT lenR rWR, .bin .div rT rT rT,
   .bin .add rI rI rT, .bin .add rC rC rI]

theorem nwSerPre_length (w : Nat) (src lenR : Fin numRegs) :
    (nwSerPre w src lenR).length = 5 := rfl

theorem nwSerPost_length (lenR : Fin numRegs) : (nwSerPost lenR).length = 5 := rfl

/-- Wrapped `SerFOK` block around a root native serializer `S0 : NSerI w enc lenR t []`. -/
@[expose] def nwSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  nwSerPre w src lenR ++ (S0.code (o + 5) ++ nwSerPost lenR)

theorem nwSerCode_length {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    (nwSerCode S0 src o).length = 5 + S0.len + 5 := by
  simp [nwSerCode, nwSerPre, nwSerPost, S0.code_length]; omega

theorem qfree_nwSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat) :
    QFree (nwSerCode S0 src o) :=
  (qfree_lit rfl).append ((S0.qfree (o + 5)).append (qfree_lit rfl))

/-- Registers preserved by `nwSerCode`: everything outside `NScratch`, `rR`, `rC`, `rONE`, `rZ`,
`rWR`, and `lenR`. -/
@[expose] def SerKeepN (lenR : Fin numRegs) (i : Fin numRegs) : Prop :=
  ¬ NScratch i ∧ i ≠ rR ∧ i ≠ rC ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ lenR

theorem serKeepN_regFp_regQ : SerKeepN regQ regFp :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem serKeepN_regOut_regQ : SerKeepN regQ regOut :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem serKeepN_regSt_regQ : SerKeepN regQ regSt :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem nwSerPre_safe {w : Nat} (hw : 0 < w) (src lenR : Fin numRegs) (c : RAMCfg numRegs) :
    SafeAll w (nwSerPre w src lenR) c := by
  have hw2 : Fits w w := Nat.lt_two_pow_self
  have h1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have h0 : Fits w 0 := Nat.two_pow_pos w
  simp [nwSerPre, SafeAll, Safe, h1, h0, hw2]

theorem nwSerPre_facts (w : Nat) (src lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) :
    (execs (nwSerPre w src lenR) c).data.mem = c.data.mem ∧
    (execs (nwSerPre w src lenR) c).data.regs rR = c.data.regs src ∧
    (execs (nwSerPre w src lenR) c).data.regs rONE = 1 ∧
    (execs (nwSerPre w src lenR) c).data.regs rZ = 0 ∧
    (execs (nwSerPre w src lenR) c).data.regs rWR = w ∧
    (execs (nwSerPre w src lenR) c).data.regs lenR = 0 ∧
    ∀ i, i ≠ rR → i ≠ rONE → i ≠ rZ → i ≠ rWR → i ≠ lenR →
      (execs (nwSerPre w src lenR) c).data.regs i = c.data.regs i := by
  have hLR : lenR ≠ rR := lenR_ne h13 (by decide)
  have hL1 : lenR ≠ rONE := lenR_ne h13 (by decide)
  have hLZ : lenR ≠ rZ := lenR_ne h13 (by decide)
  have hLW : lenR ≠ rWR := lenR_ne h13 (by decide)
  refine ⟨by simp [nwSerPre, exec], ?_, ?_, ?_, ?_, ?_, fun i a b d e f => ?_⟩
  · simp [nwSerPre, exec, hLR.symm]
  · simp [nwSerPre, exec, hL1.symm]
  · simp [nwSerPre, exec, hLZ.symm]
  · simp [nwSerPre, exec, hLW.symm]
  · simp [nwSerPre, exec]
  · simp [nwSerPre, exec, a, b, d, e, f]

theorem nwSerPost_safe {w : Nat} (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hwr : c.data.regs rWR = w)
    (hfit : Fits w (c.data.regs rC + c.data.regs lenR)) :
    SafeAll w (nwSerPost lenR) c := by
  have hLI : lenR ≠ rI := lenR_ne h13 (by decide)
  set n := c.data.regs lenR
  have hwf : wordsFor w n ≤ n := wordsFor_le_self w n
  have hsplit := wordsFor_split (w := w) (n := n) hw
  have hmod : Fits w (n % w) := lt_trans (Nat.mod_lt n hw) Nat.lt_two_pow_self
  have hdiv : Fits w (n / w) := fits_mono hfit (le_trans (Nat.div_le_self n w) (by omega))
  have hself : Fits w (n % w / (n % w)) :=
    fits_mono hmod (Nat.div_le_self _ _)
  have hwfF : Fits w (n / w + n % w / (n % w)) :=
    fits_mono hfit (by rw [← hsplit]; omega)
  have hCF : Fits w (c.data.regs rC + (n / w + n % w / (n % w))) :=
    fits_mono hfit (by rw [← hsplit]; omega)
  simp [nwSerPost, SafeAll, Safe, exec, RAMBinOp.eval, hwr, hLI, n, hdiv, hmod, hself, hwfF, hCF]

theorem nwSerPost_facts {w : Nat} (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hwr : c.data.regs rWR = w) :
    (execs (nwSerPost lenR) c).data.mem = c.data.mem ∧
    (execs (nwSerPost lenR) c).data.regs rC = c.data.regs rC + wordsFor w (c.data.regs lenR) ∧
    ∀ i, i ≠ rI → i ≠ rT → i ≠ rC → (execs (nwSerPost lenR) c).data.regs i = c.data.regs i := by
  have hLI : lenR ≠ rI := lenR_ne h13 (by decide)
  refine ⟨by simp [nwSerPost, exec], ?_, fun i a b d => ?_⟩
  · simp [nwSerPost, exec, RAMBinOp.eval, hwr, hLI, ← wordsFor_split hw]
  · simp [nwSerPost, exec, a, b, d]

/-- **`nwSerCode S0` meets `Codec.SerFOK`** for any `Keep ⊆ SerKeepN lenR`, any budget
`tS v ≥ 5 + S0.time v + 5`, and any `Out` satisfied by `((S0.bits v).length, packBits w (S0.bits v))`. -/
theorem nwSer_serFOK_of {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : NSerI w enc lenR t [])
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    {tS : t.denote → Nat} (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v)
    {Out : Nat → List Nat → t.denote → Prop}
    (hOut : ∀ v, Out (S0.bits v).length (packBits w (S0.bits v)) v)
    (hc : BlockAt p o (nwSerCode S0 src o)) :
    SerFOK (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR Keep t tS Out := by
  intro v
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  have hP : DetB (spec := spec) w M p o 5 (SerFPre w enc hb src regC (tS v) t v)
      (execs (nwSerPre w src lenR)) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o hbP).mono'
      (fun c _ => nwSerPre_safe hw src lenR c) (fun _ _ _ _ => trivial) le_rfl
  obtain ⟨gMid, hMid⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + 5) (len := S0.len) (t := S0.time v)
    (fun d => NSerPre w enc lenR hb (d.data.regs regHp) (d.data.regs rR) t v [] []
      (S0.bits v).length d)
    (fun d => (d.data.regs regHp, d.data.regs rR))
    (fun hr d => NSerPre w enc lenR hb hr.1 hr.2 t v [] [] (S0.bits v).length d ∧
      (d.data.regs regHp, d.data.regs rR) = hr)
    (WrPost w lenR [] (S0.bits v))
    (fun _ h => ⟨h, rfl⟩)
    (fun hr => by
      obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p (o + 5) hb hr.1 hr.2 v [] hbS
      exact ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ _ hq _ => hq) le_rfl⟩)
  have h1 := det_seq hP hMid (fun c _ hpre _ => by
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c
    have rHp1 : (execs (nwSerPre w src lenR) c).data.regs regHp = c.data.regs regHp :=
      ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
      ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have hbt := S0.bits_le_time v
    have htSv := htS v
    have hW0 : WordsAt (execs (nwSerPre w src lenR) c).data.mem
        ((execs (nwSerPre w src lenR) c).data.regs rC) (packBits w []) := by
      intro _ hk
      have h0 : wordsFor w 0 = 0 := by
        simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
      have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
      simp [h0] at hk'
    refine ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, ?_⟩, rfl, ?_, trivial, ?_⟩
    · rw [rC1]
      exact fits_mono hpre.2.2 (by simp; omega)
    · rw [rHp1, rC1]
      exact hpre.2.1
    · rw [rHp1, m1, rR1]
      exact hpre.1)
  have hE : DetB (spec := spec) w M p (o + (5 + S0.len)) 5
      (fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
      (execs (nwSerPost lenR)) (fun _ _ => True) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _ hbE).mono'
      (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit) (fun _ _ _ _ => trivial) le_rfl
  have h2 := det_seq h1 hE (fun c _ hpre ⟨_, hq1⟩ => by
    obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
    have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
      ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    have rWR2 : (gMid (execs (nwSerPre w src lenR) c)).data.regs rWR = w := by
      rw [hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm, rWR1]
    have rC2 : (gMid (execs (nwSerPre w src lenR) c)).data.regs rC = c.data.regs regC := by
      rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm, rC1]
    have hbt := S0.bits_le_time v
    have htSv := htS v
    refine ⟨rWR2, ?_⟩
    rw [rC2, hq1.1]
    exact fits_mono hpre.2.2 (by simp; omega))
  have hNQ := noQ_of_block hc (qfree_nwSerCode S0 src o)
  rw [nwSerCode_length] at hNQ
  refine ⟨_, h2.mono (fun _ h => h) (fun c c' hcc hh => ?_) (htS v)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  obtain ⟨hpc', rfl, ⟨⟨-, hq1⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  set d := execs (nwSerPre w src lenR) c
  set e := gMid d
  obtain ⟨m1, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
  have rC1 : d.data.regs rC = c.data.regs regC :=
    ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have rWR2 : e.data.regs rWR = w := by
    rw [hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm, rWR1]
  have rC2 : e.data.regs rC = c.data.regs regC := by
    rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm, rC1]
  obtain ⟨m3, rC3, ro3⟩ := nwSerPost_facts hw lenR h13 e rWR2
  have rL3 : (execs (nwSerPost lenR) e).data.regs lenR = (S0.bits v).length := by
    rw [ro3 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)),
      hq1.1, List.nil_append]
  have hpLen : (packBits w (S0.bits v)).length = wordsFor w (S0.bits v).length :=
    packBits_length hw (S0.bits v)
  have hwfLe : wordsFor w (S0.bits v).length ≤ (S0.bits v).length :=
    wordsFor_le_self w (S0.bits v).length
  have hbt := S0.bits_le_time v
  have htSv := htS v
  refine ⟨packBits w (S0.bits v), ?_, ?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
  · rw [rL3]
    exact hOut v
  · rw [hpLen]
    omega
  · rw [m3, hq1.2.1, List.nil_append, m1, rC1]
  · change (execs (nwSerPost lenR) e).data.regs rC = c.data.regs regC + (packBits w (S0.bits v)).length
    rw [rC3, rC2, hq1.1, List.nil_append, hpLen]
  · rw [ro3 regHp (by decide) (by decide) (by decide),
      hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm,
      ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
  · obtain ⟨hs, hR, hC, h1, hZ, hW, hL⟩ := hKeep i hi
    obtain ⟨hx, ht, hi', hd, hn, hsb⟩ := nscr_ne hs
    rw [ro3 i hi' ht hC, hq1.2.2 i hx ht hi' hd hn hsb hL, ro1 i hR h1 hZ hW hL]

/-- **`nwSerCode S0` meets `Codec.SerFOK` with exact `packBits` output.** -/
theorem nwSer_serFOK {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : NSerI w enc lenR t [])
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs)
    (hc : BlockAt p o (nwSerCode S0 src o)) :
    SerFOK (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR (SerKeepN lenR) t
      (fun v => 5 + S0.time v + 5)
      (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) :=
  nwSer_serFOK_of hw h13 S0 M p o hb src (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hc

end Computational.Proofs.WordRAM.Native.SerI
