/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesI  -- proof-setup: allow-public-import

/-!
# Native deserializer: composite nodes (NativeDes)

**Not trusted.**

Products reuse the word-level product cell `[slot0, slot1, savedD]` (`desProdP1`, `desProdP2`,
`desRestoreR`): the native stream is read in order, so the first component's bits come first.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.DesComb

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_stable
  Repr_transfer execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desRestoreR
  desRestoreR_facts desRestoreR_safe desProdP1 desProdP2 desProdP1_facts desProdP1_safe
  desProdP2_facts desProdP2_safe)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI bitsAt_frame
  RdAll rdPre_of fixBits_one_one fixBits_one_zero)
open Computational.Proofs.WordRAM.Native.Code (rdFix)
open Computational.Proofs.WordRAM.Native.Layout (fixBits)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desOptArmP desOptArmP_facts
  desSumArmP desSumArmP_facts)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Products -/

section Prod

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

private theorem ndesPre_of_step {w n : Nat} {bs : List Bool} {c0 c : RAMCfg numRegs}
    (hw : 0 < w) (h1 : c0.data.regs rONE = 1) (h0 : c0.data.regs rZ = 0) (hwr : c0.data.regs rWR = w)
    (hregs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c.data.regs i = c0.data.regs i)
    (hbits : BitsAt w c.data.mem (c0.data.regs rC) (c.data.regs rSB) bs)
    (hsR : c0.data.regs rC + (c.data.regs rSB + bs.length) / w < c.data.regs rR)
    (hRhp : c.data.regs rR < c.data.regs regHp)
    (hfitS : Fits w (c0.data.regs rC + c.data.regs rSB + bs.length))
    (hfitH : Fits w (c.data.regs regHp + n + bs.length + 2)) :
    NDesPre w bs n c :=
  have rC' := hregs rC (by decide) (by decide) (by decide)
  ⟨hw, (hregs rONE (by decide) (by decide) (by decide)).trans h1,
   (hregs rZ (by decide) (by decide) (by decide)).trans h0,
   (hregs rWR (by decide) (by decide) (by decide)).trans hwr,
   rC'.symm ▸ hbits, rC'.symm ▸ hsR, hRhp, rC'.symm ▸ hfitS, hfitH⟩

/-- **Product core**: `desProdP1 ; A ; desProdP2 ; B ; desRestoreR` on the stream `bs1 ++ bs2`. -/
theorem prod_core {t u : Ty S} (v1 : t.denote) (v2 : u.denote) (bs1 bs2 : List Bool)
    (n1 n2 lA lB tA tB o : Nat) (gA gB : RAMCfg numRegs → RAMCfg numRegs)
    (hA : DetB (spec := spec) w M p (o + 6) lA (NDesPre w bs1 n1) gA (NDesPost w enc t v1 bs1 n1) tA)
    (hB : DetB (spec := spec) w M p (o + 6 + lA + 1) lB (NDesPre w bs2 n2) gB
      (NDesPost w enc u v2 bs2 n2) tB)
    (hP1 : BlockAt p o desProdP1) (hP2 : BlockAt p (o + 6 + lA) desProdP2)
    (hP3 : BlockAt p (o + 6 + lA + 1 + lB) desRestoreR) :
    ∃ g, DetB (spec := spec) w M p o (6 + (lA + (1 + (lB + 2))))
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g
      (NDesPost w enc (.prod t u) (v1, v2) (bs1 ++ bs2) (3 + n1 + n2))
      (6 + (tA + (1 + (tB + 2)))) := by
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
  obtain ⟨hb1, hb2⟩ := bitsAt_append.mp hbits
  simp only [List.length_append] at hsR hfitS hfitH
  have hdiv1 : (c0.data.regs rSB + bs1.length) / w ≤
      (c0.data.regs rSB + (bs1.length + bs2.length)) / w := Nat.div_le_div_right (by omega)
  have hdiv2 : (c0.data.regs rSB + bs1.length + bs2.length) / w =
      (c0.data.regs rSB + (bs1.length + bs2.length)) / w := by rw [Nat.add_assoc]
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desProdP1 c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
  rw [hc1] at m1 r1R r1Hp r1o
  have hD1 : DetB (spec := spec) w M p o 6 (fun c => c = c0) (execs desProdP1) (fun _ _ => True) 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o hP1).mono'
      (fun _ h => h ▸ desProdP1_safe c0 h1 (fits_mono hfitH (by omega))) (fun _ _ _ _ => trivial) le_rfl
  have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
    fun i hi hR hh => r1o i hR (nscr_ne hi).2.1 hh
  have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
  have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 → c1.data.mem x = c0.data.mem x :=
    fun x hx1 hx2 => by rw [m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
  have hpreA : NDesPre w bs1 n1 c1 := ndesPre_of_step hw h1 h0 hwr r1o'
    (by rw [r1SB]; exact bitsAt_frame hw (fun x hx => hm1 x (by omega) (by omega)) hb1)
    (by rw [r1SB, r1R]; omega) (by rw [r1R, r1Hp]; omega)
    (by rw [r1SB]; exact fits_mono hfitS (by omega)) (by rw [r1Hp]; exact fits_mono hfitH (by omega))
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  obtain ⟨hpc2, ⟨hpA, sbA, reprA, memA, regsA⟩, -⟩ := hA.facts (by rw [← hc1, execs_pc, hpc]; rfl) hpreA
  rw [hc2] at hpc2 hpA sbA reprA memA regsA; rw [r1Hp] at hpA reprA memA; rw [r1R] at reprA memA; rw [r1SB] at sbA
  have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i :=
    fun i hi hR hh => (regsA i hi hh).trans (r1o' i hi hR hh)
  have r2R : c2.data.regs rR = c0.data.regs regHp := (regsA rR (by decide) (by decide)).trans r1R
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
  obtain ⟨c3, hc3⟩ : ∃ c3, execs desProdP2 c2 = c3 := ⟨_, rfl⟩
  obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2
  rw [hc3] at m3 r3R r3o; rw [r2R, c2ONE] at r3R
  have hD2 : DetB (spec := spec) w M p (o + 6 + lA) 1 (fun c => c = c2) (execs desProdP2) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 _ hP2).mono'
      (fun _ h => h ▸ desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
      (fun _ _ _ _ => trivial) le_rfl
  have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
    fun i hi hR hh => (r3o i hR).trans (r2o i hi hR hh)
  have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + n1 := (r3o regHp (by decide)).trans hpA
  have r3SB : c3.data.regs rSB = c0.data.regs rSB + bs1.length := (r3o rSB (by decide)).trans sbA
  have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
    fun x hx1 hx2 => by rw [m3, memA x (by omega) (Or.inl (by omega)), hm1 x hx2 (by omega)]
  have hpreB : NDesPre w bs2 n2 c3 := ndesPre_of_step hw h1 h0 hwr r3o'
    (by rw [r3SB]; exact bitsAt_frame hw (fun x hx => hm3 x (by omega) (by omega)) hb2)
    (by rw [r3SB, r3R]; omega) (by rw [r3R, r3Hp]; omega)
    (by rw [r3SB]; exact fits_mono hfitS (by omega)) (by rw [r3Hp]; exact fits_mono hfitH (by omega))
  obtain ⟨c4, hc4⟩ : ∃ c4, gB c3 = c4 := ⟨_, rfl⟩
  obtain ⟨_, ⟨hpB, sbB, reprB, memB, regsB⟩, -⟩ := hB.facts (by rw [← hc3, execs_pc, hpc2]; rfl) hpreB
  rw [hc4] at hpB sbB reprB memB regsB; rw [r3Hp] at hpB reprB memB; rw [r3R] at reprB memB; rw [r3SB] at sbB
  have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := (regsB rR (by decide) (by decide)).trans r3R
  have r4o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c4.data.regs i = c0.data.regs i :=
    fun i hi hR hh => (regsB i hi hh).trans (r3o' i hi hR hh)
  have c4ONE : c4.data.regs rONE = 1 := (r4o rONE (by decide) (by decide) (by decide)).trans h1
  have m4S : c4.data.mem (c0.data.regs regHp + 1 + 1) = c0.data.regs rR := by
    rw [memB _ (by omega) (Or.inl (by omega)), m3, memA _ (by omega) (Or.inl (by omega)), m1, Function.update_self]
  obtain ⟨c5, hc5⟩ : ∃ c5, execs desRestoreR c4 = c5 := ⟨_, rfl⟩
  obtain ⟨m5, r5R, r5o⟩ := desRestoreR_facts c4
  rw [hc5] at m5 r5R r5o; rw [r4R, c4ONE, m4S] at r5R
  have hD3 : DetB (spec := spec) w M p (o + 6 + lA + 1 + lB) 2 (fun c => c = c4) (execs desRestoreR) (fun _ _ => True) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ hP3).mono'
      (fun _ h => h ▸ desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by omega)))
      (fun _ _ _ _ => trivial) le_rfl
  have htot : c0.data.regs regHp + 1 + 1 + 1 + n1 + n2 = c0.data.regs regHp + (3 + n1 + n2) := by omega
  have h04 := det_seq hD1 (det_seq (hA.mono' (Pre' := fun c => c = c1) (fun _ h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl)
    (det_seq hD2 (det_seq (hB.mono' (Pre' := fun c => c = c3) (fun _ h => h ▸ hpreB) (fun _ _ _ h => h) le_rfl) hD3
      (fun _ _ h _ => by rw [h, hc4])) (fun _ _ h _ => by rw [h, hc3])) (fun _ _ h _ => by rw [h, hc2]))
    (fun _ _ h _ => by rw [h, hc1])
  refine ⟨_, h04.mono' (fun _ h => h) (fun c _ _ _ e => ?_) le_rfl⟩
  rw [e]; show NDesPost w enc (.prod t u) (v1, v2) (bs1 ++ bs2) (3 + n1 + n2) c0
    (execs desRestoreR (gB (execs desProdP2 (gA (execs desProdP1 c0)))))
  rw [hc1, hc2, hc3, hc4, hc5]
  refine ⟨by rw [r5o regHp (by decide), hpB, htot],
    by rw [r5o rSB (by decide), sbB, List.length_append]; omega, fun hb' hle => ?_,
    fun a ha hout => by
      rw [m5, memB a (by rcases hout with h | h <;> omega) (by rcases hout with h | h; exact Or.inl (by omega); exact Or.inr (by omega)),
        m3, memA a (by rcases hout with h | h <;> omega) (by rcases hout with h | h; exact Or.inl (by omega); exact Or.inr (by omega)),
        hm1 a ha (by rcases hout with h | h <;> omega)],
    fun i hi hh => by
      by_cases hR : i = rR
      · subst hR; exact r5R
      · rw [r5o i hR, r4o i hi hR hh]⟩
  have hD : c5.data.mem (c0.data.regs rR) = c0.data.regs regHp := by
    rw [m5, memB _ (by omega) (Or.inl (by omega)), m3, memA _ (by omega) (Or.inl (by omega)),
      m1, Function.update_of_ne (by omega), Function.update_self]
  rw [hD]
  have hrA := Repr_transfer w enc (mem' := c5.data.mem) (fun a _ ha2 => by rw [m5, memB a (by omega) (Or.inl ha2), m3])
    (hp' := c0.data.regs regHp + (3 + n1 + n2)) (by omega) t v1 _ (reprA (c0.data.regs regHp + 1 + 1 + 1) le_rfl)
  have hm0 : c5.data.mem (c0.data.regs regHp) = c2.data.mem (c0.data.regs regHp) := by
    rw [m5, memB _ (by omega) (Or.inl (by omega)), m3]
  have hrB := reprB (c0.data.regs regHp + 1 + 1 + 1 + n1) le_rfl; rw [← m5, htot] at hrB
  exact ⟨by omega, hle, by omega, by rw [hm0]; exact Repr_lower_all (by omega) t v1 _ hrA,
    Repr_lower_all (by omega) u v2 _ hrB⟩

end Prod

section Nodes

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem layEnc_prod {t u : Ty S} (L1 : Lay t) (L2 : Lay u) (v : (Ty.prod t u).denote) :
    layEnc enc (Lay.prod L1 L2) v = layEnc enc L1 v.1 ++ layEnc enc L2 v.2 := by
  simp [layEnc]

theorem layOK_prod {t u : Ty S} {L1 : Lay t} {L2 : Lay u} {v : (Ty.prod t u).denote}
    (h : LayOK enc (Lay.prod L1 L2) v) : LayOK enc L1 v.1 ∧ LayOK enc L2 v.2 := by
  simpa [LayOK] using h

/-- **Product** node. -/
@[expose] def ndesProd {t u : Ty S} {L1 : Lay t} {L2 : Lay u} (A : NDesI w enc L1)
    (B : NDesI w enc L2) : NDesI w enc (Lay.prod L1 L2) where
  code o := desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++
    desRestoreR)))
  len := 6 + (A.len + (1 + (B.len + 2)))
  code_length o := by
    simp [desProdP1, desProdP2, desRestoreR, A.code_length, B.code_length]; omega
  qfree o := (qfree_lit rfl).append ((A.qfree _).append
    ((qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))))
  alloc v := 3 + A.alloc v.1 + B.alloc v.2
  time v := 6 + (A.time v.1 + (1 + (B.time v.2 + 2)))
  ok {ι spec _ _} M p o v hl hv hc := by
    rw [layEnc_prod]
    obtain ⟨hl1, hl2⟩ := layOK_prod hl
    obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
    obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
    obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
    obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
    obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 6) v.1 hl1 hv.1 hAc
    obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o + 6 + A.len + 1) v.2 hl2 hv.2 hBc
    exact prod_core (spec := spec) v.1 v.2 _ _ _ _ _ _ _ _ o gA gB hA hB hP1 hP2 hP3

end Nodes


/-! ## 2. Tagged arms (options and sums) -/

section Arm

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- **Arm core**: a prologue `P` entered at `c1` (after the tag bit `b` was read from `c0`), the
child, then `desRestoreR`. The prologue allocates a `j + 2`-word header with the child slot at
`hp + j` and the save word at `hp + j + 1`. -/
theorem arm_coreQ {t t' : Ty S} (a : t.denote) (v' : t'.denote) (bs0 bsA : List Bool)
    (nA lA tA : Nat) (gA : RAMCfg numRegs → RAMCfg numRegs) (P : List (RAMInstr numRegs))
    (lp j o : Nat) (c0 c1 : RAMCfg numRegs) {Q : RAMCfg numRegs → Prop} (hPl : P.length = lp)
    (hPb : BlockAt p o P)
    (hA : DetB (spec := spec) w M p (o + lp) lA (fun c => NDesPre w bsA nA c ∧ Q c) gA
      (NDesPost w enc t a bsA nA) tA)
    (hRb : BlockAt p (o + lp + lA) desRestoreR)
    (hpre0 : NDesPre w (bs0 ++ bsA) (j + 2 + nA) c0)
    (hsafeP : SafeAll w P c1)
    (hP_rR : (execs P c1).data.regs rR = c0.data.regs regHp + j)
    (hP_hp : (execs P c1).data.regs regHp = c0.data.regs regHp + (j + 2))
    (hP_sb : (execs P c1).data.regs rSB = c0.data.regs rSB + bs0.length)
    (hP_regs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp →
      (execs P c1).data.regs i = c0.data.regs i)
    (hP_mD : (execs P c1).data.mem (c0.data.regs rR) = c0.data.regs regHp)
    (hP_mS : (execs P c1).data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR)
    (hP_mem : ∀ x, x ≠ c0.data.regs rR →
      (x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x) →
      (execs P c1).data.mem x = c0.data.mem x)
    (hmk : ∀ (mem : Nat → Nat),
      (∀ x, x ≠ c0.data.regs regHp + j → x < c0.data.regs regHp + (j + 2) →
        mem x = (execs P c1).data.mem x) →
      Repr w enc (c0.data.regs regHp + (j + 2)) (c0.data.regs regHp + (j + 2 + nA)) mem t a
        (mem (c0.data.regs regHp + j)) →
      ∀ hb', hb' ≤ c0.data.regs regHp →
        Repr w enc hb' (c0.data.regs regHp + (j + 2 + nA)) mem t' v' (c0.data.regs regHp))
    (hQ : Q (execs P c1)) :
    ∃ g, DetB (spec := spec) w M p o (lp + (lA + 2)) (fun c => c = c1) g
      (fun c c' => c = c1 → NDesPost w enc t' v' (bs0 ++ bsA) (j + 2 + nA) c0 c')
      (lp + (tA + 2)) := by
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre0
  have hbA : BitsAt w c0.data.mem (c0.data.regs rC) (c0.data.regs rSB + bs0.length) bsA :=
    ((bitsAt_append (xs := bs0) (ys := bsA)).mp hbits).2
  simp only [List.length_append] at hsR hfitS hfitH
  have hdiv : (c0.data.regs rSB + bs0.length + bsA.length) / w =
      (c0.data.regs rSB + (bs0.length + bsA.length)) / w := by
    rw [show c0.data.regs rSB + bs0.length + bsA.length =
      c0.data.regs rSB + (bs0.length + bsA.length) by omega]
  obtain ⟨c2, hc2⟩ : ∃ c2, execs P c1 = c2 := ⟨_, rfl⟩
  rw [hc2] at hP_rR hP_hp hP_sb hP_regs hP_mD hP_mS hP_mem hmk hQ
  have hDP : DetB (spec := spec) w M p o lp (fun c => c = c1) (execs P) (fun _ _ => True) lp := by
    have hs := det_straight (spec := spec) (w := w) (M := M) (p := p) P o hPb
    rw [hPl] at hs
    exact hs.mono' (fun c h => h ▸ hsafeP) (fun _ _ _ _ => trivial) le_rfl
  have r2C := hP_regs rC (by decide) (by decide) (by decide)
  have hpreA : NDesPre w bsA nA c2 := by
    refine ⟨hw, (hP_regs rONE (by decide) (by decide) (by decide)).trans h1,
      (hP_regs rZ (by decide) (by decide) (by decide)).trans h0,
      (hP_regs rWR (by decide) (by decide) (by decide)).trans hwr, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r2C, hP_sb]
      exact bitsAt_frame hw (fun x hx => hP_mem x (by omega) (Or.inl (by omega))) hbA
    · rw [r2C, hP_sb, hP_rR]; omega
    · rw [hP_rR, hP_hp]; omega
    · rw [r2C, hP_sb]; exact fits_mono hfitS (by omega)
    · rw [hP_hp]; exact fits_mono hfitH (by omega)
  have hA2 : DetB (spec := spec) w M p (o + lp) lA (fun c => c = c2) gA
      (NDesPost w enc t a bsA nA) tA :=
    hA.mono' (fun c h => h ▸ ⟨hpreA, hQ⟩) (fun _ _ _ h => h) le_rfl
  refine det_point _ _ (fun c0' hpc e1 => ?_)
  have hpc2 : c2.pc = o + lp := by rw [← hc2, execs_pc, ← e1, hpc, hPl]
  obtain ⟨c3, hc3⟩ : ∃ c3, gA c2 = c3 := ⟨_, rfl⟩
  obtain ⟨hpc3, ⟨hpA, sbA, reprA, memA, regsA⟩, -⟩ := hA.facts hpc2 ⟨hpreA, hQ⟩
  rw [hc3] at hpc3 hpA sbA reprA memA regsA
  rw [hP_hp] at hpA reprA memA
  rw [hP_rR] at reprA memA
  rw [hP_sb] at sbA
  have hrA0 := reprA (c0.data.regs regHp + (j + 2)) le_rfl
  have e2 : c0.data.regs regHp + (j + 2) + nA = c0.data.regs regHp + (j + 2 + nA) := by omega
  rw [e2] at hrA0
  have r3o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
    fun i hi hR hh => by rw [regsA i hi hh, hP_regs i hi hR hh]
  have r3R : c3.data.regs rR = c0.data.regs regHp + j := by
    rw [regsA rR (by decide) (by decide), hP_rR]
  have c3ONE : c3.data.regs rONE = 1 := (r3o rONE (by decide) (by decide) (by decide)).trans h1
  have m3S : c3.data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR := by
    rw [memA _ (by omega) (Or.inl (by omega)), hP_mS]
  have m3D : c3.data.mem (c0.data.regs rR) = c0.data.regs regHp := by
    rw [memA _ (by omega) (Or.inl (by omega)), hP_mD]
  obtain ⟨c4, hc4⟩ : ∃ c4, execs desRestoreR c3 = c4 := ⟨_, rfl⟩
  obtain ⟨m4, r4R, r4o⟩ := desRestoreR_facts c3
  rw [hc4] at m4 r4R r4o
  rw [r3R, c3ONE, m3S] at r4R
  have hsafeR : SafeAll w desRestoreR c3 :=
    desRestoreR_safe c3 c3ONE (by rw [r3R]; exact fits_mono hfitH (by omega))
  have hpost : NDesPost w enc t' v' (bs0 ++ bsA) (j + 2 + nA) c0 c4 := by
    refine ⟨by rw [r4o regHp (by decide), hpA]; omega,
      by rw [r4o rSB (by decide), sbA, List.length_append]; omega, fun hb' hle => ?_,
      fun x hx hout => ?_, fun i hi hh => ?_⟩
    · rw [m4, m3D]
      exact hmk c3.data.mem (fun x hx1 hx2 => memA x hx1 (Or.inl hx2)) hrA0 hb' hle
    · have hmA : x < c0.data.regs regHp + (j + 2) ∨ c0.data.regs regHp + (j + 2) + nA ≤ x := by
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hmP : x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x := by
        rcases hout with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      rw [m4, memA x (by rcases hout with h | h <;> omega) hmA, hP_mem x hx hmP]
    · by_cases hR : i = rR
      · subst hR; exact r4R
      · rw [r4o i hR, r3o i hi hR hh]
  have hDR : DetB (spec := spec) w M p (o + lp + lA) 2 (fun c => c = c3)
      (execs desRestoreR) (fun _ _ => True) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ hRb).mono'
      (fun c h => h ▸ hsafeR) (fun _ _ _ _ => trivial) le_rfl
  have h24 := det_seq hA2 hDR (fun c _ h _ => by rw [h, hc3])
  have hDP' : DetB (spec := spec) w M p o lp (fun c => c = c0') (execs P) (fun _ _ => True) lp :=
    hDP.mono' (fun c h => h.trans e1) (fun _ _ _ _ => trivial) le_rfl
  have h14 := det_seq hDP' h24 (fun c _ h _ => by rw [h, e1, hc2])
  refine ⟨_, h14.mono' (fun c h => h) ?_ le_rfl⟩
  rintro c - - - e -
  show NDesPost w enc t' v' (bs0 ++ bsA) (j + 2 + nA) c0 (execs desRestoreR (gA (execs P c)))
  rw [e, e1, hc2, hc3, hc4]
  exact hpost

/-- `arm_coreQ` for a child with the plain `NDesPre` entry. -/
theorem arm_core {t t' : Ty S} (a : t.denote) (v' : t'.denote) (b : Bool) (bsA : List Bool)
    (nA lA tA : Nat) (gA : RAMCfg numRegs → RAMCfg numRegs) (P : List (RAMInstr numRegs))
    (lp j o : Nat) (c0 c1 : RAMCfg numRegs) (hPl : P.length = lp) (hPb : BlockAt p o P)
    (hA : DetB (spec := spec) w M p (o + lp) lA (NDesPre w bsA nA) gA (NDesPost w enc t a bsA nA) tA)
    (hRb : BlockAt p (o + lp + lA) desRestoreR)
    (hpre0 : NDesPre w (b :: bsA) (j + 2 + nA) c0)
    (hsafeP : SafeAll w P c1)
    (hP_rR : (execs P c1).data.regs rR = c0.data.regs regHp + j)
    (hP_hp : (execs P c1).data.regs regHp = c0.data.regs regHp + (j + 2))
    (hP_sb : (execs P c1).data.regs rSB = c0.data.regs rSB + 1)
    (hP_regs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp →
      (execs P c1).data.regs i = c0.data.regs i)
    (hP_mD : (execs P c1).data.mem (c0.data.regs rR) = c0.data.regs regHp)
    (hP_mS : (execs P c1).data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR)
    (hP_mem : ∀ x, x ≠ c0.data.regs rR →
      (x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x) →
      (execs P c1).data.mem x = c0.data.mem x)
    (hmk : ∀ (mem : Nat → Nat),
      (∀ x, x ≠ c0.data.regs regHp + j → x < c0.data.regs regHp + (j + 2) →
        mem x = (execs P c1).data.mem x) →
      Repr w enc (c0.data.regs regHp + (j + 2)) (c0.data.regs regHp + (j + 2 + nA)) mem t a
        (mem (c0.data.regs regHp + j)) →
      ∀ hb', hb' ≤ c0.data.regs regHp →
        Repr w enc hb' (c0.data.regs regHp + (j + 2 + nA)) mem t' v' (c0.data.regs regHp)) :
    ∃ g, DetB (spec := spec) w M p o (lp + (lA + 2)) (fun c => c = c1) g
      (fun c c' => c = c1 → NDesPost w enc t' v' (b :: bsA) (j + 2 + nA) c0 c')
      (lp + (tA + 2)) :=
  arm_coreQ (Q := fun _ => True) a v' [b] bsA nA lA tA gA P lp j o c0 c1 hPl hPb
    (hA.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) hRb hpre0 hsafeP hP_rR hP_hp hP_sb
    hP_regs hP_mD hP_mS hP_mem hmk trivial

/-- Reading the 1-bit tag `[b]` of a stream `b :: bs` with `rdFix 1`. -/
theorem tag_read (hR : RdAll w) (b : Bool) (bs : List Bool) (n o : Nat) (c0 : RAMCfg numRegs)
    (hpc : c0.pc = o) (hpre : NDesPre w (b :: bs) n c0) (hRd : BlockAt p o (rdFix 1 o)) :
    ∃ g, DetB (spec := spec) w M p o 16 (fun c => c = c0) g (fun _ _ => True) (16 * 1 + 8) ∧
      (g c0).pc = o + 16 ∧
      (g c0).data.regs rN = (if b then 1 else 0) ∧
      (g c0).data.regs rSB = c0.data.regs rSB + 1 ∧ (g c0).data.mem = c0.data.mem ∧
      ∀ i, ¬ NScratch i → (g c0).data.regs i = c0.data.regs i := by
  obtain ⟨g, hg⟩ := (hR spec M p).2.1 1 (if b then 1 else 0) o hpre.wpos
    (by cases b <;> decide) hRd
  rw [Code.rdFix_length] at hg
  have hrd : RdPre w (fixBits 1 (if b then 1 else 0)) c0 := by
    rw [Computational.Proofs.WordRAM.Native.DesI.fixBits_one_bool]
    exact Computational.Proofs.WordRAM.Native.DesI.rdPre_prefix (xs := [b]) (ys := bs) hpre
  obtain ⟨hpc1, ⟨hN, hSB, hM, hRg⟩, -⟩ := hg.facts hpc hrd
  refine ⟨g, hg.mono' (fun c h => h ▸ hrd) (fun _ _ _ _ => trivial) le_rfl, hpc1, hN,
    by rw [hSB]; cases b <;> rfl, hM, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
  exact hRg i h1 h2 h3 h4 h5 h6

end Arm

section OptSum

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem layEnc_opt_none {t : Ty S} (L : Lay t) :
    layEnc enc (Lay.opt L) (none : (Ty.opt t).denote) = [false] := by simp [layEnc]

theorem layEnc_opt_some {t : Ty S} (L : Lay t) (a : t.denote) :
    layEnc enc (Lay.opt L) (some a : (Ty.opt t).denote) = true :: layEnc enc L a := by
  simp [layEnc]

theorem layOK_opt_some {t : Ty S} {L : Lay t} {a : t.denote}
    (h : LayOK enc (Lay.opt L) (some a : (Ty.opt t).denote)) : LayOK enc L a := by
  simpa [LayOK] using h

theorem layEnc_sum_inl {t u : Ty S} (L1 : Lay t) (L2 : Lay u) (a : t.denote) :
    layEnc enc (Lay.sum L1 L2) (.inl a : (Ty.sum t u).denote) = false :: layEnc enc L1 a := by
  simp [layEnc]

theorem layEnc_sum_inr {t u : Ty S} (L1 : Lay t) (L2 : Lay u) (b : u.denote) :
    layEnc enc (Lay.sum L1 L2) (.inr b : (Ty.sum t u).denote) = true :: layEnc enc L2 b := by
  simp [layEnc]

theorem layOK_sum_inl {t u : Ty S} {L1 : Lay t} {L2 : Lay u} {a : t.denote}
    (h : LayOK enc (Lay.sum L1 L2) (.inl a : (Ty.sum t u).denote)) : LayOK enc L1 a := by
  simpa [LayOK] using h

theorem layOK_sum_inr {t u : Ty S} {L1 : Lay t} {L2 : Lay u} {b : u.denote}
    (h : LayOK enc (Lay.sum L1 L2) (.inr b : (Ty.sum t u).denote)) : LayOK enc L2 b := by
  simpa [LayOK] using h

@[expose] def ndesOptCode {t : Ty S} {L : Lay t} (A : NDesI w enc L) (o : Nat) :
    List (RAMInstr numRegs) :=
  rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
    (fun o' => desOptArmP ++ (A.code (o' + 5) ++ desRestoreR))
    (fun _ => [.store rR rZ])

@[expose] def ndesOptAlloc {t : Ty S} {L : Lay t} (A : NDesI w enc L) :
    (Ty.opt t).denote → Nat
  | none => 0
  | some a => 2 + A.alloc a

@[expose] def ndesOptTime {t : Ty S} {L : Lay t} (A : NDesI w enc L) :
    (Ty.opt t).denote → Nat
  | none => (16 * 1 + 8) + (1 + 2)
  | some a => (16 * 1 + 8) + ((5 + (A.time a + 2)) + 2)

theorem ndesOpt_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (hR : RdAll w) {t : Ty S} {L : Lay t} (A : NDesI w enc L) (o : Nat) (v : (Ty.opt t).denote)
    (hl : LayOK enc (Lay.opt L) v) (hv : ValFitsW w enc (.opt t) v)
    (hc : BlockAt p o (ndesOptCode A o)) :
    ∃ g, DetB (spec := spec) w M p o (16 + ((5 + (A.len + 2)) + 2 + 1))
      (NDesPre w (layEnc enc (Lay.opt L) v) (ndesOptAlloc A v)) g
      (NDesPost w enc (.opt t) v (layEnc enc (Lay.opt L) v) (ndesOptAlloc A v))
      (ndesOptTime A v) := by
  obtain ⟨hRd, hI⟩ := blockAt_app hc (Code.rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length =
      5 + (A.len + 2) := by simp [desOptArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, List.length_singleton] at hbr hj hT
  cases v with
  | none =>
    rw [layEnc_opt_none]
    refine det_point _ _ (fun c0 hpc hpre => ?_)
    obtain ⟨g, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
      tag_read (spec := spec) (M := M) (p := p) hR false [] _ o c0 hpc hpre hRd
    obtain ⟨c1, hc1⟩ : ∃ c1, g c0 = c1 := ⟨_, rfl⟩
    rw [hc1] at hpc1 r1N r1SB m1 r1o
    have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
    have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
    have hTN : DetB (spec := spec) w M p (o + 16 + (5 + (A.len + 2)) + 2) 1
        (fun c => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2)) (execs [.store rR rZ])
        (fun c c' => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2) →
          NDesPost w enc (.opt t) none [false] (ndesOptAlloc A none) c0 c') 1 := by
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _ hT).mono'
        (fun _ _ => by simp [SafeAll, Safe]) (fun c _ _ _ e => ?_) le_rfl
      subst e
      refine ⟨by simp [execs, exec, ndesOptAlloc, r1o regHp (by decide)],
        by simp [execs, exec, r1SB],
        fun _ _ => by simp [execs, exec, r1R, h1Z, Computational.Proofs.WordRAM.Compile.Interface.Repr],
        fun a ha _ => by simp [execs, exec, r1R, Function.update_of_ne ha, m1],
        fun i hi _ => by simp [execs, exec, r1o i hi]⟩
    have hI2 := det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hTN
      (fun c _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun c _ e => by rw [e])
    have h01 := det_seq hD0 hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) le_rfl⟩
    subst e; subst hc1; exact hq.2 rfl
  | some a =>
    rw [layEnc_opt_some]
    have hla := layOK_opt_some hl
    have hva : ValFitsW w enc t a := hv
    obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : desOptArmP.length = 5)
    obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
    obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 16 + 1 + 5) a hla hva hAc
    refine det_point _ _ (fun c0 hpc hpre => ?_)
    have hpre0 : NDesPre w (true :: layEnc enc L a) (0 + 2 + A.alloc a) c0 := by
      rw [show 0 + 2 + A.alloc a = 2 + A.alloc a by omega]; exact hpre
    have hRhp := hpre.Rhp
    have hfit := hpre.fitH
    simp only [ndesOptAlloc, List.length_cons] at hfit
    obtain ⟨g, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
      tag_read (spec := spec) (M := M) (p := p) hR true _ _ o c0 hpc hpre hRd
    obtain ⟨c1, hc1⟩ : ∃ c1, g c0 = c1 := ⟨_, rfl⟩
    rw [hc1] at hpc1 r1N r1SB m1 r1o
    have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
    have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
    have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
    have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 16 + 1)) h1ONE
    simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
    have hsafeP : SafeAll w desOptArmP (goto c1 (o + 16 + 1)) := by
      simp +decide [desOptArmP, goto, SafeAll, Safe, exec, Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
        RAMBinOp.eval, h1ONE, r1Hp]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
    obtain ⟨gE, hE2⟩ := arm_core (spec := spec) (M := M) (p := p) (enc := enc) (t' := .opt t)
      a (some a) true _ _ _ _ gA desOptArmP 5 0 (o + 16 + 1) c0 (goto c1 (o + 16 + 1)) rfl hPb hA
      hRb hpre0 hsafeP (by omega) (by omega)
      (by rw [rPo rSB (by decide) (by decide) (by decide)]; exact r1SB)
      (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 hh]; exact r1o i hi)
      (by rw [mP, Function.update_of_ne (by omega), Function.update_self])
      (by simp only [Nat.add_zero]; rw [mP, Function.update_self])
      (fun x hx hout => by
        rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
          Function.update_of_ne hx])
      (fun mem _ hr hb' hle => by
        simp only [Nat.zero_add, Nat.add_zero] at hr ⊢
        exact ⟨by omega, hle, by omega, Repr_lower_all (by omega) t a _ hr⟩)
    have hI2 := det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hE2
      (fun c _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun c _ e => by rw [e])
    have h01 := det_seq hD0 hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) le_rfl⟩
    subst e; subst hc1
    have := hq.2 rfl
    simp only [ndesOptAlloc] at this ⊢
    unfold NDesPost at this ⊢
    simpa only [goto_data] using this

/-- **Option** node: one tag bit, then `[slot0, savedD]` and the payload on `true`. -/
@[expose] def ndesOpt (hR : RdAll w) {t : Ty S} {L : Lay t} (A : NDesI w enc L) :
    NDesI w enc (Lay.opt L) where
  code := ndesOptCode A
  len := 16 + ((5 + (A.len + 2)) + 2 + 1)
  code_length o := by
    simp [ndesOptCode, Code.rdFix_length, iteC, desOptArmP, desRestoreR, A.code_length]; omega
  qfree o := (Computational.Proofs.WordRAM.Native.DesI.qfree_rdFix 1 o).append
    (qfree_iteC _ _ _ _ (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl)))
      (fun _ => qfree_lit rfl))
  alloc := ndesOptAlloc A
  time := ndesOptTime A
  ok {ι spec _ _} M p o v hl hv hc := ndesOpt_ok (spec := spec) M p hR A o v hl hv hc

@[expose] def ndesSumCode {t u : Ty S} {L1 : Lay t} {L2 : Lay u} (A : NDesI w enc L1)
    (B : NDesI w enc L2) (o : Nat) : List (RAMInstr numRegs) :=
  rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
    (fun o' => desSumArmP rONE ++ (B.code (o' + 7) ++ desRestoreR))
    (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR))

@[expose] def ndesSumAlloc {t u : Ty S} {L1 : Lay t} {L2 : Lay u} (A : NDesI w enc L1)
    (B : NDesI w enc L2) : (Ty.sum t u).denote → Nat
  | .inl a => 3 + A.alloc a
  | .inr b => 3 + B.alloc b

@[expose] def ndesSumTime {t u : Ty S} {L1 : Lay t} {L2 : Lay u} (A : NDesI w enc L1)
    (B : NDesI w enc L2) : (Ty.sum t u).denote → Nat
  | .inl a => (16 * 1 + 8) + ((7 + (A.time a + 2)) + 2)
  | .inr b => (16 * 1 + 8) + ((7 + (B.time b + 2)) + 2)

private theorem ndesSum_arm_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (hR : RdAll w) {tc t u : Ty S} {Lc : Lay tc} (C : NDesI w enc Lc) (o armO iteLen : Nat)
    (tag : Bool) (val : tc.denote) (vsum : (Ty.sum t u).denote)
    (hl : LayOK enc Lc val) (hv : ValFitsW w enc tc val)
    (hRd : BlockAt p o (rdFix 1 o))
    (hArm : BlockAt p armO (desSumArmP (if tag then rONE else rZ) ++ (C.code (armO + 7) ++ desRestoreR)))
    (hmk : ∀ (mem : Nat → Nat) (hp : Nat), 0 < hp →
      mem hp = (if tag then 1 else 0) →
      Repr w enc (hp + 3) (hp + (3 + C.alloc val)) mem tc val (mem (hp + 1)) →
      ∀ hb', hb' ≤ hp → Repr w enc hb' (hp + (3 + C.alloc val)) mem (.sum t u) vsum hp)
    (hIte : ∀ (c0 c1 : RAMCfg numRegs) (gE : RAMCfg numRegs → RAMCfg numRegs),
      c1.data.regs rN = (if tag then 1 else 0) → c1.data.regs rZ = 0 →
      DetB (spec := spec) w M p armO (7 + (C.len + 2)) (fun c => c = goto c1 armO) gE
        (fun c c' => c = goto c1 armO →
          NDesPost w enc (.sum t u) vsum (tag :: layEnc enc Lc val) (1 + 2 + C.alloc val) c0 c')
        (7 + (C.time val + 2)) →
      ∃ gI, DetB (spec := spec) w M p (o + 16) iteLen (fun c => c = c1) gI
        (fun _ c' => NDesPost w enc (.sum t u) vsum (tag :: layEnc enc Lc val) (3 + C.alloc val) c0 c')
        ((7 + (C.time val + 2)) + 2)) :
    ∃ g, DetB (spec := spec) w M p o (16 + iteLen)
      (NDesPre w (tag :: layEnc enc Lc val) (3 + C.alloc val)) g
      (NDesPost w enc (.sum t u) vsum (tag :: layEnc enc Lc val) (3 + C.alloc val))
      ((16 * 1 + 8) + ((7 + (C.time val + 2)) + 2)) := by
  let reg := if tag then rONE else rZ
  have hreg : reg = rZ ∨ reg = rONE := by cases tag <;> simp [reg]
  obtain ⟨hPb, hrest⟩ := blockAt_app hArm (by rfl : (desSumArmP reg).length = 7)
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (C.code_length _)
  obtain ⟨gA, hA⟩ := C.ok (spec := spec) M p _ val hl hv hAc
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  have hpre0 : NDesPre w (tag :: layEnc enc Lc val) (1 + 2 + C.alloc val) c0 := hpre
  have hRhp := hpre.Rhp; have hfit := hpre.fitH
  obtain ⟨g, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) hR tag _ _ o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at hpc1 r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
  have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
  have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts reg hreg (goto c1 armO) h1ONE
  simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
  have hregVal : c1.data.regs reg = if tag then 1 else 0 := by cases tag <;> simp [reg, h1Z, h1ONE]
  rw [hregVal] at mP
  have hsafeP : SafeAll w (desSumArmP reg) (goto c1 armO) := by
    cases tag <;>
    · simp +decide [reg, desSumArmP, goto, SafeAll, Safe, exec,
        Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs, RAMBinOp.eval, h1ONE, r1Hp]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  obtain ⟨gE, hE2⟩ := arm_core (spec := spec) (M := M) (p := p) (enc := enc) (t' := .sum t u)
    val vsum tag _ _ _ _ gA (desSumArmP reg) 7 1 armO c0 (goto c1 armO) rfl hPb hA
    hRb hpre0 hsafeP (by omega) (by omega)
    (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
    (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
    (by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
        Function.update_of_ne (by rcases hout with h | h <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => hmk mem (c0.data.regs regHp) (by omega)
      (by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega), Function.update_self])
      hr hb' hle)
  obtain ⟨gI, hI2⟩ := hIte c0 c1 gE r1N h1Z hE2
  have h01 := det_seq hD0 hI2 (fun _ _ h _ => by rw [h, hc1])
  exact ⟨_, h01.mono' (fun _ h => h) (fun _ _ e hq _ => by subst e; exact hq.2) le_rfl⟩

theorem ndesSum_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (hR : RdAll w) {t u : Ty S} {L1 : Lay t} {L2 : Lay u} (A : NDesI w enc L1)
    (B : NDesI w enc L2) (o : Nat) (v : (Ty.sum t u).denote)
    (hl : LayOK enc (Lay.sum L1 L2) v) (hv : ValFitsW w enc (.sum t u) v)
    (hc : BlockAt p o (ndesSumCode A B o)) :
    ∃ g, DetB (spec := spec) w M p o (16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
      (NDesPre w (layEnc enc (Lay.sum L1 L2) v) (ndesSumAlloc A B v)) g
      (NDesPost w enc (.sum t u) v (layEnc enc (Lay.sum L1 L2) v) (ndesSumAlloc A B v))
      (ndesSumTime A B v) := by
  obtain ⟨hRd, hI⟩ := blockAt_app hc (Code.rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length =
      7 + (B.len + 2) := by simp [desSumArmP, desRestoreR, B.code_length]; omega
  simp only [hEl] at hbr hj hT
  have hTl : (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hTl] at hj
  cases v with
  | inl a =>
    rw [layEnc_sum_inl]
    exact ndesSum_arm_ok M p hR A o (o + 16 + (7 + (B.len + 2)) + 2) _ false a (.inl a)
      (layOK_sum_inl hl) hv hRd hT
      (fun mem hp hpos htag hr hb' hle => ⟨hpos, hle, by omega, by simpa using htag, Repr_lower_all (by omega) t a _ hr⟩)
      (fun c0 c1 _ r1N h1Z hE2 => ⟨_, (det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hE2
        (fun _ _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun _ _ e => by rw [e])).mono'
        (fun _ h => h) (fun _ _ e hq => by subst e; simpa only [NDesPost, goto_data] using hq rfl) le_rfl⟩)
  | inr bv =>
    rw [layEnc_sum_inr]
    exact ndesSum_arm_ok M p hR B o (o + 16 + 1) _ true bv (.inr bv)
      (layOK_sum_inr hl) hv hRd hE
      (fun mem hp hpos htag hr hb' hle => ⟨hpos, hle, by omega, by simpa using htag, Repr_lower_all (by omega) u bv _ hr⟩)
      (fun c0 c1 _ r1N h1Z hE2 => ⟨_, (det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hE2
        (fun _ _ e => by subst e; simp [condHolds, r1N, h1Z]) (fun _ _ e => by rw [e])).mono'
        (fun _ h => h) (fun _ _ e hq => by subst e; simpa only [NDesPost, goto_data] using hq rfl) le_rfl⟩)

/-- **Sum** node: one tag bit (`false` = `inl`), then `[tag, slot1, savedD]` and the payload. -/
@[expose] def ndesSum (hR : RdAll w) {t u : Ty S} {L1 : Lay t} {L2 : Lay u}
    (A : NDesI w enc L1) (B : NDesI w enc L2) : NDesI w enc (Lay.sum L1 L2) where
  code := ndesSumCode A B
  len := 16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
  code_length o := by
    simp [ndesSumCode, Code.rdFix_length, iteC, desSumArmP, desRestoreR, A.code_length,
      B.code_length]; omega
  qfree o := (Computational.Proofs.WordRAM.Native.DesI.qfree_rdFix 1 o).append
    (qfree_iteC _ _ _ _ (fun _ => (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl)))
      (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))))
  alloc := ndesSumAlloc A B
  time := ndesSumTime A B
  ok {ι spec _ _} M p o v hl hv hc := ndesSum_ok (spec := spec) M p hR A B o v hl hv hc

end OptSum

end Computational.Proofs.WordRAM.Native.DesComb
