/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.LeafSpec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import

/-! # Native deserializer interface and leaf nodes -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.DesI

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr BlobAt ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_stable
  Repr_transfer execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desRestoreR
  desRestoreR_facts desProdP1 desProdP2 desProdP1_facts desProdP1_safe desProdP2_facts desProdP2_safe)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame layEnc LayOK fixBits)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdNat rdFix rdBase)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_congr)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT BasePre BasePost RdNatOK
  RdFixOK RdBaseOK)
open OracleComp OracleSpec

variable {S : Sig}

@[expose] def NScratch (i : Fin numRegs) : Prop := i.val ∈ [3, 5, 6, 10, 11, 12]

instance (i : Fin numRegs) : Decidable (NScratch i) := by unfold NScratch; infer_instance

theorem nscr_ne {i : Fin numRegs} (h : ¬ NScratch i) :
    i ≠ rX ∧ i ≠ rT ∧ i ≠ rI ∧ i ≠ rD ∧ i ≠ rN ∧ i ≠ rSB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by decide)

structure NDesPre (w : Nat) (bs : List Bool) (n : Nat) (c : RAMCfg numRegs) : Prop where
  wpos : 0 < w
  one : c.data.regs rONE = 1
  zero : c.data.regs rZ = 0
  wr : c.data.regs rWR = w
  bits : BitsAt w c.data.mem (c.data.regs rC) (c.data.regs rSB) bs
  sR : c.data.regs rC + (c.data.regs rSB + bs.length) / w < c.data.regs rR
  Rhp : c.data.regs rR < c.data.regs regHp
  fitS : Fits w (c.data.regs rC + c.data.regs rSB + bs.length)
  fitH : Fits w (c.data.regs regHp + n + bs.length + 2)

@[expose] def NDesPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (v : t.denote) (bs : List Bool) (n : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧ c'.data.regs rSB = c.data.regs rSB + bs.length ∧
  (∀ hb', hb' ≤ c.data.regs regHp → Repr w enc hb' (c.data.regs regHp + n) c'.data.mem t v (c'.data.mem (c.data.regs rR))) ∧
  (∀ a, a ≠ c.data.regs rR → (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) → c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ NScratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

structure NDesI (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (L : Lay t) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), LayOK enc L v → ValFitsW w enc t v → BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (NDesPre w (layEnc enc L v) (alloc v)) g
      (NDesPost w enc t v (layEnc enc L v) (alloc v)) (time v)

@[expose] def RdAll (w : Nat) : Prop :=
  ∀ {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs),
    RdNatOK spec w M p ∧ RdFixOK spec w M p ∧ RdBaseOK spec w M p

theorem bitsAt_frame {w : Nat} (hw : 0 < w) {mem mem' : Nat → Nat} {a off : Nat} {bs : List Bool}
    (hm : ∀ x, x ≤ a + (off + bs.length) / w → mem' x = mem x) (h : BitsAt w mem a off bs) :
    BitsAt w mem' a off bs :=
  bitsAt_congr (fun j _ hj => hm _ (by have := (Nat.le_div_iff_mul_le hw).2 (show j * w ≤ off + bs.length by omega); omega)) h

theorem rdPre_of {w n : Nat} {bs : List Bool} {c : RAMCfg numRegs} (h : NDesPre w bs n c) : RdPre w bs c :=
  ⟨h.wpos, h.one, h.zero, h.wr, h.bits, h.fitS⟩

theorem rdPre_prefix {w n : Nat} {xs ys : List Bool} {c : RAMCfg numRegs} (h : NDesPre w (xs ++ ys) n c) :
    RdPre w xs c :=
  ⟨h.wpos, h.one, h.zero, h.wr, (bitsAt_append.mp h.bits).1, fits_mono h.fitS (by simp only [List.length_append]; omega)⟩

section Leaf
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

@[expose] def LeafQ (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S) (v : t.denote)
    (bs : List Bool) (n : Nat) (k : Fin numRegs) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧ c'.data.regs rSB = c.data.regs rSB + bs.length ∧
  Repr w enc (c.data.regs regHp) (c.data.regs regHp + n) c'.data.mem t v (c'.data.regs k) ∧
  (∀ a, (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) → c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ NScratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

theorem leaf_ok {t : Ty S} (v : t.denote) (bs : List Bool) (n tR lr : Nat) (k : Fin numRegs)
    (R : List (RAMInstr numRegs)) (hlr : R.length = lr) (o : Nat) (gR : RAMCfg numRegs → RAMCfg numRegs)
    (hR : DetB (spec := spec) w M p o lr (NDesPre w bs n) gR (LeafQ w enc t v bs n k) tR)
    (hc : BlockAt p o (R ++ [.store rR k])) :
    ∃ g, DetB (spec := spec) w M p o (lr + 1) (NDesPre w bs n) g (NDesPost w enc t v bs n) (tR + 1) := by
  have hD := (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR k] _ (blockAt_app hc hlr).2).mono'
    (Pre' := fun _ => True) (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  refine ⟨_, (det_seq hR hD fun _ _ _ _ => trivial).mono' (fun _ h => h) ?_ le_rfl⟩
  rintro c - hpre ⟨⟨hHp, hSB, hRep, hMem, hRegs⟩, -⟩
  have hR' : (gR c).data.regs rR = c.data.regs rR := hRegs rR (by decide) (by decide)
  have hlt := hpre.Rhp
  have hmem : (execs [.store rR k] (gR c)).data.mem = Function.update (gR c).data.mem (c.data.regs rR) ((gR c).data.regs k) := by
    simp [execs, exec, hR']
  have hregs : (execs [.store rR k] (gR c)).data.regs = (gR c).data.regs := by simp [execs, exec]
  exact ⟨by rw [hregs, hHp], by rw [hregs, hSB], fun _ hle => by
      rw [hmem, Function.update_self]
      exact Repr_lower_all hle t v _ (Repr_stable w enc (fun _ h1 _ => Function.update_of_ne (by omega) _ _) t v _ hRep),
    fun a ha hout => by rw [hmem, Function.update_of_ne ha, hMem a hout],
    fun i hi hh => by rw [hregs, hRegs i hi hh]⟩

theorem fixBits_one_bool (b : Bool) : fixBits 1 (if b then 1 else 0) = [b] := by cases b <;> rfl
theorem fixBits_one_one : fixBits 1 1 = [true] := rfl
theorem fixBits_one_zero : fixBits 1 0 = [false] := rfl

theorem leafQ_of_rd {t : Ty S} (v : t.denote) (bs : List Bool) (val : Nat)
    (hrep : ∀ hb hp (mem : Nat → Nat), Repr w enc hb hp mem t v val) (c c' : RAMCfg numRegs)
    (h : RdPost bs val c c') : LeafQ w enc t v bs 0 rN c c' := by
  obtain ⟨hN, hSB, hM, hR⟩ := h
  have hR' : ∀ i, ¬ NScratch i → c'.data.regs i = c.data.regs i := fun i hi =>
    let ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; hR i h1 h2 h3 h4 h5 h6
  exact ⟨by rw [hR' regHp (by decide)]; rfl, hSB, by rw [hN]; exact hrep _ _ _, fun _ _ => by rw [hM], fun i hi _ => hR' i hi⟩
end Leaf

section Leaves
variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem qfree_rdNat (o : Nat) : QFree (rdNat o) := qfree_lit rfl
theorem qfree_rdFix (k o : Nat) : QFree (rdFix k o) := qfree_lit rfl
theorem qfree_cpFrame : ∀ (fr : Frame) (o : Nat), QFree (Code.cpFrame fr o)
  | .fixed _, _ => qfree_lit rfl
  | .listFixed _, _ => qfree_lit rfl
  | .seq f g, o => by simp only [Code.cpFrame]; exact (qfree_cpFrame f o).append (qfree_cpFrame g _)
theorem qfree_rdBase (fr : Frame) (o : Nat) : QFree (rdBase fr o) :=
  QFree.cons rfl ((qfree_cpFrame fr _).append (qfree_lit rfl))

theorem layEnc_unit (v : (Ty.unit : Ty S).denote) : layEnc enc (Lay.unit (S := S)) v = [] := by simp [layEnc]
theorem layEnc_bool (v : (Ty.bool : Ty S).denote) : layEnc enc (Lay.bool (S := S)) v = [v] := by simp [layEnc]
theorem layEnc_nat (v : (Ty.nat : Ty S).denote) : layEnc enc (Lay.nat (S := S)) v = BitCodec.encode (v : Nat) := by simp [layEnc]
theorem layEnc_base (b : S.Base) (fr : Frame) (v : (Ty.base b : Ty S).denote) : layEnc enc (Lay.base b fr) v = enc b v := by simp [layEnc]

@[expose] def ndesUnit (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) : NDesI (S := S) w enc .unit where
  code _ := [] ++ [.store rR rZ]
  len := 0 + 1
  code_length _ := rfl
  qfree _ := qfree_lit rfl
  alloc _ := 0
  time _ := 0 + 1
  ok {ι spec _ _} M p o v _ _ hc := by
    rw [layEnc_unit]
    have hR := (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (blockAt_app hc rfl).1).mono'
      (Pre' := NDesPre w [] 0) (fun _ _ => trivial) (Q' := LeafQ w enc .unit v [] 0 rZ)
      (fun _ _ hpre _ => ⟨by simp, by simp, hpre.zero, fun _ _ => rfl, fun _ _ _ => rfl⟩) le_rfl
    exact leaf_ok (spec := spec) (enc := enc) v [] 0 0 0 rZ [] rfl o _ hR hc

@[expose] def ndesBool (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hR : RdAll w) : NDesI (S := S) w enc .bool where
  code o := rdFix 1 o ++ [.store rR rN]
  len := 16 + 1
  code_length o := by simp [Code.rdFix_length]
  qfree o := (qfree_rdFix 1 o).append (qfree_lit rfl)
  alloc _ := 0
  time _ := (16 * 1 + 8) + 1
  ok {ι spec _ _} M p o v _ _ hc := by
    rw [layEnc_bool]
    obtain ⟨g, hg⟩ := (hR spec M p).2.1 1 (if v then 1 else 0) o hw (by cases v <;> decide) (blockAt_app hc (Code.rdFix_length 1 o)).1
    rw [fixBits_one_bool, Code.rdFix_length] at hg
    exact leaf_ok (spec := spec) (enc := enc) v [v] 0 _ 16 rN _ (Code.rdFix_length 1 o) o g
      (hg.mono' (fun _ h => rdPre_of h) (fun c _ _ hq => leafQ_of_rd v [v] _ (fun _ _ _ => rfl) c _ hq) le_rfl) hc

@[expose] def ndesNat (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hR : RdAll w) :
    NDesI (S := S) w enc .nat where
  code o := rdNat o ++ [.store rR rN]
  len := 48 + 1
  code_length o := by simp [Code.rdNat_length]
  qfree o := (qfree_rdNat o).append (qfree_lit rfl)
  alloc _ := 0
  time v := rdNatT v + 1
  ok {ι spec _ _} M p o v _ hv hc := by
    rw [layEnc_nat]
    obtain ⟨g, hg⟩ := (hR spec M p).1 o v (blockAt_app hc (Code.rdNat_length o)).1
    rw [Code.rdNat_length, Nat.min_eq_left (Nat.le_sub_one_of_lt hv)] at hg
    exact leaf_ok (spec := spec) (enc := enc) v _ 0 _ 48 rN _ (Code.rdNat_length o) o g
      (hg.mono' (fun _ h => rdPre_of h) (fun c _ _ hq => leafQ_of_rd v _ _ (fun _ _ _ => ⟨rfl, hv⟩) c _ hq) le_rfl) hc

@[expose] def ndesFix (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (k : Nat) (hk : k ≤ w)
    (hR : RdAll w) : NDesI (S := S) w enc (.natFix k) where
  code o := rdFix k o ++ [.store rR rN]
  len := 16 + 1
  code_length o := by simp [Code.rdFix_length]
  qfree o := (qfree_rdFix k o).append (qfree_lit rfl)
  alloc _ := 0
  time _ := (16 * k + 8) + 1
  ok {ι spec _ _} M p o v hl hv hc := by
    rw [show layEnc enc (Lay.natFix (S := S) k) v = fixBits k v by simp [layEnc]]
    obtain ⟨g, hg⟩ := (hR spec M p).2.1 k v o hk (by simpa [LayOK] using hl) (blockAt_app hc (Code.rdFix_length k o)).1
    rw [Code.rdFix_length] at hg
    exact leaf_ok (spec := spec) (enc := enc) v _ 0 _ 16 rN _ (Code.rdFix_length k o) o g
      (hg.mono' (fun _ h => rdPre_of h) (fun c _ _ hq => leafQ_of_rd v _ _ (fun _ _ _ => ⟨rfl, hv⟩) c _ hq) le_rfl) hc

@[expose] def ndesBase (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (b : S.Base)
    (fr : Frame) (hR : RdAll w) : NDesI (S := S) w enc (.base b fr) where
  code o := rdBase fr o ++ [.store rR rN]
  len := (Code.cpFrameLen fr + 8) + 1
  code_length o := by simp [Code.rdBase_length]
  qfree o := (qfree_rdBase fr o).append (qfree_lit rfl)
  alloc v := 1 + wordsFor w (enc b v).length
  time v := (64 * ((enc b v).length + LeafSpec.Frame.size fr) + 16) + 1
  ok {ι spec _ _} M p o v hl hv hc := by
    rw [layEnc_base]
    obtain ⟨g, hg⟩ := (hR spec M p).2.2 fr (enc b v) o (by simpa [LayOK] using hl) (blockAt_app hc (Code.rdBase_length fr o)).1
    rw [Code.rdBase_length] at hg
    refine leaf_ok (spec := spec) (enc := enc) v (enc b v) (1 + wordsFor w (enc b v).length) _ _ rN _ (Code.rdBase_length fr o) o g
      (hg.mono' (Pre' := NDesPre w (enc b v) (1 + wordsFor w (enc b v).length))
        (fun _ h => ⟨rdPre_of h, ⟨lt_trans h.sR h.Rhp, fits_mono h.fitH (by omega)⟩⟩) ?_ le_rfl) hc
    rintro c _ hpre ⟨hN, hHp, hBlob, hMem, hSB, hRegs⟩
    have hpos : 0 < c.data.regs regHp := by have := hpre.Rhp; omega
    exact ⟨by rw [hHp]; omega, hSB, by rw [hN]; exact ⟨hpos, hv, by rwa [show c.data.regs regHp + (1 + wordsFor w (enc b v).length) = c.data.regs regHp + 1 + wordsFor w (enc b v).length by omega]⟩,
      fun a ha => hMem a (by omega), fun i hi hh => let ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; hRegs i h1 h2 h3 h4 h5 h6 hh⟩
end Leaves

end Computational.Proofs.WordRAM.Native.DesI
