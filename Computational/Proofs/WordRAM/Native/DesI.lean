/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.LeafSpec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import

/-!
# Native deserializer interface, leaves and products (NativeDes)

**Not trusted.**

`NDesI w enc L` is a query-free deserializer of the native bits `layEnc enc L v` of a layout
`L : Lay t`. It reads the bit stream at word base `rC`, bit cursor `rSB` (`BitsAt`), and works in
destination-passing style, like the word-level `OpIface.DesI`: it bump-allocates exactly `alloc v`
words at `regHp` and writes the representing word of `v` to the destination cell `mem[rR]`.
Composite nodes save the caller's `rR` in an extra word of their cell and restore it afterwards,
so no stack is needed. The stream lies strictly below `rR < hp`, so writes never touch it.

The leaves (`ndesBool`, `ndesNat`, `ndesFix`, `ndesBase`) are the reader leaves of
`Native/Code.lean` followed by `store rR rN`. Their contracts (`RdAll w`) are taken as a hypothesis
and discharged in `Native/BitsRd.lean`.
-/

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
  desRestoreR_facts desProdP1 desProdP2 desProdP1_facts desProdP1_safe desProdP2_facts
  desProdP2_safe)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame layEnc LayOK fixBits)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdNat rdFix rdBase)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_congr)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT BasePre BasePost RdNatOK
  RdFixOK RdBaseOK)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Contracts -/

/-- Registers a native deserializer may clobber (`rX rT rI rN rSB rD`; `rSB` is specified). -/
@[expose] def NScratch (i : Fin numRegs) : Prop := i.val ∈ [3, 5, 6, 10, 11, 12]

instance (i : Fin numRegs) : Decidable (NScratch i) := by unfold NScratch; infer_instance

theorem nscr_ne {i : Fin numRegs} (h : ¬ NScratch i) :
    i ≠ rX ∧ i ≠ rT ∧ i ≠ rI ∧ i ≠ rD ∧ i ≠ rN ∧ i ≠ rSB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by decide)

/-- Entry of a native deserializer reading `bs` and allocating `n` words: constants, the bits at
`(rC, rSB)`, the stream's last word strictly below the destination `rR`, which is below `hp`, and
room for the cursor and for `n + |bs| + 2` words above `hp`. -/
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

/-- Exit of a native deserializer: `hp` advanced by `n`, the cursor past `bs`, `v` represented at
`mem[rR]` in the fresh window (for every lower heap base), only `mem[rR]` and the window written,
and every register other than `NScratch` and `regHp` (in particular `rR`, `rC`) kept. -/
@[expose] def NDesPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (v : t.denote) (bs : List Bool) (n : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧
  c'.data.regs rSB = c.data.regs rSB + bs.length ∧
  (∀ hb', hb' ≤ c.data.regs regHp →
    Repr w enc hb' (c.data.regs regHp + n) c'.data.mem t v (c'.data.mem (c.data.regs rR))) ∧
  (∀ a, a ≠ c.data.regs rR → (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) →
    c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ NScratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

/-- **Native deserializer of layout `L`.** -/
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

/-- The reader leaf contracts, for every oracle interface and program. -/
@[expose] def RdAll (w : Nat) : Prop :=
  ∀ {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs),
    RdNatOK spec w M p ∧ RdFixOK spec w M p ∧ RdBaseOK spec w M p

/-! ## 2. Stream frame lemmas -/

theorem bitsAt_frame {w : Nat} (hw : 0 < w) {mem mem' : Nat → Nat} {a off : Nat}
    {bs : List Bool} (hm : ∀ x, x ≤ a + (off + bs.length) / w → mem' x = mem x)
    (h : BitsAt w mem a off bs) : BitsAt w mem' a off bs :=
  bitsAt_congr (fun j _ hj => hm _ (by
    have : j ≤ (off + bs.length) / w := (Nat.le_div_iff_mul_le hw).2 (by omega)
    omega)) h

/-- The entry of a reader leaf from a deserializer entry. -/
theorem rdPre_of {w n : Nat} {bs : List Bool} {c : RAMCfg numRegs} (h : NDesPre w bs n c) :
    RdPre w bs c :=
  ⟨h.wpos, h.one, h.zero, h.wr, h.bits, h.fitS⟩

/-- The reader entry for a prefix `xs` of the stream. -/
theorem rdPre_prefix {w n : Nat} {xs ys : List Bool} {c : RAMCfg numRegs}
    (h : NDesPre w (xs ++ ys) n c) : RdPre w xs c :=
  ⟨h.wpos, h.one, h.zero, h.wr, (bitsAt_append.mp h.bits).1,
    fits_mono h.fitS (by simp only [List.length_append]; omega)⟩

/-! ## 3. Leaves -/

section Leaf

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- Exit of a leaf reader: `hp` advanced by `n`, the cursor past `bs`, the value word in register
`k` representing `v` in `[hp, hp + n)`, memory outside the window kept, non-scratch registers other
than `regHp` kept. -/
@[expose] def LeafQ (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S) (v : t.denote)
    (bs : List Bool) (n : Nat) (k : Fin numRegs) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧
  c'.data.regs rSB = c.data.regs rSB + bs.length ∧
  Repr w enc (c.data.regs regHp) (c.data.regs regHp + n) c'.data.mem t v (c'.data.regs k) ∧
  (∀ a, (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) → c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ NScratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

/-- A leaf reader followed by `store rR k` is a native deserializer block. -/
theorem leaf_ok {t : Ty S} (v : t.denote) (bs : List Bool) (n tR lr : Nat) (k : Fin numRegs)
    (R : List (RAMInstr numRegs)) (hlr : R.length = lr) (o : Nat)
    (gR : RAMCfg numRegs → RAMCfg numRegs)
    (hR : DetB (spec := spec) w M p o lr (NDesPre w bs n) gR (LeafQ w enc t v bs n k) tR)
    (hc : BlockAt p o (R ++ [.store rR k])) :
    ∃ g, DetB (spec := spec) w M p o (lr + 1) (NDesPre w bs n) g
      (NDesPost w enc t v bs n) (tR + 1) := by
  obtain ⟨-, hS⟩ := blockAt_app hc hlr
  have hD := (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR k] _ hS).mono'
    (Pre' := fun _ => True) (Q' := fun _ _ => True) (fun c _ => by simp [SafeAll, Safe])
    (fun _ _ _ _ => trivial) le_rfl
  refine ⟨_, (det_seq hR hD (fun _ _ _ _ => trivial)).mono' (fun c h => h) ?_ le_rfl⟩
  rintro c - hpre ⟨hq, -⟩
  obtain ⟨hHp, hSB, hRep, hMem, hRegs⟩ := hq
  have hR' : (gR c).data.regs rR = c.data.regs rR := hRegs rR (by decide) (by decide)
  have hlt := hpre.Rhp
  have hmem : (execs [.store rR k] (gR c)).data.mem =
      Function.update (gR c).data.mem (c.data.regs rR) ((gR c).data.regs k) := by
    simp [execs, exec, hR']
  have hregs : (execs [.store rR k] (gR c)).data.regs = (gR c).data.regs := by
    simp [execs, exec]
  refine ⟨by rw [hregs, hHp], by rw [hregs, hSB], fun hb' hle => ?_, fun a ha hout => ?_,
    fun i hi hh => by rw [hregs, hRegs i hi hh]⟩
  · rw [hmem, Function.update_self]
    have hag : AgreeOn (c.data.regs regHp) (c.data.regs regHp + n) (gR c).data.mem
        (Function.update (gR c).data.mem (c.data.regs rR) ((gR c).data.regs k)) :=
      fun a h1 _ => Function.update_of_ne (by omega) _ _
    exact Repr_lower_all hle t v _ (Repr_stable w enc hag t v _ hRep)
  · rw [hmem, Function.update_of_ne ha, hMem a hout]

theorem fixBits_one_bool (b : Bool) : fixBits 1 (if b then 1 else 0) = [b] := by
  cases b <;> rfl

theorem fixBits_one_one : fixBits 1 1 = [true] := rfl

theorem fixBits_one_zero : fixBits 1 0 = [false] := rfl

/-- Reader leaf contract with `RdPost`, lifted to `LeafQ` with `n = 0`. -/
theorem leafQ_of_rd {t : Ty S} (v : t.denote) (bs : List Bool) (val : Nat)
    (hrep : ∀ hb hp (mem : Nat → Nat), Repr w enc hb hp mem t v val) (c c' : RAMCfg numRegs)
    (h : RdPost bs val c c') : LeafQ w enc t v bs 0 rN c c' := by
  obtain ⟨hN, hSB, hM, hR⟩ := h
  have hR' : ∀ i, ¬ NScratch i → c'.data.regs i = c.data.regs i := fun i hi => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
    exact hR i h1 h2 h3 h4 h5 h6
  refine ⟨by rw [hR' regHp (by decide)]; rfl, hSB, by rw [hN]; exact hrep _ _ _,
    fun a _ => by rw [hM], fun i hi _ => hR' i hi⟩

end Leaf

section Leaves

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem qfree_rdNat (o : Nat) : QFree (rdNat o) := qfree_lit rfl

theorem qfree_rdFix (k o : Nat) : QFree (rdFix k o) := qfree_lit rfl

theorem qfree_cpFrame : ∀ (fr : Frame) (o : Nat), QFree (Code.cpFrame fr o)
  | .fixed _, _ => qfree_lit rfl
  | .listFixed _, _ => qfree_lit rfl
  | .seq f g, o => by
      simp only [Code.cpFrame]
      exact (qfree_cpFrame f o).append (qfree_cpFrame g _)

theorem qfree_rdBase (fr : Frame) (o : Nat) : QFree (rdBase fr o) := by
  unfold rdBase
  exact QFree.cons rfl ((qfree_cpFrame fr _).append (qfree_lit rfl))

theorem layEnc_unit (v : (Ty.unit : Ty S).denote) : layEnc enc (Lay.unit (S := S)) v = [] := by
  simp [layEnc]

theorem layEnc_bool (v : (Ty.bool : Ty S).denote) : layEnc enc (Lay.bool (S := S)) v = [v] := by
  simp [layEnc]

theorem layEnc_nat (v : (Ty.nat : Ty S).denote) :
    layEnc enc (Lay.nat (S := S)) v = BitCodec.encode (v : Nat) := by
  simp [layEnc]

theorem layEnc_natFix (k : Nat) (v : (Ty.nat : Ty S).denote) :
    layEnc enc (Lay.natFix (S := S) k) v = fixBits k v := by
  simp [layEnc]

theorem layEnc_base (b : S.Base) (fr : Frame) (v : (Ty.base b : Ty S).denote) :
    layEnc enc (Lay.base b fr) v = enc b v := by
  simp [layEnc]

theorem layOK_natFix {k : Nat} {v : (Ty.nat : Ty S).denote}
    (h : LayOK enc (Lay.natFix (S := S) k) v) : (v : Nat) < 2 ^ k := by
  simpa [LayOK] using h

theorem layOK_base {b : S.Base} {fr : Frame} {v : (Ty.base b : Ty S).denote}
    (h : LayOK enc (Lay.base b fr) v) : fr.OK (enc b v) := by
  simpa [LayOK] using h

/-- **Unit**: no bits; writes `0`. -/
@[expose] def ndesUnit (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    NDesI (S := S) w enc .unit where
  code _ := [] ++ [.store rR rZ]
  len := 0 + 1
  code_length _ := rfl
  qfree _ := qfree_lit rfl
  alloc _ := 0
  time _ := 0 + 1
  ok {ι spec _ _} M p o v _ _ hc := by
    rw [layEnc_unit]
    have hR := (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
      (blockAt_app hc rfl).1).mono' (Pre' := NDesPre w [] 0) (fun _ _ => trivial)
      (Q' := LeafQ w enc .unit v [] 0 rZ) (fun c _ hpre _ => by
        refine ⟨by simp, by simp, ?_, fun a _ => rfl, fun i _ _ => rfl⟩
        show (execs [] c).data.regs rZ = 0
        exact hpre.zero) le_rfl
    exact leaf_ok (spec := spec) (enc := enc) v [] 0 0 0 rZ [] rfl o _ hR hc

/-- **Bool**: one bit. -/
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
    have hb := (blockAt_app hc (Code.rdFix_length 1 o)).1
    obtain ⟨g, hg⟩ := (hR spec M p).2.1 1 (if v then 1 else 0) o hw (by cases v <;> decide) hb
    rw [fixBits_one_bool, Code.rdFix_length] at hg
    exact leaf_ok (spec := spec) (enc := enc) v [v] 0 _ 16 rN _ (Code.rdFix_length 1 o) o g
      (hg.mono' (fun c h => rdPre_of h)
        (fun c _ _ hq => leafQ_of_rd v [v] _ (fun _ _ _ => rfl) c _ hq) le_rfl) hc

/-- **Framed `ℕ`** (saturating reader; exact on `Fits w` values). -/
@[expose] def ndesNat (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (hR : RdAll w) : NDesI (S := S) w enc .nat where
  code o := rdNat o ++ [.store rR rN]
  len := 48 + 1
  code_length o := by simp [Code.rdNat_length]
  qfree o := (qfree_rdNat o).append (qfree_lit rfl)
  alloc _ := 0
  time v := rdNatT v + 1
  ok {ι spec _ _} M p o v _ hv hc := by
    rw [layEnc_nat]
    have hb := (blockAt_app hc (Code.rdNat_length o)).1
    obtain ⟨g, hg⟩ := (hR spec M p).1 o v hb
    have hv' : (v : Nat) < 2 ^ w := hv
    have hmin : min (v : Nat) (2 ^ w - 1) = v := Nat.min_eq_left (Nat.le_sub_one_of_lt hv')
    rw [Code.rdNat_length, hmin] at hg
    exact leaf_ok (spec := spec) (enc := enc) v _ 0 _ 48 rN _ (Code.rdNat_length o) o g
      (hg.mono' (fun c h => rdPre_of h)
        (fun c _ _ hq => leafQ_of_rd v _ _ (fun _ _ _ => ⟨rfl, hv⟩) c _ hq) le_rfl) hc

/-- **`k ≤ w` fixed bits.** -/
@[expose] def ndesFix (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (k : Nat) (hk : k ≤ w)
    (hR : RdAll w) : NDesI (S := S) w enc (.natFix k) where
  code o := rdFix k o ++ [.store rR rN]
  len := 16 + 1
  code_length o := by simp [Code.rdFix_length]
  qfree o := (qfree_rdFix k o).append (qfree_lit rfl)
  alloc _ := 0
  time _ := (16 * k + 8) + 1
  ok {ι spec _ _} M p o v hl hv hc := by
    rw [layEnc_natFix]
    have hb := (blockAt_app hc (Code.rdFix_length k o)).1
    obtain ⟨g, hg⟩ := (hR spec M p).2.1 k v o hk (layOK_natFix hl) hb
    rw [Code.rdFix_length] at hg
    exact leaf_ok (spec := spec) (enc := enc) v _ 0 _ 16 rN _ (Code.rdFix_length k o) o g
      (hg.mono' (fun c h => rdPre_of h)
        (fun c _ _ hq => leafQ_of_rd v _ _ (fun _ _ _ => ⟨rfl, hv⟩) c _ hq) le_rfl) hc

/-- **Base payload** of frame shape `fr`, copied into a fresh blob. -/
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
    have hb := (blockAt_app hc (Code.rdBase_length fr o)).1
    obtain ⟨g, hg⟩ := (hR spec M p).2.2 fr (enc b v) o (layOK_base hl) hb
    rw [Code.rdBase_length] at hg
    refine leaf_ok (spec := spec) (enc := enc) v (enc b v) (1 + wordsFor w (enc b v).length) _
      _ rN _ (Code.rdBase_length fr o) o g
      (hg.mono' (Pre' := NDesPre w (enc b v) (1 + wordsFor w (enc b v).length))
        (fun c h => ⟨rdPre_of h, ⟨lt_trans h.sR h.Rhp, fits_mono h.fitH (by omega)⟩⟩) ?_ le_rfl) hc
    rintro c _ hpre ⟨hN, hHp, hBlob, hMem, hSB, hRegs⟩
    have hpos : 0 < c.data.regs regHp := by have := hpre.Rhp; omega
    refine ⟨by rw [hHp]; omega, hSB, ?_, fun a ha => hMem a (by omega), fun i hi hh => ?_⟩
    · rw [hN]
      refine ⟨hpos, hv, ?_⟩
      have e : c.data.regs regHp + (1 + wordsFor w (enc b v).length) =
          c.data.regs regHp + 1 + wordsFor w (enc b v).length := by omega
      rw [e]; exact hBlob
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
      exact hRegs i h1 h2 h3 h4 h5 h6 hh

end Leaves

end Computational.Proofs.WordRAM.Native.DesI
