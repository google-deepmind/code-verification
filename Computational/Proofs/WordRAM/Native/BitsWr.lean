/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.BitsWrAux  -- proof-setup: allow-public-import

/-! # Native bit codecs: writer leaf contracts -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Native.BitsWr

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp Fits
  wordsFor packBits writeWords natToBits)
open OracleComp OracleSpec
open Computational.Proofs.WordRAM.Compile.Interface (numRegs BlobAt)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe execs_nil execs_cons)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rX rC rT rI rONE rZ rWR rN rSB rD fits_mono)
open Computational.Proofs.WordRAM.Native.Code (putBit wrConst wrNat wrFix wrBlob blobLen loopC
  rdBit putBit_length wrConst_length wrNat_length wrBlob_length loopC_length)
open Computational.Proofs.WordRAM.Native.Layout (fixBits)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrBlobOK WrConstOK WrFixOK WrNatOK WrPost WrPre)
open Computational.Proofs.WordRAM.Native.BitsWrAux (PBPre PBRegs putBit_det wordsAt_writeWords
  wordsFor_succ writeWords_self writeWords_writeWords_le)

theorem lenR_ne {lenR i : Fin numRegs} (h13 : 13 ≤ lenR.val) (hi : i.val < 13) : lenR ≠ i := by
  rintro rfl; omega

private theorem lne {lenR i : Fin numRegs} (h13 : 13 ≤ lenR.val) (hi : i.val < 13 := by decide) :
    lenR ≠ i := lenR_ne h13 hi
private theorem rne {lenR i : Fin numRegs} (h13 : 13 ≤ lenR.val) (hi : i.val < 13 := by decide) :
    i ≠ lenR := (lenR_ne h13 hi).symm

theorem packBits_length_mono {w : Nat} (hw : 0 < w) {a b : List Bool} (h : a.length ≤ b.length) :
    (packBits w a).length ≤ (packBits w b).length := by
  rw [Computational.Proofs.WordRAM.Compile.MacroExtIface.packBits_length hw,
    Computational.Proofs.WordRAM.Compile.MacroExtIface.packBits_length hw]
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]; exact Nat.div_le_div_right (by omega)

theorem loopC_parts {p : RAMProgram numRegs} {cnd : RAMCond numRegs} {o : Nat}
    {B : Nat → List (RAMInstr numRegs)} (hb : BlockAt p o (loopC cnd o B)) :
    p[o]? = some (.branch cnd (o + (B (o + 1)).length + 2)) ∧
      p[o + 1 + (B (o + 1)).length]? = some (.jump o) ∧ BlockAt p (o + 1) (B (o + 1)) := by
  have h' : BlockAt p o ([RAMInstr.branch cnd (o + (B (o + 1)).length + 2)] ++ (B (o + 1) ++ [.jump o])) := hb
  exact ⟨h'.left.singleton, h'.right.right.singleton, h'.right.left⟩

theorem and_one_bit (x : Nat) : x &&& 1 = if decide (x % 2 = 1) then 1 else 0 := by
  rw [Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem fits_one {w : Nat} (hw : 0 < w) : Fits w 1 := by unfold Fits; exact Nat.one_lt_two_pow (by omega)

theorem fits_of_le_w {w n : Nat} (h : n ≤ w) : Fits w n := by unfold Fits; exact lt_of_le_of_lt h Nat.lt_two_pow_self

structure WrInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc new : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop where
  pre : WrPre w lenR (acc ++ new) k c
  mem : c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ new))
  frame : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR → c.data.regs i = r0 i

section WrInvLemmas
variable {w : Nat} {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat} {acc new : List Bool} {k : Nat}

theorem WrInv.congr {c c' : RAMCfg numRegs} (h13 : 13 ≤ lenR.val) (h : WrInv w lenR m0 r0 acc new k c)
    (hm : c'.data.mem = c.data.mem)
    (hr : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c'.data.regs i = c.data.regs i) :
    WrInv w lenR m0 r0 acc new k c' := by
  have hC := hr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨h.pre.wpos,
    by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.pre.one],
    by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.pre.zero],
    by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.pre.wr],
    by rw [hm, hC]; exact h.pre.words,
    by rw [hr lenR (lne h13) (lne h13) (lne h13) (lne h13) (lne h13) (lne h13), h.pre.len],
    by rw [hC]; exact h.pre.fit⟩, by rw [hm, h.mem],
    fun i h1 h2 h3 h4 h5 h6 h7 => (hr i h1 h2 h3 h4 h5 h6).trans (h.frame i h1 h2 h3 h4 h5 h6 h7)⟩

theorem WrInv.set {c c' : RAMCfg numRegs} (h13 : 13 ≤ lenR.val) (h : WrInv w lenR m0 r0 acc new k c)
    (i : Fin numRegs) (hi : i = rX ∨ i = rT ∨ i = rI ∨ i = rD ∨ i = rN ∨ i = rSB) (v : Nat)
    (hc : c'.data = c.data.set i v) : WrInv w lenR m0 r0 acc new k c' :=
  h.congr h13 (by rw [hc]; rfl) fun j h1 h2 h3 h4 h5 h6 => by
    rw [hc]; exact Function.update_of_ne (by rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) _ _

theorem WrInv.mono {c : RAMCfg numRegs} {k' : Nat} (h : WrInv w lenR m0 r0 acc new k c) (hk : k' ≤ k) :
    WrInv w lenR m0 r0 acc new k' c := ⟨{ h.pre with fit := fits_mono h.pre.fit (by omega) }, h.mem, h.frame⟩

theorem WrInv.new_eq {c : RAMCfg numRegs} {new' : List Bool} (h : WrInv w lenR m0 r0 acc new k c)
    (e : new = new') : WrInv w lenR m0 r0 acc new' k c := e ▸ h

theorem wrInv_init {c : RAMCfg numRegs} (h : WrPre w lenR acc k c) :
    WrInv w lenR c.data.mem c.data.regs acc [] k c :=
  ⟨by rw [List.append_nil]; exact h, by rw [List.append_nil, writeWords_self h.words], fun _ _ _ _ _ _ _ _ => rfl⟩

theorem wrPost_of_inv {c c' : RAMCfg numRegs} (h : WrInv w lenR c.data.mem c.data.regs acc new k c') :
    WrPost w lenR acc new c c' := ⟨h.pre.len, h.mem, h.frame⟩

private theorem wrInv_snoc {c c' : RAMCfg numRegs} {b : Bool} (h13 : 13 ≤ lenR.val)
    (h : WrInv w lenR m0 r0 acc new (k + 1) c) (hl : c'.data.regs lenR = (acc ++ new).length + 1)
    (hm : c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new ++ [b])))
    (hr : ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) :
    WrInv w lenR m0 r0 acc (new ++ [b]) k c' := by
  have hw := h.pre.wpos; have hC := hr rC (by decide) (by decide) (by decide) (rne h13)
  have hC0 := h.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rne h13)
  exact ⟨⟨hw,
    by rw [hr rONE (by decide) (by decide) (by decide) (rne h13), h.pre.one],
    by rw [hr rZ (by decide) (by decide) (by decide) (rne h13), h.pre.zero],
    by rw [hr rWR (by decide) (by decide) (by decide) (rne h13), h.pre.wr],
    by rw [hm, hC, ← List.append_assoc]; exact wordsAt_writeWords _ _ _,
    by rw [hl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
    by rw [hC]; exact fits_mono h.pre.fit (by simp only [List.length_append, List.length_singleton]; omega)⟩,
    by rw [hm, h.mem, hC0, ← List.append_assoc]; exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp)),
    fun i h1 h2 h3 h4 h5 h6 h7 => (hr i h4 h1 h2 h7).trans (h.frame i h1 h2 h3 h4 h5 h6 h7)⟩
end WrInvLemmas

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private abbrev len_eq := @Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq

theorem wrBit_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (putBit rC lenR false o)) :
    ∃ g, DetB (spec := spec) w M p o (putBit rC lenR false o).length
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, WrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 11 := by
  obtain ⟨g, hg⟩ := putBit_det (spec := spec) (w := w) (M := M) (p := p) rC lenR false
    ⟨by decide, by decide, by decide, lne h13, lne h13, lne h13⟩ o hb
  have pb : ∀ m0 r0 acc new k b (c : RAMCfg numRegs), WrInv w lenR m0 r0 acc new (k + 1) c →
      c.data.regs rT = (if b then 1 else 0) → PBPre w rC lenR false (acc ++ new) b c :=
    fun _ _ _ _ _ _ _ h hT => ⟨h.pre.wpos, h.pre.one, h.pre.zero, h.pre.wr, hT, h.pre.words, h.pre.len,
      fits_mono h.pre.fit (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩
  refine ⟨g, hg.mono' (fun _ ⟨_, _, _, _, _, b, h, hT⟩ => ⟨_, b, pb _ _ _ _ _ _ _ h hT⟩)
    (fun _ _ _ hq _ _ _ _ _ _ h hT => ?_) (by rfl)⟩
  obtain ⟨hl, hm, hr'⟩ := hq _ _ (pb _ _ _ _ _ _ _ h hT)
  exact ⟨wrInv_snoc h13 h hl hm hr', hr'⟩

private theorem wrInstrBit_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (instr : RAMInstr numRegs)
    (bf : RAMCfg numRegs → Bool) (q : Nat) (hb : BlockAt p q (instr :: putBit rC lenR false (q + 1)))
    (hsafe : ∀ m0 r0 acc new k c, WrInv w lenR m0 r0 acc new (k + 1) c → SafeAll w [instr] c)
    (hset : ∀ m0 r0 acc new k c, WrInv w lenR m0 r0 acc new (k + 1) c →
      WrInv w lenR m0 r0 acc new (k + 1) (execs [instr] c) ∧
      (execs [instr] c).data.regs rT = (if bf c then 1 else 0) ∧
      ∀ i, i ≠ rT → (execs [instr] c).data.regs i = c.data.regs i) :
    ∃ g, DetB (spec := spec) w M p q (instr :: putBit rC lenR false (q + 1)).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [bf c]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12 := by
  have hb' : BlockAt p q ([instr] ++ putBit rC lenR false (q + 1)) := hb
  have hA := (len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) _ q hb'.left) (rfl : _ = 1)).mono'
    (Pre' := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) (Q' := fun _ _ => True)
    (fun c ⟨_, _, _, _, _, h⟩ => hsafe _ _ _ _ _ c h) (fun _ _ _ q => q) le_rfl
  obtain ⟨_, hB⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 1) hb'.right
  have hAB := det_seq hA hB fun c _ ⟨_, _, _, _, _, h⟩ _ =>
    let ⟨h1, h2, _⟩ := hset _ _ _ _ _ c h; ⟨_, _, _, _, _, bf c, h1, h2⟩
  refine ⟨_, len_eq (hAB.mono' (fun _ h => h) (fun c _ _ hq _ _ _ _ _ h => ?_) (by simp))
    (by simp only [List.length_cons]; omega)⟩
  obtain ⟨h1, h2, h3⟩ := hset _ _ _ _ _ c h
  have hB' := hq.2 _ _ _ _ _ (bf c) h1 h2
  exact ⟨hB'.1, fun i i1 i2 i3 i4 => (hB'.2 i i1 i2 i3 i4).trans (h3 i i3)⟩

theorem wrConst_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetB (spec := spec) w M p o (wrConst lenR b o).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12 :=
  wrInstrBit_det lenR h13 (.copy rT (if b then rONE else rZ)) (fun _ => b) o hb
    (fun _ _ _ _ _ _ _ => by simp [SafeAll, Safe])
    (fun _ _ _ _ _ _ h => ⟨h.set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
      by cases b <;> simp [exec, h.pre.one, h.pre.zero], fun i hi => by simp [exec, hi]⟩)

theorem wrConstOK : WrConstOK spec w M p := fun lenR b acc o h13 hb =>
  let ⟨g, h⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  ⟨g, h.mono' (fun _ hc => ⟨_, _, acc, [], 0, wrInv_init hc⟩)
    (fun _ _ hc hq => wrPost_of_inv (hq _ _ acc [] 0 (wrInv_init hc)).1) (by omega)⟩

theorem wrLow_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1))) :
    ∃ g, DetB (spec := spec) w M p q (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1)).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12 :=
  wrInstrBit_det lenR h13 (.bin .and rT rN rONE) (fun c => decide (c.data.regs rN % 2 = 1)) q hb
    (fun _ _ _ _ _ _ h => by simp only [SafeAll, Safe, RAMBinOp.eval, h.pre.one, and_true]; exact fits_mono (fits_one h.pre.wpos) Nat.and_le_right)
    (fun _ _ _ _ _ c h => ⟨h.set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
      by rcases Nat.mod_two_eq_zero_or_one (c.data.regs rN) with h2 | h2 <;> simp [exec, RAMBinOp.eval, h.pre.one, h2],
      fun i hi => by simp [exec, hi]⟩)

private theorem fixBits_succ (j m : Nat) : fixBits (j + 1) m = decide (m % 2 = 1) :: fixBits j (m / 2) := by
  simp only [fixBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ, Nat.testBit_zero]

@[expose] def fixBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  (.bin .and rT rN rONE :: putBit rC lenR false (o' + 1)) ++
    [.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE]

@[expose] def FixInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc : List Bool) (k n j : Nat) (c : RAMCfg numRegs) : Prop :=
  ∃ pre, fixBits k n = pre ++ fixBits j (c.data.regs rN) ∧ c.data.regs rN < 2 ^ j ∧
    c.data.regs rI = j ∧ j ≤ k ∧ k ≤ w ∧ WrInv w lenR m0 r0 acc pre j c

theorem fixBody_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc : List Bool) (k n q : Nat) (hb : BlockAt p q (fixBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (fixBody lenR q).length
      (FixInv w lenR m0 r0 acc k n (j + 1)) gB (fun _ c' => FixInv w lenR m0 r0 acc k n j c') 14 := by
  obtain ⟨g1, h1⟩ := wrLow_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 q hb.left
  have h2 := det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] _ hb.right
  refine ⟨fun c => execs [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] (g1 c), fun j => ?_⟩
  have h1' := h1.mono' (Pre' := FixInv w lenR m0 r0 acc k n (j + 1)) (Q' := fun c c' =>
      ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (fun _ ⟨pre, _, _, _, _, _, hW⟩ => ⟨m0, r0, acc, pre, j, hW⟩) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2 (fun c _ ⟨pre, _, hlt, hI, hjk, hkw, hW⟩ hq => by
    have hq' := hq m0 r0 acc pre j hW
    have hN := hq'.2 rN (by decide) (by decide) (by decide) (rne h13)
    have hI' := hq'.2 rI (by decide) (by decide) (by decide) (rne h13)
    have hp1 : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    have hjw : j < 2 ^ w := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega : j ≤ w))
    have hd := Nat.div_le_self (c.data.regs rN) 2
    simp only [SafeAll, Safe, exec, RAMBinOp.eval, Fits,
      Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs, Function.update_apply,
      show (rI = rN) = False by decide, show (rONE = rN) = False by decide, ite_false, hN, hI',
      hq'.1.pre.one, hI, and_true, Nat.shiftRight_one]
    exact ⟨by omega, by omega⟩)
  refine len_eq (h12.mono' (fun _ h => h) (fun c _ ⟨pre, hf, hlt, hI, hjk, hkw, hW⟩ hq => ?_) (by simp))
    (by simp only [fixBody, List.length_append, List.length_cons, List.length_nil])
  have hq' := hq.1 m0 r0 acc pre j hW
  have hN := hq'.2 rN (by decide) (by decide) (by decide) (rne h13)
  have hI' := hq'.2 rI (by decide) (by decide) (by decide) (rne h13)
  have e1 : (execs [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] (g1 c)).data.regs rN = c.data.regs rN / 2 := by
    simp [exec, RAMBinOp.eval, show (rN = rI) = False by decide, show (rONE = rN) = False by decide, hN, hq'.1.pre.one, Nat.shiftRight_one]
  have e2 : (execs [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] (g1 c)).data.regs rI = j := by
    simp [exec, RAMBinOp.eval, show (rI = rN) = False by decide, show (rONE = rN) = False by decide, hI', hI, hq'.1.pre.one]
  refine ⟨pre ++ [decide (c.data.regs rN % 2 = 1)], by rw [e1, hf, fixBits_succ]; simp,
    by rw [e1]; rw [Nat.pow_succ] at hlt; omega, e2, by omega, hkw,
    (hq'.1.set h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ rfl).set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl⟩

theorem wrFixOK : WrFixOK spec w M p := by
  intro lenR k n acc o h13 hkw hn hb
  have hb' : BlockAt p o ([RAMInstr.const rI k] ++ loopC (.eq rI rZ) (o + 1) (fixBody lenR)) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc k c ∧ c.data.regs rN = n) ∧ (c.data.mem, c.data.regs) = a) _ (fun _ hc => ⟨hc, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  obtain ⟨_, hB⟩ := fixBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc k n (o + 1 + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ) (FixInv w lenR m0 r0 acc k n) hbr hj
    (fun _ _ _ ⟨pre, h1, h2, h3, h4, h5, h6⟩ => ⟨pre, h1, h2, h3, h4, h5, h6.congr h13 rfl fun _ _ _ _ _ _ _ => rfl⟩)
    (fun _ _ ⟨_, _, _, hI, _, _, hW⟩ => by simp [condHolds, hI, hW.pre.zero])
    (fun _ _ _ ⟨_, _, _, hI, _, _, hW⟩ => by simp [condHolds, hI, hW.pre.zero]) hB k
  have hA := (len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb'.left) (rfl : _ = 1)).mono'
    (Pre' := fun c => (WrPre w lenR acc k c ∧ c.data.regs rN = n) ∧ (c.data.mem, c.data.regs) = (m0, r0))
    (Q' := fun _ _ => True) (fun _ _ => by simp only [SafeAll, Safe, and_true]; exact fits_of_le_w hkw) (fun _ _ _ q => q) le_rfl
  have hAL := det_seq hA hL fun c _ ⟨⟨hpre, hN⟩, hpar⟩ _ => by
    cases hpar
    have e : (execs [RAMInstr.const rI k] c).data.regs rN = n := by simp [exec, show (rN = rI) = False by decide, hN]
    exact ⟨[], by rw [e]; simp, by rw [e]; exact hn, by simp [exec], le_rfl, hkw,
      (wrInv_init hpre).set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl⟩
  refine ⟨_, len_eq (hAL.mono' (fun _ h => h) (fun _ _ _ hq hpar => ?_) (by simp only [List.length_singleton]; omega))
    (by simp [wrFix, loopC, fixBody, putBit_length])⟩
  obtain ⟨pre, hf, _, _, _, _, hW⟩ := hq.2; cases hpar
  exact wrPost_of_inv (hW.new_eq (by rw [hf]; simp [fixBits]))

theorem natToBits_eq_nil {m : Nat} : natToBits m = [] ↔ m = 0 := by cases m <;> simp [natToBits]

theorem natToBits_ne {m : Nat} (h : m ≠ 0) : natToBits m = decide (m % 2 = 1) :: natToBits (m / 2) := by
  cases m with | zero => exact absurd rfl h | succ m => simp only [natToBits]

private theorem flat_length (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

theorem encodeNat_length (n : Nat) : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  show (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flat_length]; rfl

theorem wrTB_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (wrConst lenR true q ++ (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 13)))) :
    ∃ g, DetB (spec := spec) w M p q
      (wrConst lenR true q ++ (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 13))).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true, decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 24 := by
  obtain ⟨g1, h1⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 true q hb.left
  have hbB : BlockAt p (q + 12) (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 12 + 1)) := by
    have := hb.right; rwa [wrConst_length] at this
  obtain ⟨_, h2⟩ := wrLow_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 12) hbB
  have h1' := (len_eq h1 (wrConst_length lenR true q)).mono'
    (Pre' := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c)
    (Q' := fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (fun _ ⟨m0, r0, acc, new, k, h⟩ => ⟨m0, r0, acc, new, k + 1, h⟩) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2 fun _ _ ⟨m0, r0, acc, new, k, h⟩ hq =>
    ⟨m0, r0, acc, new ++ [true], k, (hq m0 r0 acc new (k + 1) h).1⟩
  refine ⟨_, len_eq (h12.mono' (fun _ h => h) (fun c _ _ hq m0 r0 acc new k h => ?_) (by omega))
    (by simp [wrConst_length, putBit_length])⟩
  have a := hq.1 m0 r0 acc new (k + 1) h; have b := hq.2 m0 r0 acc (new ++ [true]) k a.1
  rw [a.2 rN (by decide) (by decide) (by decide) (rne h13)] at b
  exact ⟨b.1.new_eq (by simp), fun i i1 i2 i3 i4 => (b.2 i i1 i2 i3 i4).trans (a.2 i i1 i2 i3 i4)⟩

@[expose] def natBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConst lenR true o' ++ (.bin .and rT rN rONE :: putBit rC lenR false (o' + 13)) ++
    [.bin .shiftRight rN rN rONE]

@[expose] def NatInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc : List Bool) (n j : Nat) (c : RAMCfg numRegs) : Prop :=
  ∃ pre, natToBits n = pre ++ natToBits (c.data.regs rN) ∧
    (natToBits (c.data.regs rN)).length = j ∧ c.data.regs rN ≤ n ∧ Fits w n ∧
    WrInv w lenR m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * j + 2) c

theorem natBody_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc : List Bool) (n q : Nat) (hb : BlockAt p q (natBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (natBody lenR q).length
      (NatInv w lenR m0 r0 acc n (j + 1)) gB (fun _ c' => NatInv w lenR m0 r0 acc n j c') 25 := by
  obtain ⟨g1, h1⟩ := wrTB_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 q hb.left
  have h2 := det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.bin .shiftRight rN rN rONE] _ hb.right
  refine ⟨fun c => execs [RAMInstr.bin .shiftRight rN rN rONE] (g1 c), fun j => ?_⟩
  have h1' := h1.mono' (Pre' := NatInv w lenR m0 r0 acc n (j + 1)) (Q' := fun c c' =>
      ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true, decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (fun _ ⟨_, _, _, _, _, hW⟩ => ⟨m0, r0, acc, _, 2 * j + 2, hW.mono (by omega)⟩) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2 (fun c _ ⟨_, _, _, hle, hF, hW⟩ hq => by
    have hq' := hq m0 r0 acc _ (2 * j + 2) (hW.mono (by omega))
    have hN := hq'.2 rN (by decide) (by decide) (by decide) (rne h13)
    simp only [SafeAll, Safe, RAMBinOp.eval, hN, hq'.1.pre.one, Nat.shiftRight_one, and_true]
    unfold Fits at hF ⊢; have := Nat.div_le_self (c.data.regs rN) 2; omega)
  refine len_eq (h12.mono' (fun _ h => h) (fun c _ ⟨pre, hf, hl, hle, hF, hW⟩ hq => ?_) (by simp))
    (by simp only [natBody, List.length_append])
  have hq' := hq.1 m0 r0 acc _ (2 * j + 2) (hW.mono (by omega))
  have hN := hq'.2 rN (by decide) (by decide) (by decide) (rne h13)
  have hne : c.data.regs rN ≠ 0 := fun h0 => by rw [h0, natToBits_eq_nil.mpr rfl] at hl; simp at hl
  have e1 : (execs [RAMInstr.bin .shiftRight rN rN rONE] (g1 c)).data.regs rN = c.data.regs rN / 2 := by
    simp [exec, RAMBinOp.eval, hN, hq'.1.pre.one, Nat.shiftRight_one]
  have hc' := natToBits_ne hne
  exact ⟨pre ++ [decide (c.data.regs rN % 2 = 1)], by rw [e1, hf, hc']; simp,
    by rw [e1]; rw [hc'] at hl; simpa using hl, by rw [e1]; exact le_trans (Nat.div_le_self _ _) hle, hF,
    (hq'.1.set h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ rfl).new_eq (by simp)⟩

theorem wrNatOK : WrNatOK spec w M p := by
  intro lenR n acc o h13 hn hb
  have hb' : BlockAt p o (loopC (.eq rN rZ) o (natBody lenR) ++
      (wrConst lenR false (o + (natBody lenR (o + 1)).length + 2) ++
        wrConst lenR false (o + (natBody lenR (o + 1)).length + 2 + 12))) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.left
  have hL0 : (natBody lenR (o + 1)).length = 25 := by simp [natBody, wrConst_length, putBit_length]
  have hb1 : BlockAt p (o + 27) (wrConst lenR false (o + 27)) := by
    have := hb'.right.left; simpa only [loopC_length, hL0, Nat.add_assoc] using this
  have hb2 : BlockAt p (o + 39) (wrConst lenR false (o + 39)) := by
    have := hb'.right.right; simpa only [loopC_length, hL0, wrConst_length, Nat.add_assoc] using this
  have hlen := encodeNat_length n
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = a) _ (fun _ hc => ⟨hc, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  obtain ⟨_, hB⟩ := natBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc n (o + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rN rZ) (NatInv w lenR m0 r0 acc n) hbr hj
    (fun _ _ _ ⟨pre, h1, h2, h3, h4, h5⟩ => ⟨pre, h1, h2, h3, h4, h5.congr h13 rfl fun _ _ _ _ _ _ _ => rfl⟩)
    (fun _ _ ⟨_, _, hl, _, _, hW⟩ => by
      simp [condHolds, natToBits_eq_nil.mp (List.eq_nil_of_length_eq_zero hl), hW.pre.zero])
    (fun _ c _ ⟨_, _, hl, _, _, hW⟩ => by
      have h0 : c.data.regs rN ≠ 0 := fun h0 => by rw [h0, natToBits_eq_nil.mpr rfl] at hl; simp at hl
      simp [condHolds, h0, hW.pre.zero]) hB (natToBits n).length
  have hL' := (len_eq hL (by rw [hL0] : (natBody lenR (o + 1)).length + 2 = 27)).mono'
    (Pre' := fun c => (WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = (m0, r0)) (Q' := fun _ c' => NatInv w lenR m0 r0 acc n 0 c')
    (fun _ ⟨⟨hpre, hN⟩, hpar⟩ => by cases hpar; rw [hlen] at hpre; exact ⟨[], by rw [hN, List.nil_append], by rw [hN], hN.le, hn, wrInv_init hpre⟩)
    (fun _ _ _ q => q) le_rfl
  obtain ⟨_, h1⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 27) hb1
  obtain ⟨_, h2⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 39) hb2
  have hA := det_seq hL' (len_eq h1 (wrConst_length _ _ _)) fun _ _ _ ⟨_, _, _, _, _, hW⟩ => ⟨m0, r0, acc, _, 1, hW.mono (by omega)⟩
  have hAB := det_seq hA (len_eq h2 (wrConst_length _ _ _)) fun _ _ _ ⟨⟨_, _, _, _, _, hW⟩, hq1⟩ =>
    ⟨m0, r0, acc, _, 0, (hq1 m0 r0 acc _ 1 (hW.mono (by omega))).1⟩
  refine ⟨_, len_eq (hAB.mono' (fun _ h => h) (fun _ _ _ hq hpar => ?_) (by rw [hlen]; omega)) (by simp only [wrNat_length])⟩
  cases hpar; obtain ⟨⟨⟨pre, hf, hl, _, _, hW⟩, hq1⟩, hq2⟩ := hq
  have e : pre = natToBits n := by rw [hf, List.eq_nil_of_length_eq_zero hl, List.append_nil]
  have b := hq2 _ _ acc _ 0 (hq1 _ _ acc _ 1 (hW.mono (by omega))).1
  refine wrPost_of_inv (b.1.new_eq ?_); subst e
  show _ = ((natToBits n).flatMap fun b => [true, b]) ++ [false, false]; simp

theorem wordsFor_lt {w : Nat} (hw : 0 < w) {i n : Nat} (h : i < n) : i / w < wordsFor w n := by
  have e := wordsFor_succ hw i
  have : wordsFor w (i + 1) ≤ wordsFor w n := by
    simp only [wordsFor, show ¬ w = 0 by omega, ite_false]; exact Nat.div_le_div_right (by omega)
  omega

theorem take_snoc_getD (bs : List Bool) {i : Nat} (h : i < bs.length) :
    bs.take i ++ [bs.getD i false] = bs.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem rdBitN_data (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) (hw : c.data.regs rWR = w) :
    (execs (rdBit rN rSB) c).data.mem = c.data.mem ∧
    (execs (rdBit rN rSB) c).data.regs rT =
      (if (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) then 1 else 0) ∧
    (execs (rdBit rN rSB) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → (execs (rdBit rN rSB) c).data.regs i = c.data.regs i :=
  ⟨by simp [rdBit, exec],
   by simp [rdBit, exec, RAMBinOp.eval, h1, hw, Nat.add_comm]
      rw [← Computational.Proofs.WordRAM.Native.Bits.and_two_pow_div, Nat.one_shiftLeft],
   by simp [rdBit, exec, RAMBinOp.eval, h1], fun i a b d => by simp [rdBit, exec, RAMBinOp.eval, a, b, d]⟩

theorem rdBitN_safe_of (c : RAMCfg numRegs) (hw0 : 0 < w) (h1 : c.data.regs rONE = 1)
    (hw : c.data.regs rWR = w) (hdivF : Fits w (c.data.regs rN + c.data.regs rSB / w))
    (hrcF : Fits w (c.data.regs rSB + 1)) : SafeAll w (rdBit rN rSB) c := by
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  have hk : c.data.regs rSB % w < w := Nat.mod_lt _ hw0
  have hpk : 2 ^ (c.data.regs rSB % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have hdiv : c.data.regs rSB / w ≤ c.data.regs rSB := Nat.div_le_self _ _
  unfold Fits at hdivF hrcF
  simp only [rdBit, SafeAll, Safe, exec, RAMBinOp.eval,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_mem, Function.update_apply,
    h1, hw, Fits, show (rT = rX) = False by decide, show (rONE = rT) = False by decide,
    show (rSB = rX) = False by decide, show (rSB = rT) = False by decide,
    show (rWR = rT) = False by decide, show (rN = rX) = False by decide,
    show (rN = rT) = False by decide, show (rONE = rX) = False by decide,
    show (rX = rT) = False by decide, ite_true, ite_false, Nat.one_shiftLeft, and_true, true_and]
  exact ⟨by omega, hpk, by omega, by omega, lt_of_le_of_lt Nat.and_le_right hpk,
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_right hpk), by omega⟩

theorem rdBitN_safe (c : RAMCfg numRegs) (hw0 : 0 < w) (h1 : c.data.regs rONE = 1)
    (hw : c.data.regs rWR = w) (hfit : Fits w (c.data.regs rN + c.data.regs rSB + 1)) :
    SafeAll w (rdBit rN rSB) c :=
  rdBitN_safe_of c hw0 h1 hw (fits_mono hfit (by have := Nat.div_le_self (c.data.regs rSB) w; omega)) (fits_mono hfit (by omega))

@[expose] def blobBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  rdBit rN rSB ++ putBit rC lenR false (o' + 8) ++ blobLen

@[expose] def BlobInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc bs : List Bool) (hb hp x j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ bs.length ∧ c.data.regs rSB = bs.length - j ∧ c.data.regs rN = x + 1 ∧
    c.data.regs rD = bs.length ∧ BlobAt w m0 hb hp x bs ∧ hp ≤ r0 rC ∧
    Fits w (x + 1 + bs.length) ∧ WrInv w lenR m0 r0 acc (bs.take (bs.length - j)) j c

section BlobSteps
variable {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat} {acc bs : List Bool} {hb hp x j : Nat}

theorem blob_rd (h13 : 13 ≤ lenR.val) {c : RAMCfg numRegs}
    (h : BlobInv w lenR m0 r0 acc bs hb hp x (j + 1) c) :
    SafeAll w (rdBit rN rSB) c ∧
    WrInv w lenR m0 r0 acc (bs.take (bs.length - (j + 1))) (j + 1) (execs (rdBit rN rSB) c) ∧
    (execs (rdBit rN rSB) c).data.regs rT = (if bs.getD (bs.length - (j + 1)) false then 1 else 0) ∧
    (execs (rdBit rN rSB) c).data.regs rSB = bs.length - j ∧
    (execs (rdBit rN rSB) c).data.regs rN = x + 1 := by
  obtain ⟨hj, hSB, hN, _, hBl, hpC, hF, hW⟩ := h
  obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
  have hw := hW.pre.wpos; have hilt : bs.length - (j + 1) < bs.length := by omega
  have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) =
      bs.getD (bs.length - (j + 1)) false := by
    have e1 := ((Computational.Proofs.WordRAM.Native.Bits.bitsAt_zero_iff hw m0 (x + 1) bs).mpr hBl.2.2.2) _ hilt
    simp only [Nat.zero_add] at e1
    have hlt := wordsFor_lt hw hilt; have hBl3 := hBl.2.2.1
    have hmem : c.data.mem (x + 1 + (bs.length - (j + 1)) / w) = m0 (x + 1 + (bs.length - (j + 1)) / w) := by
      rw [hW.mem]; exact Computational.Proofs.WordRAM.Compile.QueryG.writeWords_below _ _ _ (by omega)
    rw [hN, hSB, hmem, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; rfl
  exact ⟨rdBitN_safe c hw hW.pre.one hW.pre.wr (by rw [hN, hSB]; exact fits_mono hF (by omega)),
    hW.congr h13 hM fun i a b _ _ _ d => hR i a b d, by rw [hT, e2], by rw [hSB', hSB]; omega,
    by rw [hR rN (by decide) (by decide) (by decide), hN]⟩

theorem blob_len (h13 : 13 ≤ lenR.val) {c : RAMCfg numRegs} {new : List Bool} {k : Nat}
    (hW : WrInv w lenR m0 r0 acc new k c) (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC)
    (hF : Fits w (x + 1 + bs.length)) (hN : c.data.regs rN = x + 1) :
    SafeAll w blobLen c ∧ WrInv w lenR m0 r0 acc new k (execs blobLen c) ∧
    (execs blobLen c).data.regs rD = bs.length ∧ ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
  have hBl3 := hBl.2.2.1
  have hx : c.data.mem x = bs.length := by
    rw [hW.mem, Computational.Proofs.WordRAM.Compile.QueryG.writeWords_below _ _ _ (by omega)]; exact hBl.1
  have hr : ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := fun i hi => by simp [blobLen, exec, hi]
  exact ⟨by simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hN, hW.pre.one, and_true]; exact fits_mono hF (by omega),
    hW.congr h13 (by simp [blobLen, exec]) fun i _ _ _ h4 _ _ => hr i h4,
    by simp [blobLen, exec, RAMBinOp.eval, hN, hW.pre.one, hx], hr⟩
end BlobSteps

theorem blobBody_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc bs : List Bool) (hb hp x q : Nat)
    (hbk : BlockAt p q (blobBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (blobBody lenR q).length
      (BlobInv w lenR m0 r0 acc bs hb hp x (j + 1)) gB
      (fun _ c' => BlobInv w lenR m0 r0 acc bs hb hp x j c') 21 := by
  obtain ⟨g2, h2⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 8) hbk.left.right
  have h2' := len_eq h2 (by simp [putBit_length] : (putBit rC lenR false (q + 8)).length = 11)
  have h1 := det_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) q hbk.left.left
  have hb3 : BlockAt p (q + 19) blobLen := by
    have := hbk.right; rwa [show (rdBit rN rSB ++ putBit rC lenR false (q + 8)).length = 19 by simp [putBit_length]] at this
  have h3 := det_straight (spec := spec) (w := w) (M := M) (p := p) blobLen _ hb3
  refine ⟨fun c => execs blobLen (g2 (execs (rdBit rN rSB) c)), fun j => ?_⟩
  have h1' := (len_eq h1 (rfl : (rdBit rN rSB).length = 8)).mono'
    (Pre' := BlobInv w lenR m0 r0 acc bs hb hp x (j + 1)) (Q' := fun _ _ => True)
    (fun _ hc => (blob_rd h13 hc).1) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2' fun _ _ hc _ => let ⟨_, hW, hT, _, _⟩ := blob_rd h13 hc; ⟨m0, r0, acc, _, j, _, hW, hT⟩
  have h123 := det_seq h12 h3 fun _ _ hc hq => by
    have r := blob_rd h13 hc; obtain ⟨_, _, _, _, hBl, hpC, hF, _⟩ := hc
    have a := hq.2 m0 r0 acc _ j _ r.2.1 r.2.2.1
    exact (blob_len h13 a.1 hBl hpC hF (by rw [a.2 rN (by decide) (by decide) (by decide) (rne h13)]; exact r.2.2.2.2)).1
  refine len_eq (h123.mono' (fun _ h => h) (fun c _ hc hq => ?_) (by simp [blobLen])) (by simp [blobBody, putBit_length, blobLen])
  have r := blob_rd h13 hc; obtain ⟨hj, _, _, _, hBl, hpC, hF, _⟩ := hc
  have a := hq.1.2 m0 r0 acc _ j _ r.2.1 r.2.2.1
  have hN' : (g2 (execs (rdBit rN rSB) c)).data.regs rN = x + 1 := by
    rw [a.2 rN (by decide) (by decide) (by decide) (rne h13)]; exact r.2.2.2.2
  have hSB' : (g2 (execs (rdBit rN rSB) c)).data.regs rSB = bs.length - j := by
    rw [a.2 rSB (by decide) (by decide) (by decide) (rne h13)]; exact r.2.2.2.1
  have l := blob_len h13 a.1 hBl hpC hF hN'
  exact ⟨by omega, by rw [l.2.2.2 rSB (by decide), hSB'], by rw [l.2.2.2 rN (by decide), hN'],
    l.2.2.1, hBl, hpC, hF, l.2.1.new_eq (by rw [take_snoc_getD bs (by omega : bs.length - (j + 1) < bs.length)]; congr 1; omega)⟩

theorem wrBlobOK : WrBlobOK spec w M p := by
  intro lenR hb hp x bs acc o h13 hbk
  have hb' : BlockAt p o ([RAMInstr.bin .add rN rN rONE, .const rSB 0] ++ blobLen ++
      loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := hbk
  have hpre : BlockAt p o [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE, .load rD rD] := hb'.left
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧ BlobAt w c.data.mem hb hp x bs ∧
      hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧ (c.data.mem, c.data.regs) = a) _ (fun _ hc => ⟨hc, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  obtain ⟨_, hB⟩ := blobBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc bs hb hp x (o + 4 + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rSB rD) (BlobInv w lenR m0 r0 acc bs hb hp x) hbr hj
    (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8.congr h13 rfl fun _ _ _ _ _ _ _ => rfl⟩)
    (fun _ _ ⟨_, hSB, _, hD, _⟩ => by simp [condHolds, hSB, hD])
    (fun _ _ _ ⟨hj, hSB, _, hD, _⟩ => by simp only [condHolds, hSB, hD]; simp; omega) hB bs.length
  have hA := (len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hpre) (rfl : _ = 4)).mono'
    (Pre' := fun c => (WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧ BlobAt w c.data.mem hb hp x bs ∧
      hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧ (c.data.mem, c.data.regs) = (m0, r0))
    (Q' := fun _ _ => True)
    (fun _ ⟨⟨hpre, hN, _, _, hF⟩, _⟩ => by unfold Fits at hF; simp [SafeAll, Safe, exec, RAMBinOp.eval, hN, hpre.one, Fits]; omega)
    (fun _ _ _ q => q) le_rfl
  have hAL := det_seq hA hL fun _ _ ⟨⟨hpre, hN, hBl, hpC, hF⟩, hpar⟩ _ => by
    cases hpar
    exact ⟨le_rfl, by simp [exec], by simp [exec, RAMBinOp.eval, hN, hpre.one],
      by simp [exec, RAMBinOp.eval, hN, hpre.one, hBl.1], hBl, hpC, hF,
      ((wrInv_init hpre).new_eq (by simp)).congr h13 (by simp [exec]) fun i _ _ _ h4 h5 h6 => by simp [exec, h4, h5, h6]⟩
  refine ⟨_, len_eq (hAL.mono' (fun _ h => h) (fun _ _ _ hq hpar => ?_) (by simp only [List.length_cons, List.length_nil]; omega))
    (by simp [wrBlob_length, blobBody, putBit_length, blobLen])⟩
  cases hpar; exact wrPost_of_inv (hq.2.2.2.2.2.2.2.2.new_eq (by simp))

end Computational.Proofs.WordRAM.Native.BitsWr
