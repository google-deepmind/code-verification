/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.BitsWrAux  -- proof-setup: allow-public-import

/-!
# Native bit codecs: proofs of the writer leaf contracts (NativeDes)

**Not trusted.** Proves `WrConstOK`, `WrNatOK`, `WrFixOK`, `WrBlobOK` of `Native/LeafSpec.lean`.

Every writer leaf is a sequence of `putBit rC lenR false` calls (`BitsWrAux.putBit_det`) glued by
straight-line code and counted loops (`MacroExtDet.det_loop`). The common loop state is `WrInv`:
the stream `acc ++ new` at `rC` with `new` the bits appended so far, the memory equal to the entry
memory with `packBits w (acc ++ new)` written at `rC`, and the non-scratch registers unchanged.
The entry memory and registers are fixed by `det_param`.
-/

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
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono)
open Computational.Proofs.WordRAM.Native.Code (putBit wrConst wrNat wrFix wrBlob blobLen loopC
  rdBit putBit_length wrConst_length wrNat_length wrBlob_length loopC_length)
open Computational.Proofs.WordRAM.Native.Layout (fixBits)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrBlobOK WrConstOK WrFixOK WrNatOK WrPost WrPre)
open Computational.Proofs.WordRAM.Native.BitsWrAux (PBPre PBRegs putBit_det wordsAt_writeWords
  wordsFor_succ writeWords_self writeWords_writeWords_le)

/-! ## 1. Generic facts -/

theorem lenR_ne {lenR i : Fin numRegs} (h13 : 13 ≤ lenR.val) (hi : i.val < 13) : lenR ≠ i := by
  rintro rfl; omega

theorem packBits_length_mono {w : Nat} (hw : 0 < w) {a b : List Bool} (h : a.length ≤ b.length) :
    (packBits w a).length ≤ (packBits w b).length := by
  rw [Computational.Proofs.WordRAM.Compile.MacroExtIface.packBits_length hw,
    Computational.Proofs.WordRAM.Compile.MacroExtIface.packBits_length hw]
  simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
  exact Nat.div_le_div_right (by omega)

theorem loopC_parts {p : RAMProgram numRegs} {cnd : RAMCond numRegs} {o : Nat}
    {B : Nat → List (RAMInstr numRegs)} (hb : BlockAt p o (loopC cnd o B)) :
    p[o]? = some (.branch cnd (o + (B (o + 1)).length + 2)) ∧
      p[o + 1 + (B (o + 1)).length]? = some (.jump o) ∧ BlockAt p (o + 1) (B (o + 1)) := by
  have h' : BlockAt p o ([RAMInstr.branch cnd (o + (B (o + 1)).length + 2)] ++
      (B (o + 1) ++ [.jump o])) := hb
  exact ⟨h'.left.singleton, h'.right.right.singleton, h'.right.left⟩

/-- `x &&& 1` as a bit. -/
theorem and_one_bit (x : Nat) : x &&& 1 = if decide (x % 2 = 1) then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem fits_one {w : Nat} (hw : 0 < w) : Fits w 1 := by
  unfold Fits; exact Nat.one_lt_two_pow (by omega)

theorem fits_of_le_w {w n : Nat} (h : n ≤ w) : Fits w n := by
  unfold Fits; exact lt_of_le_of_lt h Nat.lt_two_pow_self

/-! ## 2. The writer loop state -/

/-- Writer state: `acc ++ new` packed at `rC` (room for `k` more bits); the memory is `m0` with
`packBits w (acc ++ new)` written at `r0 rC`; registers other than the scratch ones and `lenR`
are as in `r0`. -/
structure WrInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc new : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop where
  pre : WrPre w lenR (acc ++ new) k c
  mem : c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ new))
  frame : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR →
    c.data.regs i = r0 i

section WrInvLemmas

variable {w : Nat} {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
  {acc new : List Bool} {k : Nat}

theorem WrInv.congr {c c' : RAMCfg numRegs} (h13 : 13 ≤ lenR.val)
    (h : WrInv w lenR m0 r0 acc new k c) (hm : c'.data.mem = c.data.mem)
    (hr : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB →
      c'.data.regs i = c.data.regs i) :
    WrInv w lenR m0 r0 acc new k c' := by
  have hC := hr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨h.pre.wpos,
    by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.pre.one],
    by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.pre.zero],
    by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.pre.wr],
    by rw [hm, hC]; exact h.pre.words,
    by rw [hr lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))
      (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), h.pre.len],
    by rw [hC]; exact h.pre.fit⟩, by rw [hm, h.mem],
    fun i h1 h2 h3 h4 h5 h6 h7 => (hr i h1 h2 h3 h4 h5 h6).trans (h.frame i h1 h2 h3 h4 h5 h6 h7)⟩

/-- Writing a scratch register keeps the state. -/
theorem WrInv.set {c c' : RAMCfg numRegs} (h13 : 13 ≤ lenR.val)
    (h : WrInv w lenR m0 r0 acc new k c) (i : Fin numRegs)
    (hi : i = rX ∨ i = rT ∨ i = rI ∨ i = rD ∨ i = rN ∨ i = rSB) (v : Nat)
    (hc : c'.data = c.data.set i v) : WrInv w lenR m0 r0 acc new k c' :=
  h.congr h13 (by rw [hc]; rfl) fun j h1 h2 h3 h4 h5 h6 => by
    rw [hc]; exact Function.update_of_ne (by rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) _ _

theorem WrInv.mono {c : RAMCfg numRegs} {k' : Nat} (h : WrInv w lenR m0 r0 acc new k c)
    (hk : k' ≤ k) : WrInv w lenR m0 r0 acc new k' c :=
  ⟨{ h.pre with fit := fits_mono h.pre.fit (by omega) }, h.mem, h.frame⟩

theorem WrInv.new_eq {c : RAMCfg numRegs} {new' : List Bool} (h : WrInv w lenR m0 r0 acc new k c)
    (e : new = new') : WrInv w lenR m0 r0 acc new' k c := e ▸ h

theorem wrInv_init {c : RAMCfg numRegs} (h : WrPre w lenR acc k c) :
    WrInv w lenR c.data.mem c.data.regs acc [] k c :=
  ⟨by rw [List.append_nil]; exact h, by rw [List.append_nil, writeWords_self h.words],
    fun _ _ _ _ _ _ _ _ => rfl⟩

theorem wrPost_of_inv {c c' : RAMCfg numRegs}
    (h : WrInv w lenR c.data.mem c.data.regs acc new k c') : WrPost w lenR acc new c c' :=
  ⟨h.pre.len, h.mem, h.frame⟩

/-- One `putBit` step on the state. -/
theorem wrInv_snoc {c c' : RAMCfg numRegs} {b : Bool} (h13 : 13 ≤ lenR.val)
    (h : WrInv w lenR m0 r0 acc new (k + 1) c)
    (hl : c'.data.regs lenR = (acc ++ new).length + 1)
    (hm : c'.data.mem = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new ++ [b])))
    (hr : ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) :
    WrInv w lenR m0 r0 acc (new ++ [b]) k c' := by
  have hw := h.pre.wpos
  have hC := hr rC (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have hC0 := h.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨⟨hw,
    by rw [hr rONE (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, h.pre.one],
    by rw [hr rZ (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, h.pre.zero],
    by rw [hr rWR (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, h.pre.wr],
    by rw [hm, hC, ← List.append_assoc]; exact wordsAt_writeWords _ _ _,
    by rw [hl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
    by rw [hC]; exact fits_mono h.pre.fit (by simp only [List.length_append, List.length_singleton]; omega)⟩,
    by rw [hm, h.mem, hC0, ← List.append_assoc]
       exact writeWords_writeWords_le _ _ (packBits_length_mono hw (by simp)),
    fun i h1 h2 h3 h4 h5 h6 h7 => (hr i h4 h1 h2 h7).trans (h.frame i h1 h2 h3 h4 h5 h6 h7)⟩

end WrInvLemmas

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-! ## 3. Appending one bit -/

theorem wrBit_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (putBit rC lenR false o)) :
    ∃ g, DetB (spec := spec) w M p o (putBit rC lenR false o).length
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, WrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 11 := by
  have hr : PBRegs rC lenR := ⟨by decide, by decide, by decide, lenR_ne h13 (by decide),
    lenR_ne h13 (by decide), lenR_ne h13 (by decide)⟩
  obtain ⟨g, hg⟩ := putBit_det (spec := spec) (w := w) (M := M) (p := p) rC lenR false hr o hb
  have e0 : (if false = true then 1 else 0) = 0 := rfl
  have pb : ∀ m0 r0 acc new k b (c : RAMCfg numRegs), WrInv w lenR m0 r0 acc new (k + 1) c →
      c.data.regs rT = (if b then 1 else 0) → PBPre w rC lenR false (acc ++ new) b c := by
    intro m0 r0 acc new k b c h hT
    exact ⟨h.pre.wpos, h.pre.one, h.pre.zero, h.pre.wr, hT, h.pre.words, h.pre.len,
      fits_mono h.pre.fit (by rw [e0]; omega)⟩
  refine ⟨g, hg.mono' (fun c ⟨m0, r0, acc, new, k, b, h, hT⟩ => ⟨acc ++ new, b, pb _ _ _ _ _ _ _ h hT⟩)
    (fun c _ _ hq => ?_) (by rw [e0])⟩
  intro m0 r0 acc new k b h hT
  obtain ⟨hl, hm, hr'⟩ := hq (acc ++ new) b (pb _ _ _ _ _ _ _ h hT)
  exact ⟨wrInv_snoc h13 h hl hm hr', hr'⟩

private theorem wrInstrBit_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (instr : RAMInstr numRegs) (bf : RAMCfg numRegs → Bool) (q : Nat)
    (hb : BlockAt p q (instr :: putBit rC lenR false (q + 1)))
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
  have hA := (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ q hb'.left) (rfl : _ = 1)).mono'
    (Pre' := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c)
    (Q' := fun _ _ => True) (fun c ⟨m0, r0, acc, new, k, h⟩ => hsafe m0 r0 acc new k c h)
    (fun _ _ _ q => q) le_rfl
  obtain ⟨g, hB⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 1) hb'.right
  have hAB := det_seq hA hB fun c _ ⟨m0, r0, acc, new, k, h⟩ _ =>
    let ⟨h1, h2, _⟩ := hset m0 r0 acc new k c h; ⟨m0, r0, acc, new, k, bf c, h1, h2⟩
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (hAB.mono' (fun _ h => h) (fun c _ _ hq m0 r0 acc new k h => ?_) (by simp))
    (by simp only [List.length_cons]; omega)⟩
  obtain ⟨h1, h2, h3⟩ := hset m0 r0 acc new k c h
  have hB' := hq.2 m0 r0 acc new k (bf c) h1 h2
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
    (fun _ _ _ _ _ c h => ⟨h.set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
      by cases b <;> simp [exec, h.pre.one, h.pre.zero], fun i hi => by simp [exec, hi]⟩)

theorem wrConstOK : WrConstOK spec w M p := by
  intro lenR b acc o h13 hb
  obtain ⟨g, h⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  exact ⟨g, h.mono' (fun _ hc => ⟨_, _, acc, [], 0, wrInv_init hc⟩)
    (fun _ _ hc hq => wrPost_of_inv (hq _ _ acc [] 0 (wrInv_init hc)).1) (by omega)⟩

/-- `rT := rN &&& 1`, then append it. -/
theorem wrLow_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1))) :
    ∃ g, DetB (spec := spec) w M p q
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1)).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12 :=
  wrInstrBit_det lenR h13 (.bin .and rT rN rONE) (fun c => decide (c.data.regs rN % 2 = 1)) q hb
    (fun _ _ _ _ _ _ h => by simp only [SafeAll, Safe, RAMBinOp.eval, h.pre.one, and_true]; exact fits_mono (fits_one h.pre.wpos) Nat.and_le_right)
    (fun _ _ _ _ _ c h => ⟨h.set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
      by rcases Nat.mod_two_eq_zero_or_one (c.data.regs rN) with h2 | h2 <;> simp [exec, RAMBinOp.eval, h.pre.one, h2], fun i hi => by simp [exec, hi]⟩)

/-! ## 4. Fixed-width `ℕ` -/

theorem fixBits_succ (j m : Nat) :
    fixBits (j + 1) m = decide (m % 2 = 1) :: fixBits j (m / 2) := by
  simp only [fixBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ,
    Nat.testBit_zero]

/-- Body of the `wrFix` loop. -/
@[expose] def fixBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  (.bin .and rT rN rONE :: putBit rC lenR false (o' + 1)) ++
    [.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE]

/-- `wrFix` loop invariant, `j` bits left. -/
@[expose] def FixInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc : List Bool) (k n j : Nat) (c : RAMCfg numRegs) : Prop :=
  ∃ pre, fixBits k n = pre ++ fixBits j (c.data.regs rN) ∧ c.data.regs rN < 2 ^ j ∧
    c.data.regs rI = j ∧ j ≤ k ∧ k ≤ w ∧ WrInv w lenR m0 r0 acc pre j c

theorem fixBody_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc : List Bool) (k n q : Nat) (hb : BlockAt p q (fixBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (fixBody lenR q).length
      (FixInv w lenR m0 r0 acc k n (j + 1)) gB (fun _ c' => FixInv w lenR m0 r0 acc k n j c')
      14 := by
  obtain ⟨g1, h1⟩ := wrLow_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 q hb.left
  have h2 := det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] _ hb.right
  refine ⟨fun c => execs [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] (g1 c),
    fun j => ?_⟩
  have h1' := h1.mono' (Pre' := FixInv w lenR m0 r0 acc k n (j + 1)) (Q' := fun c c' =>
      ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (fun c ⟨pre, _, _, _, _, _, hW⟩ => ⟨m0, r0, acc, pre, j, hW⟩) (fun _ _ _ q => q) le_rfl
  have key : ∀ c, FixInv w lenR m0 r0 acc k n (j + 1) c →
      (∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k (g1 c) ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → (g1 c).data.regs i = c.data.regs i) →
      ∃ pre, fixBits k n = pre ++ fixBits (j + 1) (c.data.regs rN) ∧ c.data.regs rN < 2 ^ (j + 1) ∧
        c.data.regs rI = j + 1 ∧ j + 1 ≤ k ∧ k ≤ w ∧
        WrInv w lenR m0 r0 acc (pre ++ [decide (c.data.regs rN % 2 = 1)]) j (g1 c) ∧
        (g1 c).data.regs rN = c.data.regs rN ∧ (g1 c).data.regs rI = c.data.regs rI := by
    intro c ⟨pre, hf, hlt, hI, hjk, hkw, hW⟩ hq
    have hq' := hq m0 r0 acc pre j hW
    exact ⟨pre, hf, hlt, hI, hjk, hkw, hq'.1,
      hq'.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm,
      hq'.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm⟩
  have h12 := det_seq h1' h2 (fun c _ hc hq => by
    obtain ⟨pre, _, hlt, hI, hjk, hkw, hW, hN, hI'⟩ := key c hc hq
    have hp1 : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    have hjw : j < 2 ^ w := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
      (by omega) (by omega : j ≤ w))
    simp only [SafeAll, Safe, exec, RAMBinOp.eval, Fits,
      Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs, Function.update_apply,
      show (rI = rN) = False by decide, show (rONE = rN) = False by decide, ite_false, hN, hI',
      hW.pre.one, hI, and_true, Nat.shiftRight_one]
    refine ⟨?_, by omega⟩
    have := Nat.div_le_self (c.data.regs rN) 2
    omega)
  refine Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (h12.mono' (fun c h => h) (fun c _ hc hq => ?_) (by simp)) ?_
  · obtain ⟨pre, hf, hlt, hI, hjk, hkw, hW, hN, hI'⟩ := key c hc hq.1
    have e1 : (execs [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] (g1 c)).data.regs
        rN = c.data.regs rN / 2 := by
      simp [exec, RAMBinOp.eval, show (rN = rI) = False by decide,
        show (rONE = rN) = False by decide, hN, hW.pre.one, Nat.shiftRight_one]
    have e2 : (execs [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] (g1 c)).data.regs
        rI = j := by
      simp [exec, RAMBinOp.eval, show (rI = rN) = False by decide,
        show (rONE = rN) = False by decide, hI', hI, hW.pre.one]
    refine ⟨pre ++ [decide (c.data.regs rN % 2 = 1)], ?_, ?_, e2, by omega, hkw, ?_⟩
    · rw [e1, hf, fixBits_succ]; simp
    · rw [e1]; rw [Nat.pow_succ] at hlt; omega
    · exact (hW.set h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ rfl).set h13 rI
        (Or.inr (Or.inr (Or.inl rfl))) _ rfl
  · simp only [fixBody, List.length_append, List.length_cons, List.length_nil]

theorem wrFixOK : WrFixOK spec w M p := by
  intro lenR k n acc o h13 hkw hn hb
  have hb' : BlockAt p o ([RAMInstr.const rI k] ++ loopC (.eq rI rZ) (o + 1) (fixBody lenR)) := hb
  have hloop : BlockAt p (o + 1) (loopC (.eq rI rZ) (o + 1) (fixBody lenR)) := hb'.right
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc k c ∧ c.data.regs rN = n) ∧ (c.data.mem, c.data.regs) = a) _
    (fun c hc => ⟨hc, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  obtain ⟨gB, hB⟩ := fixBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc k n
    (o + 1 + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ)
    (FixInv w lenR m0 r0 acc k n) hbr hj ?_ ?_ ?_ hB k
  rotate_left
  · rintro j c pc' ⟨pre, h1, h2, h3, h4, h5, h6⟩
    exact ⟨pre, h1, h2, h3, h4, h5, h6.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩
  · rintro c _ ⟨pre, _, _, hI, _, _, hW⟩
    simp [condHolds, hI, hW.pre.zero]
  · rintro j c _ ⟨pre, _, _, hI, _, _, hW⟩
    simp [condHolds, hI, hW.pre.zero]
  have hA := (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb'.left) (rfl : _ = 1)).mono'
    (Pre' := fun c => (WrPre w lenR acc k c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = (m0, r0)) (Q' := fun _ _ => True)
    (fun c _ => by simp only [SafeAll, Safe, and_true]; exact fits_of_le_w hkw)
    (fun _ _ _ q => q) le_rfl
  have hAL := det_seq hA hL (fun c _ hc _ => by
    obtain ⟨⟨hpre, hN⟩, hpar⟩ := hc
    cases hpar
    have e : (execs [RAMInstr.const rI k] c).data.regs rN = n := by
      simp [exec, show (rN = rI) = False by decide, hN]
    refine ⟨[], by rw [e]; simp, by rw [e]; exact hn, by simp [exec], le_rfl, hkw, ?_⟩
    exact (wrInv_init hpre).set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl)
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (hAL.mono' (fun c h => h) (fun c _ hc hq => ?_) ?_) ?_⟩
  · intro hpar
    obtain ⟨pre, hf, _, _, _, _, hW⟩ := hq.2
    cases hpar
    have e : pre = fixBits k n := by rw [hf]; simp [fixBits]
    exact wrPost_of_inv (hW.new_eq e)
  · simp only [List.length_singleton]; omega
  · simp [wrFix, loopC, fixBody, Computational.Proofs.WordRAM.Native.Code.putBit_length]

/-! ## 5. Framed `ℕ` -/

theorem natToBits_eq_nil {m : Nat} : natToBits m = [] ↔ m = 0 := by
  cases m with
  | zero => simp [natToBits]
  | succ m => simp [natToBits]

theorem natToBits_ne {m : Nat} (h : m ≠ 0) :
    natToBits m = decide (m % 2 = 1) :: natToBits (m / 2) := by
  cases m with
  | zero => exact absurd rfl h
  | succ m => simp only [natToBits]

theorem flat_length (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem encodeNat_length (n : Nat) :
    (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  show (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flat_length]
  rfl

/-- `wrConst true`, then append `rN &&& 1`. -/
theorem wrTB_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (wrConst lenR true q ++
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 13)))) :
    ∃ g, DetB (spec := spec) w M p q (wrConst lenR true q ++
        (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 13))).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true, decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 24 := by
  obtain ⟨g1, h1⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 true q
    hb.left
  have hbB : BlockAt p (q + 12)
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 12 + 1)) := by
    have := hb.right
    rwa [wrConst_length] at this
  obtain ⟨g2, h2⟩ := wrLow_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 12) hbB
  have h1' := (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq h1
    (wrConst_length lenR true q)).mono'
    (Pre' := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c)
    (Q' := fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (fun c ⟨m0, r0, acc, new, k, h⟩ => ⟨m0, r0, acc, new, k + 1, h⟩) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2 (fun c _ hc hq => by
    obtain ⟨m0, r0, acc, new, k, h⟩ := hc
    exact ⟨m0, r0, acc, new ++ [true], k, (hq m0 r0 acc new (k + 1) h).1⟩)
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (h12.mono' (fun c h => h) (fun c _ _ hq => ?_) (by omega)) ?_⟩
  · intro m0 r0 acc new k h
    have a := hq.1 m0 r0 acc new (k + 1) h
    have b := hq.2 m0 r0 acc (new ++ [true]) k a.1
    have eN : (g1 c).data.regs rN = c.data.regs rN :=
      a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
    rw [eN] at b
    refine ⟨b.1.new_eq (by simp), fun i i1 i2 i3 i4 => ?_⟩
    rw [b.2 i i1 i2 i3 i4, a.2 i i1 i2 i3 i4]
  · simp [wrConst_length, putBit_length]

/-- Body of the `wrNat` loop. -/
@[expose] def natBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  wrConst lenR true o' ++ (.bin .and rT rN rONE :: putBit rC lenR false (o' + 13)) ++
    [.bin .shiftRight rN rN rONE]

/-- `wrNat` loop invariant: `j` value bits of `n` left in `rN`. -/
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
  have h2 := det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .shiftRight rN rN rONE] _ hb.right
  refine ⟨fun c => execs [RAMInstr.bin .shiftRight rN rN rONE] (g1 c), fun j => ?_⟩
  have h1' := h1.mono' (Pre' := NatInv w lenR m0 r0 acc n (j + 1)) (Q' := fun c c' =>
      ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true, decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (fun c ⟨_, _, _, _, _, hW⟩ => ⟨m0, r0, acc, _, 2 * j + 2, hW.mono (by omega)⟩)
    (fun _ _ _ q => q) le_rfl
  have key : ∀ c, NatInv w lenR m0 r0 acc n (j + 1) c →
      (∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true, decide (c.data.regs rN % 2 = 1)]) k (g1 c) ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → (g1 c).data.regs i = c.data.regs i) →
      ∃ pre, natToBits n = pre ++ natToBits (c.data.regs rN) ∧
        (natToBits (c.data.regs rN)).length = j + 1 ∧ c.data.regs rN ≤ n ∧ Fits w n ∧
        WrInv w lenR m0 r0 acc ((pre.flatMap fun b => [true, b]) ++
          [true, decide (c.data.regs rN % 2 = 1)]) (2 * j + 2) (g1 c) ∧
        (g1 c).data.regs rN = c.data.regs rN := by
    intro c ⟨pre, hf, hl, hle, hF, hW⟩ hq
    have hq' := hq m0 r0 acc _ (2 * j + 2) (hW.mono (by omega))
    exact ⟨pre, hf, hl, hle, hF, hq'.1,
      hq'.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm⟩
  have h12 := det_seq h1' h2 (fun c _ hc hq => by
    obtain ⟨pre, _, _, hle, hF, hW, hN⟩ := key c hc hq
    simp only [SafeAll, Safe, RAMBinOp.eval, hN, hW.pre.one, Nat.shiftRight_one, and_true]
    unfold Fits at hF ⊢
    have := Nat.div_le_self (c.data.regs rN) 2
    omega)
  refine Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (h12.mono' (fun c h => h) (fun c _ hc hq => ?_) (by simp)) ?_
  · obtain ⟨pre, hf, hl, hle, hF, hW, hN⟩ := key c hc hq.1
    have hne : c.data.regs rN ≠ 0 := by
      intro h0
      rw [h0, natToBits_eq_nil.mpr rfl] at hl
      simp at hl
    have e1 : (execs [RAMInstr.bin .shiftRight rN rN rONE] (g1 c)).data.regs rN =
        c.data.regs rN / 2 := by
      simp [exec, RAMBinOp.eval, hN, hW.pre.one, Nat.shiftRight_one]
    have hc' := natToBits_ne hne
    refine ⟨pre ++ [decide (c.data.regs rN % 2 = 1)], ?_, ?_, ?_, hF, ?_⟩
    · rw [e1, hf, hc']; simp
    · rw [e1]; rw [hc'] at hl; simpa using hl
    · rw [e1]; exact le_trans (Nat.div_le_self _ _) hle
    · refine (hW.set h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ rfl).new_eq ?_
      simp
  · simp only [natBody, List.length_append]

theorem wrNatOK : WrNatOK spec w M p := by
  intro lenR n acc o h13 hn hb
  have hb' : BlockAt p o (loopC (.eq rN rZ) o (natBody lenR) ++
      (wrConst lenR false (o + (natBody lenR (o + 1)).length + 2) ++
        wrConst lenR false (o + (natBody lenR (o + 1)).length + 2 + 12))) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.left
  have hL0 : (natBody lenR (o + 1)).length = 25 := by
    simp [natBody, wrConst_length, putBit_length]
  have hb1 : BlockAt p (o + 27) (wrConst lenR false (o + 27)) := by
    have := hb'.right.left
    simp only [loopC_length, hL0, Nat.add_assoc] at this
    exact this
  have hb2 : BlockAt p (o + 39) (wrConst lenR false (o + 39)) := by
    have := hb'.right.right
    simp only [loopC_length, hL0, wrConst_length, Nat.add_assoc] at this
    exact this
  have hlen := encodeNat_length n
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = a) _ (fun c hc => ⟨hc, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  obtain ⟨gB, hB⟩ := natBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc n
    (o + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rN rZ)
    (NatInv w lenR m0 r0 acc n) hbr hj ?_ ?_ ?_ hB (natToBits n).length
  rotate_left
  · rintro j c pc' ⟨pre, h1, h2, h3, h4, h5⟩
    exact ⟨pre, h1, h2, h3, h4, h5.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩
  · rintro c _ ⟨pre, _, hl, _, _, hW⟩
    have h0 : c.data.regs rN = 0 := natToBits_eq_nil.mp (List.eq_nil_of_length_eq_zero hl)
    simp [condHolds, h0, hW.pre.zero]
  · rintro j c _ ⟨pre, _, hl, _, _, hW⟩
    have h0 : c.data.regs rN ≠ 0 := by
      intro h0
      rw [h0, natToBits_eq_nil.mpr rfl] at hl
      simp at hl
    simp [condHolds, h0, hW.pre.zero]
  have hL' := (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq hL
    (by rw [hL0] : (natBody lenR (o + 1)).length + 2 = 27)).mono'
    (Pre' := fun c => (WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) ∧
      (c.data.mem, c.data.regs) = (m0, r0)) (Q' := fun _ c' => NatInv w lenR m0 r0 acc n 0 c')
    (fun c ⟨⟨hpre, hN⟩, hpar⟩ => by
      cases hpar
      refine ⟨[], by rw [hN, List.nil_append], by rw [hN], hN.le, hn, ?_⟩
      rw [hlen] at hpre
      exact wrInv_init hpre)
    (fun _ _ _ q => q) le_rfl
  obtain ⟨g1, h1⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
    (o + 27) hb1
  obtain ⟨g2, h2⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
    (o + 39) hb2
  have h1' := Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq h1
    (wrConst_length _ _ _)
  have h2' := Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq h2
    (wrConst_length _ _ _)
  have hA := det_seq hL' h1' (fun c _ _ hq => by
    obtain ⟨_, _, _, _, _, hW⟩ := hq
    exact ⟨m0, r0, acc, _, 1, hW.mono (by omega)⟩)
  have hAB := det_seq hA h2' (fun c _ _ hq => by
    obtain ⟨⟨_, _, _, _, _, hW⟩, hq1⟩ := hq
    exact ⟨m0, r0, acc, _, 0, (hq1 m0 r0 acc _ 1 (hW.mono (by omega))).1⟩)
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (hAB.mono' (fun c h => h) (fun c _ _ hq => ?_) ?_) ?_⟩
  · intro hpar
    cases hpar
    obtain ⟨⟨⟨pre, hf, hl, _, _, hW⟩, hq1⟩, hq2⟩ := hq
    have e : pre = natToBits n := by
      rw [hf, List.eq_nil_of_length_eq_zero hl, List.append_nil]
    have a := hq1 _ _ acc _ 1 (hW.mono (by omega))
    have b := hq2 _ _ acc _ 0 a.1
    refine wrPost_of_inv (b.1.new_eq ?_)
    subst e
    show _ = ((natToBits n).flatMap fun b => [true, b]) ++ [false, false]
    simp
  · rw [hlen]; omega
  · simp only [wrNat_length]


/-! ## 6. Blob payload -/

theorem wordsFor_lt {w : Nat} (hw : 0 < w) {i n : Nat} (h : i < n) : i / w < wordsFor w n := by
  have e := wordsFor_succ hw i
  have : wordsFor w (i + 1) ≤ wordsFor w n := by
    simp only [wordsFor, show ¬ w = 0 by omega, ite_false]
    exact Nat.div_le_div_right (by omega)
  omega

theorem take_snoc_getD (bs : List Bool) {i : Nat} (h : i < bs.length) :
    bs.take i ++ [bs.getD i false] = bs.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

/-- Bit extraction of `rdBit rN rSB` (the blob reader). -/
theorem rdBitN_data (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) (hw : c.data.regs rWR = w) :
    (execs (rdBit rN rSB) c).data.mem = c.data.mem ∧
    (execs (rdBit rN rSB) c).data.regs rT =
      (if (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w)
        then 1 else 0) ∧
    (execs (rdBit rN rSB) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → (execs (rdBit rN rSB) c).data.regs i = c.data.regs i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rdBit, exec]
  · simp [rdBit, exec, RAMBinOp.eval, h1, hw, Nat.add_comm]
    rw [← Computational.Proofs.WordRAM.Native.Bits.and_two_pow_div, Nat.one_shiftLeft]
  · simp [rdBit, exec, RAMBinOp.eval, h1]
  · intro i a b d
    simp [rdBit, exec, RAMBinOp.eval, a, b, d]

theorem rdBitN_safe_of (c : RAMCfg numRegs) (hw0 : 0 < w) (h1 : c.data.regs rONE = 1)
    (hw : c.data.regs rWR = w) (hdivF : Fits w (c.data.regs rN + c.data.regs rSB / w))
    (hrcF : Fits w (c.data.regs rSB + 1)) :
    SafeAll w (rdBit rN rSB) c := by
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
  rdBitN_safe_of c hw0 h1 hw
    (fits_mono hfit (by have := Nat.div_le_self (c.data.regs rSB) w; omega))
    (fits_mono hfit (by omega))

/-- Body of the `wrBlob` loop. -/
@[expose] def blobBody (lenR : Fin numRegs) (o' : Nat) : List (RAMInstr numRegs) :=
  rdBit rN rSB ++ putBit rC lenR false (o' + 8) ++ blobLen

/-- `wrBlob` loop invariant, `j` bits left: cursor `rSB = |bs| - j`, `rN = x + 1`, `rD = |bs|`,
the blob intact in the entry memory `m0` below the output, and the first `|bs| - j` bits written. -/
@[expose] def BlobInv (w : Nat) (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (acc bs : List Bool) (hb hp x j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ bs.length ∧ c.data.regs rSB = bs.length - j ∧ c.data.regs rN = x + 1 ∧
    c.data.regs rD = bs.length ∧ BlobAt w m0 hb hp x bs ∧ hp ≤ r0 rC ∧
    Fits w (x + 1 + bs.length) ∧ WrInv w lenR m0 r0 acc (bs.take (bs.length - j)) j c

section BlobSteps

variable {lenR : Fin numRegs} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat} {acc bs : List Bool}
  {hb hp x j : Nat}

theorem blob_rd (h13 : 13 ≤ lenR.val) {c : RAMCfg numRegs}
    (h : BlobInv w lenR m0 r0 acc bs hb hp x (j + 1) c) :
    SafeAll w (rdBit rN rSB) c ∧
    WrInv w lenR m0 r0 acc (bs.take (bs.length - (j + 1))) (j + 1) (execs (rdBit rN rSB) c) ∧
    (execs (rdBit rN rSB) c).data.regs rT =
      (if bs.getD (bs.length - (j + 1)) false then 1 else 0) ∧
    (execs (rdBit rN rSB) c).data.regs rSB = bs.length - j ∧
    (execs (rdBit rN rSB) c).data.regs rN = x + 1 := by
  obtain ⟨hj, hSB, hN, _, hBl, hpC, hF, hW⟩ := h
  obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
  have hw := hW.pre.wpos
  have hilt : bs.length - (j + 1) < bs.length := by omega
  have hC0 := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) =
      bs.getD (bs.length - (j + 1)) false := by
    have hbits := (Computational.Proofs.WordRAM.Native.Bits.bitsAt_zero_iff hw m0 (x + 1) bs).mpr
      hBl.2.2.2
    have e1 := hbits _ hilt
    simp only [Nat.zero_add] at e1
    have hlt := wordsFor_lt hw hilt
    have hBl3 := hBl.2.2.1
    have hmem : c.data.mem (x + 1 + (bs.length - (j + 1)) / w) =
        m0 (x + 1 + (bs.length - (j + 1)) / w) := by
      rw [hW.mem]
      exact Computational.Proofs.WordRAM.Compile.QueryG.writeWords_below _ _ _ (by omega)
    rw [hN, hSB, hmem, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
    rfl
  refine ⟨rdBitN_safe c hw hW.pre.one hW.pre.wr (by rw [hN, hSB]; exact fits_mono hF (by omega)),
    hW.congr h13 hM (fun i a b _ _ _ d => hR i a b d), by rw [hT, e2], by rw [hSB', hSB]; omega,
    by rw [hR rN (by decide) (by decide) (by decide), hN]⟩

theorem blob_len (h13 : 13 ≤ lenR.val) {c : RAMCfg numRegs} {new : List Bool} {k : Nat}
    (hW : WrInv w lenR m0 r0 acc new k c) (hBl : BlobAt w m0 hb hp x bs) (hpC : hp ≤ r0 rC)
    (hF : Fits w (x + 1 + bs.length)) (hN : c.data.regs rN = x + 1) :
    SafeAll w blobLen c ∧ WrInv w lenR m0 r0 acc new k (execs blobLen c) ∧
    (execs blobLen c).data.regs rD = bs.length ∧
    ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
  have hBl3 := hBl.2.2.1
  have hx : c.data.mem x = bs.length := by
    rw [hW.mem]
    rw [Computational.Proofs.WordRAM.Compile.QueryG.writeWords_below _ _ _ (by omega)]
    exact hBl.1
  have hr : ∀ i, i ≠ rD → (execs blobLen c).data.regs i = c.data.regs i := by
    intro i hi
    simp [blobLen, exec, hi]
  refine ⟨?_, hW.congr h13 (by simp [blobLen, exec]) (fun i _ _ _ h4 _ _ => hr i h4), ?_, hr⟩
  · simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hN, hW.pre.one, and_true]
    exact fits_mono hF (by omega)
  · simp [blobLen, exec, RAMBinOp.eval, hN, hW.pre.one, hx]

end BlobSteps

theorem blobBody_det (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (m0 : Nat → Nat)
    (r0 : Fin numRegs → Nat) (acc bs : List Bool) (hb hp x q : Nat)
    (hbk : BlockAt p q (blobBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (blobBody lenR q).length
      (BlobInv w lenR m0 r0 acc bs hb hp x (j + 1)) gB
      (fun _ c' => BlobInv w lenR m0 r0 acc bs hb hp x j c') 21 := by
  obtain ⟨g2, h2⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 8)
    hbk.left.right
  have h2' := Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq h2
    (by simp [putBit_length] : (putBit rC lenR false (q + 8)).length = 11)
  have h1 := det_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) q
    hbk.left.left
  have hb3 : BlockAt p (q + 19) blobLen := by
    have := hbk.right
    have e : (rdBit rN rSB ++ putBit rC lenR false (q + 8)).length = 19 := by
      simp [putBit_length]
    rwa [e] at this
  have h3 := det_straight (spec := spec) (w := w) (M := M) (p := p) blobLen _ hb3
  refine ⟨fun c => execs blobLen (g2 (execs (rdBit rN rSB) c)), fun j => ?_⟩
  have h1' := (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq h1
    (rfl : (rdBit rN rSB).length = 8)).mono'
    (Pre' := BlobInv w lenR m0 r0 acc bs hb hp x (j + 1)) (Q' := fun _ _ => True)
    (fun c hc => (blob_rd h13 hc).1) (fun _ _ _ q => q) le_rfl
  have h12 := det_seq h1' h2' (fun c _ hc _ => by
    obtain ⟨_, hW, hT, _, _⟩ := blob_rd h13 hc
    exact ⟨m0, r0, acc, _, j, _, hW, hT⟩)
  have h123 := det_seq h12 h3 (fun c _ hc hq => by
    have r := blob_rd h13 hc
    obtain ⟨_, _, _, _, hBl, hpC, hF, _⟩ := hc
    have a := hq.2 m0 r0 acc _ j _ r.2.1 r.2.2.1
    have hN' : (g2 (execs (rdBit rN rSB) c)).data.regs rN = x + 1 := by
      rw [a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
      exact r.2.2.2.2
    exact (blob_len h13 a.1 hBl hpC hF hN').1)
  refine Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (h123.mono' (fun c h => h) (fun c _ hc hq => ?_) (by simp [blobLen])) ?_
  · have r := blob_rd h13 hc
    obtain ⟨hj, _, _, _, hBl, hpC, hF, _⟩ := hc
    have a := hq.1.2 m0 r0 acc _ j _ r.2.1 r.2.2.1
    have hN' : (g2 (execs (rdBit rN rSB) c)).data.regs rN = x + 1 := by
      rw [a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
      exact r.2.2.2.2
    have hSB' : (g2 (execs (rdBit rN rSB) c)).data.regs rSB = bs.length - j := by
      rw [a.2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
      exact r.2.2.2.1
    have l := blob_len h13 a.1 hBl hpC hF hN'
    refine ⟨by omega, ?_, ?_, l.2.2.1, hBl, hpC, hF, l.2.1.new_eq ?_⟩
    · rw [l.2.2.2 rSB (by decide), hSB']
    · rw [l.2.2.2 rN (by decide), hN']
    · rw [take_snoc_getD bs (by omega : bs.length - (j + 1) < bs.length)]
      congr 1
      omega
  · simp [blobBody, putBit_length, blobLen]

theorem wrBlobOK : WrBlobOK spec w M p := by
  intro lenR hb hp x bs acc o h13 hbk
  have hb' : BlockAt p o ([RAMInstr.bin .add rN rN rONE, .const rSB 0] ++ blobLen ++
      loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := hbk
  have hloop : BlockAt p (o + 4) (loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := hb'.right
  have hpre : BlockAt p o [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE,
      .load rD rD] := hb'.left
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun a c => (WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
      BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧
      (c.data.mem, c.data.regs) = a) _ (fun c hc => ⟨hc, rfl⟩) ?_
  rintro ⟨m0, r0⟩
  obtain ⟨gB, hB⟩ := blobBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc bs
    hb hp x (o + 4 + 1) hbody
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rSB rD)
    (BlobInv w lenR m0 r0 acc bs hb hp x) hbr hj ?_ ?_ ?_ hB bs.length
  rotate_left
  · rintro j c pc' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩
  · rintro c _ ⟨_, hSB, _, hD, _⟩
    simp [condHolds, hSB, hD]
  · rintro j c _ ⟨hj, hSB, _, hD, _⟩
    simp only [condHolds, hSB, hD]
    simp
    omega
  have hA := (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hpre) (rfl : _ = 4)).mono'
    (Pre' := fun c => (WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
      BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) ∧
      (c.data.mem, c.data.regs) = (m0, r0)) (Q' := fun _ _ => True)
    (fun c ⟨⟨hpre, hN, _, _, hF⟩, _⟩ => by
      unfold Fits at hF
      simp [SafeAll, Safe, exec, RAMBinOp.eval, hN, hpre.one, Fits]
      omega)
    (fun _ _ _ q => q) le_rfl
  have hAL := det_seq hA hL (fun c _ hc _ => by
    obtain ⟨⟨hpre, hN, hBl, hpC, hF⟩, hpar⟩ := hc
    cases hpar
    refine ⟨le_rfl, by simp [exec], by simp [exec, RAMBinOp.eval, hN, hpre.one],
      by simp [exec, RAMBinOp.eval, hN, hpre.one, hBl.1], hBl, hpC, hF, ?_⟩
    refine ((wrInv_init hpre).new_eq (by simp)).congr h13 (by simp [exec])
      (fun i h1 h2 h3 h4 h5 h6 => ?_)
    simp [exec, h4, h5, h6])
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (hAL.mono' (fun c h => h) (fun c _ hc hq => ?_) ?_) ?_⟩
  · intro hpar
    obtain ⟨_, _, _, _, _, _, _, hW⟩ := hq.2
    cases hpar
    exact wrPost_of_inv (hW.new_eq (by simp))
  · simp only [List.length_cons, List.length_nil]; omega
  · simp [wrBlob_length, blobBody, putBit_length, blobLen]

end Computational.Proofs.WordRAM.Native.BitsWr
