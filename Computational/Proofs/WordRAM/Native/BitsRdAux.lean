/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.LeafSpec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import

/-!
# Native bit codecs: helpers for the reader leaf proofs (NativeDes)

**Not trusted.** The `rdBit` contract, a dynamic two-way branch for deterministic blocks, and
generic register-frame helpers used by `Native/BitsRd.lean`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Native.BitsRdAux

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor packBits writeWords natToBits bitsToNat)
open OracleComp OracleSpec
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false det_vac det_of det_loop loopG)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdBit)

variable {w : Nat}

/-- Bit extraction of `rdBit` on the stream word. -/
theorem rdBit_data (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) (hw : c.data.regs rWR = w) :
    (execs (rdBit rC rSB) c).data.mem = c.data.mem ∧
    (execs (rdBit rC rSB) c).data.regs rT =
      (if (c.data.mem (c.data.regs rC + c.data.regs rSB / w)).testBit (c.data.regs rSB % w)
        then 1 else 0) ∧
    (execs (rdBit rC rSB) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → (execs (rdBit rC rSB) c).data.regs i = c.data.regs i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rdBit, exec]
  · simp [rdBit, exec, RAMBinOp.eval, Function.update_apply, h1, hw, Nat.add_comm]
    rw [← Computational.Proofs.WordRAM.Native.Bits.and_two_pow_div, Nat.one_shiftLeft]
  · simp [rdBit, exec, RAMBinOp.eval, Function.update_apply, h1]
  · intro i a b d
    simp [rdBit, exec, RAMBinOp.eval, a, b, d]

theorem rdBit_safe (c : RAMCfg numRegs) (hw0 : 0 < w) (h1 : c.data.regs rONE = 1)
    (hw : c.data.regs rWR = w) (hfit : Fits w (c.data.regs rC + c.data.regs rSB + 1)) :
    SafeAll w (rdBit rC rSB) c := by
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  have hk : c.data.regs rSB % w < w := Nat.mod_lt _ hw0
  have hpk : 2 ^ (c.data.regs rSB % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have hdiv : c.data.regs rSB / w ≤ c.data.regs rSB := Nat.div_le_self _ _
  unfold Fits at hfit
  simp only [rdBit, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
    h1, hw, Fits]
  simp only [show (rT = rX) = False by decide, show (rONE = rT) = False by decide,
    show (rSB = rX) = False by decide, show (rSB = rT) = False by decide,
    show (rWR = rT) = False by decide, show (rWR = rX) = False by decide,
    show (rC = rX) = False by decide, show (rC = rT) = False by decide,
    show (rONE = rX) = False by decide, show (rX = rT) = False by decide, ite_true, ite_false, h1,
    hw, Nat.one_shiftLeft, and_true, true_and]
  refine ⟨by omega, hpk, by omega, by omega, ?_, ?_, by omega⟩
  · exact lt_of_le_of_lt Nat.and_le_right hpk
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_right hpk)

/-! ## Generic block helpers -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- **Pointwise blocks.** -/
theorem det_point {o len t : Nat} (Pre : RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (h : ∀ c0, c0.pc = o → Pre c0 → ∃ g, DetB (spec := spec) w M p o len (fun c => c = c0) g
      (fun c c' => c = c0 → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  refine Computational.Proofs.WordRAM.Compile.MacroWord.Ser.det_param (spec := spec) Pre id
    (fun a c => c = a ∧ Pre c) Q (fun c h => ⟨rfl, h⟩) (fun a => ?_)
  by_cases ha : a.pc = o ∧ Pre a
  · obtain ⟨g, hg⟩ := h a ha.1 ha.2
    exact ⟨g, hg.mono' (fun c h => h.1) (fun c _ h hq _ => hq h.1) le_rfl⟩
  · refine ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id
      (fun c c' => id c = a → Q c c')).mono (fun c h => ⟨h.1, ?_⟩) (fun _ _ _ h => h) le_rfl⟩
    obtain ⟨hpc, rfl, hP⟩ := h
    exact ha ⟨hpc, hP⟩

theorem loopC_parts {o : Nat} {cnd : RAMCond numRegs} {B : Nat → List (RAMInstr numRegs)}
    {p : RAMProgram numRegs} (h : BlockAt p o (Computational.Proofs.WordRAM.Native.Code.loopC cnd o B)) :
    p[o]? = some (.branch cnd (o + (B (o + 1)).length + 2)) ∧
    p[o + 1 + (B (o + 1)).length]? = some (.jump o) ∧ BlockAt p (o + 1) (B (o + 1)) := by
  have h' : BlockAt p o ([RAMInstr.branch cnd (o + (B (o + 1)).length + 2)] ++
      (B (o + 1) ++ [.jump o])) := by
    simpa [Computational.Proofs.WordRAM.Native.Code.loopC] using h
  exact ⟨h'.left.singleton, by simpa using h'.right.right.singleton, by simpa using h'.right.left⟩

private theorem rd_frame_regs {c : RAMCfg numRegs} {d : RAMData numRegs}
    (hR : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c.data.regs i = d.regs i) :
    c.data.regs rONE = d.regs rONE ∧ c.data.regs rZ = d.regs rZ ∧
    c.data.regs rWR = d.regs rWR ∧ c.data.regs rC = d.regs rC :=
  ⟨hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Generic

/-! ## `rdFix` -/

theorem mod_two_pow_succ' (n i : Nat) :
    n % 2 ^ (i + 1) = n % 2 ^ i + (if n.testBit i then 1 else 0) * 2 ^ i := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

section RdFix

open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost)
open Computational.Proofs.WordRAM.Native.Layout (fixBits fixBits_length)
open Computational.Proofs.WordRAM.Native.Code (rdFix loopC)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}

/-- Loop invariant of `rdFix` with `j` bits left (entry data `d`). -/
@[expose] def FixInv (k n : Nat) (d : RAMData numRegs) (j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ k ∧ c.data.regs rI = k - j ∧ c.data.regs rD = k ∧ c.data.regs rN = n % 2 ^ (k - j) ∧
  c.data.regs rSB = d.regs rSB + (k - j) ∧ c.data.mem = d.mem ∧
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c.data.regs i = d.regs i

theorem rdFix_det (k n o : Nat) (hk : k ≤ w) (hn : n < 2 ^ k) (hb : BlockAt p o (rdFix k o)) :
    ∃ g, DetB (spec := spec) w M p o (rdFix k o).length (RdPre w (fixBits k n)) g
      (RdPost (fixBits k n) n) (16 * k + 8) := by
  refine det_point _ _ (fun c0 _ h0 => ?_)
  obtain ⟨hw0, h1, hz, hw, hbits, hfit⟩ := h0
  simp only [fixBits_length] at hfit
  unfold Fits at hfit
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  have hkw : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  let B : List (RAMInstr numRegs) :=
    rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE]
  have hb' : BlockAt p o ([.const rN 0, .const rI 0, .const rD k] ++
      loopC (.eq rI rD) (o + 3) (fun _ => B)) := hb
  have hb1 := hb'.left
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  have hI := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb1).mono'
    (Pre' := fun c => c = c0) (Q' := fun _ _ => True) (fun c hc => by
      subst hc
      simp only [SafeAll, Safe, Fits]
      exact ⟨Nat.two_pow_pos w, Nat.two_pow_pos w, by omega, trivial⟩)
    (fun _ _ _ _ => trivial) le_rfl
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rD) (FixInv k n c0.data)
    (gB := execs B) hbr hj (fun _ _ _ h => h)
    (fun c _ h => by
      obtain ⟨-, hI, hD, -⟩ := h
      simp [condHolds, hI, hD])
    (fun j c _ h => by
      obtain ⟨hj, hI, hD, -⟩ := h
      simp only [condHolds, hI, hD, decide_eq_false_iff_not]; omega)
    (fun j => (det_straight (spec := spec) (w := w) (M := M) (p := p) B _ hbody).mono'
      (fun c h => ?_) (fun c _ h _ => ?_) le_rfl) k
  · refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq ((det_seq hI hL (fun c _ hc _ => ?_)).mono' (fun _ h => h)
      (fun c _ hc h => ?_) ?_) ?_⟩
    · subst hc
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [exec, Function.update_apply, Nat.mod_one]
      intro i a b c d e f
      simp [a, c, d, e]
    · subst hc
      intro _
      obtain ⟨-, -, -, hN, hSB, hM, hR⟩ := h.2
      refine ⟨?_, ?_, ?_, fun i a b c d e f => ?_⟩
      · rw [hN]; simpa using Nat.mod_eq_of_lt hn
      · rw [hSB]; simp
      · exact hM
      · exact hR i a b c d e f
    · simp [B]; nlinarith
    · simp [B, rdFix]
  -- body
  · obtain ⟨hj, hI, hD, hN, hSB, hM, hR⟩ := h
    obtain ⟨h1', -, hw', hC'⟩ := rd_frame_regs hR
    rw [h1] at h1'; rw [hw] at hw'
    obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data c h1' hw'
    simp only [B, safeAll_append]
    refine ⟨rdBit_safe c hw0 h1' hw' (by unfold Fits; rw [hSB, hC']; omega), ?_⟩
    generalize execs (rdBit rC rSB) c = c1 at hT1 hSB1 hR1 hM1 ⊢
    have hI1 : c1.data.regs rI = k - (j + 1) := by rw [hR1 rI (by decide) (by decide) (by decide), hI]
    have hN1 : c1.data.regs rN = n % 2 ^ (k - (j + 1)) := by rw [hR1 rN (by decide) (by decide) (by decide), hN]
    have hO1 : c1.data.regs rONE = 1 := by rw [hR1 rONE (by decide) (by decide) (by decide), h1']
    have hb1 : c1.data.regs rT ≤ 1 := by rw [hT1]; split <;> omega
    have hp : 2 ^ (k - (j + 1)) * 2 ≤ 2 ^ w := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hm := Nat.mod_lt n (Nat.two_pow_pos (k - (j + 1)))
    have key : c1.data.regs rT * 2 ^ (k - (j + 1)) ≤ 2 ^ (k - (j + 1)) := by
      simpa using Nat.mul_le_mul_right (2 ^ (k - (j + 1))) hb1
    simp [SafeAll, Safe, exec, RAMBinOp.eval, set_regs, Function.update_apply, Fits,
      Nat.shiftLeft_eq, hI1, hN1, hO1]
    omega
  · obtain ⟨hj, hI, hD, hN, hSB, hM, hR⟩ := h
    obtain ⟨h1', -, hw', hC'⟩ := rd_frame_regs hR
    rw [h1] at h1'; rw [hw] at hw'
    obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data c h1' hw'
    have hbit : (c.data.mem (c.data.regs rC + c.data.regs rSB / w)).testBit
        (c.data.regs rSB % w) = n.testBit (k - (j + 1)) := by
      rw [hM, hC', hSB]; simpa [fixBits] using hbits (k - (j + 1)) (by simp; omega)
    simp only [B, execs_append]
    refine ⟨by omega,
      by simp [exec, RAMBinOp.eval, Function.update_apply, hR1 rI (by decide) (by decide) (by decide),
          hR1 rONE (by decide) (by decide) (by decide), h1', hI]; omega,
      by simp [exec, Function.update_apply, hR1 rD (by decide) (by decide) (by decide), hD],
      by simp [exec, RAMBinOp.eval, Function.update_apply, hT1, hbit,
          hR1 rN (by decide) (by decide) (by decide), hR1 rI (by decide) (by decide) (by decide), hN, hI,
          Nat.shiftLeft_eq]
         rw [show k - j = k - (j + 1) + 1 by omega, mod_two_pow_succ']
         cases n.testBit (k - (j + 1)) <;> simp,
      by simp [exec, RAMBinOp.eval, Function.update_apply, hSB1, hSB]; omega,
      by simp [exec, hM1, hM],
      fun i a b c d e f => by simp [exec, Function.update_apply, a, b, c, d, e, f, hR1 i a b f, hR i a b c d e f]⟩

end RdFix

/-! ## `rdNat` -/

section RdNat

open Computational.Proofs.WordRAM.Native.Code (rdNat rdNatBody loopC maxCode rdNat_length
  rdNatBody_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}

/-- The inner saturation branch of `rdNatBody`. -/
theorem natIn_det (q : Nat)
    (hb : BlockAt p q (iteC (.eq rT rZ) q (fun _ => [.copy rN rD]) (fun _ => []))) :
    ∃ g, DetB (spec := spec) w M p q 3 (fun c => c.data.regs rZ = 0) g
      (fun c c' => c'.data.mem = c.data.mem ∧ (∀ i, i ≠ rN → c'.data.regs i = c.data.regs i) ∧
        c'.data.regs rN = if c.data.regs rT = 0 then c.data.regs rN else c.data.regs rD) 3 := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hb
  refine det_point _ _ (fun c0 _ hz => ?_)
  by_cases h0 : c0.data.regs rT = 0
  · refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_ite_true (spec := spec) (w := w) (M := M) (Pre := fun c => c = c0) _ hbr hj
      (det_straight (spec := spec) (w := w) (M := M) _ _ hT) (fun c _ hc => ?_)
      (fun c _ hc => trivial)).mono' (fun c h => h) (fun c _ hc _ => ?_) (by simp)) rfl⟩
    · subst hc; simp [condHolds, h0, hz]
    · intro e; subst hc; simp [h0]
  · refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_ite_false (spec := spec) (w := w) (M := M) (Pre := fun c => c = c0) _ hbr hj
      (det_straight (spec := spec) (w := w) (M := M) _ _ hE) (fun c _ hc => ?_)
      (fun c _ hc => ⟨trivial, trivial⟩)).mono' (fun c h => h) (fun c _ hc _ => ?_) (by simp)) rfl⟩
    · subst hc; simp [condHolds, h0, hz]
    · intro e; subst hc
      refine ⟨by simp [exec], fun i hi => by simp [exec, Function.update_apply, hi], ?_⟩
      simp [exec, h0]

/-- The accumulate-or-saturate branch of `rdNatBody`. -/
theorem natIte_det (q : Nat)
    (hb : BlockAt p q (iteC (.lt rI rWR) q
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]))) :
    ∃ g, DetB (spec := spec) w M p q 7
      (fun c => c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧ (c.data.regs rI < w →
        c.data.regs rT * 2 ^ c.data.regs rI < 2 ^ w ∧
        c.data.regs rN + c.data.regs rT * 2 ^ c.data.regs rI < 2 ^ w)) g
      (fun c c' => c'.data.mem = c.data.mem ∧
        (∀ i, i ≠ rT → i ≠ rN → c'.data.regs i = c.data.regs i) ∧
        c'.data.regs rN = if c.data.regs rI < w then c.data.regs rN + c.data.regs rT * 2 ^ c.data.regs rI
          else if c.data.regs rT = 0 then c.data.regs rN else c.data.regs rD) 5 := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hb
  refine det_point _ _ (fun c0 _ h0 => ?_)
  obtain ⟨hz, hw, hfit⟩ := h0
  by_cases hlt : c0.data.regs rI < w
  · obtain ⟨hf1, hf2⟩ := hfit hlt
    refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_ite_true (spec := spec) (w := w) (M := M) (Pre := fun c => c = c0) _ hbr hj
      (det_straight (spec := spec) (w := w) (M := M) _ _ hT) (fun c _ hc => ?_)
      (fun c _ hc => ?_)).mono' (fun c h => h) (fun c _ hc _ => ?_) (by simp)) rfl⟩
    · subst hc; simp [condHolds, hw, hlt]
    · subst hc
      simp only [SafeAll, Safe, exec, RAMBinOp.eval, set_regs, Function.update_apply, Fits,
        Nat.shiftLeft_eq, goto_data]
      simp only [show (rT = rN) = False by decide, show (rN = rT) = False by decide,
        ite_true, ite_false, and_true]
      exact ⟨hf1, hf2⟩
    · intro e; subst hc
      refine ⟨by simp [exec], fun i h1 h2 => by simp [exec, Function.update_apply, h1, h2], ?_⟩
      simp [exec, RAMBinOp.eval, Function.update_apply, hlt, Nat.shiftLeft_eq]
  · obtain ⟨gi, hgi⟩ := natIn_det (spec := spec) (w := w) (M := M) (q + 1) hE
    refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_ite_false (spec := spec) (w := w) (M := M) (Pre := fun c => c = c0) _ hbr hj
      (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq hgi rfl) (fun c _ hc => ?_)
      (fun c _ hc => ?_)).mono' (fun c h => h) (fun c _ hc hq => ?_) (by simp)) rfl⟩
    · subst hc; simp [condHolds, hw, hlt]
    · subst hc; simpa using hz
    · intro e; subst hc
      obtain ⟨hq1, hq2, hq3⟩ := hq
      simp only [goto_data] at hq1 hq2 hq3 ⊢
      exact ⟨hq1, fun i _ h2 => hq2 i h2, by
        rw [hq3]; by_cases h : c.data.regs rT = 0 <;> simp [h, hlt]⟩

/-! ### Framed-bit stream facts -/

/-- The framed encoding of a bit list (the `ℕ` codec on `natToBits`). -/
@[expose] def encR (l : List Bool) : List Bool := (l.flatMap fun b => [true, b]) ++ [false, false]

theorem encR_cons (b : Bool) (l : List Bool) : encR (b :: l) = true :: b :: encR l := by
  simp [encR]

theorem encR_length (l : List Bool) : (encR l).length = 2 * l.length + 2 := by
  induction l with
  | nil => simp [encR]
  | cons b l ih => rw [encR_cons]; simp only [List.length_cons, ih]; omega

theorem encR_even : ∀ (l : List Bool) (i : Nat), i < l.length → (encR l)[2 * i]? = some true
  | [], _, h => by simp at h
  | b :: l, 0, _ => by simp [encR_cons]
  | b :: l, i + 1, h => by
      rw [encR_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ]
      exact encR_even l i (by simp at h; omega)

theorem encR_odd : ∀ (l : List Bool) (i : Nat) (h : i < l.length), (encR l)[2 * i + 1]? = some l[i]
  | [], _, h => by simp at h
  | b :: l, 0, _ => by simp [encR_cons]
  | b :: l, i + 1, h => by
      rw [encR_cons, show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      exact encR_odd l i (by simp at h; omega)

theorem encR_end : ∀ (l : List Bool),
    (encR l)[2 * l.length]? = some false ∧ (encR l)[2 * l.length + 1]? = some false
  | [] => by simp [encR]
  | b :: l => by
      rw [encR_cons, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 1 + 1 by ring]
      simpa only [List.getElem?_cons_succ] using encR_end l

theorem bitsAt_get {mem : Nat → Nat} {a off : Nat} {bs : List Bool} {i : Nat} {b : Bool}
    (h : BitsAt w mem a off bs) (hi : bs[i]? = some b) :
    (mem (a + (off + i) / w)).testBit ((off + i) % w) = b := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact h i hlt

theorem bitsToNat_take_succ : ∀ (l : List Bool) (i : Nat) (h : i < l.length),
    bitsToNat (l.take (i + 1)) = bitsToNat (l.take i) + (if l[i] then 1 else 0) * 2 ^ i
  | [], _, h => by simp at h
  | b :: l, 0, _ => by simp [bitsToNat]
  | b :: l, i + 1, h => by
      simp only [List.take_succ_cons, bitsToNat, List.getElem_cons_succ]
      rw [bitsToNat_take_succ l i (by simp at h; omega), pow_succ]; ring

theorem sat_step (w i v b : Nat) (hb : b ≤ 1) (hv : v < 2 ^ i) :
    min (v + b * 2 ^ i) (2 ^ w - 1) =
      if i < w then min v (2 ^ w - 1) + b * 2 ^ i
      else if b = 0 then min v (2 ^ w - 1) else 2 ^ w - 1 := by
  have hbp : b * 2 ^ i ≤ 2 ^ i := by simpa using Nat.mul_le_mul_right (2 ^ i) hb
  split
  · have h2 : 2 ^ (i + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at h2
    omega
  · split
    · subst_vars; simp
    · have h2 : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have : b = 1 := by omega
      subst this; omega

theorem loopT_const (t K : Nat) :
    Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT (fun _ => t) K = K * (t + 2) + 1 := by
  induction K with
  | zero => simp [Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT_zero]
  | succ K ih => rw [Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT_succ, ih]; ring

/-- `maxCode ++ [rN := 0, rI := 0]`. -/
theorem pre_data (c : RAMCfg numRegs) (hw0 : 0 < w) (h1 : c.data.regs rONE = 1)
    (hw : c.data.regs rWR = w) :
    SafeAll w (maxCode ++ [.const rN 0, .const rI 0]) c ∧
    (execs (maxCode ++ [.const rN 0, .const rI 0]) c).data.mem = c.data.mem ∧
    (execs (maxCode ++ [.const rN 0, .const rI 0]) c).data.regs rD = 2 ^ w - 1 ∧
    (execs (maxCode ++ [.const rN 0, .const rI 0]) c).data.regs rN = 0 ∧
    (execs (maxCode ++ [.const rN 0, .const rI 0]) c).data.regs rI = 0 ∧
    ∀ i, i ≠ rD → i ≠ rN → i ≠ rI →
      (execs (maxCode ++ [.const rN 0, .const rI 0]) c).data.regs i = c.data.regs i := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hv : v < 2 ^ v := Nat.lt_two_pow_self
  have hp : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
  have hp0 : 0 < 2 ^ v := Nat.two_pow_pos v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [maxCode, SafeAll, Safe, exec, RAMBinOp.eval, Function.update_apply, h1, hw, Fits,
      Nat.shiftLeft_eq]
    omega
  · simp [maxCode, exec]
  · simp [maxCode, exec, RAMBinOp.eval, Function.update_apply, h1, hw, Nat.shiftLeft_eq]
    omega
  · simp [maxCode, exec, Function.update_apply]
  · simp [maxCode, exec, Function.update_apply]
  · intro i a b d
    simp [maxCode, exec, RAMBinOp.eval, Function.update_apply, a, b, d]

/-- Loop invariant of `rdNat` with `j` frames left (entry data `d`, payload bits `bits`). -/
@[expose] def NatInv (w : Nat) (bits : List Bool) (d : RAMData numRegs) (j : Nat)
    (c : RAMCfg numRegs) : Prop :=
  j ≤ bits.length ∧ c.data.regs rI = bits.length - j ∧
  c.data.regs rSB = d.regs rSB + 2 * (bits.length - j) + 1 ∧
  c.data.regs rT = (if j = 0 then 0 else 1) ∧
  c.data.regs rN = min (bitsToNat (bits.take (bits.length - j))) (2 ^ w - 1) ∧
  c.data.regs rD = 2 ^ w - 1 ∧ c.data.mem = d.mem ∧
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c.data.regs i = d.regs i

theorem natBody_det (bits : List Bool) (d : RAMData numRegs) (q k : Nat)
    (hbody : BlockAt p q (rdNatBody q)) (hw0 : 0 < w)
    (hbits : BitsAt w d.mem (d.regs rC) (d.regs rSB) (encR bits))
    (hfit : d.regs rC + d.regs rSB + (2 * bits.length + 2) < 2 ^ w)
    (h1 : d.regs rONE = 1) (hz : d.regs rZ = 0) (hw : d.regs rWR = w) :
    ∃ g, DetB (spec := spec) w M p q (rdNatBody q).length (NatInv w bits d (k + 1)) g
      (fun _ c' => NatInv w bits d k c') 22 := by
  have hb' : BlockAt p q (rdBit rC rSB ++ (iteC (.lt rI rWR) (q + 8)
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]) ++
      (.bin .add rI rI rONE :: rdBit rC rSB))) := hbody
  obtain ⟨gi, hI⟩ := natIte_det (spec := spec) (w := w) (M := M) (q + 8) hb'.right.left
  have hC : BlockAt p (q + ((rdBit rC rSB).length + 7)) (.bin .add rI rI rONE :: rdBit rC rSB) :=
    hb'.right.right
  refine det_point _ _ (fun c0 _ hc0 => ?_)
  obtain ⟨hj, hI0, hSB0, hT0, hN0, hD0, hM0, hR0⟩ := hc0
  have hil : bits.length - (k + 1) < bits.length := by omega
  obtain ⟨h1', hz', hw', hC'⟩ := rd_frame_regs hR0
  rw [h1] at h1'; rw [hz] at hz'; rw [hw] at hw'
  obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data c0 h1' hw'
  have hbit : (c0.data.mem (c0.data.regs rC + c0.data.regs rSB / w)).testBit
      (c0.data.regs rSB % w) = bits[bits.length - (k + 1)] := by
    rw [hM0, hC', hSB0, Nat.add_assoc (d.regs rSB)]
    exact bitsAt_get hbits (encR_odd bits _ hil)
  rw [hbit] at hT1
  have hval := Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow
    (bits.take (bits.length - (k + 1)))
  rw [List.length_take, Nat.min_eq_left (by omega)] at hval
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ q hb'.left).mono'
    (Pre' := fun c => c = c0) (Q' := fun _ _ => True)
    (fun c hc => by subst c; exact rdBit_safe c0 hw0 h1' hw' (by unfold Fits; rw [hC', hSB0]; omega))
    (fun _ _ _ _ => trivial) le_rfl
  have hAI := det_seq hA hI (fun c _ hc _ => by
    subst c
    refine ⟨by rw [hR1 rZ (by decide) (by decide) (by decide), hz'],
      by rw [hR1 rWR (by decide) (by decide) (by decide), hw'], fun hlt => ?_⟩
    rw [hR1 rI (by decide) (by decide) (by decide), hI0] at hlt ⊢
    rw [hR1 rN (by decide) (by decide) (by decide), hN0, hT1]
    have h2 : 2 ^ (bits.length - (k + 1) + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at h2
    have hbp : (if bits[bits.length - (k + 1)] then 1 else 0) * 2 ^ (bits.length - (k + 1)) ≤
        2 ^ (bits.length - (k + 1)) := by split <;> simp
    omega)
  have hC2Regs : ∀ (c2 : RAMCfg numRegs),
      (∀ i, i ≠ rT → i ≠ rN → c2.data.regs i = (execs (rdBit rC rSB) c0).data.regs i) →
      c2.data.regs rONE = 1 ∧ c2.data.regs rWR = w ∧ c2.data.regs rI = bits.length - (k + 1) ∧
      c2.data.regs rSB = d.regs rSB + 2 * (bits.length - (k + 1)) + 2 ∧ c2.data.regs rC = d.regs rC :=
    fun c2 hq2 =>
      ⟨by rw [hq2 rONE (by decide) (by decide), hR1 rONE (by decide) (by decide) (by decide), h1'],
       by rw [hq2 rWR (by decide) (by decide), hR1 rWR (by decide) (by decide) (by decide), hw'],
       by rw [hq2 rI (by decide) (by decide), hR1 rI (by decide) (by decide) (by decide), hI0],
       by rw [hq2 rSB (by decide) (by decide), hSB1, hSB0],
       by rw [hq2 rC (by decide) (by decide), hR1 rC (by decide) (by decide) (by decide), hC']⟩
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    ((det_seq hAI (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hC)
      (fun c _ hc hq => ?_)).mono' (fun c h => h) (fun c _ hc hq => ?_) (by norm_num)) rfl⟩
  · subst c; obtain ⟨-, _, hq2, _⟩ := hq
    obtain ⟨e1, e2, e3, e4, e5⟩ := hC2Regs _ hq2
    refine ⟨by simp only [Safe, RAMBinOp.eval, Fits, e3, e1]; omega,
      rdBit_safe _ hw0 (by simp [exec, Function.update_apply, e1])
        (by simp [exec, Function.update_apply, e2])
        (by simp [Fits, exec, set_regs, Function.update_apply, e4, e5]; omega)⟩
  · intro _; subst c; obtain ⟨⟨-, hq1, hq2, hq3⟩, -⟩ := hq
    obtain ⟨e1, e2, e3, e4, e5⟩ := hC2Regs _ hq2
    have e6 : (gi (execs (rdBit rC rSB) c0)).data.mem = d.mem := by rw [hq1, hM1, hM0]
    simp only [execs_cons]
    generalize hc3 : exec (.bin .add rI rI rONE) (gi (execs (rdBit rC rSB) c0)) = c3
    have f1 : c3.data.regs rONE = 1 := by subst hc3; simp [exec, Function.update_apply, e1]
    have f2 : c3.data.regs rWR = w := by subst hc3; simp [exec, Function.update_apply, e2]
    have f3 : c3.data.regs rI = bits.length - k := by subst hc3; simp [exec, RAMBinOp.eval, e3, e1]; omega
    have f4 : c3.data.regs rSB = d.regs rSB + 2 * (bits.length - (k + 1)) + 2 := by subst hc3; simp [exec, Function.update_apply, e4]
    have f5 : c3.data.regs rC = d.regs rC := by subst hc3; simp [exec, Function.update_apply, e5]
    have f6 : c3.data.mem = d.mem := by subst hc3; simp [exec, e6]
    have f7 : ∀ i, i ≠ rI → c3.data.regs i = (gi (execs (rdBit rC rSB) c0)).data.regs i := fun i hi => by
      subst hc3; simp [exec, Function.update_apply, hi]
    obtain ⟨hM3, hT3, hSB3, hR3⟩ := rdBit_data c3 f1 f2
    refine ⟨by omega, by rw [hR3 rI (by decide) (by decide) (by decide), f3], by rw [hSB3, f4]; omega, ?_,
      by rw [hR3 rN (by decide) (by decide) (by decide), f7 rN (by decide), hq3,
          hR1 rI (by decide) (by decide) (by decide), hI0, hR1 rN (by decide) (by decide) (by decide),
          hN0, hT1, hR1 rD (by decide) (by decide) (by decide), hD0,
          show bits.length - k = bits.length - (k + 1) + 1 by omega, bitsToNat_take_succ _ _ hil,
          sat_step w _ _ _ (by split <;> simp) hval],
      by rw [hR3 rD (by decide) (by decide) (by decide), f7 rD (by decide),
          hq2 rD (by decide) (by decide), hR1 rD (by decide) (by decide) (by decide), hD0],
      by rw [hM3, f6],
      fun i a b c d' e f => by rw [hR3 i a b f, f7 i c, hq2 i b e, hR1 i a b f, hR0 i a b c d' e f]⟩
    rw [hT3, f6, f5, f4]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show d.regs rSB + 2 * (bits.length - (0 + 1)) + 2 = d.regs rSB + 2 * bits.length by omega,
        bitsAt_get hbits (encR_end bits).1]; simp
    · rw [show d.regs rSB + 2 * (bits.length - (k + 1)) + 2 = d.regs rSB + 2 * (bits.length - k) by omega,
        bitsAt_get hbits (encR_even bits (bits.length - k) (by omega))]; simp; omega

theorem rdNat_det (n o : Nat) (hb : BlockAt p o (rdNat o)) :
    ∃ g, DetB (spec := spec) w M p o (rdNat o).length (RdPre w (BitCodec.encode n)) g
      (RdPost (BitCodec.encode n) (min n (2 ^ w - 1))) (16 * (BitCodec.encode n).length + 32) := by
  have henc : (BitCodec.encode n : List Bool) = encR (natToBits n) := rfl
  rw [henc, encR_length]
  refine det_point _ _ (fun c0 _ h0 => ?_)
  obtain ⟨hw0, h1, hz, hw, hbits, hfit⟩ := h0
  rw [encR_length] at hfit; unfold Fits at hfit
  have hb' : BlockAt p o ((maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB) ++
      (loopC (.eq rT rZ) (o + (maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB).length)
        rdNatBody ++ rdBit rC rSB)) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right.left
  have hF : BlockAt p (o + ((maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB).length +
      ((rdNatBody (o + (maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB).length + 1)).length
        + 2))) (rdBit rC rSB) := by
    have := hb'.right.right
    simpa [loopC, rdNatBody_length, maxCode, rdBit, Nat.add_assoc] using this
  obtain ⟨hS0, hM0, hD0, hN0, hI0, hR0⟩ := pre_data c0 hw0 h1 hw
  have h1' := hR0 rONE (by decide) (by decide) (by decide)
  have hw' := hR0 rWR (by decide) (by decide) (by decide)
  rw [h1] at h1'; rw [hw] at hw'
  obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data _ h1' hw'
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb'.left).mono'
    (Pre' := fun c => c = c0) (Q' := fun _ _ => True)
    (fun c hc => by
      subst c
      rw [safeAll_append]
      refine ⟨hS0, rdBit_safe _ hw0 h1' hw' ?_⟩
      unfold Fits
      rw [hR0 rC (by decide) (by decide) (by decide), hR0 rSB (by decide) (by decide) (by decide)]
      omega)
    (fun _ _ _ _ => trivial) le_rfl
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 22) (.eq rT rZ)
    (NatInv w (natToBits n) c0.data) (fun c => (natToBits n).length - c.data.regs rI) hbr hj
    (fun _ _ _ h => h)
    (fun _ _ h => by simp [condHolds, h.2.2.2.1, (rd_frame_regs h.2.2.2.2.2.2.2).2.1, hz])
    (fun _ _ _ h => by simp [condHolds, h.2.2.2.1, (rd_frame_regs h.2.2.2.2.2.2.2).2.1, hz])
    (fun _ _ h => by obtain ⟨hk, hI, -⟩ := h; rw [hI]; omega)
    (fun k => natBody_det (spec := spec) (w := w) (M := M) (p := p) (natToBits n) c0.data _ k
      hbody hw0 hbits hfit h1 hz hw)
    (natToBits n).length
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    ((det_seq (det_seq hA hL (fun c _ hc _ => ?_))
      (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hF)
      (fun c _ hc hq => ?_)).mono' (fun c h => h) (fun c _ hc hq => ?_) ?_) ?_⟩
  · subst c; rw [execs_append]
    refine ⟨le_rfl, by rw [hR1 rI (by decide) (by decide) (by decide), hI0]; simp,
      by rw [hSB1, hR0 rSB (by decide) (by decide) (by decide)]; simp, ?_,
      by rw [hR1 rN (by decide) (by decide) (by decide), hN0]; simp [bitsToNat],
      by rw [hR1 rD (by decide) (by decide) (by decide), hD0], by rw [hM1, hM0],
      fun i a b c d e f => by rw [hR1 i a b f, hR0 i d e c]⟩
    rw [hT1, hM0, hR0 rC (by decide) (by decide) (by decide), hR0 rSB (by decide) (by decide) (by decide)]
    rcases Nat.eq_zero_or_pos (natToBits n).length with hm | hm
    · have := bitsAt_get hbits (encR_end (natToBits n)).1; rw [hm] at this; simp at this; simp [this, hm]
    · have := bitsAt_get hbits (encR_even (natToBits n) 0 hm); simp at this; simp [this, List.ne_nil_of_length_pos hm]
  · subst c; obtain ⟨-, -, hSB, -, -, -, -, hR⟩ := hq.2
    obtain ⟨h1'', -, hw'', hC''⟩ := rd_frame_regs hR
    exact rdBit_safe _ hw0 (h1''.trans h1) (hw''.trans hw) (by unfold Fits; rw [hC'', hSB]; omega)
  · intro _; subst c; obtain ⟨⟨-, -, -, hSB, -, hN, -, hM, hR⟩, -⟩ := hq
    obtain ⟨h1'', -, hw'', -⟩ := rd_frame_regs hR
    obtain ⟨hM3, -, hSB3, hR3⟩ := rdBit_data _ (h1''.trans h1) (hw''.trans hw)
    exact ⟨by rw [hR3 rN (by decide) (by decide) (by decide), hN]
              simp [Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_natToBits],
      by rw [hSB3, hSB, encR_length]; omega, hM3.trans hM,
      fun i a b c d e f => (hR3 i a b f).trans (hR i a b c d e f)⟩
  · rw [loopT_const]; simp [maxCode, rdBit]; omega
  · rw [rdNat_length]; simp [maxCode, rdBit, rdNatBody_length]

end RdNat

end Computational.Proofs.WordRAM.Native.BitsRdAux
