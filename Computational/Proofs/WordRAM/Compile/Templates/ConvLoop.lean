/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy -- proof-setup: allow-public-import

/-!
# Macro-free byte framing loop (`convLoop`, lane L1e)

Untrusted. A relocatable word-RAM loop turning a packed `8 N`-bit source stream (a `BitVec (8 N)`
blob body, base word `a`) into the `9 N`-bit byte-list frame stream at `d`: per byte, a `true` frame
bit followed by the byte's 8 source bits (the `List (BitVec 8)` / `List UInt8` codec without its
terminator). It reuses lane L1c's field reader `BitCopy.rdCode` (9-bit read, masked to 8 bits here)
and field writer `BitCopy.wrCode`:

* `fixCode` (5 instructions): `u3 := ((u3 &&& 255) <<< 1) ||| 1` (`255 = xB >>> 1`);
* `step8Code` (4 instructions): `P += 9`, `S += 8`;
* `convLoop` (44 instructions, `44 N + 1` steps), invariant `ConvInv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ConvLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb memW
  memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode rd_det wr_det Keep det_paramG fits_two_pow_le)

/-! ## 1. Code -/

/-- Frame fix-up (5 instructions): `u3 := ((u3 &&& 255) <<< 1) ||| 1`, with `255 = xB >>> 1`. -/
@[expose] def fixCode : List (RAMInstr numRegs) :=
  [.const u4 1,
   .bin .shiftRight u5 xB u4,
   .bin .and u3 u3 u5,
   .bin .shiftLeft u3 u3 u4,
   .bin .or u3 u3 u4]

/-- Cursor step (4 instructions): `P += 9`, `S += 8`. -/
@[expose] def step8Code : List (RAMInstr numRegs) :=
  [.const u5 9,
   .bin .add xP xP u5,
   .const u5 8,
   .bin .add xS xS u5]

/-- Loop body (42 instructions). -/
@[expose] def cbodyCode : List (RAMInstr numRegs) := rdCode ++ fixCode ++ wrCode ++ step8Code

/-- Byte framing loop (44 instructions, layout of `det_loop`): exit when `S = E`. -/
@[expose] def convLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 44) :: cbodyCode ++ [.jump oL]

@[simp] theorem fixCode_length : fixCode.length = 5 := rfl
@[simp] theorem step8Code_length : step8Code.length = 4 := rfl
@[simp] theorem cbodyCode_length : cbodyCode.length = 42 := rfl
@[simp] theorem convLoop_length (oL : Nat) : (convLoop oL).length = 44 := rfl

/-! ## 2. The framed field -/

/-- A source byte (low 8 bits of `g`) framed by a leading `true` bit. -/
@[expose] def frameV (g : Nat) : Nat := ((g &&& 255) <<< 1) ||| 1

theorem frameV_lt (g : Nat) : frameV g < 2 ^ 9 := by
  unfold frameV
  have h1 : g &&& 255 ≤ 255 := Nat.and_le_right
  have h2 : (g &&& 255) <<< 1 < 2 ^ 9 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h2 (by norm_num)

theorem frameV_testBit_zero (g : Nat) : (frameV g).testBit 0 = true := by
  unfold frameV
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp

theorem frameV_testBit_succ (g t : Nat) (ht : t < 8) : (frameV g).testBit (t + 1) = g.testBit t := by
  unfold frameV
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow (x := 1) (i := t + 1)
    (by have := Nat.one_lt_two_pow (n := t + 1) (by omega); omega)]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp [show t + 1 ≥ 1 by omega, ht]

/-- Bit `t` of the framed stream, read from the source stream at `a` (`m0`). -/
@[expose] def convB (w : Nat) (m0 : Nat → Nat) (a t : Nat) : Bool :=
  if t % 9 = 0 then true else sb w m0 a (8 * (t / 9) + t % 9 - 1)

/-! ## 3. Straight-line blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
theorem fix_det (o : Nat) (hb : BlockAt p o fixCode) (g : Nat) (hw : 16 ≤ w) :
    DetB (spec := spec) w M p o 5
      (fun c => c.data.regs xB = 511 ∧ c.data.regs u3 = g)
      (execs fixCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = frameV g)
      5 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) fixCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hB, h3⟩ := hc
    have e255 : (511 : Nat) >>> 1 = 255 := by decide
    have h1 : g &&& 255 ≤ 255 := Nat.and_le_right
    have h2 : (g &&& 255) <<< 1 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
    have h3' : ((g &&& 255) <<< 1) ||| 1 < 2 ^ 16 := Nat.or_lt_two_pow h2 (by norm_num)
    simp +decide only [fixCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hB, h3, e255,
      true_and, and_true]
    exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
      fits_two_pow_le hw (by omega), fits_two_pow_le hw h2, fits_two_pow_le hw h3'⟩
  · obtain ⟨hB, h3⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_⟩
    · simp +decide only [fixCode, execs_cons, execs_nil, exec, set_mem]
    · intro i hi
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [fixCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h13, h14, h15, ite_false]
    · have e255 : (511 : Nat) >>> 1 = 255 := by decide
      simp +decide only [fixCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hB, h3, e255]
      rfl

set_option linter.unusedSimpArgs false in
theorem step8_det (o : Nat) (hb : BlockAt p o step8Code) (P S : Nat) (hw : 16 ≤ w)
    (hfP : Fits w (P + 9)) (hfS : Fits w (S + 8)) :
    DetB (spec := spec) w M p o 4
      (fun c => c.data.regs xP = P ∧ c.data.regs xS = S)
      (execs step8Code)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xP = P + 9 ∧ c'.data.regs xS = S + 8 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → c'.data.regs i = c.data.regs i)
      4 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) step8Code o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hP, hS⟩ := hc
    simp +decide only [step8Code, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hP, hS, true_and, and_true]
    exact ⟨fits_two_pow_le hw (by norm_num), hfP, fits_two_pow_le hw (by norm_num), hfS⟩
  · obtain ⟨hP, hS⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_, ?_⟩
    · simp +decide only [step8Code, execs_cons, execs_nil, exec, set_mem]
    · simp +decide only [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hP, hS]
    · simp +decide only [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hP, hS]
    · intro i hi h1 h2
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [step8Code, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h1, h2, h15, ite_false]

/-! ## 4. The loop -/

/-- Loop invariant of `convLoop` with `k` of `N` bytes remaining. `rs` fixes registers `< 11`
other than the cursors; the source stream (`m0`, base `a`) lies below `d`. -/
@[expose] def ConvInv (w a d N : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat)
    (q0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ c.queries = q0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
  c.data.regs xD = d ∧ c.data.regs xE = 8 * N ∧ c.data.regs xB = 511 ∧
  c.data.regs xS = 8 * (N - k) ∧ c.data.regs xP = 9 * (N - k) ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i) ∧
  (∀ x, x < d → c.data.mem x = m0 x) ∧
  (∀ t, t < 9 * (N - k) → sb w c.data.mem d t = convB w m0 a t) ∧
  c.data.mem (d + 9 * (N - k) / w) < 2 ^ (9 * (N - k) % w)

/-- The loop body as a composition. -/
@[expose] def cbodyG (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs step8Code (execs wrCode (execs fixCode (execs rdCode c)))

theorem cbody_det (oB : Nat) (hb : BlockAt p oB cbodyCode) (a d N : Nat) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (8 * N)) (hfa : Fits w (a + 8 * N / w + 1))
    (hfP0 : Fits w (9 * N)) (hfd : Fits w (d + 9 * N / w + 1))
    (hsrc : ∀ i, i < 8 * N → a + i / w < d) :
    DetB (spec := spec) w M p oB 42 (ConvInv w a d N m0 rs q0 (k + 1)) cbodyG
      (fun _ c' => ConvInv w a d N m0 rs q0 k c') 42 := by
  have hw0 : 0 < w := by omega
  have hbR : BlockAt p oB rdCode := hb.left.left.left
  have hbF : BlockAt p (oB + 19) fixCode := by simpa using hb.left.left.right
  have hbW : BlockAt p (oB + 19 + 5) wrCode := by simpa using hb.left.right
  have hbS : BlockAt p (oB + 19 + 5 + 14) step8Code := by simpa [cbodyCode] using hb.right
  refine det_paramG _ (fun c => c.data.mem) (fun m c => ConvInv w a d N m0 rs q0 (k + 1) c ∧
    c.data.mem = m) _ _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases hk : k + 1 ≤ N
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 42 42 cbodyG (fun _ _ => True)).mono'
      (fun c hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  let j := N - (k + 1)
  let S := 8 * j
  let P := 9 * j
  let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hfS : Fits w S := fits_mono hfS0 (by omega)
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa
    (by have := Nat.div_le_div_right (c := w) (show S ≤ 8 * N by omega); omega)
  have hfP : Fits w P := fits_mono hfP0 (by omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd
    (by have := Nat.div_le_div_right (c := w) (show P ≤ 9 * N by omega); omega)
  have hg9 : frameV g < 2 ^ 9 := frameV_lt g
  have hR := (rd_det (spec := spec) (M := M) oB hbR a S hw hfa' hfS).mono'
    (Pre' := fun c => ConvInv w a d N m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9) ∧
      ConvInv w a d N m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (fun c hc => by
      obtain ⟨⟨_, _, hW', hM', hA', _, _, hB', hS', _⟩, _⟩ := hc
      exact ⟨hW', hM', hA', hS', hB'⟩)
    (fun c _ hc hq => ⟨hq, hc⟩) le_rfl
  have hF := fix_det (spec := spec) (M := M) (p := p) (oB + 19) hbF g hw
  have hRF := det_seq hR hF (fun c _ _ hq => by
    obtain ⟨⟨_, _, hkeep, hu3⟩, hI, hm⟩ := hq
    obtain ⟨_, _, _, _, _, _, _, hB', _⟩ := hI
    exact ⟨by rw [hkeep xB (by decide)]; exact hB', by rw [hu3, hm]⟩)
  have hW := wr_det (spec := spec) (M := M) (oB + 19 + 5) hbW d P (frameV g) hw hg9 hfd' hfP
  have hRFW := det_seq hRF hW (fun c _ _ hq => by
    obtain ⟨⟨⟨_, hmem1, hkeep1, _⟩, hI, hm⟩, ⟨_, hmem2, hkeep2, hu3⟩⟩ := hq
    obtain ⟨_, _, hW', _, _, hD', _, _, _, hP', _, _, _, hinv⟩ := hI
    refine ⟨by rw [hkeep2 xW (by decide), hkeep1 xW (by decide)]; exact hW',
      by rw [hkeep2 xD (by decide), hkeep1 xD (by decide)]; exact hD',
      by rw [hkeep2 xP (by decide), hkeep1 xP (by decide)]; exact hP', hu3, ?_⟩
    rw [hmem2, hmem1]
    exact hinv)
  have hS := step8_det (spec := spec) (M := M) (oB + 19 + 5 + 14) hbS P S hw
    (fits_mono hfP0 (by omega)) (fits_mono hfS0 (by omega))
  have hAll := det_seq hRFW hS (fun c _ _ hq => by
    obtain ⟨⟨⟨⟨_, _, hkeep1, _⟩, hI, _⟩, ⟨_, _, hkeep2, _⟩⟩, ⟨_, _, hkeep3⟩⟩ := hq
    obtain ⟨_, _, _, _, _, _, _, _, hS', hP', _⟩ := hI
    refine ⟨?_, ?_⟩
    · rw [hkeep3 xP (by decide), hkeep2 xP (by decide), hkeep1 xP (by decide)]; exact hP'
    · rw [hkeep3 xS (by decide), hkeep2 xS (by decide), hkeep1 xS (by decide)]; exact hS')
  refine hAll.mono' (fun c h => h) (fun c _ hc hq hcm => ?_) le_rfl
  clear hcm
  obtain ⟨⟨⟨hR1, hF1⟩, hW1⟩, hS1⟩ := hq
  obtain ⟨⟨hq1, hmem1, hkeep1, hu3⟩, hI, hm⟩ := hR1
  obtain ⟨hq2, hmem2, hkeep2, hu3'⟩ := hF1
  obtain ⟨hq3, hmem3, hkeep3⟩ := hW1
  obtain ⟨hq4, hmem4, hP4, hS4, hkeep4⟩ := hS1
  obtain ⟨hkN, hq0, hW', hM', hA', hD', hE', hB', hS', hP', hrs, hlow, hcopy, hinv⟩ := hI
  set c1 := execs rdCode c
  set c2 := execs fixCode c1
  set c3 := execs wrCode c2
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS →
      (execs step8Code c3).data.regs i = c.data.regs i := by
    intro i hi h1 h2
    show (execs step8Code c3).data.regs i = _
    rw [hkeep4 i hi h1 h2, hkeep3 i hi, hkeep2 i hi, hkeep1 i hi]
  have hmemB : (execs step8Code c3).data.mem = memW w m d P (frameV g) := by
    show (execs step8Code c3).data.mem = _
    rw [hmem4, hmem3, hmem2, hmem1, hm]
  have hlow' : ∀ x, x < d → m x = m0 x := fun x hx => by rw [← hm]; exact hlow x hx
  have hinv' : m (d + P / w) < 2 ^ (P % w) := by
    rw [← hm]; exact hinv
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (execs step8Code c3).queries = _
    rw [hq4, hq3, hq2, hq1, hq0]
  · rw [hregs xW (by decide) (by decide) (by decide)]; exact hW'
  · rw [hregs xMask (by decide) (by decide) (by decide)]; exact hM'
  · rw [hregs xA (by decide) (by decide) (by decide)]; exact hA'
  · rw [hregs xD (by decide) (by decide) (by decide)]; exact hD'
  · rw [hregs xE (by decide) (by decide) (by decide)]; exact hE'
  · rw [hregs xB (by decide) (by decide) (by decide)]; exact hB'
  · show (execs step8Code c3).data.regs xS = _
    rw [hS4]; omega
  · show (execs step8Code c3).data.regs xP = _
    rw [hP4]; omega
  · intro i hi h1 h2
    rw [hregs i hi h2 h1]; exact hrs i hi h1 h2
  · intro x hx
    rw [hmemB, memW_other (w := w) m d P (frameV g) x
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]; exact hlow' x hx
  · intro t ht
    rw [hmemB]
    by_cases htt : t < P
    · rw [sb_memW_lt hw0 _ _ _ _ _ htt, ← hm]
      exact hcopy t (by omega)
    · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by omega⟩
      have ht' : t' < 9 := by omega
      rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']
      have hdm : (P + t') % 9 = t' ∧ (P + t') / 9 = j := by
        constructor <;> omega
      unfold convB
      rw [hdm.1, hdm.2]
      rcases Nat.eq_zero_or_pos t' with h0 | hpos
      · subst h0; simpa using frameV_testBit_zero g
      · obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
        rw [frameV_testBit_succ g t'' (by omega)]
        simp only [show t'' + 1 ≠ 0 by omega, ite_false]
        show (rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9).testBit t'' = _
        rw [rdVal_sb hw0 m a S 9 t'' (by omega) (by omega)]
        have e : 8 * j + (t'' + 1) - 1 = S + t'' := by omega
        rw [e]
        unfold sb
        rw [hlow' _ (hsrc _ (by omega))]
  · rw [hmemB]
    have := memW_inv hw0 m d P (frameV g) 9 (by omega) hg9 hinv'
    have e : 9 * (N - k) = P + 9 := by omega
    rw [e]; exact this

theorem convLoop_det (oL : Nat) (hb : BlockAt p oL (convLoop oL)) (a d N : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (8 * N)) (hfa : Fits w (a + 8 * N / w + 1))
    (hfP0 : Fits w (9 * N)) (hfd : Fits w (d + 9 * N / w + 1))
    (hsrc : ∀ i, i < 8 * N → a + i / w < d) :
    ∃ g, DetB (spec := spec) w M p oL 44 (ConvInv w a d N m0 rs q0 N) g
      (fun _ c' => ConvInv w a d N m0 rs q0 0 c') (N * 44 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq xS xE) (oL + 42 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := cbodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 42]? = some (.jump oL) := by
    have := hb.get (i := 1 + cbodyCode.length) (by simp [convLoop])
    rw [← Nat.add_assoc] at this
    simpa [convLoop, cbodyCode, rdCode, fixCode, wrCode, step8Code] using this
  have hbody : BlockAt p (oL + 1) cbodyCode := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq xS xE) (oL + 44)] ++
        (cbodyCode ++ [.jump oL])) := by simpa [convLoop] using hb
    exact h'.right.left
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xS xE)
    (ConvInv w a d N m0 rs q0) (gB := cbodyG) hbr hj ?_ ?_ ?_
    (fun k => cbody_det (oL + 1) hbody a d N m0 rs q0 k hw hfS0 hfa hfP0 hfd hsrc) N⟩
  · intro k c pc' hI
    simpa [ConvInv, goto] using hI
  · intro c _ hI
    obtain ⟨-, -, -, -, -, -, hE, -, hS, -⟩ := hI
    simp [condHolds, hE, hS]
  · intro k c _ hI
    obtain ⟨hk, -, -, -, -, -, hE, -, hS, -⟩ := hI
    simp [condHolds, hE, hS]
    omega

end Blocks

end Computational.Proofs.WordRAM.Compile.Templates.ConvLoop
