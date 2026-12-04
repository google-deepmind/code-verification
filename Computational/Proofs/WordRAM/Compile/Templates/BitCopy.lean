/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BitStream -- proof-setup: allow-public-import

/-!
# Macro-free 9-bit field copy (`copyBits`, lane L1c)

Untrusted. A relocatable word-RAM loop that copies `N` consecutive 9-bit fields from a packed
little-endian source stream (base word `a`, bit cursor `S`) to a destination stream (base word
`d`, bit cursor `P`), one funnel-shifted field per iteration (`BitStream.rdVal` / `BitStream.memW`),
plus a two-segment core finisher that allocates a fresh blob at `hp` and fills it with
`seg₁ ++ seg₂ ++ [false]`. Byte-list ops (`cat`, `cons`, `take`, `drop`) are prologues around it.

* `rdCode` (19 instructions): field read, `u3 := rdVal w x0 x1 (S % w) 9`;
* `wrCode` (14 instructions): field append at `P` (`memW`);
* `copyLoop` (38 instructions, `38 N + 1` steps).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BitCopy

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
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb mask_shr
  wrHi wrLo memW memW_other sb_memW_lt sb_memW_field memW_inv wr_fits)

/-! ## 1. Registers and code -/

abbrev xW    : Fin numRegs := ⟨2, by decide⟩
abbrev xMask : Fin numRegs := ⟨3, by decide⟩
abbrev xD    : Fin numRegs := ⟨4, by decide⟩
abbrev xP    : Fin numRegs := ⟨5, by decide⟩
abbrev xA    : Fin numRegs := ⟨6, by decide⟩
abbrev xS    : Fin numRegs := ⟨7, by decide⟩
abbrev xE    : Fin numRegs := ⟨8, by decide⟩
abbrev xB    : Fin numRegs := ⟨9, by decide⟩
abbrev xF    : Fin numRegs := ⟨10, by decide⟩
abbrev u1    : Fin numRegs := ⟨11, by decide⟩
abbrev u2    : Fin numRegs := ⟨12, by decide⟩
abbrev u3    : Fin numRegs := ⟨13, by decide⟩
abbrev u4    : Fin numRegs := ⟨14, by decide⟩
abbrev u5    : Fin numRegs := ⟨15, by decide⟩

/-- Field read (19 instructions; `xB` holds the field mask `511`): `u3 := rdVal w mem[a + S/w] mem[a + S/w + 1] (S % w) 9`. -/
@[expose] def rdCode : List (RAMInstr numRegs) :=
  [.bin .div u1 xS xW,
   .bin .mod u2 xS xW,
   .bin .add u1 xA u1,
   .load u3 u1,
   .bin .and u3 u3 xMask,
   .bin .shiftRight u3 u3 u2,
   .const u4 1,
   .bin .add u1 u1 u4,
   .load u1 u1,
   .const u5 9,
   .bin .add u5 u5 u2,
   .bin .sub u5 u5 xW,
   .bin .shiftLeft u5 u4 u5,
   .bin .sub u5 u5 u4,
   .bin .and u1 u1 u5,
   .bin .sub u5 xW u2,
   .bin .shiftLeft u1 u1 u5,
   .bin .or u3 u3 u1,
   .bin .and u3 u3 xB]

/-- Field append (14 instructions): `memW w mem d P u3`. -/
@[expose] def wrCode : List (RAMInstr numRegs) :=
  [.bin .div u1 xP xW,
   .bin .mod u2 xP xW,
   .bin .add u1 xD u1,
   .bin .sub u5 xW u2,
   .bin .shiftRight u4 u3 u5,
   .bin .shiftLeft u5 u4 u5,
   .bin .sub u3 u3 u5,
   .bin .shiftLeft u3 u3 u2,
   .load u5 u1,
   .bin .or u5 u5 u3,
   .store u1 u5,
   .const u5 1,
   .bin .add u1 u1 u5,
   .store u1 u4]

/-- Cursor step (3 instructions): `P += 9`, `S += 9`. -/
@[expose] def stepCode : List (RAMInstr numRegs) :=
  [.const u5 9,
   .bin .add xP xP u5,
   .bin .add xS xS u5]

/-- Loop body (36 instructions). -/
@[expose] def bodyCode : List (RAMInstr numRegs) := rdCode ++ wrCode ++ stepCode

/-- Field-copy loop (38 instructions, layout of `det_loop`): exit when `S = E`. -/
@[expose] def copyLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 38) :: bodyCode ++ [.jump oL]

@[simp] theorem rdCode_length : rdCode.length = 19 := rfl
@[simp] theorem wrCode_length : wrCode.length = 14 := rfl
@[simp] theorem stepCode_length : stepCode.length = 3 := rfl
@[simp] theorem bodyCode_length : bodyCode.length = 36 := rfl
@[simp] theorem copyLoop_length (oL : Nat) : (copyLoop oL).length = 38 := rfl

/-! ## 2. Arithmetic helpers -/

theorem fits_two_pow_le {w c : Nat} (hw : 16 ≤ w) (hc : c < 2 ^ 16) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem shl_mask_lt {w r x : Nat} (hr : r < w) (hw : 9 ≤ w) :
    (x &&& ((1 <<< (9 + r - w)) - 1)) <<< (w - r) < 2 ^ w := by
  have h1 : 1 <<< (9 + r - w) = 2 ^ (9 + r - w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1, and_two_pow_sub_one, Nat.shiftLeft_eq]
  have hlt : x % 2 ^ (9 + r - w) < 2 ^ (9 + r - w) := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases h : 9 + r ≤ w
  · have : 9 + r - w = 0 := by omega
    rw [this] at hlt ⊢
    have : x % 2 ^ 0 = 0 := Nat.mod_one x
    rw [this, Nat.zero_mul]; exact Nat.two_pow_pos w
  · calc x % 2 ^ (9 + r - w) * 2 ^ (w - r) < 2 ^ (9 + r - w) * 2 ^ (w - r) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 9 := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

/-- The machine form of the field read equals `rdVal`. -/
theorem rd_eq {w : Nat} (hw : 9 ≤ w) (x0 x1 r : Nat) :
    (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& ((1 <<< (9 + r - w)) - 1)) <<< (w - r))) &&& 511 =
      rdVal w x0 x1 r 9 := by
  unfold rdVal
  have h1 : 1 <<< (9 + r - w) = 2 ^ (9 + r - w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [mask_shr hw, h1]; rfl

theorem two_mul_le_two_pow (w : Nat) (hw : 1 ≤ w) : 2 * w ≤ 2 ^ w := by
  have h := Nat.lt_two_pow_self (n := w - 1)
  have : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  omega

theorem fits_lt_add {w x : Nat} (hw : 16 ≤ w) (hx : x < w + 16) : Fits w x := by
  have := two_mul_le_two_pow w (by omega)
  unfold Fits; omega

/-! ## 3. Straight-line blocks -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Registers below `u1` (index `< 11`) are kept. -/
@[expose] def Keep (c c' : RAMCfg numRegs) : Prop :=
  ∀ i : Fin numRegs, i.val < 11 → c'.data.regs i = c.data.regs i

set_option linter.unusedSimpArgs false in
theorem rd_det (o : Nat) (hb : BlockAt p o rdCode) (a S : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) :
    DetB (spec := spec) w M p o 19
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
        c.data.regs xS = S ∧ c.data.regs xB = 511)
      (execs rdCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9)
      19 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) rdCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hW, hM, hA, hS, hB⟩ := hc
    have hw0 : 0 < w := by omega
    have hr : S % w < w := Nat.mod_lt _ hw0
    simp +decide only [rdCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hM, hA, hS, hB,
      true_and, and_true]
    have hwfit : Fits w w := Nat.lt_two_pow_self
    have h5 : Fits w ((c.data.mem (a + S / w) &&& 2 ^ w - 1) >>> (S % w)) :=
      lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)
    have h11 : Fits w (1 <<< (9 + S % w - w)) := shift_one_lt (by omega)
    have h12 : Fits w (1 <<< (9 + S % w - w) - 1) := fits_mono h11 (Nat.sub_le _ _)
    have h15 : Fits w ((c.data.mem (a + S / w + 1) &&& 1 <<< (9 + S % w - w) - 1) <<<
        (w - S % w)) := shl_mask_lt hr (by omega)
    have h16 := Nat.or_lt_two_pow h5 h15
    exact ⟨fits_mono hfS (Nat.div_le_self _ _), fits_mono hwfit (le_of_lt hr),
      fits_mono hfa (by omega), and_two_pow_sub_one_lt le_rfl, h5,
      fits_two_pow_le hw (by norm_num), hfa, fits_two_pow_le hw (by norm_num),
      fits_lt_add hw (by omega), fits_lt_add hw (by omega), h11, h12,
      lt_of_le_of_lt Nat.and_le_right h12, fits_mono hwfit (Nat.sub_le _ _), h15, h16,
      lt_of_le_of_lt Nat.and_le_left h16⟩
  · obtain ⟨hW, hM, hA, hS, hB⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_⟩
    · simp +decide only [rdCode, execs_cons, execs_nil, exec, set_mem]
    · intro i hi
      have h11 : i ≠ u1 := fun h => by subst h; simp at hi
      have h12 : i ≠ u2 := fun h => by subst h; simp at hi
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [rdCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h11, h12, h13, h14, h15, ite_false]
    · simp +decide only [rdCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hW, hM, hA, hS, hB]
      exact rd_eq (by omega) _ _ _

set_option linter.unusedSimpArgs false in
theorem wr_det (o : Nat) (hb : BlockAt p o wrCode) (d P g : Nat) (hw : 16 ≤ w)
    (hg : g < 2 ^ 9) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P) :
    DetB (spec := spec) w M p o 14
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P ∧
        c.data.regs u3 = g ∧ c.data.mem (d + P / w) < 2 ^ (P % w))
      (execs wrCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = memW w c.data.mem d P g ∧ Keep c c')
      14 := by
  have hw0 : 0 < w := by omega
  have hR : P % w < w := Nat.mod_lt _ hw0
  have hg' : g < 2 ^ w := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) wrCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hW, hD, hP, h3, hinv⟩ := hc
    obtain ⟨f1, f2, f3, f4, f5⟩ := wr_fits hw0 (P % w) g w (c.data.mem (d + P / w)) hR le_rfl hg' hinv
    have hwfit : Fits w w := Nat.lt_two_pow_self
    simp +decide only [wrCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hD, hP, h3,
      true_and, and_true]
    exact ⟨fits_mono hfP (Nat.div_le_self _ _), fits_mono hwfit (le_of_lt hR),
      fits_mono hfd (by omega), fits_mono hwfit (Nat.sub_le _ _), f1,
      lt_of_le_of_lt f2 hg', f3, f4, f5, fits_two_pow_le hw (by norm_num), hfd⟩
  · obtain ⟨hW, hD, hP, h3, hinv⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_⟩
    · simp +decide only [wrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hW, hD, hP, h3]
      rfl
    · intro i hi
      have h11 : i ≠ u1 := fun h => by subst h; simp at hi
      have h12 : i ≠ u2 := fun h => by subst h; simp at hi
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [wrCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h11, h12, h13, h14, h15, ite_false]

set_option linter.unusedSimpArgs false in
theorem step_det (o : Nat) (hb : BlockAt p o stepCode) (P S : Nat) (hw : 16 ≤ w)
    (hfP : Fits w (P + 9)) (hfS : Fits w (S + 9)) :
    DetB (spec := spec) w M p o 3
      (fun c => c.data.regs xP = P ∧ c.data.regs xS = S)
      (execs stepCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xP = P + 9 ∧ c'.data.regs xS = S + 9 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → c'.data.regs i = c.data.regs i)
      3 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) stepCode o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨hP, hS⟩ := hc
    simp +decide only [stepCode, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hP, hS, true_and, and_true]
    exact ⟨fits_two_pow_le hw (by norm_num), hfP, hfS⟩
  · obtain ⟨hP, hS⟩ := hc
    refine ⟨by simp [execs_queries], ?_, ?_, ?_, ?_⟩
    · simp +decide only [stepCode, execs_cons, execs_nil, exec, set_mem]
    · simp +decide only [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hP, hS]
    · simp +decide only [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hP, hS]
    · intro i hi h1 h2
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      simp +decide only [stepCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h1, h2, h15, ite_false]

/-- Loop invariant of `copyLoop` with `k` of `N` fields remaining. `rs` fixes registers `< 11`
other than the cursors; the source stream (`m0`, base `a`) lies below `d`. -/
@[expose] def CopyInv (w a d S0 P0 N : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat)
    (q0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ c.queries = q0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
  c.data.regs xD = d ∧ c.data.regs xE = S0 + 9 * N ∧ c.data.regs xB = 511 ∧
  c.data.regs xS = S0 + 9 * (N - k) ∧ c.data.regs xP = P0 + 9 * (N - k) ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i) ∧
  (∀ x, x < d → c.data.mem x = m0 x) ∧
  (∀ i, i < P0 → sb w c.data.mem d i = sb w m0 d i) ∧
  (∀ t, t < 9 * (N - k) → sb w c.data.mem d (P0 + t) = sb w m0 a (S0 + t)) ∧
  c.data.mem (d + (P0 + 9 * (N - k)) / w) < 2 ^ ((P0 + 9 * (N - k)) % w)

/-- `det_param` with a fixed exit function. -/
theorem det_paramG {A : Type} {o len t : Nat} (Pre : RAMCfg numRegs → Prop)
    (φ : RAMCfg numRegs → A) (Pa : A → RAMCfg numRegs → Prop) (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, DetB (spec := spec) w M p o len (Pa a) g (fun c c' => φ c = a → Q c c') t) :
    DetB (spec := spec) w M p o len Pre g Q t := by
  refine ⟨fun c hc T hT => (h (φ c)).run c ⟨hc.1, hPa c hc.2⟩ T hT, fun c hc c' hc' => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (h (φ c)).post c ⟨hc.1, hPa c hc.2⟩ c' hc'
  exact ⟨⟨h1, h2, h3 rfl⟩, h4⟩

/-- The loop body as a composition. -/
@[expose] def bodyG (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs stepCode (execs wrCode (execs rdCode c))

theorem body_det (oB : Nat) (hb : BlockAt p oB bodyCode) (a d S0 P0 N : Nat) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d) :
    DetB (spec := spec) w M p oB 36 (CopyInv w a d S0 P0 N m0 rs q0 (k + 1)) bodyG
      (fun _ c' => CopyInv w a d S0 P0 N m0 rs q0 k c') 36 := by
  have hw0 : 0 < w := by omega
  have hbR : BlockAt p oB rdCode := hb.left.left
  have hbW : BlockAt p (oB + 19) wrCode := by simpa using hb.left.right
  have hbS : BlockAt p (oB + 19 + 14) stepCode := by simpa [bodyCode] using hb.right
  refine det_paramG _ (fun c => c.data.mem) (fun m c => CopyInv w a d S0 P0 N m0 rs q0 (k + 1) c ∧
    c.data.mem = m) _ _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases hk : k + 1 ≤ N
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 36 36 bodyG (fun _ _ => True)).mono'
      (fun c hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  -- fixed cursors for this iteration
  have hNk : N - k = (N - (k + 1)) + 1 := by omega
  let S := S0 + 9 * (N - (k + 1))
  let P := P0 + 9 * (N - (k + 1))
  let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hfS : Fits w S := fits_mono hfS0 (by omega)
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa
    (by have := Nat.div_le_div_right (c := w) (show S ≤ S0 + 9 * N by omega); omega)
  have hfP : Fits w P := fits_mono hfP0 (by omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd
    (by have := Nat.div_le_div_right (c := w) (show P ≤ P0 + 9 * N by omega); omega)
  have hg : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega)
  have hR := (rd_det (spec := spec) (M := M) oB hbR a S hw hfa' hfS).mono'
    (Pre' := fun c => CopyInv w a d S0 P0 N m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9) ∧
      CopyInv w a d S0 P0 N m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (fun c hc => by
      obtain ⟨⟨_, _, hW', hM', hA', _, _, hB', hS', _⟩, _⟩ := hc
      exact ⟨hW', hM', hA', hS', hB'⟩)
    (fun c _ hc hq => ⟨hq, hc⟩) le_rfl
  have hW := wr_det (spec := spec) (M := M) (oB + 19) hbW d P g hw hg hfd' hfP
  have hS := step_det (spec := spec) (M := M) (oB + 19 + 14) hbS P S hw
    (fits_mono hfP0 (by omega)) (fits_mono hfS0 (by omega))
  have hRW := det_seq hR hW (fun c _ _ hq => by
    obtain ⟨⟨_, hmem, hkeep, hu3⟩, hI, hm⟩ := hq
    obtain ⟨_, _, hW', hM', hA', hD', _, _, hS', hP', _, _, _, _, hinv⟩ := hI
    refine ⟨by rw [hkeep xW (by decide)]; exact hW', by rw [hkeep xD (by decide)]; exact hD',
      by rw [hkeep xP (by decide)]; exact hP', ?_, ?_⟩
    · rw [hu3, hm]
    · rw [hmem]
      exact hinv)
  have hRWS := det_seq hRW hS (fun c _ _ hq => by
    obtain ⟨⟨⟨_, _, hkeep1, _⟩, hI, _⟩, ⟨_, _, hkeep2⟩⟩ := hq
    obtain ⟨_, _, _, _, _, _, _, _, hS', hP', _⟩ := hI
    refine ⟨?_, ?_⟩
    · rw [hkeep2 xP (by decide), hkeep1 xP (by decide)]; exact hP'
    · rw [hkeep2 xS (by decide), hkeep1 xS (by decide)]; exact hS')
  refine hRWS.mono' (fun c h => h) (fun c _ hc hq hcm => ?_) le_rfl
  clear hcm
  obtain ⟨⟨hR1, hW1⟩, hS1⟩ := hq
  obtain ⟨⟨hq1, hmem1, hkeep1, hu3⟩, hI, hm⟩ := hR1
  obtain ⟨hq2, hmem2, hkeep2⟩ := hW1
  obtain ⟨hq3, hmem3, hP3, hS3, hkeep3⟩ := hS1
  obtain ⟨hkN, hq0, hW', hM', hA', hD', hE', hB', hS', hP', hrs, hlow, hpre, hcopy, hinv⟩ := hI
  set c1 := execs rdCode c
  set c2 := execs wrCode c1
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS →
      (execs stepCode c2).data.regs i = c.data.regs i := by
    intro i hi h1 h2
    show (execs stepCode c2).data.regs i = _
    rw [hkeep3 i hi h1 h2, hkeep2 i hi, hkeep1 i hi]
  have hmemB : (execs stepCode c2).data.mem = memW w m d P g := by
    show (execs stepCode c2).data.mem = _
    rw [hmem3, hmem2, hmem1, hm]
  have hc1m : c1.data.mem = m := by rw [hmem1, hm]
  have hlow' : ∀ x, x < d → m x = m0 x := fun x hx => by rw [← hm]; exact hlow x hx
  have hinv' : m (d + P / w) < 2 ^ (P % w) := by
    rw [← hm]; exact hinv
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (execs stepCode c2).queries = _
    rw [hq3, hq2, hq1, hq0]
  · rw [hregs xW (by decide) (by decide) (by decide)]; exact hW'
  · rw [hregs xMask (by decide) (by decide) (by decide)]; exact hM'
  · rw [hregs xA (by decide) (by decide) (by decide)]; exact hA'
  · rw [hregs xD (by decide) (by decide) (by decide)]; exact hD'
  · rw [hregs xE (by decide) (by decide) (by decide)]; exact hE'
  · rw [hregs xB (by decide) (by decide) (by decide)]; exact hB'
  · show (execs stepCode c2).data.regs xS = _
    rw [hS3]; omega
  · show (execs stepCode c2).data.regs xP = _
    rw [hP3]; omega
  · intro i hi h1 h2
    rw [hregs i hi h2 h1]; exact hrs i hi h1 h2
  · intro x hx
    rw [hmemB, memW_other (w := w) m d P g x
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]; exact hlow' x hx
  · intro i hi
    rw [hmemB, sb_memW_lt hw0 _ _ _ _ _ (by omega), ← hm]; exact hpre i hi
  · intro t ht
    rw [hmemB]
    by_cases htt : t < 9 * (N - (k + 1))
    · rw [sb_memW_lt hw0 _ _ _ _ _ (by omega), ← hm]
      exact hcopy t (by omega)
    · obtain ⟨t', rfl⟩ : ∃ t', t = 9 * (N - (k + 1)) + t' := ⟨t - 9 * (N - (k + 1)), by omega⟩
      have ht' : t' < 9 := by omega
      have e1 : P0 + (9 * (N - (k + 1)) + t') = P + t' := by omega
      have e2 : S0 + (9 * (N - (k + 1)) + t') = S + t' := by omega
      rw [e1, e2, sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']
      show (rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9).testBit t' = _
      rw [rdVal_sb hw0 m a S 9 t' (by omega) ht']
      unfold sb
      rw [hlow' _ (hsrc _ (by omega))]
  · rw [hmemB]
    have := memW_inv hw0 m d P g 9 (by omega) hg hinv'
    have e : P0 + 9 * (N - k) = P + 9 := by omega
    rw [e]; exact this

theorem copyLoop_det (oL : Nat) (hb : BlockAt p oL (copyLoop oL)) (a d S0 P0 N : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d) :
    ∃ g, DetB (spec := spec) w M p oL 38 (CopyInv w a d S0 P0 N m0 rs q0 N) g
      (fun _ c' => CopyInv w a d S0 P0 N m0 rs q0 0 c') (N * 38 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq xS xE) (oL + 36 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := bodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 36]? = some (.jump oL) := by
    have := hb.get (i := 1 + bodyCode.length) (by simp [copyLoop])
    rw [← Nat.add_assoc] at this; simpa [copyLoop, bodyCode, rdCode, wrCode, stepCode] using this
  have hbody : BlockAt p (oL + 1) bodyCode := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq xS xE) (oL + 38)] ++
        (bodyCode ++ [.jump oL])) := by simpa [copyLoop] using hb
    exact h'.right.left
  refine ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xS xE)
    (CopyInv w a d S0 P0 N m0 rs q0) (gB := bodyG) hbr hj ?_ ?_ ?_
    (fun k => body_det (oL + 1) hbody a d S0 P0 N m0 rs q0 k hw hfS0 hfa hfP0 hfd hsrc) N⟩
  · intro k c pc' hI
    simpa [CopyInv, goto] using hI
  · intro c _ hI
    obtain ⟨-, -, -, -, -, -, hE, -, hS, -⟩ := hI
    simp [condHolds, hE, hS]
  · intro k c _ hI
    obtain ⟨hk, -, -, -, -, -, hE, -, hS, -⟩ := hI
    simp [condHolds, hE, hS]
    omega

end Blocks
end Computational.Proofs.WordRAM.Compile.Templates.BitCopy
