/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

import ProofLib.X86.SymExec.StepShapes

/-!
# Shared Wave 3 x86-64 Symbolic-Execution Step Rules (`VerifiedLibraries.RustStdX86.Proofs.StepExtras`)

Reusable placement-generic step rules for instructions used across `StdinReadToEnd` and `LangStart`:
- GOT-relative pointer loads (`step_got_mov`, covering unrelaxed `mov [rip+got]`, relaxed `lea [rip+sym]`, and relaxed `mov imm32`)
- Atomic mutex fast paths (`step_lock_cmpxchg_mem32_eq`, `step_xchg_mem32_reg32`)
- Zero-extending byte loads (`step_movzx_reg32_mem8`), 1-bit shifts (`step_shl_reg64_one`), `movabs`, `and al, imm`, `sbb reg, reg`
- 128-bit SSE zeroing & unaligned store (`step_xorps_self`, `step_movups_mem128_zero_u64x2`)
- Memory compare/update (`step_cmp_mem32_imm`, `step_cmp_mem8_imm`, `step_or_mem64_reg64`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

/-! ## 1. Internal Utilities -/

private theorem elim_agreeExcept_zero_ext {pc' nextPc : BitVec 64} {rb : X86Regs} {M : X86.SepProp} :
    (⌜pc' = nextPc⌝ ∗ (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗
      X86.regsOwn rb') ∗ M) ⊢
    (⌜pc' = nextPc⌝ ∗ X86.regsOwn rb ∗ M) := by
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hEq => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hEq]
  exact X86.Entails.refl _

private theorem matchVerbatimGap_drop_ext {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero => simp [matchVerbatimGap] at h; exact ⟨h.1.symm, h.2.symm⟩
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons ah at_ =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons sh st =>
        simp only [matchVerbatimGap] at h
        split at h
        · exact ih h
        · simp at h

private theorem mem_read32_of_leBytes32_ext {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [AsmCore.Mem.read32, h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte, Nat.zero_add,
      decide_true, Bool.true_and]
  · by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
        show i - 8 < 8 by omega, decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
          show 16 + (i - 8 - 8) = i by omega]
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega,
          decide_true, Bool.true_and, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem mem_read64_of_leBytes64_ext {m : X86.Memory} {addr v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [AsmCore.Mem.read64, h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte, Nat.zero_add,
      decide_true, Bool.true_and]
  · by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
        show i - 8 < 8 by omega, decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
          show 16 + (i - 8 - 8) = i by omega]
      · by_cases h32 : i < 32
        · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
            show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega,
            decide_true, Bool.true_and, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h40 : i < 40
          · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
              show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega,
              show i - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h48 : i < 48
            · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
                show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                decide_true, Bool.true_and, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h56 : i < 56
              · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
                  show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
                  show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  decide_true, Bool.true_and, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem reloc_leBytes32_word32 (s3 s4 s5 s6 : BitVec 8) (w : BitVec 32)
    (h : [s3, s4, s5, s6] = AsmCore.leBytes32 w) :
    (s6 ++ s5 ++ s4 ++ s3) = w := by
  have h0 : s3 = w.extractLsb' 0 8 := by simpa [AsmCore.leBytes32] using congrArg (fun l => l.getD 0 0#8) h
  have h1 : s4 = w.extractLsb' 8 8 := by simpa [AsmCore.leBytes32] using congrArg (fun l => l.getD 1 0#8) h
  have h2 : s5 = w.extractLsb' 16 8 := by simpa [AsmCore.leBytes32] using congrArg (fun l => l.getD 2 0#8) h
  have h3 : s6 = w.extractLsb' 24 8 := by simpa [AsmCore.leBytes32] using congrArg (fun l => l.getD 3 0#8) h
  rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte, Nat.zero_add,
      decide_true, Bool.true_and]
  · by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
        show i - 8 < 8 by omega, decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
          show 16 + (i - 8 - 8) = i by omega]
      · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h8, ↓reduceIte,
          show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega,
          decide_true, Bool.true_and, show 24 + (i - 8 - 8 - 8) = i by omega]

public section

/-! ## 2. Pure BitVec & Register Helpers -/

theorem readXmm_writeXmm_self (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).readXmm x = v := by
  cases x <;> rfl

theorem readReg64_writeXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) (r : Reg64) :
    (rb.writeXmm x v).readReg64 r = rb.readReg64 r := rfl

theorem rflags_writeXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).rflags = rb.rflags := rfl

theorem readReg64_of_agree0 {rb1 rb2 : X86Regs} {fm : RFlagsMask}
    (h : X86Regs.agreeExcept 0#16 fm rb1 rb2) (r : Reg64) :
    rb1.readReg64 r = rb2.readReg64 r :=
  h.1 r (by simp)

theorem rflags_df_of_agree_all {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 RFlagsMask.all rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df :=
  h.2.2.1.2.2.2.2.2.2

theorem rflags_df_of_agree_af {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df :=
  h.2.2.1.2.2.2.2.2.2

theorem rflags_zf_of_agree_af {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) :
    rb1.rflags.zf = rb2.rflags.zf :=
  h.2.2.1.2.2.2.1 (by decide)

theorem reaches_weaken_flags_all {cfg : RunCfg} {pc nextPc : BitVec 64}
    {P : X86.SepProp} {rb' : X86Regs} {fm : RFlagsMask}
    (h : X86.Reaches cfg pc P
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 fm rb' rbOut⌝ ∗ X86.regsOwn rbOut)) :
    X86.Reaches cfg pc P
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all rb' rbOut⌝ ∗ X86.regsOwn rbOut) := by
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)) h
  refine X86.pure_sepConj_elim_left fun hag => X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _)
  refine ⟨hag.1, hag.2.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, hag.2.2.1.2.2.2.2.2.2⟩, hag.2.2.2⟩
  all_goals intro hne; simp [RFlagsMask.all] at hne

/-! ## 3. GOT-Relative Pointer Load (`mov dst, [rip+got]` + all 3 link relaxations) -/

theorem codeAtomRealizesBytes_got7_mov {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hposAll : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → pos ≤ r'.offset - 3)
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    {rex modrm : BitVec 8}
    (hOrig : (a.drop (r.offset - 3 - pos)).take 3 = [rex, 0x8b#8, modrm]) :
    ∃ s0 s1 s2 s3 s4 s5 s6,
      (s.drop (r.offset - 3 - pos)).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        rex 0x8b#8 modrm s0 s1 s2 s3 s4 s5 s6 = true := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hltRest, hsortedTail⟩
    have hnoTlsTail : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnoTls r' (List.mem_cons_of_mem _ hr')
    have hgapTail : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset :=
      fun r' hr' => hgap3 r' (List.mem_cons_of_mem _ hr')
    have hclearTail : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1.offset < r2.offset → r2.kind.isGotPcRel = true →
        r1.offset + relocWidth r1.kind ≤ r2.offset - 3 :=
      fun r1 hr1 r2 hr2 => hclearAll r1 (List.mem_cons_of_mem _ hr1) r2 (List.mem_cons_of_mem _ hr2)
    unfold codeAtomRealizesBytes at h
    by_cases hg0 : r0.kind.isGotPcRel = true
    · simp only [hg0, ↓reduceIte] at h
      have hw0 : relocWidth r0.kind = 4 := by
        cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hg0
        all_goals rfl
      have h7 : decide (r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3) = true :=
        decide_eq_true ⟨hgap3 r0 (List.mem_cons_self ..) hg0, hposAll r0 (List.mem_cons_self ..) hg0⟩
      rw [h7] at h; simp only [↓reduceIte] at h
      have h7p := of_decide_eq_true h7
      split at h
      · rename_i a0 a1 a2' _ _ _ _ aNext s0 s1 s2 s3 s4 s5 s6 sNext hgap
        obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop_ext hgap
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hr with rfl | hrTail
        · have h3 : (a.drop (r.offset - 3 - pos)).take 3 = [a0, a1, a2'] := by
            simpa using (congrArg (List.take 3) haDrop).symm
          rw [hOrig] at h3
          have ha0 : a0 = rex := by simpa using congrArg (fun l => l.getD 0 0#8) h3.symm
          have ha1 : a1 = 0x8b#8 := by simpa using congrArg (fun l => l.getD 1 0#8) h3.symm
          have ha2 : a2' = modrm := by simpa using congrArg (fun l => l.getD 2 0#8) h3.symm
          subst ha0; subst ha1; subst ha2
          have hsTake : (s.drop (r.offset - 3 - pos)).take 7 = [s0, s1, s2, s3, s4, s5, s6] := by
            simpa using (congrArg (List.take 7) hsDrop).symm
          exact ⟨s0, s1, s2, s3, s4, s5, s6, hsTake, h.1⟩
        · have hposNext : ∀ r' ∈ rs, r'.kind.isGotPcRel = true → r0.offset + 4 ≤ r'.offset - 3 := by
            intro r' hr' hg'
            simpa [hw0] using hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
              (hltRest r' hr') hg'
          have haNext : aNext = a.drop (r0.offset + 4 - pos) := by
            have := congrArg (List.drop 7) haDrop
            rw [List.drop_drop] at this
            simpa [show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] using this
          have hsNext : sNext = s.drop (r0.offset + 4 - pos) := by
            have := congrArg (List.drop 7) hsDrop
            rw [List.drop_drop] at this
            simpa [show r0.offset - 3 - pos + 7 = r0.offset + 4 - pos by omega] using this
          have hposR : r0.offset + 4 ≤ r.offset - 3 := hposNext r hrTail hgot
          have hOrigNext : (aNext.drop (r.offset - 3 - (r0.offset + 4))).take 3 = [rex, 0x8b#8, modrm] := by
            rw [haNext, List.drop_drop,
              show r0.offset + 4 - pos + (r.offset - 3 - (r0.offset + 4)) = r.offset - 3 - pos by omega]
            exact hOrig
          obtain ⟨t0, t1, t2, t3, t4, t5, t6, htTake, htChk⟩ :=
            ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hposNext hrTail hOrigNext
          rw [hsNext, List.drop_drop,
            show r0.offset + 4 - pos + (r.offset - 3 - (r0.offset + 4)) = r.offset - 3 - pos by omega] at htTake
          exact ⟨t0, t1, t2, t3, t4, t5, t6, htTake, htChk⟩
      · simp at h
    · have hnt := hnoTls r0 (List.mem_cons_self ..)
      have hnt1 : (r0.kind == .tlsgd) = false := beq_false_of_ne hnt.1
      have hnt2 : (r0.kind == .tlsld) = false := beq_false_of_ne hnt.2
      simp only [hg0, hnt1, hnt2, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hle0
        have hle0' : pos ≤ r0.offset := of_decide_eq_true hle0
        rcases List.mem_cons.mp hr with rfl | hrTail
        · exact absurd hgot hg0
        · have hclearR0 : ∀ r' ∈ rs, r'.kind.isGotPcRel = true →
              r0.offset + relocWidth r0.kind ≤ r'.offset - 3 :=
            fun r' hr' hg' => hclearAll r0 (List.mem_cons_self ..) r' (List.mem_cons_of_mem _ hr')
              (hltRest r' hr') hg'
          split at h
          · rename_i aRest sRest hgap
            obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop_ext hgap
            split at h
            · simp only [Bool.and_eq_true] at h
              have haNext : aRest.drop (relocWidth r0.kind) = a.drop (r0.offset + relocWidth r0.kind - pos) := by
                rw [haDrop, List.drop_drop,
                  show r0.offset - pos + relocWidth r0.kind = r0.offset + relocWidth r0.kind - pos by omega]
              have hsNext : sRest.drop (relocWidth r0.kind) = s.drop (r0.offset + relocWidth r0.kind - pos) := by
                rw [hsDrop, List.drop_drop,
                  show r0.offset - pos + relocWidth r0.kind = r0.offset + relocWidth r0.kind - pos by omega]
              have hposR : r0.offset + relocWidth r0.kind ≤ r.offset - 3 := hclearR0 r hrTail hgot
              have hOrigNext : ((aRest.drop (relocWidth r0.kind)).drop (r.offset - 3 - (r0.offset + relocWidth r0.kind))).take 3 =
                  [rex, 0x8b#8, modrm] := by
                rw [haNext, List.drop_drop,
                  show r0.offset + relocWidth r0.kind - pos + (r.offset - 3 - (r0.offset + relocWidth r0.kind)) =
                    r.offset - 3 - pos by omega]
                exact hOrig
              obtain ⟨t0, t1, t2, t3, t4, t5, t6, htTake, htChk⟩ :=
                ih h.2 hsortedTail hnoTlsTail hgapTail hclearTail hclearR0 hrTail hOrigNext
              rw [hsNext, List.drop_drop,
                show r0.offset + relocWidth r0.kind - pos + (r.offset - 3 - (r0.offset + relocWidth r0.kind)) =
                  r.offset - 3 - pos by omega] at htTake
              exact ⟨t0, t1, t2, t3, t4, t5, t6, htTake, htChk⟩
            · simp at h
          · simp at h
      · simp at h

private theorem step_mov_reg64_rip_mem64 {cfg : RunCfg} {pc disp gotAddr val : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst)
      (.mem { ripRel := true, disp := disp }), bs.length))
    (haddr : pc + BitVec.ofNat 64 bs.length + disp = gotAddr) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 gotAddr .discarded val)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst val) ∗ X86.ptsToU64 gotAddr .discarded val) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := gotAddr) (rb' := rb.writeReg64 dst val) (q := .discarded)
      (memBs := AsmCore.leBytes64 val) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead gotAddr 8 = true := hRd
  have hVal : s.mem.read64 gotAddr = val := mem_read64_of_leBytes64_ext hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst)
      (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [↓reduceIte, haddr]
    change (match (match (if !(s.mem.canRead gotAddr 8) then none else some (s.mem.read64 gotAddr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hRd8, hVal]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem gotSlotFrozen_eq_ptsToU64_ext (pl : LinkPlacement) (tgt : TargetRef)
    (hdef : pl.isUndefWeakTarget tgt = false) :
    GotSlotFrozen pl tgt = X86.ptsToU64 (pl.gotSlot tgt) .discarded (pl.codeTargetBase tgt) := by
  have hct : pl.codeTargetBase tgt = pl.targetBase tgt := by
    simp [LinkPlacement.codeTargetBase, hdef]
  rw [hct]; rfl

theorem step_got_mov {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {r : RelocSite} {rex modrm : BitVec 8}
    {rb : X86Regs} {dst : Reg64}
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsortEq : sortRelocsByOffset atom.relocs = atom.relocs)
    (hsorted : atom.relocs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap3 : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ atom.relocs, ∀ r2 ∈ atom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3)
    (hr : r ∈ atom.relocs) (hgot : r.kind.isGotPcRel = true) (hadd : r.addend = -4)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hMod : (modrm &&& 0xc7#8) = 0x05#8)
    (hDecUnrel : ∀ s3 s4 s5 s6 : BitVec 8,
      X86.decode [rex, 0x8b#8, modrm, s3, s4, s5, s6] =
        some (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64 }), 7))
    (hDecLea : ∀ s3 s4 s5 s6 : BitVec 8,
      X86.decode [rex, 0x8d#8, modrm, s3, s4, s5, s6] =
        some (.lea .Q64 dst { ripRel := true, disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64 }, 7))
    (hDecImm : ∀ s3 s4 s5 s6 : BitVec 8,
      X86.decode [X86.ObjLink.expectedMovImmRex rex, 0xc7#8, 0xc0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6] =
        some (.mov .Q64 (.reg dst) (.imm ((s6 ++ s5 ++ s4 ++ s3).signExtend 64)), 7))
    (hRexHi : (rex &&& 0xf0#8) = 0x40#8)
    (hOrig : (atom.bytes.drop (r.offset - 3)).take 3 = [rex, 0x8b#8, modrm])
    (hLen : r.offset + 4 ≤ atom.bytes.length) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 3)
    X86.Reaches cfg pc
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ GotSlotFrozen pl r.target)
      (fun pc' => ⌜pc' = pc + 7#64⌝ ∗
        X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (rb.writeReg64 dst (pl.codeTargetBase r.target)) ∗
        GotSlotFrozen pl r.target) := by
  intro pc
  have hbytes : codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes slice atom.relocs = true := by
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true] at hreal
    simpa [hsortEq] using hreal.2
  have hrOff : 3 ≤ r.offset := hgap3 r hr hgot
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hsTake, hchk⟩ :=
    codeAtomRealizesBytes_got7_mov hbytes hsorted hnoTls hgap3 hclearAll
      (fun _ _ _ => Nat.zero_le _) hr hgot (by simpa using hOrig)
  have hSliceSub : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt pc [s0, s1, s2, s3, s4, s5, s6] := by
    have hsub := codeAt_atom_subslice hreal (off := r.offset - 3) (len := 7) (by omega)
    rw [Nat.sub_zero] at hsTake
    rw [hsTake] at hsub
    exact hsub
  have hPcNext : pc + 7#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset + 4) := by
    have h1 : BitVec.ofNat 64 (r.offset - 3) + 7#64 = BitVec.ofNat 64 (r.offset + 4) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [pc, BitVec.add_assoc, h1]
  have hGotEq := gotSlotFrozen_eq_ptsToU64_ext pl r.target hdef
  have hGotPatch : ∀ (pc' sBase' : BitVec 64) (add' : Int),
      patchCodeRelocBytes r.kind pc' sBase' add' = AsmCore.leBytes32 (X86.Obj.relocWord32 r.kind pc' sBase' add') := by
    intro pc' sBase' add'
    cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot
    all_goals rfl
  unfold checkGotWindow7 at hchk
  cases hdet : detectGotRelaxBytes 0x8b#8 modrm s1 s2 s6 (some rex) (some s0) with
  | none =>
    rw [hdet] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hrng⟩, hbytes4⟩
    subst s0; subst s1; subst s2
    rw [hGotPatch] at hbytes4
    have hw := reloc_leBytes32_word32 s3 s4 s5 s6 _ hbytes4
    have hDispAddr : pc + 7#64 + (s6 ++ s5 ++ s4 ++ s3).signExtend 64 = pl.gotSlot r.target := by
      rw [hw, hPcNext]
      have h1 := pcRel_target_eq (Or.inr (Or.inr hgot)) (nextOff := r.offset + 4) (by simpa [hadd] using hrng)
      rw [show (-4 : Int) + ((↑(r.offset + 4) : Int) - ↑r.offset) = 0 by omega] at h1
      simpa [hadd] using h1
    have hstep := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := pc)
      (disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64)
      (gotAddr := pl.gotSlot r.target) (val := pl.codeTargetBase r.target)
      (bs := [rex, 0x8b#8, modrm, s3, s4, s5, s6]) (dst := dst) (rb := rb)
      (hNoExt _) (by simp) (by simp) (hDecUnrel s3 s4 s5 s6)
      (by simpa using hDispAddr)
    have hfr := X86.Reaches.frame (X86.codeAt (pl.atomAddr atom.id) slice) hstep
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hfr
    · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ GotSlotFrozen pl r.target) ∗
          X86.codeAt (pl.atomAddr atom.id) slice)) ?_
      rw [hGotEq]
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSliceSub)
    · rw [hGotEq]; sep_perm
  | some rk =>
    rw [hdet] at hchk
    cases rk with
    | movToLea =>
      have hlea : s1 = 0x8d#8 ∧ s2 = modrm := by
        simp only [detectGotRelaxBytes, beq_self_eq_true, hMod, Bool.and_self, ↓reduceIte, hRexHi] at hdet
        split at hdet
        · rename_i h'; simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'
        · split at hdet
          · split at hdet
            · split at hdet <;> simp at hdet
            · simp at hdet
          · simp at hdet
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hlea with ⟨hs1, hs2⟩; rcases hchk with ⟨hs0, hdisp⟩
      subst s0; subst s1; subst s2
      simp only [gotRelaxDispOk, hadd, Bool.and_eq_true, beq_iff_eq] at hdisp
      have hw := reloc_leBytes32_word32 s3 s4 s5 s6 _ hdisp.2
      have hDispAddr : pc + 7#64 + (s6 ++ s5 ++ s4 ++ s3).signExtend 64 = pl.codeTargetBase r.target := by
        rw [hw, hPcNext]
        have h1 := pcRel_target_eq (Or.inl rfl) (nextOff := r.offset + 4) hdisp.1
        rw [show (-4 : Int) + ((↑(r.offset + 4) : Int) - ↑r.offset) = 0 by omega] at h1
        simpa using h1
      have hstep := step_lea_rip (cfg := cfg) (pc := pc)
        (disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64)
        (bs := [rex, 0x8d#8, modrm, s3, s4, s5, s6]) (dst := dst) (rb := rb)
        (hNoExt _) (by simp) (by simp) (hDecLea s3 s4 s5 s6)
      rw [show pc + BitVec.ofNat 64 [rex, 0x8d#8, modrm, s3, s4, s5, s6].length = pc + 7#64 from rfl,
        hDispAddr] at hstep
      have hfr := X86.Reaches.frame (X86.codeAt (pl.atomAddr atom.id) slice ∗ GotSlotFrozen pl r.target) hstep
      refine X86.Reaches.conseq ?_ (fun pc' => ?_) hfr
      · refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb) ∗
            (X86.codeAt (pl.atomAddr atom.id) slice ∗ GotSlotFrozen pl r.target))) ?_
        exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSliceSub)
      · sep_perm
    | movToImm32 hasRex =>
      cases hasRex with
      | false =>
        simp only [detectGotRelaxBytes, beq_self_eq_true, hMod, Bool.and_self, ↓reduceIte, hRexHi] at hdet
        split at hdet
        · simp at hdet
        · split at hdet
          · split at hdet
            · split at hdet <;> simp at hdet
            · simp at hdet
          · simp at hdet
      | true =>
        have himm : s1 = 0xc7#8 ∧ s2 = 0xc0#8 ||| ((modrm >>> 3) &&& 0x07#8) ∧ s0 = X86.ObjLink.expectedMovImmRex rex := by
          simp only [detectGotRelaxBytes, beq_self_eq_true, hMod, Bool.and_self, ↓reduceIte, hRexHi] at hdet
          split at hdet
          · simp at hdet
          · split at hdet
            · split at hdet
              · split at hdet
                · rename_i hs1 hs2 hs0
                  exact ⟨eq_of_beq hs1, eq_of_beq hs2, eq_of_beq hs0⟩
                · simp at hdet
              · simp at hdet
            · simp at hdet
        rcases himm with ⟨hs1, hs2, hs0⟩
        subst s0; subst s1; subst s2
        simp only [gotRelaxDispOk, hadd, Int.reduceAdd, Bool.and_eq_true, beq_iff_eq] at hchk
        have hw := reloc_leBytes32_word32 s3 s4 s5 s6 _ hchk.2
        have hval : (s6 ++ s5 ++ s4 ++ s3).signExtend 64 = pl.codeTargetBase r.target := by
          rw [hw]
          have h0 := signExtend64_relocWord32_abs32s hchk.1
          simpa using h0
        have hdec := hDecImm s3 s4 s5 s6
        rw [hval] at hdec
        have hstep := step_mov_reg64_imm (cfg := cfg) (pc := pc) (dst := dst) (imm := pl.codeTargetBase r.target)
          (bs := [X86.ObjLink.expectedMovImmRex rex, 0xc7#8, 0xc0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6])
          (rb := rb) (hNoExt _) (by simp) (by simp) hdec
        have hfr := X86.Reaches.frame (X86.codeAt (pl.atomAddr atom.id) slice ∗ GotSlotFrozen pl r.target) hstep
        refine X86.Reaches.conseq ?_ (fun pc' => ?_) hfr
        · refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb) ∗
              (X86.codeAt (pl.atomAddr atom.id) slice ∗ GotSlotFrozen pl r.target))) ?_
          exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSliceSub)
        · sep_perm
    | callAddr32 | callNop | jmpAddr32 | jmpNop =>
      simp only [detectGotRelaxBytes, beq_self_eq_true, hMod, Bool.and_self, ↓reduceIte, hRexHi] at hdet
      split at hdet
      · simp at hdet
      · split at hdet
        · split at hdet
          · split at hdet <;> simp at hdet
          · simp at hdet
        · simp at hdet

/-! ## 4. Mutex Atomics, Byte Loads, & ALU/SSE Step Rules -/

private theorem bv32_trunc_zext64 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

theorem step_lock_cmpxchg_mem32_eq {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {oldVal : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .D32 (baseDispAddr base disp) (.reg src), bs.length))
    (hEq : (rb.readReg64 .rax).truncate 32 = oldVal) :
    let addr := rb.readReg64 base + disp
    let newVal := (rb.readReg64 src).truncate 32
    let rf := (computeSub .D32 (oldVal.zeroExtend 64) (oldVal.zeroExtend 64) false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr .full newVal) := by
  intro addr newVal rf
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = oldVal := mem_read32_of_leBytes32_ext hRdBs
  have hres : X86.execInstPure (.lockCmpxchg .D32 (baseDispAddr base disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 newVal))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.readReg64 base + disp) = oldVal := hVal
    have hAcc : s.readReg32 .rax = oldVal := hEq
    rw [hRd4', hVal', hAcc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if rf.zf = true then _ else _) = _
    rw [hzf]; simp only [↓reduceIte, hWr4', bv32_trunc_zext64, X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_xchg_mem32_reg32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base r : Reg64} {rb : X86Regs} {oldVal : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xchgMem .D32 (baseDispAddr base disp) (.reg r), bs.length)) :
    let addr := rb.readReg64 base + disp
    let newVal := (rb.readReg64 r).truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 r (oldVal.zeroExtend 64)) ∗ X86.ptsToU32 addr .full newVal) := by
  intro addr newVal
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 r (oldVal.zeroExtend 64))
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = oldVal := mem_read32_of_leBytes32_ext hRdBs
  have hres : X86.execInstPure (.xchgMem .D32 (baseDispAddr base disp) (.reg r)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 newVal))).writeReg32 r oldVal).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, writeOpSize,
      CpuState.readRegSize, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.readReg64 base + disp) = oldVal := hVal
    rw [hRd4', hVal']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWr4', bv32_trunc_zext64,
      X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_movzx_reg32_mem8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ X86.ptsTo addr q [b]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.zeroExtend 64)) (q := q)
      (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd1 : s.mem.canRead addr 1 = true := hRd
  have hVal : s.mem.read8 addr = b := by
    have := hRdBs 0 (by simp)
    simpa [BitVec.add_zero] using this
  have htr : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [show i < 32 by omega]
    · have hge : b.getLsbD i = false := by
        have hlt : b.toNat < 2 ^ i := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      simp [hge]
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd1' : s.mem.canRead (s.readReg64 base + disp) 1 = true := hRd1
    have hVal' : s.mem.read8 (s.readReg64 base + disp) = b := hVal
    rw [hRd1', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_shl_reg64_one {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .one, bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst (rb.readReg64 dst <<< 1)) rb'⌝ ∗
          X86.regsOwn rb') := by
  let rf0 : RFlags :=
    { cf := (rb.readReg64 dst).getLsbD 63
      pf := parity8 ((rb.readReg64 dst <<< 1).truncate 8)
      af := false
      zf := (rb.readReg64 dst <<< 1) == 0#64
      sf := (rb.readReg64 dst <<< 1).getLsbD 63
      of := ((rb.readReg64 dst <<< 1).getLsbD 63 != (rb.readReg64 dst).getLsbD 63)
      df := rb.rflags.df }
  have h1 : X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 dst (rb.readReg64 dst <<< 1)).setRFlags rf0) rb'⌝ ∗
          X86.regsOwn rb') := by
    refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := (rb.writeReg64 dst (rb.readReg64 dst <<< 1)).setRFlags rf0)
      (ug := 0#16) (uf := { af := true })
      hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
    subst hrb; subst hrip
    have hmask : ∀ x : BitVec 64, x &&& opSizeMask .Q64 = x := fun x => by
      change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes
    have hres : X86.execInstPure (.shift .shl .Q64 (.reg dst) .one) bs.length s =
        { state := ((s.writeReg64 dst (s.readReg64 dst <<< 1)).setRFlags rf0).setRip (s.rip + BitVec.ofNat 64 bs.length)
          undefFlags := { af := true } } := by
      dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readOperand, writeRmOperand,
        readShiftCount, OpSize.bits, CpuState.readRegSize, CpuState.writeRegSize]
      simp only [hmask]
      rfl
    dsimp only; rw [hres]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.mono_post (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)) h1
  refine X86.pure_sepConj_elim_left fun hag => X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _)
  refine ⟨hag.1, hag.2.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hag.2.2.2⟩
  · intro h; simp [RFlagsMask.all] at h
  · intro h; simp [RFlagsMask.all] at h
  · intro h; simp [RFlagsMask.all] at h
  · intro h; simp [RFlagsMask.all] at h
  · intro h; simp [RFlagsMask.all] at h
  · intro h; simp [RFlagsMask.all] at h
  · exact hag.2.2.1.2.2.2.2.2.2

theorem step_movabs_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.writeReg64 dst imm) hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.movabs dst imm) bs.length s =
      EvalResult.pure ((s.writeReg64 dst imm).setRip (s.rip + BitVec.ofNat 64 bs.length)) := rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_xorps_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {x : XmmReg} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseBitwise .xorps x (.xmm x), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm x 0#128)) := by
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.writeXmm x 0#128) hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.sseBitwise .xorps x (.xmm x)) bs.length s =
      EvalResult.pure ((s.writeXmm x 0#128).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, evalSseBitwise, readXmmRm128, BitVec.xor_self]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ptsToU128_iff_ptsToU64x2 (addr : BitVec 64) (q : Dfrac) (v : BitVec 128) :
    X86.ptsToU128 addr q v =
      (X86.ptsToU64 addr q (v.extractLsb' 0 64) ∗ X86.ptsToU64 (addr + 8#64) q (v.extractLsb' 64 64)) := by
  have h16le64 : 16 ≤ 2 ^ 64 :=
    Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 64))
  have hlen8 : ∀ x : BitVec 64, (AsmCore.leBytes64 x).length = 8 := fun _ => rfl
  unfold X86.ptsToU128 X86.ptsToU64 AsmCore.leBytes128
  rw [X86.ptsTo_append (by rw [hlen8, hlen8]; exact h16le64), hlen8]

private theorem leBytes128_len_ext (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl

private theorem le16_pow64_ext : 16 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 64))

private theorem mem_write_pure_obligations_ext {s : X86.State} {nextPc addr : BitVec 64}
    {rb' : X86Regs} {bs : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hreg : X86Regs.ofState s = rb')
    (hlen : bs.length ≤ 2 ^ 64) :
    let res := EvalResult.pure ((s.setMem (s.mem.writeBytes addr bs)).setRip nextPc)
    res.state.status = .Running ∧ res.state.rip = nextPc ∧
    X86Regs.ofState res.state = rb' ∧
    (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
    (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
    (∀ (i : Nat) (hi : i < bs.length),
      res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < bs.length → res.state.mem.cells a = s.mem.cells a) ∧
    res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
    res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none :=
  ⟨hrun, rfl, hreg, fun a => X86.mem_writeBytes_perm s.mem addr bs a,
   fun a => X86.mem_writeBytes_anon s.mem addr bs a,
   X86.mem_writeBytes_in s.mem addr bs hlen,
   fun _ hout => X86.mem_writeBytes_cells_out s.mem addr bs hlen hout,
   rfl, rfl, rfl, rfl, rfl⟩

theorem step_movups_mem128_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs} {vOld : BitVec 128}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.mem (baseDispAddr base disp)) (.xmm src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v := rb.readXmm src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU128 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU128 addr .full v) := by
  intro addr v
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb := rb) (rb' := rb)
      (bsOld := AsmCore.leBytes128 vOld) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by rw [leBytes128_len_ext, leBytes128_len_ext])
      fun s hrun hrip hrb hWr _ _ => ?_)
  have hsrc : s.readXmm src = v := by
    have := congrArg (fun r : X86Regs => r.readXmm src) hrb
    exact this
  rw [leBytes128_len_ext] at hWr
  have haddrS : evalAddr s (baseDispAddr base disp) bs.length = addr := by
    have hreg : s.readReg64 base = rb.readReg64 base := by
      have := congrArg (fun r : X86Regs => r.readReg64 base) hrb; exact this
    dsimp only [evalAddr, evalEffectiveOffset, baseDispAddr, addr]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hreg]
  have hres : X86.execInstPure (.sseMove128 .movups (.mem (baseDispAddr base disp)) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes128 v))).setRip
        (pc + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [hsrc, haddrS, hWr, hrip]
    have hnotal : (SseMoveKind.movups == .movaps || SseMoveKind.movups == .movdqa) = false := by decide
    simp only [hnotal, Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
      X86.mem_write128_eq_writeBytes]
  dsimp only; rw [hres]
  exact mem_write_pure_obligations_ext hrun hrb (by rw [leBytes128_len_ext]; exact le16_pow64_ext)

theorem step_movups_mem128_u64x2 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs} {v0Old v1Old v0New v1New : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hLo : (rb.readXmm src).extractLsb' 0 64 = v0New)
    (hHi : (rb.readXmm src).extractLsb' 64 64 = v1New) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full v0Old ∗ X86.ptsToU64 (addr + 8#64) .full v1Old)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full v0New ∗ X86.ptsToU64 (addr + 8#64) .full v1New) := by
  intro addr
  have hOldLo : (v1Old ++ v0Old).extractLsb' 0 64 = v0Old := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      Nat.zero_add, ↓reduceIte]
  have hOldHi : (v1Old ++ v0Old).extractLsb' 64 64 = v1Old := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  have hstep := step_movups_mem128_ptsTo (rb := rb) (vOld := v1Old ++ v0Old) hNoExt hpos hle15 hdec
  dsimp only at hstep
  rw [ptsToU128_iff_ptsToU64x2, hOldLo, hOldHi, ptsToU128_iff_ptsToU64x2, hLo, hHi] at hstep
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

theorem step_cmp_mem32_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (computeSub .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr q v) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = v := mem_read32_of_leBytes32_ext hRdBs
  have hres : X86.execInstPure (.alu .cmp .D32 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hRd4
    have hVal' : s.mem.read32 (s.readReg64 base + disp) = v := hVal
    rw [hRd4', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, EvalResult.pure]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_mem8_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (computeSub .B8 (v.zeroExtend 64) (imm &&& 0xff#64) false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [v])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsTo addr q [v]) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero_ext)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q)
      (memBs := [v]) (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd1 : s.mem.canRead addr 1 = true := hRd
  have hVal : s.mem.read8 addr = v := by
    have := hRdBs 0 (by simp)
    simpa [BitVec.add_zero] using this
  have hres : X86.execInstPure (.alu .cmp .B8 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd1' : s.mem.canRead (s.readReg64 base + disp) 1 = true := hRd1
    have hVal' : s.mem.read8 (s.readReg64 base + disp) = v := hVal
    rw [hRd1', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, EvalResult.pure]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_sbb_reg64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sbb .Q64 (.reg r) (.reg r), bs.length)) :
    let res := (computeSub .Q64 (rb.readReg64 r) (rb.readReg64 r) rb.rflags.cf rb.rflags.df).1
    let rf := (computeSub .Q64 (rb.readReg64 r) (rb.readReg64 r) rb.rflags.cf rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 r res).setRFlags rf) hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.alu .sbb .Q64 (.reg r) (.reg r)) bs.length s =
      EvalResult.pure (((s.writeReg64 r res).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_or_mem64_reg64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {oldVal : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let newVal := oldVal ||| rb.readReg64 src
    let rf := (computeLogicFlags .Q64 newVal rb.rflags.df).1
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗ X86.regsOwn rb') ∗
        X86.ptsToU64 addr .full newVal) := by
  intro addr newVal rf
  refine X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
    (addr := addr) (rb' := rb.setRFlags rf)
    (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 newVal)
    (ug := 0#16) (uf := { af := true })
    hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr hRd hRdBs => ?_
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = oldVal := mem_read64_of_leBytes64_ext hRdBs
  have hmask : newVal &&& opSizeMask .Q64 = newVal := by
    change newVal &&& BitVec.allOnes 64 = newVal; exact BitVec.and_allOnes
  have hres : X86.execInstPure (.alu .or .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      { state := (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRFlags rf).setRip
          (s.rip + BitVec.ofNat 64 bs.length))
        undefFlags := (computeLogicFlags .Q64 newVal s.rflags.df).2 } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hRd8
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    have hVal' : s.mem.read64 (s.readReg64 base + disp) = oldVal := hVal
    have hmask' : (oldVal ||| s.readReg64 src) &&& opSizeMask .Q64 = newVal := hmask
    rw [hRd8', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmask', hWr8',
      X86.mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_and_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg8} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .B8 (.reg8 r) (.imm imm), bs.length)) :
    let v := ((rb.readReg8 r).zeroExtend 64 &&& (imm &&& 0xff#64)) &&& 0xff#64
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg8 r (v.truncate 8)).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v rf
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg8 r (v.truncate 8)).setRFlags rf)
    (ug := 0#16) (uf := { af := true })
    hNoExt hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : X86.execInstPure (.alu .and .B8 (.reg8 r) (.imm imm)) bs.length s =
      { state := (((s.writeReg8 r (v.truncate 8)).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length))
        undefFlags := (computeLogicFlags .B8 v s.rflags.df).2 } := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      opSizeMask]
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end VerifiedLibraries.RustStdX86.Helpers
