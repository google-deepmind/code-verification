/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.Pure

/-!
# `frc_streq` Proof (`VerifiedLibraries.FrcCli.Proofs.Streq`)

Verifies `frc_streqAtom` (`0x34` bytes, `stackNeed = 0`) comparing two NUL-terminated C strings
`ptsTo rb.x0 dq1 (s1 ++ [0#8])` and `ptsTo rb.x1 dq2 (s2 ++ [0#8])` (`0#8 ∉ s1`, `0#8 ∉ s2`),
returning `1#64` (`w0 = 1#32`) iff `s1 = s2` and `0#64` (`w0 = 0#32`) otherwise.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

/-- AAPCS64 contract for `frc_streq(a, b)` (`stackNeed = 0`). -/
def frcStreqSpec (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ s1.length + 1 ≤ 2 ^ 64 ∧ s2.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = if s1 = s2 then 1#64 else 0#64⌝ ∗
    ptsTo rb.x0 dq1 (s1 ++ [0#8]) ∗
    ptsTo rb.x1 dq2 (s2 ++ [0#8])

theorem frcStreqSpec_frameX16 (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    (frcStreqSpec dq1 dq2 s1 s2).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem frcStreqSpec_frameX30 (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    (frcStreqSpec dq1 dq2 s1 s2).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private theorem ptsTo_cons_eq (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8)
    (rest : List (BitVec 8)) (h : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest) := by
  have h1 : ([b] : List (BitVec 8)).length + rest.length ≤ 2 ^ 64 := by
    simp only [List.length_singleton]; omega
  simpa using ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := rest) h1

private theorem zext_eq_iff (w : Nat) (hw : 8 ≤ w) (b1 b2 : BitVec 8) :
    b1.zeroExtend w = b2.zeroExtend w ↔ b1 = b2 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at hnat
    have hpow : 256 ≤ 2 ^ w := by
      have : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      omega
    have h1 : b1.toNat < 256 := b1.isLt
    have h2 : b2.toNat < 256 := b2.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact hnat
  · rintro rfl; rfl

private theorem zext32_bne_eq (b1 b2 : BitVec 8) :
    (b1.zeroExtend 32 != b2.zeroExtend 32) = (b1 != b2) := by
  cases hb : (b1 != b2)
  · rw [bne_eq_false_iff_eq] at hb ⊢
    exact congrArg (BitVec.zeroExtend 32) hb
  · rw [bne_iff_ne] at hb ⊢
    exact fun h => hb ((zext_eq_iff 32 (by decide) b1 b2).mp h)

private theorem zext64_beq_zero (b : BitVec 8) :
    (b.zeroExtend 64 == 0#64) = (b == 0#8) := by
  have h0 : (0#8 : BitVec 8).zeroExtend 64 = 0#64 := rfl
  rw [← h0]
  cases hb : (b == 0#8)
  · rw [beq_eq_false_iff_ne] at hb ⊢
    exact fun h => hb ((zext_eq_iff 64 (by decide) b 0#8).mp h)
  · rw [beq_iff_eq] at hb ⊢
    exact congrArg (BitVec.zeroExtend 64) hb

private theorem zext64_bne_zero_of_ne (b : BitVec 8) (hb : b ≠ 0#8) :
    (b.zeroExtend 64 != 0#64) = true := by
  rw [bne_iff_ne]
  intro h
  exact hb ((zext_eq_iff 64 (by decide) b 0#8).mp h)

private theorem cset_eq_byte_val (b1 b2 : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (b1.zeroExtend 32 != b2.zeroExtend 32) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
    (if b1 == b2 then 1#64 else 0#64) := by
  rw [zext32_bne_eq]
  cases hb : (b1 == b2)
  · have hne : (b1 != b2) = true := by simp [bne, hb]
    rw [hne]; decide
  · have hne : (b1 != b2) = false := by simp [bne, hb]
    rw [hne]; decide

private def streqTailRes (b : BitVec 8) (s2 : List (BitVec 8)) : BitVec 64 :=
  match s2 with
  | [] => if b == 0#8 then 1#64 else 0#64
  | c :: _ => if b == c then 1#64 else 0#64

private theorem cs_step {rb0 rb rb' : MachineRegs}
    (hcs : CalleeSavedPreserved rb0 rb)
    (h19 : rb'.x19 = rb.x19 := by rfl) (h20 : rb'.x20 = rb.x20 := by rfl)
    (h21 : rb'.x21 = rb.x21 := by rfl) (h22 : rb'.x22 = rb.x22 := by rfl)
    (h23 : rb'.x23 = rb.x23 := by rfl) (h24 : rb'.x24 = rb.x24 := by rfl)
    (h25 : rb'.x25 = rb.x25 := by rfl) (h26 : rb'.x26 = rb.x26 := by rfl)
    (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (h29 : rb'.x29 = rb.x29 := by rfl) (hsp : rb'.sp = rb.sp := by rfl)
    (hd8 : rb'.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl)
    (hd9 : rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hd10 : rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hd11 : rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hd12 : rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hd13 : rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hd14 : rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hd15 : rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    CalleeSavedPreserved rb0 rb' :=
  ⟨h19.trans hcs.x19_eq, h20.trans hcs.x20_eq, h21.trans hcs.x21_eq, h22.trans hcs.x22_eq,
   h23.trans hcs.x23_eq, h24.trans hcs.x24_eq, h25.trans hcs.x25_eq, h26.trans hcs.x26_eq,
   h27.trans hcs.x27_eq, h28.trans hcs.x28_eq, h29.trans hcs.x29_eq, hsp.trans hcs.sp_eq,
   hd8.trans hcs.d8_eq, hd9.trans hcs.d9_eq, hd10.trans hcs.d10_eq, hd11.trans hcs.d11_eq,
   hd12.trans hcs.d12_eq, hd13.trans hcs.d13_eq, hd14.trans hcs.d14_eq, hd15.trans hcs.d15_eq⟩

/-- Tail at `+0x24..+0x30`: `ldrb w9, [x1]; cmp w8, w9; cset w0, eq; ret`. -/
private theorem streq_tail_at_0x24
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp)
    (rb0 rb : MachineRegs) (b : BitVec 8) (p2 : BitVec 64) (dq2 : Dfrac)
    (s2 : List (BitVec 8))
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hcs : CalleeSavedPreserved rb0 rb) (hx30 : rb.x30 = rb0.x30)
    (hx8 : rb.x8 = b.zeroExtend 64) (hx1 : rb.x1 = p2)
    (hlen2 : s2.length + 1 ≤ 2 ^ 64)
    (Q : MachineRegs → SepProp)
    (hpost : ∀ rb' : MachineRegs,
      rb'.x0 = streqTailRes b s2 →
      (ptsTo p2 dq2 (s2 ++ [0#8]) ∗ R) ⊢ Q rb') :
    Reaches onExit (pl.atomAddr frc_streqAtom.id + 0x24#64)
      (CodeAtomLoaded frc_streqAtom pl ∗ regsOwn rb ∗ ptsTo p2 dq2 (s2 ++ [0#8]) ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ Q rb') := by
  have hrb : rb = { rb with x8 := b.zeroExtend 64, x1 := p2, x30 := rb0.x30, sp := rb0.sp } := by
    rw [Carbon.MachineRegs.eta_eq rb, hx8, hx1, hx30, hcs.sp_eq]
  have hcs' : CalleeSavedPreserved rb0
      { rb with x8 := b.zeroExtend 64, x1 := p2, x30 := rb0.x30, sp := rb0.sp } := hrb ▸ hcs
  rw [hrb]
  cases s2 with
  | nil =>
    simp only [List.nil_append] at hpost ⊢
    sym_steps 3
    sym_ret
    have hx0_eq :
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (b.zeroExtend 32 != BitVec.truncate 32 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
        streqTailRes b [] := by
      have h0 : BitVec.truncate 32 0#64 = (0#8 : BitVec 8).zeroExtend 32 := rfl
      rw [h0]
      exact cset_eq_byte_val b 0#8
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (hpost _ hx0_eq)
    sep_cancel
  | cons c s2' =>
    have hsplit : ptsTo p2 dq2 ((c :: s2') ++ [0#8]) =
        (ptsTo p2 dq2 [c] ∗ ptsTo (p2 + 1#64) dq2 (s2' ++ [0#8])) := by
      simp only [List.cons_append]
      exact ptsTo_cons_eq p2 dq2 c (s2' ++ [0#8])
        (by simp only [List.length_cons, List.length_append] at hlen2 ⊢; omega)
    rw [hsplit]
    sym_steps 3
    sym_ret
    have hx0_eq :
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (b.zeroExtend 32 != c.zeroExtend 32) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
        streqTailRes b (c :: s2') :=
      cset_eq_byte_val b c
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (hpost _ hx0_eq)
    rw [hsplit]
    sep_cancel

/-- Loop at `+0x0c..+0x20`: compares `b :: s1` against `s2` with `b ≠ 0#8` already loaded in `w8`,
    `p1` (`x9`) pointing at `s1 ++ [0#8]`, and `p2` (`x1`) pointing at `s2 ++ [0#8]`. -/
private theorem streq_loop_at_0x0c
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (dq1 dq2 : Dfrac)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (s1 : List (BitVec 8)) (b : BitVec 8) (s2 : List (BitVec 8))
      (p1 p2 : BitVec 64) (rb : MachineRegs) (R : SepProp) (Q : MachineRegs → SepProp),
      b ≠ 0#8 →
      0#8 ∉ s1 → 0#8 ∉ s2 →
      s1.length + 1 ≤ 2 ^ 64 → s2.length + 1 ≤ 2 ^ 64 →
      CalleeSavedPreserved rb0 rb → rb.x30 = rb0.x30 →
      rb.x8 = b.zeroExtend 64 → rb.x9 = p1 → rb.x1 = p2 →
      (∀ rb' : MachineRegs,
        rb'.x0 = (if b :: s1 = s2 then 1#64 else 0#64) →
        (ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]) ∗ R) ⊢ Q rb') →
      Reaches onExit (pl.atomAddr frc_streqAtom.id + 0x0c#64)
        (CodeAtomLoaded frc_streqAtom pl ∗ regsOwn rb ∗
          ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8]) ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ Q rb') := by
  intro s1
  induction s1 with
  | nil =>
    intro b s2 p1 p2 rb R Q hb_ne _ hnn2 _ hlen2 hcs hx30 hx8 hx9 hx1 hpost
    simp only [List.nil_append] at hpost ⊢
    have hrb : rb = { rb with x8 := b.zeroExtend 64, x9 := p1, x1 := p2, x30 := rb0.x30, sp := rb0.sp } := by
      rw [Carbon.MachineRegs.eta_eq rb, hx8, hx9, hx1, hx30, hcs.sp_eq]
    have hcs' : CalleeSavedPreserved rb0
        { rb with x8 := b.zeroExtend 64, x9 := p1, x1 := p2, x30 := rb0.x30, sp := rb0.sp } := hrb ▸ hcs
    rw [hrb]
    cases s2 with
    | nil =>
      simp only [List.nil_append]
      sym_steps 2
      sym_branch hne
      · apply with_cur_regs; intro rb_cur
        refine Reaches.mono_pre (by sep_perm)
          (streq_tail_at_0x24 onExit pl (ptsTo p1 dq1 [0#8] ∗ R) rb0 rb_cur b p2 dq2 [] hsp0
            (cs_step hcs') rfl rfl rfl hlen2 Q fun rb' hx0' => ?_)
        dsimp only [streqTailRes] at hx0'
        rw [beq_eq_false_iff_ne.mpr hb_ne] at hx0'
        refine Entails.trans (by sep_perm) (hpost rb' ?_)
        simpa using hx0'
      · have h0 : BitVec.truncate 32 0#64 = (0#8 : BitVec 8).zeroExtend 32 := rfl
        rw [h0, zext32_bne_eq, bne_eq_false_iff_eq] at hne
        exact absurd hne hb_ne
    | cons c s2' =>
      have hc_ne : c ≠ 0#8 := fun h => hnn2 (h ▸ List.mem_cons_self ..)
      have hnn2' : 0#8 ∉ s2' := fun h => hnn2 (List.mem_cons_of_mem c h)
      have hlen2' : s2'.length + 1 ≤ 2 ^ 64 := by simp only [List.length_cons] at hlen2; omega
      have hsplit2 : ptsTo p2 dq2 ((c :: s2') ++ [0#8]) =
          (ptsTo p2 dq2 [c] ∗ ptsTo (p2 + 1#64) dq2 (s2' ++ [0#8])) := by
        simp only [List.cons_append]
        exact ptsTo_cons_eq p2 dq2 c (s2' ++ [0#8]) (by simp only [List.length_append]; omega)
      rw [hsplit2]
      sym_steps 2
      sym_branch hne
      · rw [zext32_bne_eq, bne_iff_ne] at hne
        apply with_cur_regs; intro rb_cur
        refine Reaches.mono_pre (by rw [hsplit2]; sep_perm)
          (streq_tail_at_0x24 onExit pl (ptsTo p1 dq1 [0#8] ∗ R) rb0 rb_cur b p2 dq2 (c :: s2') hsp0
            (cs_step hcs') rfl rfl rfl hlen2 Q fun rb' hx0' => ?_)
        dsimp only [streqTailRes] at hx0'
        rw [beq_eq_false_iff_ne.mpr hne] at hx0'
        refine Entails.trans (by sep_perm) (hpost rb' ?_)
        simp only [List.cons.injEq, hne, false_and, ↓reduceIte]
        exact hx0'
      · rw [zext32_bne_eq, bne_eq_false_iff_eq] at hne
        subst hne
        sym_steps 3
        apply with_cur_regs; intro rb_cur
        refine Reaches.mono_pre (by sep_perm)
          (streq_tail_at_0x24 onExit pl (ptsTo p1 dq1 [0#8] ∗ ptsTo p2 dq2 [b] ∗ R)
            rb0 rb_cur 0#8 (p2 + 1#64) dq2 s2' hsp0
            (cs_step hcs') rfl rfl rfl hlen2' Q fun rb' hx0' => ?_)
        have hrecomb :
            (ptsTo (p2 + 1#64) dq2 (s2' ++ [0#8]) ∗
              (ptsTo p1 dq1 [0#8] ∗ ptsTo p2 dq2 [b] ∗ R)) ⊢
            (ptsTo p1 dq1 [0#8] ∗ ptsTo p2 dq2 ((b :: s2') ++ [0#8]) ∗ R) := by
          rw [hsplit2]; sep_perm
        refine Entails.trans hrecomb (hpost rb' ?_)
        cases s2' with
        | nil => simpa [streqTailRes] using hx0'
        | cons d s2'' =>
          have hd_ne : d ≠ 0#8 := fun h => hnn2' (h ▸ List.mem_cons_self ..)
          have h0d : (0#8 == d) = false := beq_eq_false_iff_ne.mpr (Ne.symm hd_ne)
          dsimp only [streqTailRes] at hx0'
          rw [h0d] at hx0'
          simpa using hx0'
  | cons b' s1' ih =>
    intro b s2 p1 p2 rb R Q hb_ne hnn1 hnn2 hlen1 hlen2 hcs hx30 hx8 hx9 hx1 hpost
    have hb'_ne : b' ≠ 0#8 := fun h => hnn1 (h ▸ List.mem_cons_self ..)
    have hnn1' : 0#8 ∉ s1' := fun h => hnn1 (List.mem_cons_of_mem b' h)
    have hlen1' : s1'.length + 1 ≤ 2 ^ 64 := by simp only [List.length_cons] at hlen1; omega
    have hrb : rb = { rb with x8 := b.zeroExtend 64, x9 := p1, x1 := p2, x30 := rb0.x30, sp := rb0.sp } := by
      rw [Carbon.MachineRegs.eta_eq rb, hx8, hx9, hx1, hx30, hcs.sp_eq]
    have hcs' : CalleeSavedPreserved rb0
        { rb with x8 := b.zeroExtend 64, x9 := p1, x1 := p2, x30 := rb0.x30, sp := rb0.sp } := hrb ▸ hcs
    rw [hrb]
    cases s2 with
    | nil =>
      simp only [List.nil_append]
      sym_steps 2
      sym_branch hne
      · apply with_cur_regs; intro rb_cur
        refine Reaches.mono_pre (by sep_perm)
          (streq_tail_at_0x24 onExit pl (ptsTo p1 dq1 ((b' :: s1') ++ [0#8]) ∗ R) rb0 rb_cur b p2 dq2 [] hsp0
            (cs_step hcs') rfl rfl rfl hlen2 Q fun rb' hx0' => ?_)
        dsimp only [streqTailRes] at hx0'
        rw [beq_eq_false_iff_ne.mpr hb_ne] at hx0'
        refine Entails.trans (by sep_perm) (hpost rb' ?_)
        simpa using hx0'
      · have h0 : BitVec.truncate 32 0#64 = (0#8 : BitVec 8).zeroExtend 32 := rfl
        rw [h0, zext32_bne_eq, bne_eq_false_iff_eq] at hne
        exact absurd hne hb_ne
    | cons c s2' =>
      have hc_ne : c ≠ 0#8 := fun h => hnn2 (h ▸ List.mem_cons_self ..)
      have hnn2' : 0#8 ∉ s2' := fun h => hnn2 (List.mem_cons_of_mem c h)
      have hlen2' : s2'.length + 1 ≤ 2 ^ 64 := by simp only [List.length_cons] at hlen2; omega
      have hsplit1 : ptsTo p1 dq1 ((b' :: s1') ++ [0#8]) =
          (ptsTo p1 dq1 [b'] ∗ ptsTo (p1 + 1#64) dq1 (s1' ++ [0#8])) := by
        simp only [List.cons_append]
        exact ptsTo_cons_eq p1 dq1 b' (s1' ++ [0#8]) (by simp only [List.length_append]; omega)
      have hsplit2 : ptsTo p2 dq2 ((c :: s2') ++ [0#8]) =
          (ptsTo p2 dq2 [c] ∗ ptsTo (p2 + 1#64) dq2 (s2' ++ [0#8])) := by
        simp only [List.cons_append]
        exact ptsTo_cons_eq p2 dq2 c (s2' ++ [0#8]) (by simp only [List.length_append]; omega)
      rw [hsplit2]
      sym_steps 2
      sym_branch hne
      · rw [zext32_bne_eq, bne_iff_ne] at hne
        apply with_cur_regs; intro rb_cur
        refine Reaches.mono_pre (by rw [hsplit2]; sep_perm)
          (streq_tail_at_0x24 onExit pl (ptsTo p1 dq1 ((b' :: s1') ++ [0#8]) ∗ R) rb0 rb_cur b p2 dq2 (c :: s2') hsp0
            (cs_step hcs') rfl rfl rfl hlen2 Q fun rb' hx0' => ?_)
        dsimp only [streqTailRes] at hx0'
        rw [beq_eq_false_iff_ne.mpr hne] at hx0'
        refine Entails.trans (by sep_perm) (hpost rb' ?_)
        simp only [List.cons.injEq, hne, false_and, ↓reduceIte]
        exact hx0'
      · rw [zext32_bne_eq, bne_eq_false_iff_eq] at hne
        subst hne
        rw [hsplit1]
        sym_steps 2
        sym_branch hnz
        · apply with_cur_regs; intro rb_cur
          refine Reaches.mono_pre (by sep_perm)
            (ih b' s2' (p1 + 1#64) (p2 + 1#64) rb_cur (ptsTo p1 dq1 [b'] ∗ ptsTo p2 dq2 [b] ∗ R) Q
              hb'_ne hnn1' hnn2' hlen1' hlen2'
              (cs_step hcs') rfl rfl rfl rfl fun rb' hx0' => ?_)
          have hrecomb :
              (ptsTo (p1 + 1#64) dq1 (s1' ++ [0#8]) ∗ ptsTo (p2 + 1#64) dq2 (s2' ++ [0#8]) ∗
                (ptsTo p1 dq1 [b'] ∗ ptsTo p2 dq2 [b] ∗ R)) ⊢
              (ptsTo p1 dq1 ((b' :: s1') ++ [0#8]) ∗ ptsTo p2 dq2 ((b :: s2') ++ [0#8]) ∗ R) := by
            rw [hsplit1, hsplit2]; sep_perm
          refine Entails.trans hrecomb (hpost rb' ?_)
          simpa using hx0'
        · exact absurd (zext64_bne_zero_of_ne b' hb'_ne) (by simp [hnz])

/-- `frc_streqAtom` satisfies `frcStreqSpec` (`stackNeed = 0`). -/
theorem frc_streq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr frc_streqAtom.id)
      (CodeAtomLoaded frc_streqAtom pl) (frcStreqSpec dq1 dq2 s1 s2) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcStreqSpec]
  apply Reaches.assert_pure
    (φ := 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ s1.length + 1 ≤ 2 ^ 64 ∧ s2.length + 1 ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hnn1, hnn2, hlen1, hlen2⟩
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases s1 with
  | nil =>
    simp only [List.nil_append]
    sym_step
    sym_branch hz
    · apply with_cur_regs; intro rb_cur
      refine Reaches.mono_pre (by sep_cancel)
        (streq_tail_at_0x24 onExit pl (StackBelow rb0.sp 0 ∗ ptsTo rb0.x0 dq1 [0#8])
          rb0 rb_cur 0#8 rb0.x1 dq2 s2 hsp0
          (cs_step hcs0) rfl rfl rfl hlen2 _ fun rb' hx0' => ?_)
      have hx0_eq : rb'.x0 = (if ([] : List (BitVec 8)) = s2 then 1#64 else 0#64) := by
        cases s2 with
        | nil => simpa [streqTailRes] using hx0'
        | cons c s2' =>
          have hc_ne : c ≠ 0#8 := fun h => hnn2 (h ▸ List.mem_cons_self ..)
          have h0c : (0#8 == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hc_ne)
          dsimp only [streqTailRes] at hx0'
          rw [h0c] at hx0'
          simpa using hx0'
      refine Entails.trans ?_
        (sepConj_mono_right _ (pure_sepConj_intro_left hx0_eq Entails.rfl))
      sep_cancel
  | cons b s1' =>
    have hb_ne : b ≠ 0#8 := fun h => hnn1 (h ▸ List.mem_cons_self ..)
    have hnn1' : 0#8 ∉ s1' := fun h => hnn1 (List.mem_cons_of_mem b h)
    have hlen1' : s1'.length + 1 ≤ 2 ^ 64 := by simp only [List.length_cons] at hlen1; omega
    have hsplit1 : ptsTo rb0.x0 dq1 ((b :: s1') ++ [0#8]) =
        (ptsTo rb0.x0 dq1 [b] ∗ ptsTo (rb0.x0 + 1#64) dq1 (s1' ++ [0#8])) := by
      simp only [List.cons_append]
      exact ptsTo_cons_eq rb0.x0 dq1 b (s1' ++ [0#8]) (by simp only [List.length_append]; omega)
    rw [hsplit1]
    sym_step
    sym_branch hz
    · rw [zext64_beq_zero, beq_iff_eq] at hz
      exact absurd hz hb_ne
    · sym_step
      apply with_cur_regs; intro rb_cur
      refine Reaches.mono_pre (by sep_cancel)
        (streq_loop_at_0x0c onExit pl dq1 dq2 rb0 hsp0 s1' b s2 (rb0.x0 + 1#64) rb0.x1 rb_cur
          (StackBelow rb0.sp 0 ∗ ptsTo rb0.x0 dq1 [b]) _
          hb_ne hnn1' hnn2 hlen1' hlen2
          (cs_step hcs0) rfl rfl rfl rfl fun rb' hx0' => ?_)
      refine Entails.trans ?_
        (sepConj_mono_right _ (pure_sepConj_intro_left hx0' Entails.rfl))
      sep_cancel

end VerifiedLibraries.FrcCli

end
