/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.Shared.Interfaces
public import CaseStudies.Ryu.Generated.RyuCliMainAtoms

/-!
# CLI Driver `main` Machine-Code Proof (`CaseStudies.Ryu.Proofs.CliMain`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `RyuCliMainPlacement`: placement-generic symbol and direct-call (non-veneer) assumptions for
    `mainAtom` (`read`, `ryu_format_f64`, `ryu_format_f32`, `write`).
  - `main_atom_ok`: `AbiCallOk` proof for `mainAtom` against `ryuCliMainSpec`, abstract over
    `MuslStdioIface` and `RyuEntryIface`.
  - `main_sym_ok`: `@[fn_spec "main"]` symbol contract derived via `#derive_fn_specs`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

/-! ## 1. Placement Assumptions -/

/-- Link-placement obligations for `main` (`mainAtom`): symbol binding and direct-call
    (non-veneer) `.call26` sites for `read`, `ryu_format_f64`, `ryu_format_f32`, and `write`. -/
structure RyuCliMainPlacement (pl : LinkPlacement) : Prop where
  sym_main      : pl.symAddr "main" = pl.atomAddr mainAtom.id := by rfl
  ven_read_tag  : pl.veneerAt mainAtom.id 0x3c = none := by rfl
  ven_read_f32  : pl.veneerAt mainAtom.id 0x74 = none := by rfl
  ven_read_f64  : pl.veneerAt mainAtom.id 0xa0 = none := by rfl
  ven_fmt_f64   : pl.veneerAt mainAtom.id 0xbc = none := by rfl
  ven_fmt_f32   : pl.veneerAt mainAtom.id 0xcc = none := by rfl
  ven_write_str : pl.veneerAt mainAtom.id 0xf0 = none := by rfl
  ven_write_nl  : pl.veneerAt mainAtom.id 0x114 = none := by rfl

/-! ## 2. BitVec, Stream, & Stack-Frame Helpers -/

private theorem sp_sub_112_mod16 {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hbound : 112 ≤ sp.toNat) :
    (sp - 112#64).toNat % 16 = 0 := by
  have h : (sp - 112#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
  omega

private theorem sp_sub_112_aligned {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hbound : 112 ≤ sp.toNat) :
    ((sp - 112#64) &&& 0b1111#64 == 0#64) = true := by
  have hmod : (sp - 112#64).toNat % 16 = 0 := sp_sub_112_mod16 hsp hbound
  rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
  have h15 : (0b1111#64).toNat = 15 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod _ 4]; simp; omega

private theorem sp_sub_112_buf_nowrap {sp : BitVec 64} (hbound : 112 ≤ sp.toNat) :
    (sp - 112#64).toNat + ryuBufferBytes ≤ 2 ^ 64 := by
  have h : (sp - 112#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
  have hlt := sp.isLt; dsimp [ryuBufferBytes]; omega

private theorem ofNat64_lt_syscallErrThreshold {n : Nat} (hle : n ≤ 24) :
    BitVec.ofNat 64 n < Pure.syscallErrThreshold := by
  change (BitVec.ofNat 64 n).toNat < Pure.syscallErrThreshold.toNat
  simp [Pure.syscallErrThreshold]; omega

private theorem sub_ofNat64_eq {m k : Nat} (hle : k ≤ m) (hm : m ≤ 24) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 k = BitVec.ofNat 64 (m - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp; omega

private theorem sub_ofNat64_toNat {m k : Nat} (hle : k ≤ m) (hm : m ≤ 24) :
    (BitVec.ofNat 64 m - BitVec.ofNat 64 k).toNat = m - k := by
  rw [sub_ofNat64_eq hle hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem sub_ofNat64_ne_zero {m k : Nat} (hlt : k < m) (hm : m ≤ 24) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 k ≠ 0#64 := by
  rw [sub_ofNat64_eq (by omega) hm]
  intro h; have := congrArg BitVec.toNat h; simp at this; omega

private theorem zero_slt_ofNat64_true {n : Nat} (hpos : 1 ≤ n) (hle : n ≤ 24) :
    BitVec.slt 0#64 (BitVec.ofNat 64 n) = true := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]; split <;> split <;> omega

private theorem ofNat64_le_zero_false {n : Nat} (hpos : 1 ≤ n) (hle : n ≤ 24) :
    decide (BitVec.ofNat 64 n ≤ 0#64) = false := by
  simp only [decide_eq_false_iff_not, BitVec.le_def]; simp; omega

private theorem ofNat64_ult_ofNat64_false {k m : Nat} (hle : k ≤ m) (hm : m ≤ 24) :
    decide (BitVec.ofNat 64 m < BitVec.ofNat 64 k) = false := by
  simp only [decide_eq_false_iff_not, BitVec.lt_def]; simp; omega

private theorem zext64_trunc32_1_toNat :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := by decide

private theorem word64OfBytesLE_eq_u64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 =
      u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7 := by
  change (b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0) =
    b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [show i < 8 + 8 + 8 + 8 by omega, ite_true]
    by_cases h8 : i < 8
    · simp only [h8, ite_true]
    · by_cases h16 : i < 16
      · simp only [h8, ite_false, show i - 8 < 8 by omega, ite_true]
      · by_cases h24 : i < 24
        · simp only [h8, show ¬i - 8 < 8 by omega, ite_false, show i - 8 - 8 < 8 by omega, ite_true]
        · simp only [h8, show ¬i - 8 < 8 by omega, show ¬i - 8 - 8 < 8 by omega, ite_false,
            show i - 8 - 8 - 8 < 8 by omega, ite_true]
  · simp only [show ¬i < 8 + 8 + 8 + 8 by omega, show ¬i < 8 by omega, show ¬i - 8 < 8 by omega,
      show ¬i - 8 - 8 < 8 by omega, show ¬i - 8 - 8 - 8 < 8 by omega, ite_false]
    by_cases h40 : i < 40
    · simp only [show i - (8 + 8 + 8 + 8) < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
        ite_true]
      exact congrArg b4.getLsbD (by omega)
    · by_cases h48 : i < 48
      · simp only [show ¬i - (8 + 8 + 8 + 8) < 8 by omega, show ¬i - 8 - 8 - 8 - 8 < 8 by omega,
          ite_false, show i - (8 + 8 + 8 + 8) - 8 < 8 by omega,
          show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, ite_true]
        exact congrArg b5.getLsbD (by omega)
      · by_cases h56 : i < 56
        · simp only [show ¬i - (8 + 8 + 8 + 8) < 8 by omega, show ¬i - 8 - 8 - 8 - 8 < 8 by omega,
            show ¬i - (8 + 8 + 8 + 8) - 8 < 8 by omega, show ¬i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
            ite_false, show i - (8 + 8 + 8 + 8) - 8 - 8 < 8 by omega,
            show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ite_true]
          exact congrArg b6.getLsbD (by omega)
        · simp only [show ¬i - (8 + 8 + 8 + 8) < 8 by omega, show ¬i - 8 - 8 - 8 - 8 < 8 by omega,
            show ¬i - (8 + 8 + 8 + 8) - 8 < 8 by omega, show ¬i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
            show ¬i - (8 + 8 + 8 + 8) - 8 - 8 < 8 by omega,
            show ¬i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ite_false]
          exact congrArg b7.getLsbD (by omega)

private theorem tag_cmp_eq_iff (tag c : BitVec 8) :
    ((BitVec.zeroExtend 32 tag) == (BitVec.zeroExtend 32 c)) = true ↔ tag = c := by
  constructor
  · intro h
    have h2 : (BitVec.zeroExtend 32 tag).toNat = (BitVec.zeroExtend 32 c).toNat :=
      congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp only [BitVec.toNat_setWidth] at h2
    have ht : tag.toNat < 2 ^ 32 := Nat.lt_trans tag.isLt (by decide)
    have hc : c.toNat < 2 ^ 32 := Nat.lt_trans c.isLt (by decide)
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hc] at h2
    exact BitVec.eq_of_toNat_eq h2
  · intro h; subst h; simp

private theorem evalRyuStream_d_cons (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8)
    (tail : List (BitVec 8)) :
    evalRyuStream (asciic!"d" :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail) =
      let (ok, outTail) := evalRyuStream tail
      (ok, render64 (u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7) ++ [asciic!"\n"] ++ outTail) := rfl

private theorem evalRyuStream_f_cons (b0 b1 b2 b3 : BitVec 8) (tail : List (BitVec 8)) :
    evalRyuStream (asciic!"f" :: b0 :: b1 :: b2 :: b3 :: tail) =
      let (ok, outTail) := evalRyuStream tail
      (ok, render32 (u32OfLeBytes b0 b1 b2 b3) ++ [asciic!"\n"] ++ outTail) := by
  conv => lhs; unfold evalRyuStream
  simp only [show (asciic!"f" = asciic!"d") = False by decide, ite_false, ite_true]

private theorem evalRyuStream_bad_tag {tag : BitVec 8} (hnd : tag ≠ asciic!"d")
    (hnf : tag ≠ asciic!"f") (rest : List (BitVec 8)) :
    evalRyuStream (tag :: rest) = (false, []) := by
  unfold evalRyuStream; simp [hnd, hnf]

private theorem evalRyuStream_d_short {rest : List (BitVec 8)} (h : rest.length < 8) :
    evalRyuStream (asciic!"d" :: rest) = (false, []) := by
  rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | (simp at h; omega)

private theorem evalRyuStream_f_short {rest : List (BitVec 8)} (h : rest.length < 4) :
    evalRyuStream (asciic!"f" :: rest) = (false, []) := by
  rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
  all_goals first
    | (simp at h; omega)
    | (conv => lhs; unfold evalRyuStream
       simp only [show (asciic!"f" = asciic!"d") = False by decide, ite_false, ite_true])

private theorem list_split8 {rest : List (BitVec 8)} (h : ¬ rest.length < 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 tail,
      rest = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail := by
  rcases rest with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, tail, rfl⟩ | (simp at h)

private theorem list_split4 {rest : List (BitVec 8)} (h : ¬ rest.length < 4) :
    ∃ b0 b1 b2 b3 tail, rest = b0 :: b1 :: b2 :: b3 :: tail := by
  rcases rest with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩⟩
  all_goals first | exact ⟨b0, b1, b2, b3, tail, rfl⟩ | (simp at h)

private theorem ptsToUninit_split_4_4 (a : BitVec 64) :
    ptsToUninit (a + 24#64) 8 =
      (ptsToUninit (a + 24#64) 4 ∗ ptsToUninit (a + 28#64) 4) := by
  rw [show (8 : Nat) = 4 + 4 by rfl, ptsToUninit_add (by omega)]
  have haddr : a + 24#64 + BitVec.ofNat 64 4 = a + 28#64 := by bv_omega
  rw [haddr]

private theorem ptsTo_reuninit_slice (addr : BitVec 64) (bs : List (BitVec 8)) (k n : Nat)
    (hlen : bs.length = k) (hle : k ≤ n) (hn : n ≤ 8) :
    (ptsTo addr .full bs ∗ ptsToUninit (addr + BitVec.ofNat 64 k) (n - k)) ⊢
      |==> ptsToUninit addr n := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full addr bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono; rw [hlen, ← ptsToUninit_add (by omega), Nat.add_sub_cancel' hle]; exact Entails.refl _

private theorem ptsTo_reuninit_4_of_8 (addr : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hlen : bs.length = k) (hle : k ≤ 4) :
    (ptsTo addr .full bs ∗ ptsToUninit (addr + BitVec.ofNat 64 k) (4 - k) ∗
      ptsToUninit (addr + 4#64) 4) ⊢
      |==> ptsToUninit addr 8 := by
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_reuninit_slice addr bs k 4 hlen hle (by omega))) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono; rw [← ptsToUninit_add (by omega)]; exact Entails.refl _

private structure SimdSaved (s0 s1 : SimdRegs) : Prop where
  d8  : s1.v8.truncate 64  = s0.v8.truncate 64  := by rfl
  d9  : s1.v9.truncate 64  = s0.v9.truncate 64  := by rfl
  d10 : s1.v10.truncate 64 = s0.v10.truncate 64 := by rfl
  d11 : s1.v11.truncate 64 = s0.v11.truncate 64 := by rfl
  d12 : s1.v12.truncate 64 = s0.v12.truncate 64 := by rfl
  d13 : s1.v13.truncate 64 = s0.v13.truncate 64 := by rfl
  d14 : s1.v14.truncate 64 = s0.v14.truncate 64 := by rfl
  d15 : s1.v15.truncate 64 = s0.v15.truncate 64 := by rfl

private theorem SimdSaved.of_cs {r1 r2 : MachineRegs} (h : CalleeSavedPreserved r1 r2) :
    SimdSaved r1.simd r2.simd :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩

private theorem SimdSaved.trans {s0 s1 s2 : SimdRegs}
    (h1 : SimdSaved s0 s1) (h2 : SimdSaved s1 s2) : SimdSaved s0 s2 :=
  ⟨h2.d8.trans h1.d8, h2.d9.trans h1.d9, h2.d10.trans h1.d10, h2.d11.trans h1.d11,
   h2.d12.trans h1.d12, h2.d13.trans h1.d13, h2.d14.trans h1.d14, h2.d15.trans h1.d15⟩

/-- Register invariant maintained throughout the `main` record loop. -/
private structure MainRegInv (rb0 rb : MachineRegs) : Prop where
  sp_eq  : rb.sp  = rb0.sp - 112#64
  x22_eq : rb.x22 = (rb0.sp - 112#64) + 24#64
  x23_eq : rb.x23 = 8#64
  x24_eq : rb.x24 = 4#64
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  x29_eq : rb.x29 = (rb0.sp - 112#64) + 32#64
  simd   : SimdSaved rb0.simd rb.simd

private theorem MainRegInv.step_cs {rb0 rb_call rb_ret : MachineRegs}
    (hcs : CalleeSavedPreserved rb_call rb_ret) (hsimd : SimdSaved rb0.simd rb_call.simd)
    (hsp : rb_call.sp = rb0.sp - 112#64 := by rfl)
    (hx22 : rb_call.x22 = (rb0.sp - 112#64) + 24#64 := by rfl)
    (hx23 : rb_call.x23 = 8#64 := by rfl) (hx24 : rb_call.x24 = 4#64 := by rfl)
    (hx26 : rb_call.x26 = rb0.x26 := by rfl) (hx27 : rb_call.x27 = rb0.x27 := by rfl)
    (hx28 : rb_call.x28 = rb0.x28 := by rfl)
    (hx29 : rb_call.x29 = (rb0.sp - 112#64) + 32#64 := by rfl) :
    MainRegInv rb0 rb_ret :=
  ⟨hcs.sp_eq.trans hsp, hcs.x22_eq.trans hx22, hcs.x23_eq.trans hx23, hcs.x24_eq.trans hx24,
   hcs.x26_eq.trans hx26, hcs.x27_eq.trans hx27, hcs.x28_eq.trans hx28, hcs.x29_eq.trans hx29,
   SimdSaved.trans hsimd (SimdSaved.of_cs hcs)⟩

/-- Static portions of `main`'s 112-byte stack frame (spilled callee-saved registers and padding). -/
private def mainSaveArea (sp' : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp' + 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 48#64) .full (leBytes64 rb0.x25) ∗
  ptsToUninit (sp' + 57#64) 3 ∗ ptsToUninit (sp' + 61#64) 3 ∗
  ptsTo (sp' + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp' + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp' + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private abbrev mainLoopFrame (rb0 : MachineRegs) (buf : List (BitVec 8)) : SepProp :=
  StackBelow (rb0.sp - 112#64) 96 ∗ ptsTo (rb0.sp - 112#64) .full buf ∗
  ptsToUninit ((rb0.sp - 112#64) + 24#64) 8 ∗ ptsTo ((rb0.sp - 112#64) + 56#64) .full [0x0a#8] ∗
  ptsToUninit ((rb0.sp - 112#64) + 60#64) 1 ∗ mainSaveArea (rb0.sp - 112#64) rb0

private abbrev mainExitPost (rb0 : MachineRegs) (retCode : BitVec 32)
    (outFinal : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp 208 ∗
      ∃ₛ rem'' : List (BitVec 8),
        ⌜rb'.x0.truncate 32 = retCode⌝ ∗ stdinStream rem'' ∗ stdoutStream outFinal

/-! ## 3. Shared Epilogue (`0x0124` / `0x0128 .. 0x0144`) -/

private theorem main_epilogue (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (rb0 rb : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat) (hinv : MainRegInv rb0 rb)
    (retCode : BitVec 32) (hx19 : rb.x19.truncate 32 = retCode)
    (buf : List (BitVec 8)) (hbuf : buf.length = ryuBufferBytes)
    (rem' outFinal : List (BitVec 8)) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x128#64)
      (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗
       regsOwn rb ∗ mainLoopFrame rb0 buf ∗ stdinStream rem' ∗ stdoutStream outFinal)
      (mainExitPost rb0 retCode outFinal) := by
  have hsp_mod := sp_sub_112_mod16 hsp hsp_bound
  have hsp_al := sp_sub_112_aligned hsp hsp_bound
  dsimp only [mainLoopFrame, mainSaveArea]; norm_regs; rw [hinv.sp_eq]
  sym_steps to 0x144
  stack_frame join (rb0.sp - 112#64)
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ rem')
  sep_frame

private theorem main_err_exit (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (rb0 rb : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat) (hinv : MainRegInv rb0 rb)
    (buf : List (BitVec 8)) (hbuf : buf.length = ryuBufferBytes)
    (rem' outFinal : List (BitVec 8)) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x124#64)
      (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗
       regsOwn rb ∗ mainLoopFrame rb0 buf ∗ stdinStream rem' ∗ stdoutStream outFinal)
      (mainExitPost rb0 1#32 outFinal) := by
  norm_regs; sym_steps to 0x128
  sym_generalize_regs rb1 keeping [sp, x19, x22, x23, x24, x26, x27, x28, x29,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre (by sep_perm)
    (main_epilogue onExit pl stdio ryu rb0 rb1 hsp hsp_bound ?_ 1#32 ?_ buf hbuf rem' outFinal)
  · cases hinv; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
  · simp [*]

/-! ## 4. Shared Post-Format Write & Loop Continuation (`0x00d0 .. 0x011c -> 0x0030`) -/

private theorem main_write_and_continue (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (hpl : RyuCliMainPlacement pl) (rb0 rb : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat) (hinv : MainRegInv rb0 rb)
    (ptr : BitVec 64) (dq : Dfrac) (rendered buf1 tail outBytes : List (BitVec 8))
    (hx0 : rb.x0 = ptr) (hx1 : rb.x1.toNat = rendered.length) (hlen : rendered.length ≤ 24)
    (post : BitVec 64 → SepProp)
    (hk : ∀ rbNext : MachineRegs, MainRegInv rb0 rbNext →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x30#64)
        (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗ regsOwn rbNext ∗
         mainLoopFrame rb0 buf1 ∗ stdinStream tail ∗
         stdoutStream (outBytes ++ rendered ++ [0x0a#8]))
        post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xd0#64)
      (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗ regsOwn rb ∗
       StackBelow (rb0.sp - 112#64) 96 ∗
       ptsTo ptr dq rendered ∗ (ptsTo ptr dq rendered -∗ ptsTo (rb0.sp - 112#64) .full buf1) ∗
       ptsToUninit ((rb0.sp - 112#64) + 24#64) 8 ∗ ptsTo ((rb0.sp - 112#64) + 56#64) .full [0x0a#8] ∗
       ptsToUninit ((rb0.sp - 112#64) + 60#64) 1 ∗ mainSaveArea (rb0.sp - 112#64) rb0 ∗
       stdinStream tail ∗ stdoutStream outBytes)
      post := by
  have hx1_eq : rb.x1 = BitVec.ofNat 64 rendered.length := by
    apply BitVec.eq_of_toNat_eq; rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp_mod := sp_sub_112_mod16 hsp hsp_bound
  have hven_w1 := hpl.ven_write_str; have hven_w2 := hpl.ven_write_nl
  have hwrite_nl : ∀ (rbN : MachineRegs), MainRegInv rb0 rbN →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x104#64)
        (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗ regsOwn rbN ∗
         StackBelow (rb0.sp - 112#64) 96 ∗
         ptsTo ptr dq rendered ∗ (ptsTo ptr dq rendered -∗ ptsTo (rb0.sp - 112#64) .full buf1) ∗
         ptsToUninit ((rb0.sp - 112#64) + 24#64) 8 ∗ ptsTo ((rb0.sp - 112#64) + 56#64) .full [0x0a#8] ∗
         ptsToUninit ((rb0.sp - 112#64) + 60#64) 1 ∗ mainSaveArea (rb0.sp - 112#64) rb0 ∗
         stdinStream tail ∗ stdoutStream (outBytes ++ rendered))
        post := by
    intro rbN hinvN
    reframe_wand_ac; norm_regs
    rw [hinvN.sp_eq, hinvN.x22_eq, hinvN.x23_eq, hinvN.x24_eq, hinvN.x26_eq, hinvN.x27_eq,
      hinvN.x28_eq, hinvN.x29_eq]
    sym_steps to 0x114
    sym_call (stdio.write_ok .full [0x0a#8] (outBytes ++ rendered))
    sym_open_inv as ⟨hret_nl⟩
    have hmin1 : min 1 MAX_RW_COUNT = 1 := by decide
    simp only [hmin1, List.take_succ_cons, List.take_zero] at hret_nl ⊢; rw [hret_nl]
    have hinvN' := MainRegInv.step_cs hcs hinvN.simd; clear hcs
    sym_steps to 0x11c; sym_branch hbr_nl
    sym_generalize_regs rbLoop keeping [sp, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; simp only [List.append_assoc]; sep_perm)
      (hk rbLoop ?_)
    cases hinvN'; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
  norm_regs
  rw [hx0, hx1_eq, hinv.sp_eq, hinv.x22_eq, hinv.x23_eq, hinv.x24_eq, hinv.x26_eq, hinv.x27_eq,
    hinv.x28_eq, hinv.x29_eq]
  sym_steps to 0xe0
  by_cases hzero : rendered.length = 0
  · have hnil : rendered = [] := List.eq_nil_of_length_eq_zero hzero
    subst hnil; simp only [List.length_nil]; sym_branch hbr0
    sym_generalize_regs rbN keeping [sp, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by simp only [List.append_nil]; sep_perm) (hwrite_nl rbN ?_)
    cases hinv; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
  · have hpos : 1 ≤ rendered.length := by omega
    have hls_false := ofNat64_le_zero_false hpos hlen
    have hlt_thr := ofNat64_lt_syscallErrThreshold hlen
    have hnil_va : rendered = [] → ptr.toNat ≤ USER_VA_LIMIT := fun h => by simp [h] at hpos
    sym_branch hbr_pos; sym_steps to 0xf0
    sym_call (stdio.write_ok dq rendered outBytes); sym_open_inv as ⟨hret_w⟩
    have hmin : min rendered.length MAX_RW_COUNT = rendered.length := by simp [MAX_RW_COUNT]; omega
    simp only [hmin, List.take_length] at hret_w ⊢; rw [hret_w]
    have hinv1 := MainRegInv.step_cs hcs hinv.simd; clear hcs
    have hgt := zero_slt_ofNat64_true hpos hlen
    sym_steps to 0xfc; sym_branch hbr_gt; sym_steps to 0xe0; sym_branch hbr_done
    · sym_generalize_regs rbN keeping [sp, x22, x23, x24, x26, x27, x28, x29,
        v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by sep_perm) (hwrite_nl rbN ?_)
      cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
    · exfalso; simp at hbr_done

/-! ## 5. Truncated `read_exact` Helpers (`f32` at `0x005c`, `f64` at `0x0088`) -/

private theorem main_read_f32_short (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (hpl : RyuCliMainPlacement pl) (rb0 rb : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat) (hinv : MainRegInv rb0 rb)
    (buf rest outBytes : List (BitVec 8))
    (hbuf : buf.length = ryuBufferBytes) (hshort : rest.length < 4) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x5c#64)
      (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗
       regsOwn rb ∗ mainLoopFrame rb0 buf ∗ stdinStream rest ∗ stdoutStream outBytes)
      (mainExitPost rb0 1#32 outBytes) := by
  have hsp_mod := sp_sub_112_mod16 hsp hsp_bound; have hven := hpl.ven_read_f32
  dsimp only [mainLoopFrame]; sep_rw [ptsToUninit_split_4_4 (rb0.sp - 112#64)]; norm_regs
  rw [hinv.sp_eq, hinv.x22_eq, hinv.x23_eq, hinv.x24_eq, hinv.x26_eq, hinv.x27_eq,
    hinv.x28_eq, hinv.x29_eq]
  sym_steps to 0x64; sym_branch hbr0; sym_steps to 0x74
  sym_call (stdio.read_ok rest); sym_open_inv as ⟨hret1⟩
  have hmin : min 4 MAX_RW_COUNT = 4 := by decide
  have htake : rest.take 4 = rest := List.take_of_length_le (by omega)
  have hdrop : rest.drop 4 = [] := List.drop_eq_nil_of_le (by omega)
  simp only [hmin, htake, hdrop] at hret1 ⊢; rw [hret1]
  have hinv1 := MainRegInv.step_cs hcs hinv.simd; clear hcs
  by_cases hnil : rest.length = 0
  · have hrest : rest = [] := List.eq_nil_of_length_eq_zero hnil
    subst hrest; simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]
    sym_steps to 0x80; sym_branch hbr_gt0; sym_steps to 0x124
    sep_rw [← ptsToUninit_split_4_4 (rb0.sp - 112#64)]
    sym_generalize_regs rbE keeping [sp, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
      (main_err_exit onExit pl stdio ryu rb0 rbE hsp hsp_bound ?_ buf hbuf [] outBytes)
    cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
  · have hpos : 1 ≤ rest.length := by omega
    have hgt := zero_slt_ofNat64_true hpos (by omega)
    have hhi := ofNat64_ult_ofNat64_false (k := rest.length) (m := 3) (by omega) (by omega)
    sym_steps to 0x80; sym_branch hbr_gt; sym_steps to 0x64; sym_branch hbr_hi; sym_steps to 0x74
    have hlt4 : 4#64 - BitVec.ofNat 64 rest.length < Pure.syscallErrThreshold := by
      rw [sub_ofNat64_eq (by omega) (by omega)]; exact ofNat64_lt_syscallErrThreshold (by omega)
    have hne4 : 4#64 - BitVec.ofNat 64 rest.length = 0#64 →
        (rb0.sp - 112#64 + BitVec.ofNat 64 (24 + rest.length)).toNat ≤ USER_VA_LIMIT :=
      fun h0 => absurd h0 (sub_ofNat64_ne_zero (by omega) (by omega))
    sym_call (stdio.read_ok []); sym_open_inv as ⟨hret2⟩
    simp only [List.take_nil, List.drop_nil, List.length_nil, Nat.sub_zero, ptsTo_nil] at hret2 ⊢
    rw [hret2]
    have hinv2 := MainRegInv.step_cs hcs hinv1.simd; clear hcs
    sym_steps to 0x80; sym_branch hbr_gt2; sym_steps to 0x124
    have hrem4 : (4#64 - BitVec.ofNat 64 rest.length).toNat = 4 - rest.length :=
      sub_ofNat64_toNat (by omega) (by omega)
    have haddr4 : rb0.sp - 112#64 + BitVec.ofNat 64 (24 + rest.length + 0) =
        ((rb0.sp - 112#64) + 24#64) + BitVec.ofNat 64 rest.length := by bv_omega
    rw [hrem4, haddr4]
    sym_bupd (ptsTo_reuninit_4_of_8 ((rb0.sp - 112#64) + 24#64) rest rest.length rfl (by omega))
    sym_generalize_regs rbE keeping [sp, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
      (main_err_exit onExit pl stdio ryu rb0 rbE hsp hsp_bound ?_ buf hbuf [] outBytes)
    cases hinv2; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]

private theorem main_read_f64_short (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (hpl : RyuCliMainPlacement pl) (rb0 rb : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat) (hinv : MainRegInv rb0 rb)
    (buf rest outBytes : List (BitVec 8))
    (hbuf : buf.length = ryuBufferBytes) (hshort : rest.length < 8) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x88#64)
      (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗
       regsOwn rb ∗ mainLoopFrame rb0 buf ∗ stdinStream rest ∗ stdoutStream outBytes)
      (mainExitPost rb0 1#32 outBytes) := by
  have hsp_mod := sp_sub_112_mod16 hsp hsp_bound; have hven := hpl.ven_read_f64
  dsimp only [mainLoopFrame]; norm_regs
  rw [hinv.sp_eq, hinv.x22_eq, hinv.x23_eq, hinv.x24_eq, hinv.x26_eq, hinv.x27_eq,
    hinv.x28_eq, hinv.x29_eq]
  sym_steps to 0x90; sym_branch hbr0; sym_steps to 0xa0
  sym_call (stdio.read_ok rest); sym_open_inv as ⟨hret1⟩
  have hmin : min 8 MAX_RW_COUNT = 8 := by decide
  have htake : rest.take 8 = rest := List.take_of_length_le (by omega)
  have hdrop : rest.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
  simp only [hmin, htake, hdrop] at hret1 ⊢; rw [hret1]
  have hinv1 := MainRegInv.step_cs hcs hinv.simd; clear hcs
  by_cases hnil : rest.length = 0
  · have hrest : rest = [] := List.eq_nil_of_length_eq_zero hnil
    subst hrest; simp only [List.length_nil, Nat.sub_zero, ptsTo_nil]
    sym_steps to 0xac; sym_branch hbr_gt0; sym_steps to 0x124
    sym_generalize_regs rbE keeping [sp, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
      (main_err_exit onExit pl stdio ryu rb0 rbE hsp hsp_bound ?_ buf hbuf [] outBytes)
    cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
  · have hpos : 1 ≤ rest.length := by omega
    have hgt := zero_slt_ofNat64_true hpos (by omega)
    have hhi := ofNat64_ult_ofNat64_false (k := rest.length) (m := 7) (by omega) (by omega)
    sym_steps to 0xac; sym_branch hbr_gt; sym_steps to 0x90; sym_branch hbr_hi; sym_steps to 0xa0
    have hlt8 : 8#64 - BitVec.ofNat 64 rest.length < Pure.syscallErrThreshold := by
      rw [sub_ofNat64_eq (by omega) (by omega)]; exact ofNat64_lt_syscallErrThreshold (by omega)
    have hne8 : 8#64 - BitVec.ofNat 64 rest.length = 0#64 →
        (rb0.sp - 112#64 + BitVec.ofNat 64 (24 + rest.length)).toNat ≤ USER_VA_LIMIT :=
      fun h0 => absurd h0 (sub_ofNat64_ne_zero (by omega) (by omega))
    sym_call (stdio.read_ok []); sym_open_inv as ⟨hret2⟩
    simp only [List.take_nil, List.drop_nil, List.length_nil, Nat.sub_zero, ptsTo_nil] at hret2 ⊢
    rw [hret2]
    have hinv2 := MainRegInv.step_cs hcs hinv1.simd; clear hcs
    sym_steps to 0xac; sym_branch hbr_gt2; sym_steps to 0x124
    have hrem8 : (8#64 - BitVec.ofNat 64 rest.length).toNat = 8 - rest.length :=
      sub_ofNat64_toNat (by omega) (by omega)
    have haddr8 : rb0.sp - 112#64 + BitVec.ofNat 64 (24 + rest.length + 0) =
        ((rb0.sp - 112#64) + 24#64) + BitVec.ofNat 64 rest.length := by bv_omega
    rw [hrem8, haddr8]
    sym_bupd (ptsTo_reuninit_slice ((rb0.sp - 112#64) + 24#64) rest rest.length 8 rfl
      (by omega) (by omega))
    sym_generalize_regs rbE keeping [sp, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
      (main_err_exit onExit pl stdio ryu rb0 rbE hsp hsp_bound ?_ buf hbuf [] outBytes)
    cases hinv2; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]

/-! ## 6. Outer Record Loop (`0x0030`) & `main_atom_ok` -/

private theorem main_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (hpl : RyuCliMainPlacement pl) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat) (fuel : Nat) :
    ∀ (rb : MachineRegs) (buf rem outBytes : List (BitVec 8)),
      rem.length ≤ fuel → buf.length = ryuBufferBytes → MainRegInv rb0 rb →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x30#64)
        (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx ∗
         regsOwn rb ∗ mainLoopFrame rb0 buf ∗ stdinStream rem ∗ stdoutStream outBytes)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp 208 ∗
            let (ok, expected) := evalRyuStream rem
            ∃ₛ rem' : List (BitVec 8),
              ⌜rb'.x0.truncate 32 = (if ok then 0#32 else 1#32)⌝ ∗
              stdinStream rem' ∗ stdoutStream (outBytes ++ expected)) := by
  have hsp_mod := sp_sub_112_mod16 hsp hsp_bound
  have hven_tag := hpl.ven_read_tag; have hven_f32 := hpl.ven_read_f32
  have hven_f64 := hpl.ven_read_f64; have hven_fmt64 := hpl.ven_fmt_f64
  have hven_fmt32 := hpl.ven_fmt_f32
  induction fuel with
  | zero =>
    intro rb buf rem outBytes hfuel hbuf hinv
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem; simp only [evalRyuStream, ite_true, List.append_nil]
    dsimp only [mainLoopFrame]; norm_regs
    rw [hinv.sp_eq, hinv.x22_eq, hinv.x23_eq, hinv.x24_eq, hinv.x26_eq, hinv.x27_eq,
      hinv.x28_eq, hinv.x29_eq]
    sym_steps to 0x3c; sym_call (stdio.read_ok []); sym_open_inv as ⟨hret0⟩
    simp only [zext64_trunc32_1_toNat, List.take_nil, List.drop_nil, List.length_nil,
      Nat.sub_zero, ptsTo_nil] at hret0 ⊢; rw [hret0]
    have hinv1 := MainRegInv.step_cs hcs hinv.simd; clear hcs
    sym_steps to 0x40; sym_branch hbr_eof; sym_steps to 0x128
    sym_generalize_regs rbE keeping [sp, x19, x22, x23, x24, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
      (main_epilogue onExit pl stdio ryu rb0 rbE hsp hsp_bound ?_ 0#32 ?_ buf hbuf [] outBytes)
    · cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
    · simp [*]
  | succ fuel ih =>
    intro rb buf rem outBytes hfuel hbuf hinv
    cases rem with
    | nil => exact ih rb buf [] outBytes (by simp) hbuf hinv
    | cons tag rest =>
      dsimp only [mainLoopFrame]; norm_regs
      rw [hinv.sp_eq, hinv.x22_eq, hinv.x23_eq, hinv.x24_eq, hinv.x26_eq, hinv.x27_eq,
        hinv.x28_eq, hinv.x29_eq]
      sym_steps to 0x3c; sym_call (stdio.read_ok (tag :: rest)); sym_open_inv as ⟨hret_tag⟩
      have hmin1 : min 1 MAX_RW_COUNT = 1 := by decide
      simp only [zext64_trunc32_1_toNat, hmin1, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.length_singleton, Nat.sub_self,
        ptsToUninit_zero] at hret_tag ⊢; rw [hret_tag]
      have hinv1 := MainRegInv.step_cs hcs hinv.simd; clear hcs
      sym_steps to 0x40; sym_branch hbr_cbz; sym_steps to 0x44; sym_branch hbr_tbnz
      sym_steps to 0x4c
      sym_bupd (ptsTo_uninit_of_full ((rb0.sp - 112#64) + 60#64) [tag])
      simp only [List.length_singleton]
      sym_steps to 0x50; sym_branch hbr_d
      · have htag_d : tag = asciic!"d" := (tag_cmp_eq_iff tag (asciic!"d")).mp hbr_d
        subst htag_d
        by_cases hshort : rest.length < 8
        · rw [evalRyuStream_d_short hshort]; simp only [List.append_nil]
          sym_generalize_regs rbS keeping [sp, x22, x23, x24, x26, x27, x28, x29,
            v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
            (main_read_f64_short onExit pl stdio ryu hpl rb0 rbS hsp hsp_bound ?_
              buf rest outBytes hbuf hshort)
          cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
        · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, tail, rfl⟩ := list_split8 hshort
          rw [evalRyuStream_d_cons]
          sym_steps to 0x90; sym_branch hbr_f64_0; sym_steps to 0xa0
          sym_call (stdio.read_ok (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail))
          sym_open_inv as ⟨hret8⟩
          have hmin8 : min 8 MAX_RW_COUNT = 8 := by decide
          simp only [hmin8, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, List.length_cons, List.length_nil, Nat.sub_self,
            ptsToUninit_zero] at hret8 ⊢; rw [hret8]
          have hinv2 := MainRegInv.step_cs hcs hinv1.simd; clear hcs
          sym_steps to 0xac; sym_branch hbr_f64_gt
          sym_steps to 0x90; sym_branch hbr_f64_hi; sym_steps to 0xbc
          sym_bupd (ptsTo_uninit_of_full ((rb0.sp - 112#64) + 24#64)
            [b0, b1, b2, b3, b4, b5, b6, b7])
          have hlen8 : ([b0, b1, b2, b3, b4, b5, b6, b7] : List (BitVec 8)).length = 8 := rfl
          rw [hlen8]
          let x := u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7
          have hx : Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 = x :=
            word64OfBytesLE_eq_u64 b0 b1 b2 b3 b4 b5 b6 b7
          have hbuf_nw := sp_sub_112_buf_nowrap hsp_bound
          sym_call (ryu.f64_ok x buf)
          sym_open_inv as ⟨dq, buf1, hbuf1, hlen1, hle1, _, _⟩
          have hinv3 := MainRegInv.step_cs hcs
            ⟨hinv2.simd.d8, hinv2.simd.d9, hinv2.simd.d10, hinv2.simd.d11,
             hinv2.simd.d12, hinv2.simd.d13, hinv2.simd.d14, hinv2.simd.d15⟩; clear hcs
          sym_steps to 0xd0
          sym_generalize_regs rbW keeping [sp, x0, x1, x22, x23, x24, x26, x27, x28, x29,
            v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre (by sep_perm)
            (main_write_and_continue onExit pl stdio ryu hpl rb0 rbW hsp hsp_bound ?_
              rb_ret.x0 dq (render64 x) buf1 tail outBytes (by assumption) (by simp [*])
              (by dsimp [ryuMaxF64Len] at hle1; omega)
              _ fun rbNext hinvNext => ?_)
          · cases hinv3; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
          · refine Reaches.mono_post ?_ (ih rbNext buf1 tail
              (outBytes ++ render64 x ++ [0x0a#8]) (by simp at hfuel; omega) hbuf1 hinvNext)
            intro pc'; simp only [List.append_assoc]; exact Entails.refl _
      · have htag_nd : tag ≠ asciic!"d" := fun h =>
          Bool.noConfusion (hbr_d.symm.trans ((tag_cmp_eq_iff tag (asciic!"d")).mpr h))
        sym_steps to 0x58; sym_branch hbr_nf
        · have htag_nf : tag ≠ asciic!"f" := fun h => by
            have hfalse : ((BitVec.zeroExtend 32 tag) == (BitVec.zeroExtend 32 (asciic!"f"))) = false := by
              simpa [Bool.not_eq_true'] using hbr_nf
            exact Bool.noConfusion (hfalse.symm.trans ((tag_cmp_eq_iff tag (asciic!"f")).mpr h))
          rw [evalRyuStream_bad_tag htag_nd htag_nf]; simp only [List.append_nil]
          sym_generalize_regs rbE keeping [sp, x22, x23, x24, x26, x27, x28, x29,
            v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
            (main_err_exit onExit pl stdio ryu rb0 rbE hsp hsp_bound ?_ buf hbuf rest outBytes)
          cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
        · have htag_f : tag = asciic!"f" := by
            have htrue : ((BitVec.zeroExtend 32 tag) == (BitVec.zeroExtend 32 (asciic!"f"))) = true := by
              simpa [Bool.not_eq_false'] using hbr_nf
            exact (tag_cmp_eq_iff tag (asciic!"f")).mp htrue
          subst htag_f
          by_cases hshort : rest.length < 4
          · rw [evalRyuStream_f_short hshort]; simp only [List.append_nil]
            sym_generalize_regs rbS keeping [sp, x22, x23, x24, x26, x27, x28, x29,
              v8, v9, v10, v11, v12, v13, v14, v15]
            refine Reaches.mono_pre (by dsimp only [mainLoopFrame]; sep_perm)
              (main_read_f32_short onExit pl stdio ryu hpl rb0 rbS hsp hsp_bound ?_
                buf rest outBytes hbuf hshort)
            cases hinv1; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
          · obtain ⟨b0, b1, b2, b3, tail, rfl⟩ := list_split4 hshort
            rw [evalRyuStream_f_cons]
            sep_rw [ptsToUninit_split_4_4 (rb0.sp - 112#64)]
            sym_steps to 0x64; sym_branch hbr_f32_0; sym_steps to 0x74
            sym_call (stdio.read_ok (b0 :: b1 :: b2 :: b3 :: tail))
            sym_open_inv as ⟨hret4⟩
            have hmin4 : min 4 MAX_RW_COUNT = 4 := by decide
            simp only [hmin4, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
              List.drop_zero, List.length_cons, List.length_nil, Nat.sub_self,
              ptsToUninit_zero] at hret4 ⊢; rw [hret4]
            have hinv2 := MainRegInv.step_cs hcs hinv1.simd; clear hcs
            sym_steps to 0x80; sym_branch hbr_f32_gt
            sym_steps to 0x64; sym_branch hbr_f32_hi; sym_steps to 0xcc
            sym_bupd (ptsTo_uninit_of_full ((rb0.sp - 112#64) + 24#64) [b0, b1, b2, b3])
            simp only [List.length_cons, List.length_nil]
            sep_rw [← ptsToUninit_split_4_4 (rb0.sp - 112#64)]
            let x := u32OfLeBytes b0 b1 b2 b3
            have hx : Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 = x := rfl
            have hbuf_nw := sp_sub_112_buf_nowrap hsp_bound
            sym_call (ryu.f32_ok x buf)
            sym_open_inv as ⟨dq, buf1, hbuf1, hlen1, hle1, _, _⟩
            have hinv3 := MainRegInv.step_cs hcs
              ⟨hinv2.simd.d8, hinv2.simd.d9, hinv2.simd.d10, hinv2.simd.d11,
               hinv2.simd.d12, hinv2.simd.d13, hinv2.simd.d14, hinv2.simd.d15⟩; clear hcs
            sym_generalize_regs rbW keeping [sp, x0, x1, x22, x23, x24, x26, x27, x28, x29,
              v8, v9, v10, v11, v12, v13, v14, v15]
            refine Reaches.mono_pre (by sep_perm)
              (main_write_and_continue onExit pl stdio ryu hpl rb0 rbW hsp hsp_bound ?_
                rb_ret.x0 dq (render32 x) buf1 tail outBytes (by assumption) (by simp [*])
                (by dsimp [ryuMaxF32Len] at hle1; omega)
                _ fun rbNext hinvNext => ?_)
            · cases hinv3; rename_i hs; cases hs; constructor <;> (try constructor) <;> simp [*]
            · refine Reaches.mono_post ?_ (ih rbNext buf1 tail
                (outBytes ++ render32 x ++ [0x0a#8]) (by simp at hfuel; omega) hbuf1 hinvNext)
              intro pc'; simp only [List.append_assoc]; exact Entails.refl _

/-- `mainAtom` satisfies `ryuCliMainSpec rem outBytes` against arbitrary `MuslStdioIface` and
    `RyuEntryIface` implementations. -/
theorem main_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stdio : MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write"))
    (ryu : RyuEntryIface onExit (pl.symAddr "ryu_format_f64") (pl.symAddr "ryu_format_f32"))
    (hpl : RyuCliMainPlacement pl := by exact {}) (rem outBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id)
      (CodeAtomLoaded mainAtom pl ∗ stdio.Ctx ∗ ryu.Ctx)
      (ryuCliMainSpec rem outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [ryuCliMainSpec]
  sym_stack_alloc 112
  stack_frame split (rb0.sp - 112#64) [24, 8, 24, 1, 3, 1, 3, 48]
  sym_steps to 0x30
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.materialize_uninit (rb0.sp - 112#64) 24 fun buf hbuf => ?_)
  sym_generalize_regs rbLoop keeping [sp, x22, x23, x24, x26, x27, x28, x29,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre ?_
    (main_loop onExit pl stdio ryu hpl rb0 hsp hsp_bound rem.length rbLoop buf rem outBytes
      (Nat.le_refl _) hbuf ?_)
  · dsimp only [mainLoopFrame, mainSaveArea]; sep_perm
  · constructor <;> (try constructor) <;> simp [*] <;> first | bv_omega | decide

#derive_fn_specs sym "main" from main_atom_ok as main_sym_ok

end CaseStudies.Ryu.Proofs.V2

end
