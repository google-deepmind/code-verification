/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Enumeration Sub-Loops (`PolyNextChunkEnumLoops`)

Pure `enumeratePts` / bitwise alignment lemmas and symbolic loop contracts for
`checkCompletePoints` (`0x0564 .. 0x0584`), the scalar `enumeratePts` tail loop
(`0x0534 .. 0x0554`), and the 4-wide NEON `st2` loop (`0x10b0 .. 0x10e8`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsTo_append ptsTo_nil ptsToUninit_add ptsToUninit_zero
  simdStoreRegsBytes encodeSimdSizedPure
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom gf16ListLeBytes_append ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyEval (ptsTo_gf16_cons)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  ptsTo_ptListLeBytes_focus lsl1_ofNat_eq lsl2_ofNat_eq
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (enumeratePts_length d11To15)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add pack4h zext128_trunc64_pack4h ptsTo_gf16_4
  zipSimdLanes_add_4h dup4h_orr_seq4 st2_4h_bytes_eq
)

/-! ## 1. Pure `enumeratePts`, List-Splitting, & Bitwise Alignment Helpers -/

private theorem enumeratePts_4 (cur : Nat) (y0 y1 y2 y3 : GF16) :
    PolyEncoder.enumeratePts cur [y0, y1, y2, y3] =
      [{ x := { value := BitVec.ofNat 16 cur }, y := { value := y0.value } },
       { x := { value := BitVec.ofNat 16 (cur + 1) }, y := { value := y1.value } },
       { x := { value := BitVec.ofNat 16 (cur + 2) }, y := { value := y2.value } },
       { x := { value := BitVec.ofNat 16 (cur + 3) }, y := { value := y3.value } }] := by
  simp [PolyEncoder.enumeratePts, GF16.new, Nat.add_assoc]

theorem enumeratePts_append :
    ∀ (start : Nat) (xs ys : List GF16),
      PolyEncoder.enumeratePts start (xs ++ ys) =
        PolyEncoder.enumeratePts start xs ++ PolyEncoder.enumeratePts (start + xs.length) ys
  | start, [], ys => by simp [PolyEncoder.enumeratePts]
  | start, x :: xs, ys => by
    rw [List.cons_append, PolyEncoder.enumeratePts, PolyEncoder.enumeratePts,
        List.cons_append, List.length_cons, enumeratePts_append (start + 1) xs ys,
        show start + 1 + xs.length = start + (xs.length + 1) by omega]

theorem enumeratePts_getElem :
    ∀ (start : Nat) (ys : List GF16) (i : Nat)
      (hi : i < (PolyEncoder.enumeratePts start ys).length),
      (PolyEncoder.enumeratePts start ys)[i] =
        { x := GF16.new (BitVec.ofNat 16 (start + i))
          y := ys[i]'(by rw [enumeratePts_length] at hi; exact hi) }
  | _, [], _, hi => by simp [PolyEncoder.enumeratePts] at hi
  | start, y :: ys, 0, _ => by simp [PolyEncoder.enumeratePts]
  | start, y :: ys, i + 1, hi => by
    simp only [PolyEncoder.enumeratePts, List.getElem_cons_succ]
    rw [enumeratePts_getElem (start + 1) ys i (by simp [PolyEncoder.enumeratePts] at hi; omega),
        show start + 1 + i = start + (i + 1) by omega]

theorem list_split4 {α : Type} (xs : List α) (h : 4 ≤ xs.length) :
    ∃ a b c d rest, xs = [a, b, c, d] ++ rest := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, rest, rfl⟩

theorem list_split16 {α : Type} (xs : List α) (h : 16 ≤ xs.length) :
    ∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 tail,
      xs = [y0, y1, y2, y3, y4, y5, y6, y7] ++
           ([y8, y9, y10, y11, y12, y13, y14, y15] ++ tail) := by
  obtain ⟨y0, y1, y2, y3, r1, hr1⟩ := list_split4 xs (by omega)
  have hl1 : 12 ≤ r1.length := by have := congrArg List.length hr1; simp at this; omega
  obtain ⟨y4, y5, y6, y7, r2, hr2⟩ := list_split4 r1 (by omega)
  have hl2 : 8 ≤ r2.length := by have := congrArg List.length hr2; simp at this; omega
  obtain ⟨y8, y9, y10, y11, r3, hr3⟩ := list_split4 r2 (by omega)
  have hl3 : 4 ≤ r3.length := by have := congrArg List.length hr3; simp at this; omega
  obtain ⟨y12, y13, y14, y15, tail, hr4⟩ := list_split4 r3 hl3
  refine ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, tail, ?_⟩
  rw [hr1, hr2, hr3, hr4]; rfl

private theorem nat_and1_bne0 (x : Nat) : (1 &&& x != 0) = decide (x % 2 = 1) := by
  rw [Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem bv_and_mask16_eq {n : Nat} (_hn : n ≤ 65536) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 (n / 16 * 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and]
  have hm : (0xfffffffffffffff0#64).getLsbD b = decide (4 ≤ b) := by
    have hfin : ∀ k : Fin 64, (0xfffffffffffffff0#64).getLsbD k.val = decide (4 ≤ k.val) := by decide
    exact hfin ⟨b, hb⟩
  rw [hm, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, nat_and1_bne0]
  by_cases hb4 : 4 ≤ b
  · simp only [hb4, decide_true, Bool.and_true]
    have hsh : 2 ^ b = 16 * 2 ^ (b - 4) := by
      rw [← Nat.pow_add 2 4 (b - 4), show 4 + (b - 4) = b by omega]
    rw [hsh, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show n / 16 * 16 / 16 = n / 16 by omega]
  · simp only [hb4, decide_false, Bool.and_false]
    rcases b with _ | _ | _ | _ | b <;>
      first | omega | exact (decide_eq_false (by omega)).symm

theorem bv_and_mask4_eq {n : Nat} (_hn : n ≤ 65536) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 (n / 4 * 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_and]
  have hm : (0xfffffffffffffffc#64).getLsbD b = decide (2 ≤ b) := by
    have hfin : ∀ k : Fin 64, (0xfffffffffffffffc#64).getLsbD k.val = decide (2 ≤ k.val) := by decide
    exact hfin ⟨b, hb⟩
  rw [hm, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, nat_and1_bne0]
  by_cases hb2 : 2 ≤ b
  · simp only [hb2, decide_true, Bool.and_true]
    have hsh : 2 ^ b = 4 * 2 ^ (b - 2) := by
      rw [← Nat.pow_add 2 2 (b - 2), show 2 + (b - 2) = b by omega]
    rw [hsh, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show n / 4 * 4 / 4 = n / 4 by omega]
  · simp only [hb2, decide_false, Bool.and_false]
    rcases b with _ | _ | b <;>
      first | omega | exact (decide_eq_false (by omega)).symm

theorem bv_and_0xc_eq_zero_iff (n : Nat) :
    (BitVec.ofNat 64 n &&& 0xc#64 = 0#64) ↔ n % 16 < 4 := by
  have heq : BitVec.ofNat 64 n &&& 0xc#64 = BitVec.ofNat 64 (n % 16) &&& 0xc#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    by_cases h23 : b = 2 ∨ b = 3
    · rcases h23 with rfl | rfl
      · simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, Nat.testBit,
          Nat.shiftRight_eq_div_pow, nat_and1_bne0]
        have hm2 : n / 2 ^ 2 % 2 = n % 16 / 2 ^ 2 % 2 := by omega
        rw [hm2]
      · simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, Nat.testBit,
          Nat.shiftRight_eq_div_pow, nat_and1_bne0]
        have hm3 : n / 2 ^ 3 % 2 = n % 16 / 2 ^ 3 % 2 := by omega
        rw [hm3]
    · have hm : (0xc#64).getLsbD b = false := by
        have hfin : ∀ k : Fin 64, k.val ≠ 2 → k.val ≠ 3 → (0xc#64).getLsbD k.val = false := by decide
        exact hfin ⟨b, hb⟩ (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr h))
      simp [hm]
  rw [heq]
  have hfin : ∀ r : Fin 16, (BitVec.ofNat 64 r.val &&& 0xc#64 = 0#64) ↔ r.val < 4 := by decide
  exact hfin ⟨n % 16, Nat.mod_lt n (by decide)⟩

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q_rest) post) (hp : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hp)) hk

/-! ## 2. Sub-Loops: `checkCompletePoints` (`0x0564`), Scalar (`0x0534`), & 4-Wide (`0x10b0`) -/

section SubLoops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

/-- `checkCompletePoints` loop (`0x0564 .. 0x0584`): verifies `pt.x == i` for `i = 0 .. n - 1`
and never takes the `0x14a4` panic branch when `n ≤ 65536`. -/
theorem check_complete_loop
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr : BitVec 64) (ys : List GF16) (n : Nat) (frameR : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hlen : ys.length = n) (hn : n ≤ 65536) (hbnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64) :
    ∀ (rem i : Nat) (rb : MachineRegs),
      i + rem = n →
      rb.x8 = BitVec.ofNat 64 (4 * i) →
      rb.x9 = BitVec.ofNat 64 i →
      rb.x26 = BitVec.ofNat 64 (4 * n) →
      rb.x28 = ptVecPtr →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 → rb_out.x14 = rb.x14 →
        rb_out.x24 = rb.x24 → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr →
        rb_out.simd = rb.simd →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x584)
          (ctx ∗ regsOwn rb_out ∗
           ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x564)
        (ctx ∗ regsOwn rb ∗
         ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ frameR)
        postGoal
  | 0, i, rb, hsum, hx8, hx9, hx26, hx28, hk => by
    have hin : i = n := by omega
    subst hin
    have hrb : rb = { rb with x8 := BitVec.ofNat 64 (4 * i), x26 := BitVec.ofNat 64 (4 * i), x28 := ptVecPtr } := by
      cases rb; simp_all
    rw [hrb]; clear hrb hx8 hx9 hx28
    sym_steps to 0x584
    exact hk _ rfl rfl rfl rfl rfl hx26.symm rfl rfl rfl
  | rem + 1, i, rb, hsum, hx8, hx9, hx26, hx28, hk => by
    have hi_len : i < (PolyEncoder.enumeratePts 0 ys).length := by
      rw [enumeratePts_length, hlen]; omega
    have hbnd4 : 4 * (PolyEncoder.enumeratePts 0 ys).length ≤ 2 ^ 64 := by
      rw [enumeratePts_length, hlen]; omega
    have hfocus := ptsTo_ptListLeBytes_focus (ptsPtr := ptVecPtr) (dq := .full) hi_len hbnd4
    have hget := enumeratePts_getElem 0 ys i hi_len
    simp only [Nat.zero_add] at hget
    rw [hget] at hfocus
    have hrb : rb = { rb with
        x8 := BitVec.ofNat 64 (4 * i), x9 := BitVec.ofNat 64 i,
        x26 := BitVec.ofNat 64 (4 * n), x28 := ptVecPtr } := by
      cases rb; simp_all
    rw [hrb, hfocus]; clear hrb hx8 hx9 hx28
    sym_steps
    sym_branch hbr_done
    · exfalso
      have heq : (BitVec.ofNat 64 (4 * n)).toNat = (BitVec.ofNat 64 (4 * i)).toNat := by
        simp at hbr_done; exact congrArg BitVec.toNat hbr_done
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    · sym_steps
      sym_branch hbr_eq
      · have ha8 : BitVec.ofNat 64 (4 * i) + 4#64 = BitVec.ofNat 64 (4 * (i + 1)) := by
          rw [← BitVec.ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega]
        have ha9 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [← BitVec.ofNat_add]
        refine reaches_perm_from_2nd
          (check_complete_loop hcode ptVecPtr ys n frameR postGoal hlen hn hbnd rem (i + 1) _
            (by omega) ha8 ha9 rfl rfl
            (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd =>
              hk rb_out hsp h29 h14 h24 h25 (h26.trans hx26.symm) h27 h28 hsimd))
          (by rw [hfocus]; sep_perm)
      · exfalso
        simp [GF16.new] at hbr_eq

/-- Scalar `enumeratePts` tail loop (`0x053c .. 0x0554`). -/
theorem enum_scalar_loop
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr ysPtr : BitVec 64) (n : Nat) (frameR : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (hys_bnd : ysPtr.toNat + 2 * n ≤ 2 ^ 64) :
    ∀ (ysRem : List GF16) (idx : Nat) (rb : MachineRegs),
      ysRem ≠ [] →
      idx + ysRem.length = n →
      rb.x8 = BitVec.ofNat 64 idx →
      rb.x9 = (ptVecPtr + BitVec.ofNat 64 (4 * idx)) + 2#64 →
      rb.x19 = ysPtr →
      rb.x24 = BitVec.ofNat 64 n →
      rb.x28 = ptVecPtr →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 → rb_out.x14 = rb.x14 →
        rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr → rb_out.simd = rb.simd →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x554)
          (ctx ∗ regsOwn rb_out ∗
           ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full
             (ptListLeBytes (PolyEncoder.enumeratePts idx ysRem)) ∗
           ptsTo (ysPtr + BitVec.ofNat 64 (2 * idx)) .full (gf16ListLeBytes ysRem) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x53c)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * idx)) (4 * ysRem.length) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * idx)) .full (gf16ListLeBytes ysRem) ∗
         frameR) postGoal
  | [], _, _, hne, _, _, _, _, _, _, _ => absurd rfl hne
  | y :: rest, idx, rb, _, hsum, hx8, hx9, hx19, hx24, hx28, hk => by
    simp only [List.length_cons] at hsum ⊢
    rw [ptsTo_gf16_cons _ .full y rest (by simp only [List.length_cons]; omega),
        show 4 * (rest.length + 1) = 4 + 4 * rest.length by omega,
        ptsToUninit_add (by omega),
        show (4 : Nat) = 2 + 2 from rfl,
        ptsToUninit_add (by omega)]
    have hrb : rb = { rb with
        x8 := BitVec.ofNat 64 idx,
        x9 := (ptVecPtr + BitVec.ofNat 64 (4 * idx)) + 2#64,
        x19 := ysPtr, x24 := BitVec.ofNat 64 n, x28 := ptVecPtr } := by
      cases rb; simp_all
    rw [hrb]; clear hrb hx8 hx9 hx19 hx24 hx28
    have hlsl1 : (BitVec.ofNat 64 idx) <<< 1 = BitVec.ofNat 64 (2 * idx) := lsl1_ofNat_eq (by omega)
    have hys_addr : ptsToU16 (ysPtr + BitVec.ofNat 64 (2 * idx)) .full y.value =
        ptsToU16 (ysPtr + BitVec.ofNat 64 idx <<< 1) .full y.value := by rw [hlsl1]
    rw [hys_addr]
    generalize hptCur : ptVecPtr + BitVec.ofNat 64 (4 * idx) = ptCur
    sym_steps
    rw [← hptCur, ← hys_addr]; clear hptCur
    have hw8 : (BitVec.ofNat 64 idx).truncate 16 = BitVec.ofNat 16 idx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hw10 : (BitVec.zeroExtend 64 y.value).truncate 16 = y.value := by
      apply BitVec.eq_of_toNat_eq; simp
    have hpt1 : (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full (leBytes16 (BitVec.ofNat 16 idx)) ∗
        ptsTo ((ptVecPtr + BitVec.ofNat 64 (4 * idx)) + 2#64) .full (leBytes16 y.value)) =
        ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full
          (ptListLeBytes [Pt.mk (GF16.new (BitVec.ofNat 16 idx)) y]) := by
      symm
      simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, GF16.new]
      have hl2 : (leBytes16 (BitVec.ofNat 16 idx)).length = 2 := rfl
      have hl2' : (leBytes16 y.value).length = 2 := rfl
      rw [ptsTo_append (by rw [hl2, hl2']; decide), hl2]
    have hys1 : (ptsToU16 (ysPtr + BitVec.ofNat 64 (2 * idx)) .full y.value ∗
        ptsTo ((ysPtr + BitVec.ofNat 64 (2 * idx)) + 2#64) .full (gf16ListLeBytes rest)) =
        ptsTo (ysPtr + BitVec.ofNat 64 (2 * idx)) .full (gf16ListLeBytes (y :: rest)) :=
      (ptsTo_gf16_cons (ysPtr + BitVec.ofNat 64 (2 * idx)) .full y rest
        (by simp only [List.length_cons] at hsum ⊢; omega)).symm
    sym_branch hbr_more
    · rcases rest with _ | ⟨y2, rest'⟩
      · exfalso
        have hn_eq : n = idx + 1 := by
          simp only [List.length_nil] at hsum; omega
        subst hn_eq
        have ha1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
          (@BitVec.ofNat_add 64 idx 1).symm
        simp [ha1] at hbr_more
      · have ha8 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
          (@BitVec.ofNat_add 64 idx 1).symm
        have ha9 : (ptVecPtr + BitVec.ofNat 64 (4 * idx)) + 6#64 =
            (ptVecPtr + BitVec.ofNat 64 (4 * (idx + 1))) + 2#64 := by
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
        have hpt_next : (ptVecPtr + BitVec.ofNat 64 (4 * idx)) + 4#64 =
            ptVecPtr + BitVec.ofNat 64 (4 * (idx + 1)) := by
          rw [bv_add_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
        have hys_next : (ysPtr + BitVec.ofNat 64 (2 * idx)) + 2#64 =
            ysPtr + BitVec.ofNat 64 (2 * (idx + 1)) := by
          rw [bv_add_ofNat_add, show 2 * idx + 2 = 2 * (idx + 1) by omega]
        refine reaches_perm_from_2nd
          (enum_scalar_loop hcode ptVecPtr ysPtr n
            (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full
               (ptListLeBytes [Pt.mk (GF16.new (BitVec.ofNat 16 idx)) y]) ∗
             ptsToU16 (ysPtr + BitVec.ofNat 64 (2 * idx)) .full y.value ∗ frameR)
            postGoal hn hpt_bnd hys_bnd (y2 :: rest') (idx + 1) _
            (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hsum ⊢; omega)
            ha8 ha9 rfl rfl rfl
            (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd => ?_))
          (by simp only [hw8, hw10, ← hpt_next, ← hys_next]; sep_rw [hpt1]; sep_perm)
        have hpt_join :
            (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full
               (ptListLeBytes [Pt.mk (GF16.new (BitVec.ofNat 16 idx)) y]) ∗
             ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (idx + 1))) .full
               (ptListLeBytes (PolyEncoder.enumeratePts (idx + 1) (y2 :: rest')))) =
            ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full
              (ptListLeBytes (PolyEncoder.enumeratePts idx (y :: y2 :: rest'))) := by
          rw [← hpt_next]
          have hlen4 : (ptListLeBytes [Pt.mk (GF16.new (BitVec.ofNat 16 idx)) y]).length = 4 := rfl
          rw [show PolyEncoder.enumeratePts idx (y :: y2 :: rest') =
                [Pt.mk (GF16.new (BitVec.ofNat 16 idx)) y] ++
                  PolyEncoder.enumeratePts (idx + 1) (y2 :: rest') from rfl,
              ptListLeBytes_append,
              ptsTo_append (by
                rw [hlen4, ptListLeBytes_length, enumeratePts_length]
                simp only [List.length_cons] at hsum ⊢; omega),
              hlen4]
        refine reaches_perm_from_2nd
          (hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd)
          (by rw [← hpt_join, ← hys1, hys_next]; sep_perm)
    · rcases rest with _ | ⟨y2, rest'⟩
      · refine reaches_perm_from_2nd (hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
        simp only [hw8, hw10, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
        rw [show PolyEncoder.enumeratePts idx [y] = [Pt.mk (GF16.new (BitVec.ofNat 16 idx)) y] from rfl]
        sep_rw [hpt1]
        sep_rw [hys1]
        sep_perm
      · exfalso
        simp only [List.length_cons] at hsum
        have hne_bv : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 idx + 1#64 := by
          intro heq
          have ht := congrArg BitVec.toNat heq
          have ha1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
            (@BitVec.ofNat_add 64 idx 1).symm
          rw [ha1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
          omega
        simp [hne_bv] at hbr_more

/-- Entry wrapper at `0x0534` (`add x9, x28, x8, lsl #2; add x9, x9, #2`) feeding `enum_scalar_loop`. -/
theorem enum_scalar_from_534
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr ysPtr : BitVec 64) (ysRem : List GF16) (idx n : Nat) (frameR : SepProp)
    (rb : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (hys_bnd : ysPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hne : ysRem ≠ []) (hsum : idx + ysRem.length = n)
    (hx8 : rb.x8 = BitVec.ofNat 64 idx) (hx19 : rb.x19 = ysPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 n) (hx28 : rb.x28 = ptVecPtr)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = rb.sp → rb_out.x29 = rb.x29 → rb_out.x14 = rb.x14 →
      rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
      rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr → rb_out.simd = rb.simd →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x554)
        (ctx ∗ regsOwn rb_out ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * idx)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts idx ysRem)) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * idx)) .full (gf16ListLeBytes ysRem) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x534)
      (ctx ∗ regsOwn rb ∗
       ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * idx)) (4 * ysRem.length) ∗
       ptsTo (ysPtr + BitVec.ofNat 64 (2 * idx)) .full (gf16ListLeBytes ysRem) ∗
       frameR) postGoal := by
  have hrb : rb = { rb with
      x8 := BitVec.ofNat 64 idx, x19 := ysPtr,
      x24 := BitVec.ofNat 64 n, x28 := ptVecPtr } := by
    cases rb; simp_all
  rw [hrb]; clear hrb hx8 hx19 hx24 hx28
  sym_steps to 0x53c
  exact enum_scalar_loop hcode ptVecPtr ysPtr n frameR postGoal hn hpt_bnd hys_bnd ysRem idx _
    hne hsum rfl (by rw [lsl2_ofNat_eq (by omega)]) rfl rfl rfl
    (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd =>
      hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd)

private theorem st2_4h_mregs_eq {r : MachineRegs}
    (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 16)
    (hv0 : r.simd.v0 = pack4h x0 x1 x2 x3)
    (hv1 : r.simd.v1 = pack4h y0 y1 y2 y3) :
    leBytes64 ((simdInterleaveChunk false 1#2 2 0#5 r.readVReg128 0#5).truncate 64) ++
      leBytes64 ((simdInterleaveChunk false 1#2 2 0#5 r.readVReg128 1#5).truncate 64) =
      ptListLeBytes
        [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
          { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ] := by
  have h := st2_4h_bytes_eq 0#5 r.readVReg128 x0 x1 x2 x3 y0 y1 y2 y3
    (by change r.simd.v0.truncate 64 = _; rw [hv0])
    (by change r.simd.v1.truncate 64 = _; rw [hv1])
  simpa only [simdStoreRegsBytes, encodeSimdSizedPure, List.append_nil,
    show (0#5 : BitVec 5) + 1#5 = 1#5 from rfl] using h

set_option maxHeartbeats 400000 in
/-- 4-wide NEON `st2` inner loop (`0x10cc .. 0x10e8`). -/
theorem enum_neon4_loop
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr ysPtr : BitVec 64) (n n4 : Nat) (frameR : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hn4_eq : n4 = n / 4 * 4)
    (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (hys_bnd : ysPtr.toNat + 2 * n ≤ 2 ^ 64) :
    ∀ (blocks cur : Nat) (ysRem : List GF16) (rb : MachineRegs),
      1 ≤ blocks →
      cur + 4 * blocks = n4 →
      cur + ysRem.length = n →
      rb.x8 = BitVec.ofNat 64 n4 →
      rb.x9 = ptVecPtr + BitVec.ofNat 64 (4 * cur) →
      rb.x10 = ysPtr + BitVec.ofNat 64 (2 * cur) →
      rb.x11 = BitVec.ofNat 64 cur - BitVec.ofNat 64 n4 →
      rb.x19 = ysPtr →
      rb.x24 = BitVec.ofNat 64 n →
      rb.x28 = ptVecPtr →
      rb.simd.v0 = pack4h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                          (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)) →
      rb.simd.v10.truncate 64 = 0x0004000400040004#64 →
      (∀ rb_out : MachineRegs,
        rb_out.sp = rb.sp → rb_out.x29 = rb.x29 → rb_out.x14 = rb.x14 →
        rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
        rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr →
        rb_out.simd.v4 = rb.simd.v4 →
        rb_out.simd.v9.truncate 64 = rb.simd.v9.truncate 64 →
        rb_out.simd.v10.truncate 64 = 0x0004000400040004#64 →
        d11To15 rb_out = d11To15 rb →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x554)
          (ctx ∗ regsOwn rb_out ∗
           ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
             (ptListLeBytes (PolyEncoder.enumeratePts cur ysRem)) ∗
           ptsTo (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (gf16ListLeBytes ysRem) ∗
           frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x10cc)
        (ctx ∗ regsOwn rb ∗
         ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * cur)) (4 * ysRem.length) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (gf16ListLeBytes ysRem) ∗
         frameR) postGoal := by
  intro blocks
  revert frameR
  induction blocks with
  | zero => intro _ _ _ _ h1; omega
  | succ b' ih =>
    intro frameR cur ysRem rb _ hb_sum hys_sum hx8 hx9 hx10 hx11 hx19 hx24 hx28 hv0 hv10 hk
    obtain ⟨y0, y1, y2, y3, tail, hys_eq⟩ := list_split4 ysRem (by omega)
    subst hys_eq
    simp only [List.cons_append, List.nil_append, List.length_cons] at hys_sum ⊢
    have hys_split :
        ptsTo (ysPtr + BitVec.ofNat 64 (2 * cur)) .full (gf16ListLeBytes (y0 :: y1 :: y2 :: y3 :: tail)) =
        (ptsToU64 (ysPtr + BitVec.ofNat 64 (2 * cur)) .full
           ((pack4h y0.value y1.value y2.value y3.value).truncate 64) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * (cur + 4))) .full (gf16ListLeBytes tail)) := by
      change ptsTo _ .full (gf16ListLeBytes ([y0, y1, y2, y3] ++ tail)) = _
      have hlen8 : (gf16ListLeBytes [y0, y1, y2, y3]).length = 8 := rfl
      rw [gf16ListLeBytes_append, ptsTo_append (by rw [hlen8, gf16ListLeBytes_length]; omega),
          hlen8, ptsTo_gf16_4, bv_add_ofNat_add, show 2 * cur + 8 = 2 * (cur + 4) by omega]
    have hpt_split :
        ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * cur)) (4 * (tail.length + 1 + 1 + 1 + 1)) =
        (ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * cur)) 16 ∗
         ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 4))) (4 * tail.length)) := by
      rw [show 4 * (tail.length + 1 + 1 + 1 + 1) = 16 + 4 * tail.length by omega,
          ptsToUninit_add (by omega), bv_add_ofNat_add, show 4 * cur + 16 = 4 * (cur + 4) by omega]
    rw [hys_split, hpt_split]
    have hrb : rb = { rb with
        x8 := BitVec.ofNat 64 n4,
        x9 := ptVecPtr + BitVec.ofNat 64 (4 * cur),
        x10 := ysPtr + BitVec.ofNat 64 (2 * cur),
        x11 := BitVec.ofNat 64 cur - BitVec.ofNat 64 n4,
        x19 := ysPtr, x24 := BitVec.ofNat 64 n, x28 := ptVecPtr,
        simd := { rb.simd with v0 := pack4h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                                            (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)) } } := by
      clear hv10; cases rb; rename_i simd; cases simd; simp_all
    rw [hrb]; clear hrb hx8 hx9 hx10 hx11 hx19 hx24 hx28 hv0
    sym_steps
    have hv10_pack : rb.simd.v10.truncate 64 = (pack4h 4#16 4#16 4#16 4#16).truncate 64 := by
      rw [hv10]; decide
    have hv0_next :
        zipSimdLanes false 16
          (pack4h (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                  (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3)))
          rb.simd.v10 (fun a b => if false = true then a - b else a + b) =
        pack4h (BitVec.ofNat 16 (cur + 4)) (BitVec.ofNat 16 (cur + 4 + 1))
               (BitVec.ofNat 16 (cur + 4 + 2)) (BitVec.ofNat 16 (cur + 4 + 3)) := by
      rw [zipSimdLanes_add_4h _ _ _ _ 4#16 4#16 4#16 4#16 hv10_pack
        (fun a b => if false = true then a - b else a + b) (fun _ _ => rfl)]
      have add16 (m k : Nat) : BitVec.ofNat 16 m + BitVec.ofNat 16 k = BitVec.ofNat 16 (m + k) :=
        (@BitVec.ofNat_add 16 m k).symm
      rw [add16, add16, add16, add16,
          show cur + 1 + 4 = cur + 4 + 1 by omega,
          show cur + 2 + 4 = cur + 4 + 2 by omega,
          show cur + 3 + 4 = cur + 4 + 3 by omega]
    have hx11_next : (BitVec.ofNat 64 cur - BitVec.ofNat 64 n4) + 4#64 =
        BitVec.ofNat 64 (cur + 4) - BitVec.ofNat 64 n4 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          BitVec.add_comm (-BitVec.ofNat 64 n4) 4#64, ← BitVec.add_assoc, ← BitVec.ofNat_add]
    sym_branch hbr_more
    · rcases b' with _ | b2
      · exfalso
        have hn4_cur : n4 = cur + 4 := by omega
        rw [hx11_next, hn4_cur, BitVec.sub_self] at hbr_more
        simp at hbr_more
      · have hx9_next : ptVecPtr + BitVec.ofNat 64 (4 * cur + 16) =
            ptVecPtr + BitVec.ofNat 64 (4 * (cur + 4)) := rfl
        have hx10_next : ysPtr + BitVec.ofNat 64 (2 * cur + 8) =
            ysPtr + BitVec.ofNat 64 (2 * (cur + 4)) := rfl
        refine reaches_perm_from_2nd
          (ih (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
                 (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])) ∗
               ptsToU64 (ysPtr + BitVec.ofNat 64 (2 * cur)) .full
                 ((pack4h y0.value y1.value y2.value y3.value).truncate 64) ∗ frameR)
            (cur + 4) tail _ (by omega) (by omega) (by omega)
            rfl hx9_next hx10_next hx11_next rfl rfl rfl hv0_next hv10
            (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4 hv9 hv10' hd11 => ?_))
          (by rw [st2_4h_mregs_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
                y0.value y1.value y2.value y3.value]
              · rw [enumeratePts_4]; sep_cancel
              · rfl
              · exact zext128_trunc64_pack4h _ _ _ _)
        have hpt_join :
            (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
               (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])) ∗
             ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * (cur + 4))) .full
               (ptListLeBytes (PolyEncoder.enumeratePts (cur + 4) tail))) =
            ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
              (ptListLeBytes (PolyEncoder.enumeratePts cur ([y0, y1, y2, y3] ++ tail))) := by
          rw [enumeratePts_append]
          have hlen16 : (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])).length = 16 := rfl
          rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil,
              ptListLeBytes_append,
              ptsTo_append (by rw [hlen16, ptListLeBytes_length, enumeratePts_length]; omega),
              hlen16, bv_add_ofNat_add, hx9_next]
        refine reaches_perm_from_2nd
          (hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4 hv9 hv10' hd11)
          (by sep_rw [hys_split.symm]; sep_rw [hpt_join]; dsimp only [List.cons_append, List.nil_append]; sep_cancel)
    · rcases b' with _ | b2
      · have hn4_cur : n4 = cur + 4 := by omega
        sym_steps
        sym_branch hbr_exact
        · have hnn4 : n = n4 := by
            simp at hbr_exact
            have ht := congrArg BitVec.toNat hbr_exact
            rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
          have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst htail_nil
          refine reaches_perm_from_2nd
            (hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv10 rfl) ?_
          simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]
          rw [st2_4h_mregs_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
            (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
            y0.value y1.value y2.value y3.value]
          · dsimp only [List.cons_append, List.nil_append]; rw [enumeratePts_4]; sep_rw [hys_split.symm]; sep_cancel
          · rfl
          · exact zext128_trunc64_pack4h _ _ _ _
        · have hne_nn4 : n ≠ n4 := by intro heq; subst heq; simp at hbr_exact
          have htail_ne : tail ≠ [] := by intro hnil; subst hnil; simp at hys_sum; omega
          sym_steps to 0x534
          refine reaches_perm_from_2nd
            (enum_scalar_from_534 hcode ptVecPtr ysPtr tail n4 n
              (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
                 (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])) ∗
               ptsToU64 (ysPtr + BitVec.ofNat 64 (2 * cur)) .full
                 ((pack4h y0.value y1.value y2.value y3.value).truncate 64) ∗ frameR)
              _ postGoal hn hpt_bnd hys_bnd htail_ne (by omega) rfl rfl rfl rfl
              (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hsimd => ?_))
            (by rw [st2_4h_mregs_eq (BitVec.ofNat 16 cur) (BitVec.ofNat 16 (cur + 1))
                  (BitVec.ofNat 16 (cur + 2)) (BitVec.ofNat 16 (cur + 3))
                  y0.value y1.value y2.value y3.value]
                · rw [hn4_cur, enumeratePts_4]; sep_cancel
                · rfl
                · exact zext128_trunc64_pack4h _ _ _ _)
          have hpt_join :
              (ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
                 (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])) ∗
               ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * n4)) .full
                 (ptListLeBytes (PolyEncoder.enumeratePts n4 tail))) =
              ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * cur)) .full
                (ptListLeBytes (PolyEncoder.enumeratePts cur (y0 :: y1 :: y2 :: y3 :: tail))) := by
            subst hn4_cur
            change _ = ptsTo _ .full (ptListLeBytes (PolyEncoder.enumeratePts cur ([y0, y1, y2, y3] ++ tail)))
            rw [enumeratePts_append]
            have hlen16 : (ptListLeBytes (PolyEncoder.enumeratePts cur [y0, y1, y2, y3])).length = 16 := rfl
            rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil,
                ptListLeBytes_append,
                ptsTo_append (by rw [hlen16, ptListLeBytes_length, enumeratePts_length]; omega),
                hlen16, bv_add_ofNat_add]; rfl
          refine reaches_perm_from_2nd
            (hk rb_out hsp h29 h14 h24 h25 h26 h27 h28
              (by rw [hsimd]) (by rw [hsimd]) (by rw [hsimd]; exact hv10)
              (by simp only [d11To15, hsimd]))
            (by rw [hn4_cur]
                sep_rw [hys_split.symm]
                rw [← hn4_cur]
                sep_rw [hpt_join]; dsimp only [List.cons_append, List.nil_append]; sep_cancel)
      · exfalso
        have hlt_n4 : cur + 4 < n4 := by omega
        have hn4_le : n4 ≤ 65536 := by omega
        have hne_x11 : BitVec.ofNat 64 (cur + 4) - BitVec.ofNat 64 n4 ≠ 0#64 := by
          intro heq
          have h2 : BitVec.ofNat 64 (cur + 4) = BitVec.ofNat 64 n4 := by
            rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (cur + 4)) (BitVec.ofNat 64 n4),
                heq, BitVec.zero_add]
          have ht := congrArg BitVec.toNat h2
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
          omega
        rw [hx11_next] at hbr_more
        simp [hne_x11] at hbr_more

/-- Entry wrapper at `0x10b0` (`dup v0.4h, w11; ...; orr v0.8b, v0.8b, v9.8b`) feeding `enum_neon4_loop`. -/
theorem enum_neon4_from_10b0
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (ptVecPtr ysPtr : BitVec 64) (ysRem : List GF16) (start n : Nat) (frameR : SepProp)
    (rb : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hn : n ≤ 65536) (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (hys_bnd : ysPtr.toNat + 2 * n ≤ 2 ^ 64)
    (halign4 : start % 4 = 0) (hge4 : start + 4 ≤ n) (hsum : start + ysRem.length = n)
    (hx8 : rb.x8 = BitVec.ofNat 64 start) (hx19 : rb.x19 = ysPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 n) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = rb.sp → rb_out.x29 = rb.x29 → rb_out.x14 = rb.x14 →
      rb_out.x24 = BitVec.ofNat 64 n → rb_out.x25 = rb.x25 → rb_out.x26 = rb.x26 →
      rb_out.x27 = rb.x27 → rb_out.x28 = ptVecPtr →
      rb_out.simd.v4 = rb.simd.v4 →
      rb_out.simd.v9.truncate 64 = 0x0003000200010000#64 →
      rb_out.simd.v10.truncate 64 = 0x0004000400040004#64 →
      d11To15 rb_out = d11To15 rb →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x554)
        (ctx ∗ regsOwn rb_out ∗
         ptsTo (ptVecPtr + BitVec.ofNat 64 (4 * start)) .full
           (ptListLeBytes (PolyEncoder.enumeratePts start ysRem)) ∗
         ptsTo (ysPtr + BitVec.ofNat 64 (2 * start)) .full (gf16ListLeBytes ysRem) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x10b0)
      (ctx ∗ regsOwn rb ∗
       ptsToUninit (ptVecPtr + BitVec.ofNat 64 (4 * start)) (4 * ysRem.length) ∗
       ptsTo (ysPtr + BitVec.ofNat 64 (2 * start)) .full (gf16ListLeBytes ysRem) ∗
       frameR) postGoal := by
  have hrb : rb = { rb with
      x8 := BitVec.ofNat 64 start, x19 := ysPtr,
      x24 := BitVec.ofNat 64 n, x28 := ptVecPtr } := by
    clear hv9 hv10; cases rb; simp_all
  rw [hrb]; clear hrb hx8 hx19 hx24 hx28
  sym_steps to 0x10cc
  let n4 := n / 4 * 4
  let blocks := (n4 - start) / 4
  have hand4 : BitVec.ofNat 64 n &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 n4 :=
    bv_and_mask4_eq hn
  have hstart_mod4 : (BitVec.ofNat 64 start).toNat % 4 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 64)]; exact halign4
  have hv0_init :
      (((mapSimdLanes false 16 0#128
          (fun _ => ((BitVec.ofNat 64 start).zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) |||
          rb.simd.v9).truncate 64).zeroExtend 128) =
      pack4h (BitVec.ofNat 16 start) (BitVec.ofNat 16 (start + 1))
             (BitVec.ofNat 16 (start + 2)) (BitVec.ofNat 16 (start + 3)) := by
    rw [dup4h_orr_seq4 hv9 (BitVec.ofNat 64 start) hstart_mod4]
    have htr : (BitVec.ofNat 64 start).truncate 16 = BitVec.ofNat 16 start := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [htr, BitVec.add_zero, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact enum_neon4_loop hcode ptVecPtr ysPtr n n4 frameR postGoal hn rfl hpt_bnd hys_bnd
    blocks start ysRem _ (by omega) (by omega) hsum
    hand4 (by rw [lsl2_ofNat_eq (by omega)]) (by rw [lsl1_ofNat_eq (by omega)]) (by rw [hand4])
    rfl rfl rfl hv0_init hv10
    (fun rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4 hv9' hv10' hd11 =>
      hk rb_out hsp h29 h14 h24 h25 h26 h27 h28 hv4 (hv9'.trans hv9) hv10' hd11)

end SubLoops

end LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops
