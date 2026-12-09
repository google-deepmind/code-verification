/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Constant-Time Compare (`ChunkedRecvEkCt2Compare`)

Proves `ek_ct2_compare_reaches` for the inline SIMD/scalar XOR-accumulate MAC compare block
(`0x360..0x4c8` of `ekSentCt1RecvRecvCt2ChunkAtom`, including `0x4c4: bl is_non_zero`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Compare

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 regsOwn StackBelow Reaches
  sepConj_emp ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (compare_prefix)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (ekSentCt1RecvRecvCt2ChunkAtom isNonZeroAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  isNonZeroCallSpec isNonZeroCallSpec_frameX16 isNonZeroCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_pure_pull bv8_or_eq_zero_iff bv8_xor_eq_zero_iff compare_prefix_of_zero_iff
  horizOr64 horizOr64_eq_zero_iff word64_xor_eq_zero_iff
  SpSimdEq spSimdEq_trans
)

attribute [local simp] isNonZeroCallSpec_frameX16 isNonZeroCallSpec_frameX30
attribute [local irreducible] word64OfBytesLE word128OfBytesLE

/-! ## 1. Concrete-Metavariable-Free Separation-Logic & BitVec Helpers -/

private theorem reaches_with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest target : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ target) post)
    (hperm : (ctx ∗ regsOwn rb ∗ rest) ⊢ (ctx ∗ regsOwn rb ∗ target)) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  Reaches.mono_pre hperm h

private theorem reaches_merge2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regs A1 A2 A B1 B2 B frame : SepProp} {post : BitVec 64 → SepProp}
    (hA : (A1 ∗ A2) = A) (hB : (B1 ∗ B2) = B)
    (h : Reaches onExit pc (ctx ∗ regs ∗ A ∗ B ∗ frame) post) :
    Reaches onExit pc (ctx ∗ regs ∗ B1 ∗ A1 ∗ A2 ∗ B2 ∗ frame) post := by
  refine Reaches.mono_pre ?_ h
  have hp : (ctx ∗ regs ∗ B1 ∗ A1 ∗ A2 ∗ B2 ∗ frame) ⊢
      (ctx ∗ regs ∗ (A1 ∗ A2) ∗ (B1 ∗ B2) ∗ frame) := by sep_perm
  rw [hA, hB] at hp; exact hp

private theorem reaches_step2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regs A1 A2 B1 B2 frame : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regs ∗ A2 ∗ B2 ∗ (A1 ∗ B1 ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regs ∗ B1 ∗ A1 ∗ A2 ∗ B2 ∗ frame) post :=
  Reaches.mono_pre (by sep_perm) h

private theorem reaches_unframe2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regs A1 A2 A B1 B2 B frame : SepProp} {post : BitVec 64 → SepProp}
    (hA : (A1 ∗ A2) = A) (hB : (B1 ∗ B2) = B)
    (h : Reaches onExit pc (ctx ∗ regs ∗ A ∗ B ∗ frame) post) :
    Reaches onExit pc (ctx ∗ regs ∗ A2 ∗ B2 ∗ (A1 ∗ B1 ∗ frame)) post := by
  refine Reaches.mono_pre ?_ h
  have hp : (ctx ∗ regs ∗ A2 ∗ B2 ∗ (A1 ∗ B1 ∗ frame)) ⊢
      (ctx ∗ regs ∗ (A1 ∗ A2) ∗ (B1 ∗ B2) ∗ frame) := by sep_perm
  rw [hA, hB] at hp; exact hp

private theorem reaches_pull_fourth_pure {φ : Prop} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ rest) post :=
  reaches_pure_pull (φ := φ) (by sep_perm) hk

private theorem scalar_step_x0_trunc8 (bC bM : BitVec 8) (x0 : BitVec 64) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 bC ^^^ BitVec.zeroExtend 64 bM)) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x0)))).truncate 8 =
      ((bC ^^^ bM) ||| x0.truncate 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk8
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hk8, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and]

private theorem d64_step_v0_eq (wC wM acc64 : BitVec 64) :
    BitVec.zeroExtend 128
      (BitVec.truncate 64
        (BitVec.zeroExtend 128
          (BitVec.truncate 64 (BitVec.zeroExtend 128 wC ^^^ BitVec.zeroExtend 128 wM)) |||
         BitVec.zeroExtend 128 acc64)) =
      BitVec.zeroExtend 128 ((wC ^^^ wM) ||| acc64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h64 : i < 64
  · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, hi, h64, decide_true, Bool.true_and]
  · have hge : ((wC ^^^ wM) ||| acc64).getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h64, hge,
      decide_true, decide_false, Bool.false_and, Bool.and_false]

private theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide

private theorem mid_w0_horizOr64 (d : BitVec 64) :
    let x1 := d ||| (d >>> 32)
    let x2 := x1 ||| (x1 >>> 16)
    let x3 := if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then x2 >>> 8
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then x2.sshiftRight 8
      else (x2 >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x2) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x3)))).truncate 8 =
      horizOr64 d := by
  dsimp only [horizOr64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk8
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.truncate_eq_setWidth, ubfm_beq_self]

private theorem truncate64_append_self_shr64 (v16 : BitVec 128) :
    BitVec.truncate 64 (v16 ||| BitVec.truncate 128 ((v16 ++ v16) >>> 64)) =
      (v16.truncate 64 ||| (v16 >>> 64).truncate 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi128 : i < 128 := by omega
  have h64i : 64 + i < 128 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi, hi128, h64i,
    decide_true, Bool.true_and, ↓reduceIte]

private theorem eq32_w0_horizOr64 (v16 : BitVec 128) :
    let v64 := BitVec.truncate 64 (v16 ||| BitVec.truncate 128 (((v16 ++ v16)) >>> 64))
    let x1 := v64 ||| (v64 >>> 32)
    let x2 := x1 ||| (x1 >>> 16)
    let x3 := if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then x2 >>> 8
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then x2.sshiftRight 8
      else (x2 >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x2) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x3)))).truncate 8 =
      horizOr64 (v16.truncate 64 ||| (v16 >>> 64).truncate 64) :=
  (mid_w0_horizOr64 _).trans (congrArg horizOr64 (truncate64_append_self_shr64 v16))

private theorem word128_pair_xor_eq_zero_iff {m c : List (BitVec 8)}
    (hm : m.length = 32) (hc : c.length = 32) :
    ((word128OfBytesLE c 16 ^^^ word128OfBytesLE m 16) |||
     (word128OfBytesLE c 0 ^^^ word128OfBytesLE m 0)) = 0#128 ↔ m = c := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
  constructor
  · rintro ⟨h16, h0⟩
    have hb0 := congrArg leBytes128 h0
    have hb16 := congrArg leBytes128 h16
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)] at hb0
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)] at hb16
    simp only [List.drop_zero] at hb0
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hb16
    rw [← List.take_append_drop 16 m, ← List.take_append_drop 16 c, hb0.symm, hb16.symm]
  · rintro rfl; exact ⟨rfl, rfl⟩

private theorem truncate64_zeroExtend128 (x : BitVec 64) :
    (BitVec.zeroExtend 128 x).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi,
    show i < 128 by omega, decide_true, Bool.true_and]

private theorem fold128_eq_zero_iff (v16 : BitVec 128) :
    (v16.truncate 64 ||| (v16 >>> 64).truncate 64) = 0#64 ↔ v16 = 0#128 := by
  constructor
  · intro hz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun x : BitVec 64 => x.getLsbD i) hz
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
        BitVec.getLsbD_zero, h64, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hb
      rw [BitVec.getLsbD_zero]; exact hb.1
    · have hb := congrArg (fun x : BitVec 64 => x.getLsbD (i - 64)) hz
      have hi64 : i - 64 < 64 := by omega
      have hadd64 : 64 + (i - 64) = i := by omega
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, hi64, hadd64, decide_true,
        Bool.true_and, Bool.or_eq_false_iff] at hb
      rw [BitVec.getLsbD_zero]; exact hb.2
  · rintro rfl; rfl

/-! ## 2. Inner Scalar & 64-Bit Loop Lemmas -/

private theorem scalar_xor_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl) :
    ∀ (mTail cTail : List (BitVec 8)) (rb : MachineRegs) (pM pC : BitVec 64),
      mTail ≠ [] → mTail.length ≤ 32 → mTail.length ≤ cTail.length →
      pM.toNat + mTail.length ≤ 2 ^ 64 → pC.toNat + cTail.length ≤ 2 ^ 64 →
      rb.x8 = pM → rb.x9 = pC → rb.x10 = BitVec.ofNat 64 mTail.length →
      (∀ rb' : MachineRegs,
        (rb'.x0.truncate 8 = 0#8 ↔ (rb.x0.truncate 8 = 0#8 ∧ mTail = cTail.take mTail.length)) →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
        rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
        SpSimdEq rb rb' →
        Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x4c4#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo pM .full mTail ∗ ptsTo pC .full cTail ∗ frame) post) →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x4ac#64)
        (ctx ∗ regsOwn rb ∗ ptsTo pM .full mTail ∗ ptsTo pC .full cTail ∗ frame) post
  | [], _, _, _, _, hne, _, _, _, _, _, _, _, _ => absurd rfl hne
  | _ :: _, [], _, _, _, _, _, hle, _, _, _, _, _, _ => by simp at hle
  | bM :: ms, bC :: cs, rb, pM, pC, _, hm_le32, hle, hpM_bnd, hpC_bnd, hx8, hx9, hx10, hk => by
    subst hx8 hx9
    have hm_split : (bM :: ms) = [bM] ++ ms := rfl
    have hc_split : (bC :: cs) = [bC] ++ cs := rfl
    rw [hm_split, ptsTo_append (addr := rb.x8) (dq := .full) (bs1 := [bM]) (by simp at hpM_bnd ⊢; omega),
        hc_split, ptsTo_append (addr := rb.x9) (dq := .full) (bs1 := [bC]) (by simp at hpC_bnd ⊢; omega)]
    change Reaches onExit _
      (ctx ∗ regsOwn rb ∗ (ptsTo rb.x8 .full [bM] ∗ ptsTo (rb.x8 + 1#64) .full ms) ∗
        (ptsTo rb.x9 .full [bC] ∗ ptsTo (rb.x9 + 1#64) .full cs) ∗ frame) post
    cases ms with
    | nil =>
      have hx10_1 : rb.x10 = 1#64 := hx10
      sym_steps 5
      sym_branch hbr
      · exfalso; rw [hx10_1] at hbr; simp at hbr
      · have hm_back : (ptsTo rb.x8 .full [bM] ∗ ptsTo (rb.x8 + 1#64) .full []) =
            ptsTo rb.x8 .full [bM] := by simp [ptsTo_nil, sepConj_emp]
        have hc_back : (ptsTo rb.x9 .full [bC] ∗ ptsTo (rb.x9 + 1#64) .full cs) =
            ptsTo rb.x9 .full (bC :: cs) :=
          (ptsTo_append (addr := rb.x9) (dq := .full) (bs1 := [bC]) (bs2 := cs)
            (by simp at hpC_bnd ⊢; omega)).symm
        refine reaches_merge2 hm_back hc_back
          (hk _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by prove_sp_simd))
        rw [scalar_step_x0_trunc8, bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff]
        simp only [List.length_singleton, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    | cons bM2 ms2 =>
      have hlen_le32' : (bM2 :: ms2).length ≤ 32 := by simp at hm_le32 ⊢; omega
      have hlt_len : (bM :: bM2 :: ms2).length < 2 ^ 64 := by simp at hm_le32 ⊢; omega
      have h1_le_bv : 1#64 ≤ BitVec.ofNat 64 (bM :: bM2 :: ms2).length := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hlt_len]; simp
      have hx10_next : rb.x10 - 1#64 = BitVec.ofNat 64 (bM2 :: ms2).length := by
        rw [hx10]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le h1_le_bv]
        simp only [BitVec.toNat_ofNat, List.length_cons] at hm_le32 ⊢; omega
      sym_steps 5
      sym_branch hbr
      · refine reaches_step2
          (scalar_xor_loop_reaches hcode (bM2 :: ms2) cs _ (rb.x8 + 1#64) (rb.x9 + 1#64)
            (by simp) hlen_le32' (by simpa using hle)
            (add_ofNat_bound (ptr := rb.x8) (n1 := 1) (n2 := (bM2 :: ms2).length) (by simp at hpM_bnd ⊢; omega))
            (add_ofNat_bound (ptr := rb.x9) (n1 := 1) (n2 := cs.length) (by simp at hpC_bnd ⊢; omega))
            rfl rfl hx10_next ?_)
        intro rb' hiff' h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 hsp'
        have hm_back : (ptsTo rb.x8 .full [bM] ∗ ptsTo (rb.x8 + 1#64) .full (bM2 :: ms2)) =
            ptsTo rb.x8 .full (bM :: bM2 :: ms2) :=
          (ptsTo_append (addr := rb.x8) (dq := .full) (bs1 := [bM]) (bs2 := bM2 :: ms2)
            (by simp at hpM_bnd ⊢; omega)).symm
        have hc_back : (ptsTo rb.x9 .full [bC] ∗ ptsTo (rb.x9 + 1#64) .full cs) =
            ptsTo rb.x9 .full (bC :: cs) :=
          (ptsTo_append (addr := rb.x9) (dq := .full) (bs1 := [bC]) (bs2 := cs)
            (by simp at hpC_bnd ⊢; omega)).symm
        refine reaches_unframe2 hm_back hc_back
          (hk rb' ?_ h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
            (spSimdEq_trans (by prove_sp_simd) hsp'))
        rw [hiff', scalar_step_x0_trunc8, bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff]
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1.symm, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1.symm, h2⟩, h3⟩⟩
      · exfalso
        have hx10_eq1 : rb.x10 = 1#64 := bne_eq_false_iff_eq.mp hbr
        rw [hx10] at hx10_eq1
        have ht := congrArg BitVec.toNat hx10_eq1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_len] at ht; simp at ht

private theorem take_eight_mul_succ {α : Type} (xs : List α) (k : Nat) :
    xs.take (8 * (k + 1)) = xs.take 8 ++ (xs.drop 8).take (8 * k) := by
  have heq : 8 * (k + 1) = 8 + 8 * k := by omega
  rw [heq, List.take_add]

private theorem d64_xor_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl) :
    ∀ (k : Nat) (mBs cBs : List (BitVec 8)) (rb : MachineRegs) (pM pC : BitVec 64) (acc64 : BitVec 64),
      1 ≤ k → k ≤ 3 → 8 * k ≤ mBs.length → 8 * k ≤ cBs.length →
      mBs.length ≤ 32 → cBs.length ≤ 32 →
      pM.toNat + mBs.length ≤ 2 ^ 64 → pC.toNat + cBs.length ≤ 2 ^ 64 →
      rb.x11 = pM → rb.x10 = pC → rb.x9 = 0#64 - BitVec.ofNat 64 (8 * k) →
      rb.simd.v0 = acc64.zeroExtend 128 →
      (∀ (rb' : MachineRegs) (accOut : BitVec 64),
        rb'.simd.v0.truncate 64 = accOut →
        (accOut = 0#64 ↔ (acc64 = 0#64 ∧ mBs.take (8 * k) = cBs.take (8 * k))) →
        rb'.x8 = rb.x8 → rb'.x13 = rb.x13 →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
        rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
        SpSimdEq rb rb' →
        Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x47c#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo pM .full mBs ∗ ptsTo pC .full cBs ∗ frame) post) →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x464#64)
        (ctx ∗ regsOwn rb ∗ ptsTo pM .full mBs ∗ ptsTo pC .full cBs ∗ frame) post := by
  intro k
  induction k generalizing frame with
  | zero => intro _ _ _ _ _ _ hk1; omega
  | succ k' ih =>
    intro mBs cBs rb pM pC acc64 _ hk3 hm_len hc_len hm32 hc32 hpM_bnd hpC_bnd hx11 hx10 hx9 hv0 hk
    subst hx11 hx10
    have hm_eq : mBs = mBs.take 8 ++ mBs.drop 8 := (List.take_append_drop 8 mBs).symm
    have hc_eq : cBs = cBs.take 8 ++ cBs.drop 8 := (List.take_append_drop 8 cBs).symm
    have hm8 : (mBs.take 8).length = 8 := by simp; omega
    have hc8 : (cBs.take 8).length = 8 := by simp; omega
    have hm_sum : (mBs.take 8).length + (mBs.drop 8).length ≤ 2 ^ 64 := by simp [hm8]; omega
    have hc_sum : (cBs.take 8).length + (cBs.drop 8).length ≤ 2 ^ 64 := by simp [hc8]; omega
    conv_lhs => rw [hm_eq, hc_eq]
    rw [ptsTo_append (addr := rb.x11) (dq := .full) (bs1 := mBs.take 8) hm_sum, hm8,
        ptsTo_append (addr := rb.x10) (dq := .full) (bs1 := cBs.take 8) hc_sum, hc8]
    let stepAcc := (word64OfBytesLE (cBs.take 8) 0 ^^^ word64OfBytesLE (mBs.take 8) 0) ||| acc64
    cases k' with
    | zero =>
      have hx9_8 : rb.x9 + 8#64 = 0#64 := by rw [hx9]; decide
      sym_steps 5
      sym_branch hbr
      · exfalso; rw [hx9_8] at hbr; simp at hbr
      · have hm_back : (ptsTo rb.x11 .full (mBs.take 8) ∗ ptsTo (rb.x11 + 8#64) .full (mBs.drop 8)) =
            ptsTo rb.x11 .full mBs := by
          have := (ptsTo_append (addr := rb.x11) (dq := .full) (bs1 := mBs.take 8)
            (bs2 := mBs.drop 8) hm_sum).symm
          rw [hm8, ← hm_eq] at this; exact this
        have hc_back : (ptsTo rb.x10 .full (cBs.take 8) ∗ ptsTo (rb.x10 + 8#64) .full (cBs.drop 8)) =
            ptsTo rb.x10 .full cBs := by
          have := (ptsTo_append (addr := rb.x10) (dq := .full) (bs1 := cBs.take 8)
            (bs2 := cBs.drop 8) hc_sum).symm
          rw [hc8, ← hc_eq] at this; exact this
        refine reaches_merge2 hm_back hc_back
          (hk _ stepAcc ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by prove_sp_simd))
        · rw [hv0, d64_step_v0_eq, truncate64_zeroExtend128]
        · dsimp only [stepAcc]
          rw [BitVec.or_eq_zero_iff, word64_xor_eq_zero_iff hm8 hc8]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
    | succ k'' =>
      have hx9_ne0 : rb.x9 + 8#64 ≠ 0#64 := by
        rw [hx9]; rcases (by omega : k'' = 0 ∨ k'' = 1) with rfl | rfl <;> decide
      have hx9_next : rb.x9 + 8#64 = 0#64 - BitVec.ofNat 64 (8 * (k'' + 1)) := by
        rw [hx9]; rcases (by omega : k'' = 0 ∨ k'' = 1) with rfl | rfl <;> decide
      sym_steps 5
      sym_branch hbr
      · refine reaches_step2
          (ih (mBs.drop 8) (cBs.drop 8) _ (rb.x11 + 8#64) (rb.x10 + 8#64) stepAcc
            (by omega) (by omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
            (add_ofNat_bound (ptr := rb.x11) (n1 := 8) (n2 := (mBs.drop 8).length) (by simp; omega))
            (add_ofNat_bound (ptr := rb.x10) (n1 := 8) (n2 := (cBs.drop 8).length) (by simp; omega))
            rfl rfl hx9_next ?_ ?_)
        · rw [hv0, d64_step_v0_eq]
        · intro rb' accOut haccOut hiff' hx8' hx13' h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 hsp'
          have hm_back : (ptsTo rb.x11 .full (mBs.take 8) ∗ ptsTo (rb.x11 + 8#64) .full (mBs.drop 8)) =
              ptsTo rb.x11 .full mBs := by
            have := (ptsTo_append (addr := rb.x11) (dq := .full) (bs1 := mBs.take 8)
              (bs2 := mBs.drop 8) hm_sum).symm
            rw [hm8, ← hm_eq] at this; exact this
          have hc_back : (ptsTo rb.x10 .full (cBs.take 8) ∗ ptsTo (rb.x10 + 8#64) .full (cBs.drop 8)) =
              ptsTo rb.x10 .full cBs := by
            have := (ptsTo_append (addr := rb.x10) (dq := .full) (bs1 := cBs.take 8)
              (bs2 := cBs.drop 8) hc_sum).symm
            rw [hc8, ← hc_eq] at this; exact this
          refine reaches_unframe2 hm_back hc_back
            (hk rb' accOut haccOut ?_ hx8' hx13' h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
              (spSimdEq_trans (by prove_sp_simd) hsp'))
          rw [hiff', take_eight_mul_succ mBs (k'' + 1), take_eight_mul_succ cBs (k'' + 1)]
          dsimp only [stepAcc]
          rw [BitVec.or_eq_zero_iff, word64_xor_eq_zero_iff hm8 hc8]
          constructor
          · rintro ⟨⟨hhead, hacc0⟩, htail⟩; refine ⟨hacc0, ?_⟩; rw [hhead, htail]
          · rintro ⟨hacc0, hboth⟩
            have hhead : mBs.take 8 = cBs.take 8 := by
              have ht := congrArg (List.take 8) hboth
              rw [List.take_append, List.take_append] at ht
              simpa [List.take_take, hm8, hc8] using ht
            rw [hhead, List.append_cancel_left_eq] at hboth
            exact ⟨⟨hhead, hacc0⟩, hboth⟩
      · exact absurd (bne_eq_false_iff_eq.mp hbr) hx9_ne0

/-! ## 3. Branch Sub-Block Lemmas (`mac.length = 32`, `8..31`, `1..7`) -/

private abbrev CompareRest (sp : BitVec 64) (stackRem : Nat) (macPtr hmacPtr : BitVec 64)
    (mac computedMac : List (BitVec 8)) (frame : SepProp) : SepProp :=
  StackBelow sp stackRem ∗
  ptsToU64 (sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
  ptsToU64 (sp + 0x30#64) .full macPtr ∗
  ptsToU64 (sp + 0x4f0#64) .full 32#64 ∗
  ptsTo macPtr .full mac ∗
  ptsTo hmacPtr .full computedMac ∗ frame

private abbrev CompareCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (rb : MachineRegs) (stackRem : Nat) (macPtr hmacPtr : BitVec 64)
    (mac computedMac : List (BitVec 8)) (frame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ rb' : MachineRegs,
    rb'.x0 = (compare_prefix mac computedMac).zeroExtend 64 →
    rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
    rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
    rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
    SpSimdEq rb rb' →
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x4c8#64)
      (ctx ∗ regsOwn rb' ∗ CompareRest rb.sp stackRem macPtr hmacPtr mac computedMac frame) post

private theorem mask8_of_fin32 :
    ∀ m : Fin 32, 8 ≤ m.1 →
      (BitVec.ofNat 64 m.1 &&& 0x7ffffffffffffff8#64) = BitVec.ofNat 64 (8 * (m.1 / 8)) := by
  decide

private theorem ek_ct2_compare_eq32_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hven_inz : pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id 0x4c4 = none)
    (hinz : AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroCallSpec)
    (rb : MachineRegs) (stackRem : Nat) (macPtr hmacPtr : BitVec 64)
    (mac computedMac : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hst : 16 ≤ stackRem)
    (hm32 : mac.length = 32) (hcomp_len : computedMac.length = 32)
    (hx23 : rb.x23 = 32#64) (hx28 : rb.x28 = hmacPtr)
    (_hm_bnd : macPtr.toNat + mac.length ≤ 2 ^ 64) (_hcomp_bnd : hmacPtr.toNat + 32 ≤ 2 ^ 64)
    (hk : CompareCont onExit pl ctx rb stackRem macPtr hmacPtr mac computedMac frame post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x3d0#64)
      (ctx ∗ regsOwn rb ∗ CompareRest rb.sp stackRem macPtr hmacPtr mac computedMac frame) post := by
  dsimp only [CompareRest]
  have hle_comp : mac.length ≤ computedMac.length := by omega
  subst hx28
  sym_steps 17
  sym_branch hbr_qloop
  · exfalso; rw [hx23] at hbr_qloop; revert hbr_qloop; decide
  · sym_steps 9
    sym_branch hbr_qeq
    · sym_call hinz
      apply reaches_pull_fourth_pure; intro hret_x0
      refine reaches_with_regs
        (hk _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by prove_sp_simd))
        (by dsimp only [CompareRest]; sep_perm)
      rw [hret_x0]; congr 1
      refine compare_prefix_of_zero_iff hle_comp ?_
      rw [eq32_w0_horizOr64, horizOr64_eq_zero_iff, fold128_eq_zero_iff,
          word128_pair_xor_eq_zero_iff hm32 hcomp_len, hm32,
          List.take_of_length_le (by omega)]
    · exfalso; rw [hx23] at hbr_qeq; revert hbr_qeq; decide

private theorem ek_ct2_compare_mid_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hven_inz : pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id 0x4c4 = none)
    (hinz : AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroCallSpec)
    (rb : MachineRegs) (stackRem : Nat) (macPtr hmacPtr : BitVec 64)
    (mac computedMac : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hst : 16 ≤ stackRem)
    (hge8 : 8 ≤ mac.length) (hlt32_nat : mac.length < 32) (hcomp_len : computedMac.length = 32)
    (hx13 : rb.x13 = BitVec.ofNat 64 (128 + mac.length))
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length) (hx28 : rb.x28 = hmacPtr)
    (hm_bnd : macPtr.toNat + mac.length ≤ 2 ^ 64) (_hcomp_bnd : hmacPtr.toNat + 32 ≤ 2 ^ 64)
    (hk : CompareCont onExit pl ctx rb stackRem macPtr hmacPtr mac computedMac frame post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x3c4#64)
      (ctx ∗ regsOwn rb ∗ CompareRest rb.sp stackRem macPtr hmacPtr mac computedMac frame) post := by
  dsimp only [CompareRest]
  have hmac_le : mac.length ≤ 32 := by omega
  have hle_comp : mac.length ≤ computedMac.length := by omega
  let n8 := mac.length / 8
  have hn8_1 : 1 ≤ n8 := by dsimp [n8]; omega
  have hn8_3 : n8 ≤ 3 := by dsimp [n8]; omega
  have hand8 : (rb.x23 &&& 0x7ffffffffffffff8#64) = BitVec.ofNat 64 (8 * n8) := by
    rw [hx23]; exact mask8_of_fin32 ⟨mac.length, hlt32_nat⟩ hge8
  subst hx28
  sym_steps 11
  refine reaches_with_regs
    (d64_xor_loop_reaches
      (frame := StackBelow rb.sp stackRem ∗
        ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
        ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
        ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗ frame)
      hcode n8 mac computedMac _ macPtr rb.x28 0#64
      hn8_1 hn8_3 (by dsimp [n8]; omega) (by dsimp [n8]; omega) hmac_le (by omega)
      hm_bnd (by omega) rfl rfl
      (by simp [hand8]) (by dsimp only; decide) ?_)
    (by sep_perm)
  intro rb1 accOut haccOut hiff8 hx8_1 hx13_1 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 _ hsp1
  have hx8_val : rb1.x8 = BitVec.ofNat 64 (8 * n8) := by rw [hx8_1, hand8]
  have hx23_val : rb1.x23 = BitVec.ofNat 64 mac.length := by rw [h23, hx23]
  have hx13_val : rb1.x13 = BitVec.ofNat 64 (128 + mac.length) := by rw [hx13_1, hx13]
  have hx28_val : rb1.x28 = rb.x28 := h28
  have hsp1_eq : rb1.sp = rb.sp := hsp1.sp_eq
  have hsp1_align : rb1.sp.toNat % 16 = 0 := by rw [hsp1_eq]; exact hsp
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb.sp stackRem ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗
      ptsTo macPtr .full mac ∗ ptsTo rb.x28 .full computedMac ∗ frame)
    (by sep_perm) ?_
  sym_steps 6
  by_cases hrem0 : mac.length = 8 * n8
  · have heq_bv : rb1.x23 = rb1.x8 := by rw [hx23_val, hx8_val, hrem0]
    sym_branch hbr_rem
    · rw [← hsp1_eq]
      sym_call hinz
      apply reaches_pull_fourth_pure; intro hret_x0
      rw [hsp1_eq]
      refine reaches_with_regs
        (hk _ ?_ h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 (by prove_sp_simd))
        (by dsimp only [CompareRest]; sep_perm)
      rw [hret_x0]; congr 1
      refine compare_prefix_of_zero_iff hle_comp ?_
      rw [mid_w0_horizOr64, horizOr64_eq_zero_iff, haccOut, hiff8]
      simp [← hrem0, List.take_length]
    · exfalso; rw [heq_bv] at hbr_rem; simp at hbr_rem
  · have hne_bv : rb1.x23 ≠ rb1.x8 := by
      rw [hx23_val, hx8_val]; intro he
      have ht := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp [n8]; omega)] at ht
      exact hrem0 ht
    sym_branch hbr_rem
    · exact absurd (beq_iff_eq.mp hbr_rem) hne_bv
    · rw [← hsp1_eq]
      sym_steps 5
      rw [hsp1_eq]
      have hm_split : mac = mac.take (8 * n8) ++ mac.drop (8 * n8) :=
        (List.take_append_drop (8 * n8) mac).symm
      have hc_split : computedMac = computedMac.take (8 * n8) ++ computedMac.drop (8 * n8) :=
        (List.take_append_drop (8 * n8) computedMac).symm
      have hmt_len : (mac.take (8 * n8)).length = 8 * n8 := by simp; dsimp [n8]; omega
      have hct_len : (computedMac.take (8 * n8)).length = 8 * n8 := by simp [hcomp_len]; dsimp [n8]; omega
      have hm_sum8 : (mac.take (8 * n8)).length + (mac.drop (8 * n8)).length ≤ 2 ^ 64 := by
        simp [hmt_len]; dsimp [n8]; omega
      have hc_sum8 : (computedMac.take (8 * n8)).length + (computedMac.drop (8 * n8)).length ≤ 2 ^ 64 := by
        simp [hct_len]; dsimp [n8]; omega
      have hm_fwd8 : ptsTo macPtr .full mac =
          (ptsTo macPtr .full (mac.take (8 * n8)) ∗
            ptsTo (macPtr + BitVec.ofNat 64 (8 * n8)) .full (mac.drop (8 * n8))) := by
        conv_lhs => rw [hm_split]
        rw [ptsTo_append (addr := macPtr) (dq := .full) (bs1 := mac.take (8 * n8)) hm_sum8, hmt_len]
      have hc_fwd8 : ptsTo rb.x28 .full computedMac =
          (ptsTo rb.x28 .full (computedMac.take (8 * n8)) ∗
            ptsTo (rb.x28 + BitVec.ofNat 64 (8 * n8)) .full (computedMac.drop (8 * n8))) := by
        conv_lhs => rw [hc_split]
        rw [ptsTo_append (addr := rb.x28) (dq := .full) (bs1 := computedMac.take (8 * n8)) hc_sum8, hct_len]
      rw [hm_fwd8, hc_fwd8]
      have hx10_rem : (rb1.x13 - rb1.x8) - 0x80#64 = BitVec.ofNat 64 (mac.drop (8 * n8)).length := by
        rw [hx13_val, hx8_val]; apply BitVec.eq_of_toNat_eq
        have hle1 : BitVec.ofNat 64 (8 * n8) ≤ BitVec.ofNat 64 (128 + mac.length) := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by dsimp [n8]; omega), Nat.mod_eq_of_lt (by omega)]; dsimp [n8]; omega
        have h1 : (BitVec.ofNat 64 (128 + mac.length) - BitVec.ofNat 64 (8 * n8)).toNat =
            128 + mac.length - 8 * n8 := by
          rw [BitVec.toNat_sub_of_le hle1]; simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp [n8]; omega)]
        have hle2 : 0x80#64 ≤ BitVec.ofNat 64 (128 + mac.length) - BitVec.ofNat 64 (8 * n8) := by
          rw [BitVec.le_def, h1]; change 128 ≤ _; dsimp [n8]; omega
        rw [BitVec.toNat_sub_of_le hle2, h1]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by simp; omega)]; simp; dsimp [n8]; omega
      refine reaches_with_regs
        (scalar_xor_loop_reaches
          (frame := ptsTo macPtr .full (mac.take (8 * n8)) ∗
            ptsTo rb.x28 .full (computedMac.take (8 * n8)) ∗
            StackBelow rb.sp stackRem ∗
            ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
            ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
            ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗ frame)
          hcode (mac.drop (8 * n8)) (computedMac.drop (8 * n8))
          _ (macPtr + BitVec.ofNat 64 (8 * n8)) (rb.x28 + BitVec.ofNat 64 (8 * n8))
          (by intro hnil; have := congrArg List.length hnil; simp at this; dsimp [n8] at this; omega)
          (by simp; omega) (by simp; omega)
          (add_ofNat_bound (ptr := macPtr) (n1 := 8 * n8) (n2 := (mac.drop (8 * n8)).length)
            (by simp; dsimp [n8]; omega))
          (add_ofNat_bound (ptr := rb.x28) (n1 := 8 * n8) (n2 := (computedMac.drop (8 * n8)).length)
            (by simp [hcomp_len]; dsimp [n8]; omega))
          (by rw [hx8_val]) (by rw [hx28_val, hx8_val]) hx10_rem ?_)
        (by sep_perm)
      intro rb2 hiff_rem h19' h20' h21' h22' h23' h24' h25' h26' h27' h28' h29' _ hsp2
      have hsp2_eq : rb2.sp = rb.sp := hsp2.sp_eq
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp stackRem ∗
          ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
          ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
          ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗
          ptsTo macPtr .full mac ∗ ptsTo rb.x28 .full computedMac ∗ frame)
        (by rw [hsp2_eq]; sep_rw [Entails.of_eq hm_fwd8.symm, Entails.of_eq hc_fwd8.symm]; sep_perm) ?_
      have hsp2_align : rb2.sp.toNat % 16 = 0 := by rw [hsp2_eq]; exact hsp
      sym_call hinz
      apply reaches_pull_fourth_pure; intro hret_x0
      rw [hsp2_eq]
      refine reaches_with_regs
        (hk _ ?_ (h19'.trans h19) (h20'.trans h20) (h21'.trans h21) (h22'.trans h22)
          (h23'.trans h23) (h24'.trans h24) (h25'.trans h25) (h26'.trans h26)
          (h27'.trans h27) (h28'.trans h28) (h29'.trans h29) (by prove_sp_simd))
        (by dsimp only [CompareRest]; sep_perm)
      rw [hret_x0]; congr 1
      refine compare_prefix_of_zero_iff hle_comp ?_
      rw [hiff_rem]
      dsimp only
      rw [mid_w0_horizOr64, horizOr64_eq_zero_iff, haccOut, hiff8]
      have hsplit_take : computedMac.take mac.length =
          computedMac.take (8 * n8) ++ (computedMac.drop (8 * n8)).take (mac.length - 8 * n8) := by
        have heq : mac.length = 8 * n8 + (mac.length - 8 * n8) := by dsimp [n8]; omega
        conv_lhs => rw [heq]; exact List.take_add
      simp only [true_and, List.length_drop, hsplit_take]
      constructor
      · rintro ⟨hhead, htail⟩
        conv_rhs => rw [← hhead, ← htail]
        exact hm_split
      · intro heq
        have hhead : mac.take (8 * n8) = computedMac.take (8 * n8) := by
          have ht := congrArg (List.take (8 * n8)) heq; rw [List.take_append] at ht
          simpa [List.take_take, hmt_len, hct_len] using ht
        conv at heq => lhs; rw [hm_split]
        rw [hhead, List.append_cancel_left_eq] at heq
        exact ⟨hhead, heq⟩

private theorem ek_ct2_compare_lt8_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hven_inz : pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id 0x4c4 = none)
    (hinz : AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroCallSpec)
    (rb : MachineRegs) (stackRem : Nat) (macPtr hmacPtr : BitVec 64)
    (mac computedMac : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hst : 16 ≤ stackRem)
    (hmac0 : mac.length ≠ 0) (hlt8_nat : mac.length < 8) (hcomp_len : computedMac.length = 32)
    (hx13 : rb.x13 = BitVec.ofNat 64 (128 + mac.length)) (hx28 : rb.x28 = hmacPtr)
    (hm_bnd : macPtr.toNat + mac.length ≤ 2 ^ 64) (_hcomp_bnd : hmacPtr.toNat + 32 ≤ 2 ^ 64)
    (hk : CompareCont onExit pl ctx rb stackRem macPtr hmacPtr mac computedMac frame post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x380#64)
      (ctx ∗ regsOwn rb ∗ CompareRest rb.sp stackRem macPtr hmacPtr mac computedMac frame) post := by
  dsimp only [CompareRest]
  have hmac_le : mac.length ≤ 32 := by omega
  have hle_comp : mac.length ≤ computedMac.length := by omega
  subst hx28
  sym_steps 8
  have hx10_eq : rb.x13 - 0x80#64 = BitVec.ofNat 64 mac.length := by
    rw [hx13]; apply BitVec.eq_of_toNat_eq
    have hle128 : 0x80#64 ≤ BitVec.ofNat 64 (128 + mac.length) := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle128]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; omega
  refine reaches_with_regs
    (scalar_xor_loop_reaches
      (frame := StackBelow rb.sp stackRem ∗
        ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
        ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
        ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗ frame)
      hcode mac computedMac _ macPtr rb.x28
      (by intro hnil; subst hnil; simp at hmac0)
      hmac_le hle_comp hm_bnd (by omega)
      rfl rfl hx10_eq ?_)
    (by sep_perm)
  intro rb1 hiff1 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 _ hsp1
  have hsp1_eq : rb1.sp = rb.sp := hsp1.sp_eq
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp stackRem ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗
      ptsTo macPtr .full mac ∗ ptsTo rb.x28 .full computedMac ∗ frame)
    (by rw [hsp1_eq]; sep_perm) ?_
  have hsp1_align : rb1.sp.toNat % 16 = 0 := by rw [hsp1_eq]; exact hsp
  sym_call hinz
  apply reaches_pull_fourth_pure; intro hret_x0
  rw [hsp1_eq]
  refine reaches_with_regs
    (hk _ ?_ h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 (by prove_sp_simd))
    (by dsimp only [CompareRest]; sep_perm)
  rw [hret_x0]; congr 1
  refine compare_prefix_of_zero_iff hle_comp ?_
  simpa using hiff1

/-! ## 4. Top-Level Constant-Time Compare Theorem (`0x360..0x4c8`) -/

/-- Steps the inline constant-time MAC prefix comparison (`0x360..0x4c8`, including
`0x4c4: bl is_non_zero`) for any `mac.length ≤ 32` and `computedMac.length = 32`. -/
theorem ek_ct2_compare_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hven_inz : pl.veneerAt ekSentCt1RecvRecvCt2ChunkAtom.id 0x4c4 = none)
    (hinz : AbiCallOk onExit (pl.atomAddr isNonZeroAtom.id) ctx isNonZeroCallSpec)
    (rb : MachineRegs) (stackRem : Nat) (macPtr hmacPtr : BitVec 64)
    (mac computedMac : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hst : 16 ≤ stackRem)
    (hmac_le : mac.length ≤ 32) (hcomp_len : computedMac.length = 32)
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length) (hx28 : rb.x28 = hmacPtr)
    (hmac_bnd : mac.length ≠ 0 → macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hcomp_bnd : hmacPtr.toNat + 32 ≤ 2 ^ 64)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗
      ptsTo macPtr .full mac ∗
      ptsTo hmacPtr .full computedMac ∗ frame)
    (hk : ∀ rb' : MachineRegs,
      rb'.x0 = (compare_prefix mac computedMac).zeroExtend 64 →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
      rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SpSimdEq rb rb' →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x4c8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp stackRem ∗
          ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
          ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
          ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗
          ptsTo macPtr .full mac ∗
          ptsTo hmacPtr .full computedMac ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x360#64) pre post := by
  refine Reaches.mono_pre hpull ?_
  by_cases hmac0 : mac.length = 0
  · have hnil : mac = [] := List.eq_nil_of_length_eq_zero hmac0
    subst hnil
    have hx23_0 : rb.x23 = 0#64 := hx23
    sym_branch hbr
    · sym_steps 2
      sym_call hinz
      apply reaches_pull_fourth_pure; intro hret_x0
      refine reaches_with_regs
        (hk _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by prove_sp_simd)) (by sep_perm)
      exact hret_x0
    · exfalso; rw [hx23_0] at hbr; simp at hbr
  · have hm_bnd := hmac_bnd hmac0
    have hx23_nz : rb.x23 ≠ 0#64 := by
      rw [hx23]; intro h0; have ht := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
    have hls_false : ¬ (32#64 ≤ BitVec.ofNat 64 (128 + mac.length) - 0x81#64) := by
      rw [BitVec.le_def]
      have hlt : 128 + mac.length < 2 ^ 64 := by omega
      have h129_le : 0x81#64 ≤ BitVec.ofNat 64 (128 + mac.length) := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hlt]; omega
      have hsub : (BitVec.ofNat 64 (128 + mac.length) - 0x81#64).toNat = mac.length - 1 := by
        rw [BitVec.toNat_sub_of_le h129_le]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by decide)]; omega
      rw [hsub]; change ¬ (32 ≤ mac.length - 1); omega
    sym_branch hbr0
    · exact absurd (beq_iff_eq.mp hbr0) hx23_nz
    · sym_steps 4
      sym_branch hbr_ls
      · exact absurd (of_decide_eq_true hbr_ls) hls_false
      · sym_steps 1
        by_cases hge8 : 8 ≤ mac.length
        · have hhs8 : 8#64 ≤ rb.x23 := by
            rw [hx23]; simp only [BitVec.le_def, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; exact hge8
          sym_branch hbr8
          · sym_steps 1
            by_cases hge32 : 32 ≤ mac.length
            · have hm32 : mac.length = 32 := by omega
              have hhs32 : 32#64 ≤ rb.x23 := by rw [hx23, hm32]; decide
              sym_branch hbr32
              · refine reaches_with_regs
                  (ek_ct2_compare_eq32_reaches hcode hven_inz hinz _ stackRem macPtr hmacPtr
                    mac computedMac hsp hst hm32 hcomp_len
                    (by rw [hx23, hm32]) hx28 hm_bnd hcomp_bnd
                    (fun rb' h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp' =>
                      hk rb' h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
                        (spSimdEq_trans (by prove_sp_simd) hsp')))
                  (by dsimp only [CompareRest]; sep_perm)
              · exact absurd hhs32 (of_decide_eq_false hbr32)
            · have hlt32 : ¬ (32#64 ≤ rb.x23) := by
                rw [hx23]; simp only [BitVec.le_def, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; omega
              sym_branch hbr32
              · exact absurd (of_decide_eq_true hbr32) hlt32
              · refine reaches_with_regs
                  (ek_ct2_compare_mid_reaches hcode hven_inz hinz _ stackRem macPtr hmacPtr
                    mac computedMac hsp hst hge8 (by omega) hcomp_len
                    rfl hx23 hx28 hm_bnd hcomp_bnd
                    (fun rb' h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp' =>
                      hk rb' h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
                        (spSimdEq_trans (by prove_sp_simd) hsp')))
                  (by dsimp only [CompareRest]; sep_perm)
          · exact absurd hhs8 (of_decide_eq_false hbr8)
        · have hlt8 : ¬ (8#64 ≤ rb.x23) := by
            rw [hx23]; simp only [BitVec.le_def, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]; omega
          sym_branch hbr8
          · exact absurd (of_decide_eq_true hbr8) hlt8
          · refine reaches_with_regs
              (ek_ct2_compare_lt8_reaches hcode hven_inz hinz _ stackRem macPtr hmacPtr
                mac computedMac hsp hst hmac0 (by omega) hcomp_len
                rfl hx28 hm_bnd hcomp_bnd
                (fun rb' h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp' =>
                  hk rb' h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
                    (spSimdEq_trans (by prove_sp_simd) hsp')))
              (by dsimp only [CompareRest]; sep_perm)

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Compare
