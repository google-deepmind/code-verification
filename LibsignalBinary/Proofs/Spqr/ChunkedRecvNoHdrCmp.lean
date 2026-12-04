/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Constant-Time MAC Compare (`ChunkedRecvNoHdrCmp`)

Symbolic execution of the inlined `spqr::util::compare` (`0x2c0..0x410` of `noHdrRecvHdrChunkAtom`:
`0`-byte fast path, `32`-byte 2×128-bit NEON block, `8`-byte SIMD loop, and `1`-byte scalar tail
loop) plus normalized ABI-call helper `exec_abi_call_norm` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo regsOwn StackBelow Reaches ReachesAt
  ptsTo_append sepExists_sepConj_left sepConj_mono_right pers_dup
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (noHdrRecvHdrChunkAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (
  xorOrBytes xorOrBytes_nil_left xorOrBytes_cons
  xorOrBytes_acc_or xorOrBytes_append
  reduceOr64 reduceOr64_def_zext bitvec_or4_swap reduceOr64_or
  reduceOr64_xor_word64 ext16b_eight_lo64 word128_xor_lo_hi
)

/-! ## 1. Normalized `AbiCallOk` Continuation Helper & Tail Permutation Wrapper -/

private theorem callee_saved_regs_eq {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = { post with
      x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
      x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
      x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp } := by
  cases post; cases h; subst_vars; rfl

/-- Permute the spatial tail beneath `ctx ∗ regsOwn rb`, elaborating `hk` first so both `rb` and `Q`
are determined before `hperm : P ⊢ Q` runs. -/
theorem reaches_perm_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q) post)
    (hperm : P ⊢ Q) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) hk

/-- Execute an `AbiCallOk` contract at `entry`, automatically normalizing callee-saved GPRs and `sp`
in `rb'` back to `rb`. -/
theorem exec_abi_call_norm {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P_rest R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (cap : Nat) (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hpre : P_rest ⊢ (StackBelow rb.sp cap ∗ spec.pre rb) ∗ R)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } →
      Reaches onExit rb.x30
        (ctx ∗
          regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
          StackBelow rb.sp cap ∗
          spec.post rb { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R)
        post) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ P_rest) post := by
  have hmono :
      (ctx ∗ regsOwn rb ∗ P_rest) ⊢
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) ?_
    conv => lhs; rw [pers_dup ctx]
    sep_perm
  refine Reaches.mono_pre hmono ?_
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗
          (ctx ∗ R)) ⊢
        (⌜CalleeSavedPreserved rb rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hpure_front ?_
  refine Reaches.pure_left fun hcs => ?_
  have hnorm_eq := callee_saved_regs_eq hcs
  have hcs_norm : CalleeSavedPreserved rb { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by
    rw [← hnorm_eq]; exact hcs
  have hgoal_eq :
      (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) =
      (ctx ∗ regsOwn { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
      StackBelow rb.sp cap ∗
      spec.post rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R) := by
    rw [← hnorm_eq]
  rw [hgoal_eq]
  exact hcont rb' hcs_norm

/-! ## 2. Arithmetic & Bit-Width Lemmas for `0x2c0..0x410` -/

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem zip_take_length {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.zip (ys.take xs.length) = xs.zip ys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => congrArg (_ :: ·) (zip_take_length xs ys)

private theorem byte_step_or_xor (a b : BitVec 8) (x0 : BitVec 64) :
    (((((b.zeroExtend 64 ^^^ a.zeroExtend 64).truncate 32).zeroExtend 64 |||
        (x0.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 =
      x0.truncate 8 ||| (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : i < 32 := by omega
  have h64 : i < 64 := by omega
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, h32, h64, decide_true, Bool.true_and]
  rw [Bool.xor_comm, Bool.or_comm]

private theorem u64_lane_eor_orr (v0 : BitVec 128) (wL wR : BitVec 64) :
    ((((((wR.zeroExtend 128 ^^^ wL.zeroExtend 128).truncate 64).zeroExtend 128 |||
        v0).truncate 64).zeroExtend 128).truncate 64) =
      (wR ^^^ wL) ||| v0.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h128 : i < 128 := by omega
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    hi, h128, decide_true, Bool.true_and]

private theorem reduceOr64_ubfm_eq (w : BitVec 64) :
    (((((w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16).truncate 32).zeroExtend 64 |||
        ((if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
            (w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16) >>> 8
          else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
            (w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16).sshiftRight 8
          else
            (w ||| w >>> 32 ||| (w ||| w >>> 32) >>> 16) >>> 8 &&&
              BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 =
      reduceOr64 w := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hcond, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : i < 32 := by omega
  have h64 : i < 64 := by omega
  rw [← reduceOr64_def_zext]
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, h32, h64, decide_true, Bool.true_and]

/-! ## 3. Scalar 1-Byte Tail Loop (`0x3f8..0x410`) -/

theorem compare_byte_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (lhs rhs : List (BitVec 8)) (hlhs_ne : lhs ≠ []) (hlhs_lt : lhs.length < 2 ^ 63)
    (hlen_eq : lhs.length = rhs.length)
    (pL pR : BitVec 64)
    (hbL : pL.toNat + lhs.length ≤ 2 ^ 64) (hbR : pR.toNat + rhs.length ≤ 2 ^ 64)
    (R : SepProp)
    (hx8 : rb.x8 = pL) (hx9 : rb.x9 = pR) (hx10 : rb.x10 = BitVec.ofNat 64 lhs.length)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      rb'.x0.truncate 8 = xorOrBytes lhs rhs (rb.x0.truncate 8) →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x410#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo pL .full lhs ∗ ptsTo pR .full rhs ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x3f8#64)
      (ctx ∗ regsOwn rb ∗ ptsTo pL .full lhs ∗ ptsTo pR .full rhs ∗ R) post := by
  induction lhs generalizing rhs pL pR rb R with
  | nil => exact absurd rfl hlhs_ne
  | cons a xs ih =>
    rcases rhs with _ | ⟨b, ys⟩
    · simp at hlen_eq
    have hxy_len : xs.length = ys.length := by simp at hlen_eq; omega
    cases xs with
    | nil =>
      rcases ys with _ | ⟨_, _⟩
      · have hx10_1 : rb.x10 = 1#64 := by simpa using hx10
        subst hx8 hx9
        sym_steps
        sym_branch hbr
        · exfalso; rw [hx10_1] at hbr; simp at hbr
        · apply reaches_perm_tail
          · apply hcont
            · exact {}
            · dsimp only
              rw [xorOrBytes_cons, xorOrBytes_nil_left]
              exact byte_step_or_xor a b rb.x0
          · sep_perm
      · simp at hxy_len
    | cons a2 xs2 =>
      have hxs_ne : a2 :: xs2 ≠ [] := List.cons_ne_nil _ _
      have hsplitL : ptsTo pL .full (a :: a2 :: xs2) =
          (ptsTo pL .full [a] ∗ ptsTo (pL + 1#64) .full (a2 :: xs2)) := by
        change ptsTo pL .full ([a] ++ (a2 :: xs2)) = _
        rw [ptsTo_append (by simp at hbL ⊢; omega)]
        rfl
      have hsplitR : ptsTo pR .full (b :: ys) =
          (ptsTo pR .full [b] ∗ ptsTo (pR + 1#64) .full ys) := by
        change ptsTo pR .full ([b] ++ ys) = _
        rw [ptsTo_append (by simp at hbR ⊢; omega)]
        rfl
      rw [hsplitL, hsplitR]
      have hsub : BitVec.ofNat 64 ((a2 :: xs2).length + 1) - 1#64 =
          BitVec.ofNat 64 (a2 :: xs2).length := by
        apply BitVec.eq_of_toNat_eq
        have hlt1 : (a2 :: xs2).length + 1 < 2 ^ 64 := by simp at hlhs_lt ⊢; omega
        have hlt0 : (a2 :: xs2).length < 2 ^ 64 := by omega
        have hm1 := toNat_ofNat_lt hlt1
        have hm0 := toNat_ofNat_lt hlt0
        have hle1 : 1#64 ≤ BitVec.ofNat 64 ((a2 :: xs2).length + 1) := by
          rw [BitVec.le_def, hm1]; change 1 ≤ (a2 :: xs2).length + 1; omega
        rw [BitVec.toNat_sub_of_le hle1, hm1, hm0]
        change (a2 :: xs2).length + 1 - 1 = (a2 :: xs2).length; omega
      subst hx8 hx9
      sym_steps
      sym_branch hbr
      · apply reaches_perm_tail
        · apply ih ys hxs_ne (by simp at hlhs_lt ⊢; omega) hxy_len
            (rb.x8 + 1#64) (rb.x9 + 1#64)
            (add_ofNat_bound (n1 := 1) (n2 := (a2 :: xs2).length) (by simpa [Nat.add_comm] using hbL))
            (add_ofNat_bound (n1 := 1) (n2 := ys.length) (by simpa [Nat.add_comm] using hbR))
            (ptsTo rb.x8 .full [a] ∗ ptsTo rb.x9 .full [b] ∗ R)
          · rfl
          · rfl
          · dsimp only; rw [hx10]; exact hsub
          · intro rb' hcs hacc
            apply reaches_perm_tail
            · apply hcont rb' (CalleeSavedPreserved.trans (by exact {}) hcs)
              rw [hacc]
              dsimp only
              rw [byte_step_or_xor, xorOrBytes_cons]
            · rw [hsplitL, hsplitR]; sep_perm
        · sep_perm
      · exfalso
        have hne1 : rb.x10 ≠ 1#64 := by
          rw [hx10]; intro heq
          have hto := congrArg BitVec.toNat heq
          rw [toNat_ofNat_lt (by simp at hlhs_lt ⊢; omega)] at hto
          change (a :: a2 :: xs2).length = 1 at hto
          simp at hto
        exact hne1 (bne_eq_false_iff_eq.mp hbr)

/-! ## 4. 8-Byte SIMD Loop (`0x3b4..0x3cc`) -/

theorem compare_u64_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (k : Nat) (hk : 1 ≤ k) (hk_lt : 8 * k < 2 ^ 63)
    (lhs8 rhs8 : List (BitVec 8)) (hlhs : lhs8.length = 8 * k) (hrhs : rhs8.length = 8 * k)
    (pL pR : BitVec 64)
    (hbL : pL.toNat + 8 * k ≤ 2 ^ 64) (hbR : pR.toNat + 8 * k ≤ 2 ^ 64)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx11 : rb.x11 = pL) (hx10 : rb.x10 = pR)
    (hx9 : rb.x9 = 0#64 - BitVec.ofNat 64 (8 * k))
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      rb'.x8 = rb.x8 →
      reduceOr64 (rb'.simd.v0.truncate 64) =
        xorOrBytes lhs8 rhs8 (reduceOr64 (rb.simd.v0.truncate 64)) →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x3cc#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo pL .full lhs8 ∗ ptsTo pR .full rhs8 ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo pL .full lhs8 ∗ ptsTo pR .full rhs8 ∗ R) post := by
  induction k generalizing lhs8 rhs8 pL pR rb R with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hl8 : lhs8.length = 8 := by omega
      have hr8 : rhs8.length = 8 := by omega
      have hx9_8 : rb.x9 + 8#64 = 0#64 := by rw [hx9]; bv_omega
      subst hx11 hx10
      sym_steps
      sym_branch hbr
      · exfalso; rw [hx9_8] at hbr; simp at hbr
      · apply reaches_perm_tail
        · apply hcont
          · exact {}
          · rfl
          · dsimp only
            rw [u64_lane_eor_orr, reduceOr64_or, reduceOr64_xor_word64 hl8 hr8,
                BitVec.or_comm, ← xorOrBytes_acc_or, BitVec.or_zero]
        · sep_perm
    | succ k2 =>
      have hL_take : (lhs8.take 8).length = 8 := List.length_take_of_le (by omega)
      have hR_take : (rhs8.take 8).length = 8 := List.length_take_of_le (by omega)
      have hL_drop : (lhs8.drop 8).length = 8 * (k2 + 1) := by rw [List.length_drop, hlhs]; omega
      have hR_drop : (rhs8.drop 8).length = 8 * (k2 + 1) := by rw [List.length_drop, hrhs]; omega
      have hsplitL : ptsTo pL .full lhs8 =
          (ptsTo pL .full (lhs8.take 8) ∗ ptsTo (pL + 8#64) .full (lhs8.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 lhs8]
        rw [ptsTo_append (by rw [hL_take, hL_drop]; omega), hL_take]
      have hsplitR : ptsTo pR .full rhs8 =
          (ptsTo pR .full (rhs8.take 8) ∗ ptsTo (pR + 8#64) .full (rhs8.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 rhs8]
        rw [ptsTo_append (by rw [hR_take, hR_drop]; omega), hR_take]
      have hx9_step : rb.x9 + 8#64 = 0#64 - BitVec.ofNat 64 (8 * (k2 + 1)) := by
        rw [hx9]
        have hmul : BitVec.ofNat 64 (8 * (k2 + 1 + 1)) =
            BitVec.ofNat 64 (8 * (k2 + 1)) + 8#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add,
              toNat_ofNat_lt (n := 8 * (k2 + 1 + 1)) (by omega),
              toNat_ofNat_lt (n := 8 * (k2 + 1)) (by omega)]
          change 8 * (k2 + 1 + 1) = (8 * (k2 + 1) + 8) % 2 ^ 64
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        change 0#64 - BitVec.ofNat 64 (8 * (k2 + 1 + 1)) + 8#64 = _
        rw [hmul]; bv_omega
      have hx9_nz : rb.x9 + 8#64 ≠ 0#64 := by
        rw [hx9_step]; intro hz
        have hneg : BitVec.ofNat 64 (8 * (k2 + 1)) = 0#64 := by bv_omega
        have hto := congrArg BitVec.toNat hneg
        rw [toNat_ofNat_lt (n := 8 * (k2 + 1)) (by omega)] at hto
        change 8 * (k2 + 1) = 0 at hto; omega
      rw [hsplitL, hsplitR]
      subst hx11 hx10
      sym_steps
      sym_branch hbr
      · apply reaches_perm_tail
        · apply ih (by omega) (by omega) (lhs8.drop 8) (rhs8.drop 8) hL_drop hR_drop
            (rb.x11 + 8#64) (rb.x10 + 8#64)
            (add_ofNat_bound (n1 := 8) (n2 := 8 * (k2 + 1)) (by omega))
            (add_ofNat_bound (n1 := 8) (n2 := 8 * (k2 + 1)) (by omega))
            _ (ptsTo rb.x11 .full (lhs8.take 8) ∗ ptsTo rb.x10 .full (rhs8.take 8) ∗ R)
          · rfl
          · rfl
          · exact hx9_step
          · intro rb' hcs hx8_eq hacc
            apply reaches_perm_tail
            · apply hcont rb' (CalleeSavedPreserved.trans (by exact {}) hcs) hx8_eq
              rw [hacc]
              dsimp only
              rw [u64_lane_eor_orr, reduceOr64_or, reduceOr64_xor_word64 hL_take hR_take,
                  BitVec.or_comm, ← xorOrBytes_acc_or (lhs8.take 8) (rhs8.take 8), BitVec.or_zero]
              conv_rhs => rw [← List.take_append_drop 8 lhs8, ← List.take_append_drop 8 rhs8]
              rw [xorOrBytes_append _ (by omega)]
            · rw [hsplitL, hsplitR]; sep_perm
        · sep_perm
      · exfalso
        exact hx9_nz (bne_eq_false_iff_eq.mp hbr)

/-! ## 5. 32-Byte NEON Path (`0x328..0x410`) & `8..31`-Byte Path (`0x398..0x410`) -/

private theorem neon32_final_eq {mac cmac : List (BitVec 8)}
    (hmac : mac.length = 32) (hcmac : cmac.length = 32) :
    let q2 := word128OfBytesLE mac 0
    let q3 := word128OfBytesLE mac 16
    let q4 := word128OfBytesLE cmac 0
    let q5 := word128OfBytesLE cmac 16
    let v0 := (q5 ^^^ q3) ||| (q4 ^^^ q2)
    let ext1 := ((v0 ++ v0 : BitVec 256) >>> 64).truncate 128
    reduceOr64 ((v0 ||| ext1).truncate 64) = xorOrBytes mac cmac 0#8 := by
  intro q2 q3 q4 q5 v0 ext1
  have hd0 : (v0 ||| ext1).truncate 64 = v0.truncate 64 ||| v0.extractLsb' 64 64 := by
    have htr : (v0 ||| ext1).truncate 64 = v0.truncate 64 ||| ext1.truncate 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate_eq_setWidth, hi]
    dsimp only [ext1]
    rw [htr, ext16b_eight_lo64]
  have htr_or : v0.truncate 64 = (q5 ^^^ q3).truncate 64 ||| (q4 ^^^ q2).truncate 64 := by
    dsimp only [v0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, hi]
  have hex_or : v0.extractLsb' 64 64 =
      (q5 ^^^ q3).extractLsb' 64 64 ||| (q4 ^^^ q2).extractLsb' 64 64 := by
    dsimp only [v0]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hm0 : (mac.take 16).length = 16 := by simp [hmac]
  have hm1 : (mac.drop 16).length = 16 := by simp [hmac]
  have hc0 : (cmac.take 16).length = 16 := by simp [hcmac]
  have hc1 : (cmac.drop 16).length = 16 := by simp [hcmac]
  have hq2 : q2 = word128OfBytesLE (mac.take 16) 0 := by
    dsimp only [q2]
    rw [← Carbon.word128OfBytesLE_leBytes128 (word128OfBytesLE mac 0),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have hq3 : q3 = word128OfBytesLE (mac.drop 16) 0 := by
    dsimp only [q3]
    rw [← Carbon.word128OfBytesLE_leBytes128 (word128OfBytesLE mac 16),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        List.take_of_length_le (by simp [hmac])]
  have hq4 : q4 = word128OfBytesLE (cmac.take 16) 0 := by
    dsimp only [q4]
    rw [← Carbon.word128OfBytesLE_leBytes128 (word128OfBytesLE cmac 0),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have hq5 : q5 = word128OfBytesLE (cmac.drop 16) 0 := by
    dsimp only [q5]
    rw [← Carbon.word128OfBytesLE_leBytes128 (word128OfBytesLE cmac 16),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        List.take_of_length_le (by simp [hcmac])]
  have hor_rearr :
      ((q5 ^^^ q3).truncate 64 ||| (q4 ^^^ q2).truncate 64) |||
        ((q5 ^^^ q3).extractLsb' 64 64 ||| (q4 ^^^ q2).extractLsb' 64 64) =
      ((q4 ^^^ q2).truncate 64 ||| (q4 ^^^ q2).extractLsb' 64 64) |||
        ((q5 ^^^ q3).truncate 64 ||| (q5 ^^^ q3).extractLsb' 64 64) := by
    rw [BitVec.or_comm ((q5 ^^^ q3).truncate 64) ((q4 ^^^ q2).truncate 64),
        BitVec.or_comm ((q5 ^^^ q3).extractLsb' 64 64) ((q4 ^^^ q2).extractLsb' 64 64),
        bitvec_or4_swap]
  rw [hd0, htr_or, hex_or, hor_rearr, reduceOr64_or,
      hq2, hq3, hq4, hq5,
      word128_xor_lo_hi hm0 hc0, word128_xor_lo_hi hm1 hc1]
  conv_rhs => rw [← List.take_append_drop 16 mac, ← List.take_append_drop 16 cmac]
  rw [xorOrBytes_append 0#8 (by omega), ← xorOrBytes_acc_or, BitVec.or_zero]

private theorem compare_neon32_328_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (mac cmac : List (BitVec 8)) (hmac32 : mac.length = 32) (hcmac32 : cmac.length = 32)
    (macPtr cmacPtr : BitVec 64)
    (hm_bnd : macPtr.toNat + 32 ≤ 2 ^ 64) (hc_bnd : cmacPtr.toNat + 32 ≤ 2 ^ 64)
    (R : SepProp)
    (hx22 : rb.x22 = 32#64) (hx23 : rb.x23 = macPtr) (hx28 : rb.x28 = cmacPtr)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      rb'.x0.truncate 8 = xorOrBytes mac cmac 0#8 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x410#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo macPtr .full mac ∗ ptsTo cmacPtr .full cmac ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x328#64)
      (ctx ∗ regsOwn rb ∗ ptsTo macPtr .full mac ∗ ptsTo cmacPtr .full cmac ∗ R) post := by
  subst hx23 hx28
  sym_steps
  sym_branch hbr_loop32
  · exfalso; rw [hx22] at hbr_loop32; simp at hbr_loop32
  · sym_steps
    sym_branch hbr_eq32
    · apply reaches_perm_tail
      · apply hcont
        · exact {}
        · dsimp only
          rw [reduceOr64_ubfm_eq]
          exact neon32_final_eq hmac32 hcmac32
      · sep_perm
    · exfalso; rw [hx22] at hbr_eq32; simp at hbr_eq32

private theorem compare_mid_398_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (mac cmac : List (BitVec 8)) (hm8 : 8 ≤ mac.length) (hm32 : mac.length < 32)
    (hcmac_len : cmac.length = 32)
    (macPtr cmacPtr : BitVec 64)
    (hm_bnd : macPtr.toNat + mac.length ≤ 2 ^ 64) (hc_bnd : cmacPtr.toNat + 32 ≤ 2 ^ 64)
    (R : SepProp)
    (hx0 : rb.x0 = 0#64) (hx8 : rb.x8 = 0#64)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 (mac.length + 64))
    (hx23 : rb.x23 = macPtr) (hx28 : rb.x28 = cmacPtr)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      rb'.x0.truncate 8 = xorOrBytes mac cmac 0#8 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x410#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo macPtr .full mac ∗ ptsTo cmacPtr .full cmac ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x398#64)
      (ctx ∗ regsOwn rb ∗ ptsTo macPtr .full mac ∗ ptsTo cmacPtr .full cmac ∗ R) post := by
  let k := mac.length / 8
  have hk_ge : 1 ≤ k := by omega
  have hmask8 : rb.x22 &&& 0x7ffffffffffffff8#64 = BitVec.ofNat 64 (8 * k) := by
    rw [hx22]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, toNat_ofNat_lt (n := mac.length) (by omega),
        toNat_ofNat_lt (n := 8 * k) (by omega)]
    rcases (by omega : mac.length = 8 ∨ mac.length = 9 ∨ mac.length = 10 ∨ mac.length = 11 ∨
      mac.length = 12 ∨ mac.length = 13 ∨ mac.length = 14 ∨ mac.length = 15 ∨
      mac.length = 16 ∨ mac.length = 17 ∨ mac.length = 18 ∨ mac.length = 19 ∨
      mac.length = 20 ∨ mac.length = 21 ∨ mac.length = 22 ∨ mac.length = 23 ∨
      mac.length = 24 ∨ mac.length = 25 ∨ mac.length = 26 ∨ mac.length = 27 ∨
      mac.length = 28 ∨ mac.length = 29 ∨ mac.length = 30 ∨ mac.length = 31) with
      h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h <;> simp [k, h]
  have hmac_split : ptsTo macPtr .full mac =
      (ptsTo macPtr .full (mac.take (8 * k)) ∗
        ptsTo (macPtr + BitVec.ofNat 64 (8 * k)) .full (mac.drop (8 * k))) := by
    conv_lhs => rw [← List.take_append_drop (8 * k) mac]
    have ht : (mac.take (8 * k)).length = 8 * k := List.length_take_of_le (by omega)
    rw [ptsTo_append (by rw [ht, List.length_drop]; omega), ht]
  have hcmac_split8 : ptsTo cmacPtr .full cmac =
      (ptsTo cmacPtr .full (cmac.take (8 * k)) ∗
        ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full (cmac.drop (8 * k))) := by
    conv_lhs => rw [← List.take_append_drop (8 * k) cmac]
    have ht : (cmac.take (8 * k)).length = 8 * k := List.length_take_of_le (by omega)
    rw [ptsTo_append (by rw [ht, List.length_drop, hcmac_len]; omega), ht]
  sym_steps
  rw [hmac_split, hcmac_split8]
  apply reaches_perm_tail
  · apply compare_u64_loop_reaches hcode k hk_ge (by omega)
      (mac.take (8 * k)) (cmac.take (8 * k))
      (List.length_take_of_le (by omega)) (List.length_take_of_le (by omega))
      macPtr cmacPtr (by omega) (by omega)
      _ (ptsTo (macPtr + BitVec.ofNat 64 (8 * k)) .full (mac.drop (8 * k)) ∗
          ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full (cmac.drop (8 * k)) ∗ R)
      post
    · dsimp only; rw [hx23, hx8]; simp
    · dsimp only; rw [hx28, hx8]; simp
    · dsimp only; rw [hx8, hmask8]
    · intro rb1 hcs1 hx8_1 hacc8
      have hx22_1 : rb1.x22 = rb.x22 := hcs1.x22_eq
      have hx23_1 : rb1.x23 = macPtr := hcs1.x23_eq.trans hx23
      have hx26_1 : rb1.x26 = rb.x26 := hcs1.x26_eq
      have hx28_1 : rb1.x28 = cmacPtr := hcs1.x28_eq.trans hx28
      have hx8_val : rb1.x8 = BitVec.ofNat 64 (8 * k) := hx8_1.trans hmask8
      have hacc8' : reduceOr64 (rb1.simd.v0.truncate 64) =
          xorOrBytes (mac.take (8 * k)) (cmac.take (8 * k)) 0#8 := by
        simpa [hx0] using hacc8
      sym_steps
      by_cases hmod0 : mac.length = 8 * k
      · have heq_x8 : rb1.x22 = rb1.x8 := by rw [hx22_1, hx22, hx8_val, hmod0]
        sym_branch hbr_eq8
        · apply reaches_perm_tail
          · apply hcont
            · exact CalleeSavedPreserved.trans (CalleeSavedPreserved.trans (by exact {}) hcs1) (by exact {})
            · dsimp only
              rw [reduceOr64_ubfm_eq, hacc8']
              have htake_mac : mac.take (8 * k) = mac := List.take_of_length_le (by omega)
              rw [htake_mac, ← hmod0]
              unfold xorOrBytes
              rw [zip_take_length]
          · rw [hmac_split, hcmac_split8]; sep_perm
        · exfalso; rw [heq_x8] at hbr_eq8; simp at hbr_eq8
      · have hne_x8 : rb1.x22 ≠ rb1.x8 := by
          rw [hx22_1, hx22, hx8_val]; intro he
          have hto := congrArg BitVec.toNat he
          rw [toNat_ofNat_lt (n := mac.length) (by omega),
              toNat_ofNat_lt (n := 8 * k) (by omega)] at hto
          exact hmod0 hto
        sym_branch hbr_eq8
        · exfalso; exact hne_x8 (beq_iff_eq.mp hbr_eq8)
        · let rem := mac.length - 8 * k
          have hrem_bv : rb1.x26 - rb1.x8 - 0x40#64 = BitVec.ofNat 64 rem := by
            rw [hx26_1, hx26, hx8_val]
            apply BitVec.eq_of_toNat_eq
            have hm1 := toNat_ofNat_lt (n := mac.length + 64) (by omega)
            have hm2 := toNat_ofNat_lt (n := 8 * k) (by omega)
            have hsub1 : (BitVec.ofNat 64 (mac.length + 64) - BitVec.ofNat 64 (8 * k)).toNat =
                mac.length + 64 - 8 * k := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm1, hm2]; omega), hm1, hm2]
            have hle64 : 0x40#64 ≤
                BitVec.ofNat 64 (mac.length + 64) - BitVec.ofNat 64 (8 * k) := by
              rw [BitVec.le_def, hsub1]; change 64 ≤ mac.length + 64 - 8 * k; omega
            rw [BitVec.toNat_sub_of_le hle64, hsub1, toNat_ofNat_lt (n := rem) (by omega)]
            change mac.length + 64 - 8 * k - 64 = rem; omega
          have hcmac_rem_split :
              ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full (cmac.drop (8 * k)) =
              (ptsTo (cmacPtr + BitVec.ofNat 64 (8 * k)) .full ((cmac.drop (8 * k)).take rem) ∗
                ptsTo ((cmacPtr + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 rem) .full
                  ((cmac.drop (8 * k)).drop rem)) := by
            conv_lhs => rw [← List.take_append_drop rem (cmac.drop (8 * k))]
            have ht : ((cmac.drop (8 * k)).take rem).length = rem :=
              List.length_take_of_le (by rw [List.length_drop, hcmac_len]; omega)
            rw [ptsTo_append (by rw [ht, List.length_drop, List.length_drop, hcmac_len]; omega), ht]
          sym_steps
          rw [hcmac_rem_split]
          apply reaches_perm_tail
          · apply compare_byte_loop_reaches hcode
              (mac.drop (8 * k)) ((cmac.drop (8 * k)).take rem)
              (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega))
              (by rw [List.length_drop]; omega)
              (by rw [List.length_drop,
                List.length_take_of_le (by rw [List.length_drop, hcmac_len]; omega)])
              (macPtr + BitVec.ofNat 64 (8 * k)) (cmacPtr + BitVec.ofNat 64 (8 * k))
              (add_ofNat_bound (n1 := 8 * k) (n2 := (mac.drop (8 * k)).length)
                (by rw [List.length_drop]; omega))
              (add_ofNat_bound (n1 := 8 * k) (n2 := ((cmac.drop (8 * k)).take rem).length)
                (by rw [List.length_take_of_le (by rw [List.length_drop, hcmac_len]; omega)]; omega))
              (ptsTo macPtr .full (mac.take (8 * k)) ∗
                  ptsTo cmacPtr .full (cmac.take (8 * k)) ∗
                  ptsTo ((cmacPtr + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 rem) .full
                    ((cmac.drop (8 * k)).drop rem) ∗ R)
            · dsimp only; rw [hx23_1, hx8_val]
            · dsimp only; rw [hx28_1, hx8_val]
            · dsimp only; rw [List.length_drop]; exact hrem_bv
            · intro rb2 hcs2 hacc_rem
              apply reaches_perm_tail
              · apply hcont rb2
                  (CalleeSavedPreserved.trans (CalleeSavedPreserved.trans (by exact {}) hcs1)
                    (CalleeSavedPreserved.trans (by exact {}) hcs2))
                rw [hacc_rem]
                dsimp only
                rw [reduceOr64_ubfm_eq, hacc8']
                conv_rhs =>
                  rw [← List.take_append_drop (8 * k) mac, ← List.take_append_drop (8 * k) cmac]
                rw [xorOrBytes_append 0#8 (by
                  rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])]
                have hrem_len : (mac.drop (8 * k)).length = rem := by rw [List.length_drop]
                rw [← hrem_len]
                unfold xorOrBytes
                rw [zip_take_length]
              · rw [hmac_split, hcmac_split8, hcmac_rem_split]; sep_perm
          · sep_perm
  · sep_perm

/-! ## 6. Full `no_hdr_compare_reaches` (`0x2c0..0x410`) -/

/-- Full `0x2c0..0x410` constant-time MAC comparison in `noHdrRecvHdrChunkAtom` for any `mac`
(`mac.length ≤ 32`) against 32-byte `cmac`, delivering `rb'.x0.truncate 8 = xorOrBytes mac cmac 0#8`
at `0x410` (`bl is_non_zero`). -/
theorem no_hdr_compare_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (mac cmac : List (BitVec 8)) (hmac_le : mac.length ≤ 32) (hcmac_len : cmac.length = 32)
    (macPtr cmacPtr : BitVec 64)
    (hmac_bnd : mac.length = 0 ∨ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hcmac_bnd : cmacPtr.toNat + 32 ≤ 2 ^ 64)
    (rb : MachineRegs)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 (mac.length + 64))
    (hx23 : rb.x23 = macPtr) (hx28 : rb.x28 = cmacPtr)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      rb'.x0.truncate 8 = xorOrBytes mac cmac 0#8 →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x410#64)
        (ctx ∗ regsOwn rb' ∗
          ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗
          (if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗
          ptsTo cmacPtr .full cmac ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x2c0#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗
        ptsTo cmacPtr .full cmac ∗ R) post := by
  by_cases hm0 : mac.length = 0
  · have hmac_nil : mac = [] := List.eq_nil_of_length_eq_zero hm0
    have hx22_0 : rb.x22 = 0#64 := by simp [hx22, hm0]
    sym_branch hbr
    · sym_steps
      apply hcont
      · exact {}
      · simp [hmac_nil]
    · exfalso; rw [hx22_0] at hbr; simp at hbr
  · have hm_pos : 1 ≤ mac.length := by omega
    have hm_bnd : macPtr.toNat + mac.length ≤ 2 ^ 64 := hmac_bnd.resolve_left hm0
    simp only [hm0, ↓reduceIte] at hcont ⊢
    have hx22_nz : rb.x22 ≠ 0#64 := by
      rw [hx22]; intro hz
      have hto := congrArg BitVec.toNat hz
      rw [toNat_ofNat_lt (n := mac.length) (by omega)] at hto
      change mac.length = 0 at hto; omega
    have hbounds_sub : (rb.x26 - 0x41#64).toNat = mac.length - 1 := by
      rw [hx26]
      have hm1 := toNat_ofNat_lt (n := mac.length + 64) (by omega)
      have hle : 0x41#64 ≤ BitVec.ofNat 64 (mac.length + 64) := by
        rw [BitVec.le_def, hm1]; change 65 ≤ mac.length + 64; omega
      rw [BitVec.toNat_sub_of_le hle, hm1]
      change mac.length + 64 - 65 = mac.length - 1; omega
    have hx22_nat : rb.x22.toNat = mac.length := by
      rw [hx22, toNat_ofNat_lt (n := mac.length) (by omega)]
    sym_branch hbr_cbz
    · exfalso; exact hx22_nz (beq_iff_eq.mp hbr_cbz)
    · sym_steps
      sym_branch hbr_ls
      · exfalso
        have hle := of_decide_eq_true hbr_ls
        rw [BitVec.le_def, hbounds_sub] at hle
        change 32 ≤ mac.length - 1 at hle; omega
      · sym_steps
        by_cases hm8 : mac.length < 8
        · sym_branch hbr_hs8
          · exfalso
            have hge8 : 8#64 ≤ rb.x22 := of_decide_eq_true hbr_hs8
            rw [BitVec.le_def, hx22_nat] at hge8
            change 8 ≤ mac.length at hge8; omega
          · have hrem_eq : rb.x26 - 0x40#64 = BitVec.ofNat 64 mac.length := by
              rw [hx26]; apply BitVec.eq_of_toNat_eq
              have hm1 := toNat_ofNat_lt (n := mac.length + 64) (by omega)
              have hle : 0x40#64 ≤ BitVec.ofNat 64 (mac.length + 64) := by
                rw [BitVec.le_def, hm1]; change 64 ≤ mac.length + 64; omega
              rw [BitVec.toNat_sub_of_le hle, hm1, toNat_ofNat_lt (n := mac.length) (by omega)]
              change mac.length + 64 - 64 = mac.length; omega
            have hcmac_split : ptsTo cmacPtr .full cmac =
                (ptsTo cmacPtr .full (cmac.take mac.length) ∗
                  ptsTo (cmacPtr + BitVec.ofNat 64 mac.length) .full (cmac.drop mac.length)) := by
              conv_lhs => rw [← List.take_append_drop mac.length cmac]
              have ht : (cmac.take mac.length).length = mac.length := List.length_take_of_le (by omega)
              rw [ptsTo_append (by rw [ht, List.length_drop, hcmac_len]; omega), ht]
            sym_steps 7
            rw [hcmac_split]
            apply reaches_perm_tail
            · apply compare_byte_loop_reaches hcode mac (cmac.take mac.length)
                (List.ne_nil_of_length_pos (by omega)) (by omega)
                (by rw [List.length_take_of_le (by omega)])
                macPtr cmacPtr hm_bnd (by rw [List.length_take_of_le (by omega)]; omega)
                (ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗
                  ptsTo (cmacPtr + BitVec.ofNat 64 mac.length) .full (cmac.drop mac.length) ∗ R)
              · exact hx23
              · exact hx28
              · exact hrem_eq
              · intro rb1 hcs1 hacc
                apply reaches_perm_tail
                · apply hcont rb1 (CalleeSavedPreserved.trans (by exact {}) hcs1)
                  rw [hacc]
                  dsimp only [xorOrBytes]
                  rw [zip_take_length]
                  rfl
                · rw [hcmac_split]; sep_perm
            · sep_perm
        · sym_branch hbr_hs8
          · sym_steps
            by_cases hm32 : mac.length < 32
            · sym_branch hbr_hs32
              · exfalso
                have hge32 : 32#64 ≤ rb.x22 := of_decide_eq_true hbr_hs32
                rw [BitVec.le_def, hx22_nat] at hge32
                change 32 ≤ mac.length at hge32; omega
              · sym_steps 3
                apply reaches_perm_tail
                · apply compare_mid_398_reaches hcode mac cmac (by omega) hm32 hcmac_len
                    macPtr cmacPtr hm_bnd hcmac_bnd
                    (ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗ R)
                  · rfl
                  · rfl
                  · exact hx22
                  · exact hx26
                  · exact hx23
                  · exact hx28
                  · intro rb1 hcs1 hacc
                    apply reaches_perm_tail
                    · exact hcont rb1 (CalleeSavedPreserved.trans (by exact {}) hcs1) hacc
                    · sep_perm
                · sep_perm
            · have hmac32 : mac.length = 32 := by omega
              have hx22_32 : rb.x22 = 32#64 := by simp [hx22, hmac32]
              sym_branch hbr_hs32
              · apply reaches_perm_tail
                · apply compare_neon32_328_reaches hcode mac cmac hmac32 hcmac_len
                    macPtr cmacPtr (by rw [← hmac32]; exact hm_bnd) hcmac_bnd
                    (ptsTo (rb.x29 - 0x38#64) .full (leBytes64 32#64) ∗ R)
                  · exact hx22_32
                  · exact hx23
                  · exact hx28
                  · intro rb1 hcs1 hacc
                    apply reaches_perm_tail
                    · exact hcont rb1 (CalleeSavedPreserved.trans (by exact {}) hcs1) hacc
                    · sep_perm
                · sep_perm
              · exfalso; rw [hx22_32] at hbr_hs32; simp at hbr_hs32
          · exfalso
            have hlt8 : ¬(8#64 ≤ rb.x22) := of_decide_eq_false hbr_hs8
            apply hlt8
            rw [BitVec.le_def, hx22_nat]; change 8 ≤ mac.length; omega

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp
