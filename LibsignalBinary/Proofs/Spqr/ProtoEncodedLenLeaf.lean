/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase

/-!
# Leaf `prost::Message::encoded_len` Proofs (`LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf`)

Proves `0-sorry` `AbiCallOk` contracts (`prostEncodedLenSpec`, `stackNeed = 16`) for all 11 leaf
`Message::encoded_len` atoms in `GeneratedLean.SpqrAtoms` (`LibsignalBinary`):
`PolynomialEncoder`, `PolynomialDecoder`, and all 9 `v1_state::unchunked::*` message types.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder ProtoAuthenticator
  V1State pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen u32VarintFieldEncodedLen u64VarintFieldEncodedLen
  bytesFieldEncodedLen authenticatorPBEncodedLen hwVarintLen_eq_ofNat_varintLen varintLen_bounds
  u64VarintFieldEncodedLen_eq_proto bytesFieldEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  OptProtoAuthenticatorOwn UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodedLenCodeCtx encLenPolyEncoderAtom
  encLenPolyDecoderAtom encLenUcKeysUnsampledAtom encLenUcHeaderSentAtom encLenUcEkSentAtom
  encLenUcEkSentCt1RecvAtom encLenUcNoHeaderRecvAtom encLenUcHeaderRecvAtom encLenUcCt1SentAtom
  encLenUcCt1SentEkRecvAtom encLenUcCt2SentAtom repeatedBytesBodiesLen repeatedBytesFieldEncodedLen
  repeatedBytesBodiesLen_cons boolFieldEncodedLen optAuthenticatorFieldEncodedLen
  optAuthenticatorFieldEncodedLen_eq_proto polyEncoder_encodedLen_eq polyDecoder_encodedLen_eq)

/-! ## 1. Shared Hardware Varint, Loop, & Overflow-Branch Helpers -/

@[expose] def encLenRetPost (rb : MachineRegs) (ownPred : SepProp) (encLen stackNeed : Nat) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗ ownPred

private theorem countLeadingZeros_loop_eq_clzAuxRec (bv : BitVec 64) (n : Nat) (hn : n < 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros.loop bv (n + 1)) = bv.clzAuxRec n := by
  induction n with
  | zero => unfold Arm64.countLeadingZeros.loop; rw [BitVec.clzAuxRec_zero]; split <;> rfl
  | succ m ih =>
    unfold Arm64.countLeadingZeros.loop; rw [BitVec.clzAuxRec_succ]
    rw [show 64 - 1 - (m + 1) = 63 - (m + 1) by omega]; split
    · rfl
    · exact ih (by omega)

theorem countLeadingZeros64_bitvec_eq_clz (bv : BitVec 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros bv) = bv.clz := by
  rw [BitVec.clz.eq_1]; exact countLeadingZeros_loop_eq_clzAuxRec bv 63 (by decide)
theorem ubfm_lsr6 (w : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then w >>> 6
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then w.sshiftRight 6
     else w >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 58 - 1)) = w >>> 6 := rfl
theorem hw_clz_lsr6_eq_varintLen (v : BitVec 64) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) := by
  rw [countLeadingZeros64_bitvec_eq_clz]; exact hwVarintLen_eq_ofNat_varintLen v

theorem u64_field_zero {v : BitVec 64} (h : (v == 0#64) = true) : v = BitVec.ofNat 64 (u64VarintFieldEncodedLen v) := by
  have hv : v = 0#64 := by simpa using h
  subst hv; rfl
theorem u64_field_nonzero {v : BitVec 64} (h : (v == 0#64) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u64VarintFieldEncodedLen v) := by
  have hv : v ≠ 0#64 := by simpa using h
  have := (varintLen_bounds v).2; rw [hw_clz_lsr6_eq_varintLen]; simp only [u64VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem u32_field_zero_eq {v : BitVec 32} (h : (v == 0#32) = true) : BitVec.ofNat 64 (u32VarintFieldEncodedLen v) = 0#64 := by
  have hv : v = 0#32 := by simpa using h
  subst hv; rfl
theorem u32_field_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.zeroExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]; simp only [u32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem u32_field_ne_false_eq {v : BitVec 32} (h : (v != 0#32) = false) :
    BitVec.ofNat 64 (u32VarintFieldEncodedLen v) = 0#64 := u32_field_zero_eq (by simpa using h)
theorem u32_field_ne_true {v : BitVec 32} (h : (v != 0#32) = true) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := u32_field_nonzero (Bool.eq_false_iff.mpr (by simpa using h))

theorem bytes_field_zero {bs : List (BitVec 8)} (hlen : bs.length < 2 ^ 63) (h : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  have hnat := congrArg BitVec.toNat (by simpa using h : BitVec.ofNat 64 bs.length = 0#64)
  simp only [BitVec.toNat_ofNat] at hnat; have h0 : bs.length = 0 := by omega
  simp [bytesFieldEncodedLen, List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0), h0]
theorem bytes_field_nonzero {bs : List (BitVec 8)} (h : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    BitVec.ofNat 64 bs.length +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 +
      1#64 = BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  have hne : BitVec.ofNat 64 bs.length ≠ 0#64 := by simpa using h
  have hpos : bs.length ≠ 0 := fun h0 => hne (by simp [h0])
  have hemp : bs.isEmpty = false := by
    cases hb : bs.isEmpty
    · rfl
    · exact False.elim (hpos (by rw [List.isEmpty_iff.mp hb]; rfl))
  have := (varintLen_bounds (BitVec.ofNat 64 bs.length)).2; rw [hw_clz_lsr6_eq_varintLen]
  simp only [bytesFieldEncodedLen, hemp, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem loop_acc_step (acc : Nat) (v : List (BitVec 8)) :
    BitVec.ofNat 64 v.length + BitVec.ofNat 64 acc +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 v.length ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 v.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)) := by
  rw [hw_clz_lsr6_eq_varintLen]; simp only [← BitVec.ofNat_add]; congr 1; omega
theorem msg_wrap_eq (inner : Nat) :
    BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 inner) + inner) := by
  simp only [← BitVec.ofNat_add]; congr 1; omega
theorem ofNat_add_comm_eq (a b : Nat) : BitVec.ofNat 64 b + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add, Nat.add_comm]
theorem ofNat_add_eq (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add]
theorem ofNat_succ_sub_one (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
theorem ofNat_add2_sub_one (n : Nat) : BitVec.ofNat 64 (n + 2) - 1#64 = BitVec.ofNat 64 (n + 1) :=
  ofNat_succ_sub_one (n + 1)
theorem cmn_one_ofNat_false {cap : Nat} (hcap : cap < 2 ^ 63) (h : (BitVec.ofNat 64 cap + 1#64 == 0#64) = true) : False := by
  have hnat := congrArg BitVec.toNat (by simpa using h : BitVec.ofNat 64 cap + 1#64 = 0#64)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
theorem ofNat_pos_eq_zero_false {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) (h : (BitVec.ofNat 64 n == 0#64) = true) : False := by
  have hnat := congrArg BitVec.toNat (by simpa using h : BitVec.ofNat 64 n = 0#64)
  simp only [BitVec.toNat_ofNat] at hnat; omega
theorem ofNat_pos_ne_zero_false {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) (h : (BitVec.ofNat 64 n != 0#64) = false) : False := by
  have hnat := congrArg BitVec.toNat (by simpa using h : BitVec.ofNat 64 n = 0#64)
  simp only [BitVec.toNat_ofNat] at hnat; omega
theorem subs_one_ne_cons_false {n : Nat} (hlt : n + 2 < 2 ^ 64) (h : (BitVec.ofNat 64 (n + 2) != 1#64) = false) : False := by
  have hnat := congrArg BitVec.toNat (by simpa using h : BitVec.ofNat 64 (n + 2) = 1#64)
  simp only [BitVec.toNat_ofNat] at hnat; omega
theorem loop_cmp_lo_false {acc step : Nat} (hfit : acc + step < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 (acc + step) < BitVec.ofNat 64 acc) = true) : False := by
  simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at h; omega
theorem adds_xzr_lo_false {w : BitVec 64} (h : decide (0 + w.toNat < 18446744073709551616) = false) : False := by
  simp only [decide_eq_false_iff_not] at h; have := w.isLt; omega
theorem adds_xzr_hs_false {w : BitVec 64} (h : decide (18446744073709551616 ≤ 0 + w.toNat) = true) : False := by
  simp only [decide_eq_true_eq] at h; have := w.isLt; omega
theorem adds_ofNat_hs_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : decide (18446744073709551616 ≤ (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat) = true) : False := by
  simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
theorem adds_ofNat_lo_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : decide ((BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat < 18446744073709551616) = false) : False := by
  simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega
theorem msg_wrap_ls_false {inner : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 inner) + inner < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64 ≤
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner))) = true) : False := by
  simp only [decide_eq_true_eq, msg_wrap_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  have := (varintLen_bounds (BitVec.ofNat 64 inner)).2; omega

theorem reaches_congr_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx rest : SepProp}
    {r1 r2 : MachineRegs} {post : BitVec 64 → SepProp} (hr : r1 = r2)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r2 ∗ rest) post) : Reaches onExit pc (ctx ∗ regsOwn r1 ∗ rest) post := hr ▸ hk
theorem reaches_perm_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx R R' : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ R') post)
    (hperm : R ⊢ R') : Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) hk
theorem reaches_perm_congr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx R R' : SepProp}
    {r1 r2 : MachineRegs} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ctx ∗ regsOwn r2 ∗ R') post)
    (hr : r1 = r2) (hperm : R ⊢ R') : Reaches onExit pc (ctx ∗ regsOwn r1 ∗ R) post :=
  hr ▸ Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) hk

private theorem ptr_step_16_24 (p : BitVec 64) : p + 40#64 = p + 24#64 + 16#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem ite_cap_ne_zero {cap : Nat} (P : SepProp) (h : cap ≠ 0) : (if cap = 0 then emp else P) = P := by simp [h]
private theorem ld_bool_false_add (s : Nat) :
    BitVec.ofNat 64 s + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) <<< 1 = BitVec.ofNat 64 (s + boolFieldEncodedLen false) := ofNat_add_eq s 0
private theorem ld_bool_true_add (s : Nat) :
    BitVec.ofNat 64 s + BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) <<< 1 = BitVec.ofNat 64 (s + boolFieldEncodedLen true) := ofNat_add_eq s 2
private theorem slice_cons {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} (p : BitVec 64)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn block p dq (v :: vs) =
      (SpqrByteVecOwn block p dq v ∗ SpqrByteVecSliceOwn block (p + 24#64) dq vs) := rfl

/-! ## 2. `PolynomialEncoder::encoded_len` & `PolynomialDecoder::encoded_len` -/

set_option hygiene false in
local macro "prove_bytevec_slice_loop" exitOff:num ","
    rPtr:ident "," rRem:ident "," rAcc:ident "," rCur:ident "," rTmp:ident : term => `(by
  revert elemPtr acc rest rb hlen_lt hfit hk
  induction vs generalizing v with
  | nil =>
    intro elemPtr acc rest rb _ hfit hk
    rw [repeatedBytesBodiesLen_cons] at hfit hk; simp only [repeatedBytesBodiesLen, List.foldl_nil, Nat.add_zero] at hfit hk
    have hb_v := (varintLen_bounds (BitVec.ofNat 64 v.length)).1
    dsimp only [SpqrByteVecSliceOwn]; sym_open_inv SpqrByteVecOwn as ⟨cap_v, buf_v, hp0, hp1, hp2, hp3, hp4⟩; sym_steps
    refine reaches_congr_regs (r2 := { rb with
        $rPtr:ident := elemPtr + 40#64, $rRem:ident := 1#64, $rAcc:ident := BitVec.ofNat 64 acc,
        $rCur:ident := BitVec.ofNat 64 (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)), $rTmp:ident := _,
        pstate := AtomSep.subPState (BitVec.ofNat 64 (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length))) (BitVec.ofNat 64 acc) })
      (by simp only [List.length_singleton, loop_acc_step]; try rfl) ?_
    sym_branch hbr_lo
    · exact False.elim (loop_cmp_lo_false (by omega) hbr_lo)
    · sym_steps to $exitOff
      exact reaches_perm_congr (hk _ _ _ _) (by rfl) (by dsimp only [SpqrByteVecSliceOwn]; sym_pack_post SpqrByteVecOwn [cap_v, buf_v])
  | cons v2 vs' ih =>
    intro elemPtr acc rest rb hlen_lt hfit hk; rw [repeatedBytesBodiesLen_cons] at hfit hk
    have hb_v := (varintLen_bounds (BitVec.ofNat 64 v.length)).1
    rw [slice_cons]; sym_open_inv SpqrByteVecOwn as ⟨cap_v, buf_v, hp0, hp1, hp2, hp3, hp4⟩; sym_steps
    refine reaches_congr_regs (r2 := { rb with
        $rPtr:ident := elemPtr + 40#64, $rRem:ident := BitVec.ofNat 64 (vs'.length + 2), $rAcc:ident := BitVec.ofNat 64 acc,
        $rCur:ident := BitVec.ofNat 64 (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)), $rTmp:ident := _,
        pstate := AtomSep.subPState (BitVec.ofNat 64 (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length))) (BitVec.ofNat 64 acc) })
      (by simp only [List.length_cons, loop_acc_step]; try rfl) ?_
    sym_branch hbr_lo
    · exact False.elim (loop_cmp_lo_false (by omega) hbr_lo)
    · sym_steps; sym_branch hbr_ne
      · exact reaches_perm_congr
          (ih v2 (elemPtr + 24#64) (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length))
            (SpqrByteVecOwn block elemPtr dq v ∗ rest)
            { rb with
              $rCur:ident := BitVec.ofNat 64 (acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)),
              $rTmp:ident := (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 v.length ||| 1#64)) ^^^ 63#64) +
                (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 v.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64,
              pstate := AtomSep.subPState (BitVec.ofNat 64 (vs'.length + 2)) 1#64 }
            (by simp only [List.length_cons] at hlen_lt ⊢; omega) (by omega)
            fun p' r' t' pstate' => reaches_perm_congr (hk p' r' t' pstate')
              (by rw [Nat.add_assoc]; try rfl) (by rw [slice_cons elemPtr]; sep_perm))
          (by simp only [ptr_step_16_24, List.length_cons, ofNat_add2_sub_one]; try rfl)
          (by sym_pack_post SpqrByteVecOwn [cap_v, buf_v])
      · exact False.elim (subs_one_ne_cons_false (by simp only [List.length_cons] at hlen_lt; omega) hbr_ne))

private theorem poly_enc_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded encLenPolyEncoderAtom pl)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (elemPtr : BitVec 64) (acc : Nat) (rest : SepProp) (rb : MachineRegs)
    (hlen_lt : (v :: vs).length < 2 ^ 64) (hfit : acc + repeatedBytesBodiesLen (v :: vs) < 2 ^ 64)
    (hk : ∀ (p' r' t' : BitVec 64) (pst' : PState), Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0x78#64)
      (ctx ∗ regsOwn { rb with
        x10 := p', x11 := r', x12 := BitVec.ofNat 64 (acc + repeatedBytesBodiesLen (v :: vs)),
        x13 := BitVec.ofNat 64 (acc + repeatedBytesBodiesLen (v :: vs)), x14 := t', pstate := pst' } ∗
        SpqrByteVecSliceOwn block elemPtr dq (v :: vs) ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0x44#64)
      (ctx ∗ regsOwn { rb with x10 := elemPtr + 16#64, x11 := BitVec.ofNat 64 (v :: vs).length, x12 := BitVec.ofNat 64 acc } ∗
        SpqrByteVecSliceOwn block elemPtr dq (v :: vs) ∗ rest) post := prove_bytevec_slice_loop 0x78, x10, x11, x12, x13, x14

private theorem poly_enc_polys_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded encLenPolyEncoderAtom pl)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (elemPtr : BitVec 64) (acc : Nat) (rest : SepProp) (rb : MachineRegs)
    (hlen_lt : (v :: vs).length < 2 ^ 64) (hfit : acc + repeatedBytesBodiesLen (v :: vs) < 2 ^ 64)
    (hk : ∀ (p' r' t' : BitVec 64) (pst' : PState), Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0xec#64)
      (ctx ∗ regsOwn { rb with
        x10 := p', x11 := r', x12 := BitVec.ofNat 64 (acc + repeatedBytesBodiesLen (v :: vs)),
        x13 := BitVec.ofNat 64 (acc + repeatedBytesBodiesLen (v :: vs)), x14 := t', pstate := pst' } ∗
        SpqrByteVecSliceOwn block elemPtr dq (v :: vs) ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0xb8#64)
      (ctx ∗ regsOwn { rb with x10 := elemPtr + 16#64, x11 := BitVec.ofNat 64 (v :: vs).length, x12 := BitVec.ofNat 64 acc } ∗
        SpqrByteVecSliceOwn block elemPtr dq (v :: vs) ∗ rest) post := prove_bytevec_slice_loop 0xec, x10, x11, x12, x13, x14

private theorem poly_dec_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {post : BitVec 64 → SepProp} (hcode : ctx ⊢ CodeAtomLoaded encLenPolyDecoderAtom pl)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (elemPtr : BitVec 64) (acc : Nat) (rest : SepProp) (rb : MachineRegs)
    (hlen_lt : (v :: vs).length < 2 ^ 64) (hfit : acc + repeatedBytesBodiesLen (v :: vs) < 2 ^ 64)
    (hk : ∀ (p' r' t' : BitVec 64) (pst' : PState), Reaches onExit (pl.atomAddr encLenPolyDecoderAtom.id + 0x9c#64)
      (ctx ∗ regsOwn { rb with
        x11 := p', x12 := r', x13 := BitVec.ofNat 64 (acc + repeatedBytesBodiesLen (v :: vs)),
        x14 := BitVec.ofNat 64 (acc + repeatedBytesBodiesLen (v :: vs)), x15 := t', pstate := pst' } ∗
        SpqrByteVecSliceOwn block elemPtr dq (v :: vs) ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenPolyDecoderAtom.id + 0x68#64)
      (ctx ∗ regsOwn { rb with x11 := elemPtr + 16#64, x12 := BitVec.ofNat 64 (v :: vs).length, x13 := BitVec.ofNat 64 acc } ∗
        SpqrByteVecSliceOwn block elemPtr dq (v :: vs) ∗ rest) post := prove_bytevec_slice_loop 0x9c, x11, x12, x13, x14, x15

theorem enc_len_poly_encoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (m : PolynomialEncoder) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (PolynomialEncoderPBOwn block selfPtr dq m) (PolynomialEncoder.encodedLen m) 16) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenPolyEncoderAtom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc := polyEncoder_encodedLen_eq m; rcases m with ⟨idx, pts, polys⟩
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc] at hfit ⊢
  change Reaches onExit _ _ (encLenRetPost rb (PolynomialEncoderPBOwn block rb.x0 dq { idx := idx, pts := pts, polys := polys })
    (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts + repeatedBytesFieldEncodedLen polys) 16)
  sym_open_inv [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn, SpqrNestedByteVecOwn]
  dsimp only [pbToProtoPolyEncoder] at *; sym_stack_alloc 16; sym_steps; sym_frame_keep [rb.x0 + 16#64, bufPtr] as ptsRest
  suffices h98 : ∀ (y10 y11 y12 y13 y14 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0x98#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx), x9 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts),
        x10 := y10, x11 := y11, x12 := y12, x13 := y13, x14 := y14, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
        ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗ ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 pts.length) ∗
        (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr dq pts ∗
          if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (pts.length * 24)) ((cap - pts.length) * 24) ∗ block bufPtr (cap * 24) else emp) ∗
        ptsRest)
      (encLenRetPost rb (PolynomialEncoderPBOwn block rb.x0 dq { idx := idx, pts := pts, polys := polys })
        (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts + repeatedBytesFieldEncodedLen polys) 16) by
    rcases pts with _ | ⟨v0, vs0⟩
    · sym_branch hbr_idx <;> sym_steps to 0x98
      · exact reaches_perm_congr (h98 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 _) (by rw [u32_field_zero_eq hbr_idx]; try rfl) (by sep_perm)
      · exact reaches_perm_congr (h98 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 _) (by simp only [u32_field_nonzero hbr_idx]; try rfl) (by sep_perm)
    · have hcap0 : cap ≠ 0 := by simp only [List.length_cons] at hinv_3; omega
      have hlen_lt : (v0 :: vs0).length < 2 ^ 64 := by simp only [List.length_cons] at hinv_3 ⊢; omega
      suffices h34 : ∀ (pst : PState), Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0x34#64)
          (ctx ∗ regsOwn { rb with
            x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx), x9 := BitVec.ofNat 64 (v0 :: vs0).length,
            x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
            ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 (v0 :: vs0).length) ∗ ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗
            (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr dq (v0 :: vs0) ∗
              if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 ((v0 :: vs0).length * 24)) ((cap - (v0 :: vs0).length) * 24) ∗ block bufPtr (cap * 24) else emp) ∗
            ptsRest)
          (encLenRetPost rb (PolynomialEncoderPBOwn block rb.x0 dq { idx := idx, pts := v0 :: vs0, polys := polys })
            (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen (v0 :: vs0) + repeatedBytesFieldEncodedLen polys) 16) by
        sym_branch hbr_idx <;> sym_steps <;> sym_branch hbr_pts
        · exact reaches_congr_regs (by rw [u32_field_zero_eq hbr_idx]; try rfl) (h34 _)
        · exact False.elim (ofNat_pos_ne_zero_false (by simp) hlen_lt hbr_pts)
        · exact False.elim (ofNat_pos_eq_zero_false (by simp) hlen_lt hbr_pts)
        · exact reaches_congr_regs (by simp only [ubfm_lsr6, u32_field_nonzero hbr_idx]; try rfl) (h34 _)
      intro pst34; rw [ite_cap_ne_zero _ hcap0]; sym_steps to 0x44
      refine reaches_perm_congr (poly_enc_pts_loop (block := block) (dq := dq) hcode v0 vs0 bufPtr 0 _
        { rb with
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx), x9 := BitVec.ofNat 64 (v0 :: vs0).length,
          x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst34 }
        hlen_lt (by simp only [repeatedBytesFieldEncodedLen, List.length_cons] at hfit; omega) ?_) (by rfl) (by sep_frame; exact Entails.rfl)
      intro p' r' t' pst'; rw [Nat.zero_add]; sym_steps; sym_branch hbr_7c
      · exact reaches_perm_congr (h98 p' r' _ _ t' _)
          (by dsimp only [repeatedBytesFieldEncodedLen]; rw [ofNat_add_eq]; try rfl) (by rw [ite_cap_ne_zero _ hcap0]; sep_perm)
      · exact False.elim (adds_ofNat_lo_false (by simp only [repeatedBytesFieldEncodedLen, List.length_cons] at hfit; omega) hbr_7c)
  intro y10_0 y11_0 y12_0 y13_0 y14_0 pst98; dsimp only [ptsRest]; sym_steps; sym_branch hbr_9c
  · exact False.elim (adds_ofNat_hs_false (by omega) hbr_9c)
  · refine reaches_congr_regs (r2 := { rb with
        x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts),
        x9 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts), x10 := y10_0, x11 := y11_0, x12 := y12_0,
        x13 := y13_0, x14 := y14_0, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ }) (by rw [ofNat_add_comm_eq]; try rfl) ?_
    sym_steps; sym_frame_keep [rb.x0 + 24#64 + 16#64, bufPtr_1] as polysRest
    suffices hf4 : ∀ (z10 z11 z12 z13 z14 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr encLenPolyEncoderAtom.id + 0xf4#64)
        (ctx ∗ regsOwn { rb with
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts),
          x9 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen polys), x10 := z10, x11 := z11, x12 := z12,
          x13 := z13, x14 := z14, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
          ptsToU64 (rb.x0 + 24#64 + 16#64) dq (BitVec.ofNat 64 polys.length) ∗ ptsToU64 (rb.x0 + 24#64 + 8#64) dq bufPtr_1 ∗
          (if cap_1 = 0 then emp else SpqrByteVecSliceOwn block bufPtr_1 dq polys ∗
            if dq = .full then ptsToUninit (bufPtr_1 + BitVec.ofNat 64 (polys.length * 24)) ((cap_1 - polys.length) * 24) ∗ block bufPtr_1 (cap_1 * 24) else emp) ∗
          polysRest)
        (encLenRetPost rb (PolynomialEncoderPBOwn block rb.x0 dq { idx := idx, pts := pts, polys := polys })
          (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts + repeatedBytesFieldEncodedLen polys) 16) by
      rcases polys with _ | ⟨w0, ws0⟩
      · sym_steps to 0xf4; exact reaches_perm_congr (hf4 y10_0 y11_0 y12_0 y13_0 y14_0 _) (by rfl) (by sep_perm)
      · have hcap1 : cap_1 ≠ 0 := by simp only [List.length_cons] at hinv_9; omega
        have hlen1_lt : (w0 :: ws0).length < 2 ^ 64 := by simp only [List.length_cons] at hinv_9 ⊢; omega
        sym_branch hbr_a4
        · exact False.elim (ofNat_pos_eq_zero_false (by simp) hlen1_lt hbr_a4)
        · rw [ite_cap_ne_zero _ hcap1]; sym_steps to 0xb8
          refine reaches_perm_congr (poly_enc_polys_loop (block := block) (dq := dq) hcode w0 ws0 bufPtr_1 0 _
            { rb with
              x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts),
              x9 := BitVec.ofNat 64 (w0 :: ws0).length, x13 := y13_0, x14 := y14_0, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ }
            hlen1_lt (by simp only [repeatedBytesFieldEncodedLen, List.length_cons] at hfit; omega) ?_) (by rfl) (by sep_frame; exact Entails.rfl)
          intro p' r' t' pst'; rw [Nat.zero_add]; sym_steps; sym_branch hbr_f0
          · exact False.elim (adds_ofNat_hs_false (by simp only [repeatedBytesFieldEncodedLen, List.length_cons] at hfit; omega) hbr_f0)
          · exact reaches_perm_congr (hf4 p' r' _ _ t' _)
              (by dsimp only [repeatedBytesFieldEncodedLen]; rw [ofNat_add_eq]; try rfl) (by rw [ite_cap_ne_zero _ hcap1]; sep_perm)
    intro z10 z11 z12 z13 z14 pstf4; dsimp only [polysRest]; sym_steps; sym_branch hbr_f8
    · exact False.elim (adds_ofNat_hs_false (by omega) hbr_f8)
    · refine reaches_congr_regs (r2 := { rb with
          x0 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts + repeatedBytesFieldEncodedLen polys),
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen idx + repeatedBytesFieldEncodedLen pts),
          x9 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen polys), x10 := z10, x11 := z11, x12 := z12,
          x13 := z13, x14 := z14, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ }) (by rw [ofNat_add_comm_eq]; try rfl) ?_
      sym_steps; sym_stack_free; unfold encLenRetPost; sym_ret
      sym_pack_post unfold [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn, SpqrNestedByteVecOwn, pbToProtoPolyEncoder] [pad, cap, bufPtr, cap_1, bufPtr_1]

theorem enc_len_poly_decoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (m : PolynomialDecoder) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (PolynomialDecoderPBOwn block selfPtr dq m) (PolynomialDecoder.encodedLen m) 16) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenPolyDecoderAtom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc := polyDecoder_encodedLen_eq m; rcases m with ⟨ptsNeeded, polys, pts, isComplete⟩
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc] at hfit ⊢
  change Reaches onExit _ _ (encLenRetPost rb (PolynomialDecoderPBOwn block rb.x0 dq { ptsNeeded := ptsNeeded, polys := polys, pts := pts, isComplete := isComplete })
    (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts + boolFieldEncodedLen isComplete) 16)
  sym_open_inv [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
  dsimp only [pbToProtoPolyDecoder] at *; sym_stack_alloc 16; sym_steps; sym_frame_keep [rb.x0 + 28#64, rb.x0 + 16#64, bufPtr] as decRest
  suffices ha4 : ∀ (y11 y12 y13 y14 y15 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr encLenPolyDecoderAtom.id + 0xa4#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded), x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen polys),
        x10 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts), x11 := y11, x12 := y12, x13 := y13, x14 := y14, x15 := y15,
        x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
        ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗ ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 pts.length) ∗
        (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr dq pts ∗
          if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (pts.length * 24)) ((cap - pts.length) * 24) ∗ block bufPtr (cap * 24) else emp) ∗
        ptsToU32 (rb.x0 + 28#64) dq polys ∗ decRest)
      (encLenRetPost rb (PolynomialDecoderPBOwn block rb.x0 dq { ptsNeeded := ptsNeeded, polys := polys, pts := pts, isComplete := isComplete })
        (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts + boolFieldEncodedLen isComplete) 16) by
    rcases pts with _ | ⟨v0, vs0⟩
    · sym_branch hbr8 <;> sym_steps <;> sym_branch hbr9 <;> sym_steps to 0xa4
      · exact reaches_perm_congr (ha4 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 _)
          (by simp only [u32_field_zero_eq hbr8, u32_field_ne_true hbr9]; try rfl) (by sep_perm)
      · exact reaches_perm_congr (ha4 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 _)
          (by rw [u32_field_zero_eq hbr8, u32_field_ne_false_eq hbr9]; try rfl) (by sep_perm)
      · exact reaches_perm_congr (ha4 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 _)
          (by simp only [ubfm_lsr6, u32_field_nonzero hbr8, u32_field_zero_eq hbr9]; try rfl) (by sep_perm)
      · exact reaches_perm_congr (ha4 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 _)
          (by simp only [ubfm_lsr6, u32_field_nonzero hbr8, u32_field_nonzero hbr9]; try rfl) (by sep_perm)
    · have hcap0 : cap ≠ 0 := by simp only [List.length_cons] at hinv_3; omega
      have hlen_lt : (v0 :: vs0).length < 2 ^ 64 := by simp only [List.length_cons] at hinv_3 ⊢; omega
      suffices h58 : ∀ (pst : PState), Reaches onExit (pl.atomAddr encLenPolyDecoderAtom.id + 0x58#64)
          (ctx ∗ regsOwn { rb with
            x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded), x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen polys),
            x10 := BitVec.ofNat 64 (v0 :: vs0).length, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
            ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 (v0 :: vs0).length) ∗ ptsToU32 (rb.x0 + 28#64) dq polys ∗
            ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗
            (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr dq (v0 :: vs0) ∗
              if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 ((v0 :: vs0).length * 24)) ((cap - (v0 :: vs0).length) * 24) ∗ block bufPtr (cap * 24) else emp) ∗
            decRest)
          (encLenRetPost rb (PolynomialDecoderPBOwn block rb.x0 dq { ptsNeeded := ptsNeeded, polys := polys, pts := v0 :: vs0, isComplete := isComplete })
            (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen (v0 :: vs0) + boolFieldEncodedLen isComplete) 16) by
        sym_branch hbr8 <;> sym_steps <;> sym_branch hbr9 <;> sym_steps <;> sym_branch hbr10
        · exact False.elim (ofNat_pos_eq_zero_false (by simp) hlen_lt hbr10)
        · exact reaches_congr_regs (by simp only [ubfm_lsr6, u32_field_zero_eq hbr8, u32_field_ne_true hbr9]; try rfl) (h58 _)
        · exact reaches_congr_regs (by rw [u32_field_zero_eq hbr8, u32_field_ne_false_eq hbr9]; try rfl) (h58 _)
        · exact False.elim (ofNat_pos_ne_zero_false (by simp) hlen_lt hbr10)
        · exact reaches_congr_regs (by simp only [ubfm_lsr6, u32_field_nonzero hbr8, u32_field_zero_eq hbr9]; try rfl) (h58 _)
        · exact False.elim (ofNat_pos_ne_zero_false (by simp) hlen_lt hbr10)
        · exact False.elim (ofNat_pos_eq_zero_false (by simp) hlen_lt hbr10)
        · exact reaches_congr_regs (by simp only [ubfm_lsr6, u32_field_nonzero hbr8, u32_field_nonzero hbr9]; try rfl) (h58 _)
      intro pst58; rw [ite_cap_ne_zero _ hcap0]; sym_steps to 0x68
      refine reaches_perm_congr (poly_dec_pts_loop (block := block) (dq := dq) hcode v0 vs0 bufPtr 0 _
        { rb with
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded), x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen polys),
          x10 := BitVec.ofNat 64 (v0 :: vs0).length, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst58 }
        hlen_lt (by simp only [repeatedBytesFieldEncodedLen, List.length_cons] at hfit; omega) ?_) (by rfl) (by sep_frame; exact Entails.rfl)
      intro p' r' t' pst'; rw [Nat.zero_add]; sym_steps; sym_branch hbr_a0
      · exact False.elim (adds_ofNat_hs_false (by simp only [repeatedBytesFieldEncodedLen, List.length_cons] at hfit; omega) hbr_a0)
      · exact reaches_perm_congr (ha4 p' r' _ _ t' _)
          (by dsimp only [repeatedBytesFieldEncodedLen]; rw [ofNat_add_eq]; try rfl) (by rw [ite_cap_ne_zero _ hcap0]; sep_perm)
  intro y11 y12 y13 y14 y15 psta4; dsimp only [decRest]; sym_steps to 0xa8
  refine reaches_congr_regs (r2 := { rb with
      x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys),
      x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen polys), x10 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts),
      x11 := y11, x12 := y12, x13 := y13, x14 := y14, x15 := y15, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := psta4 })
    (by rw [ofNat_add_comm_eq]; try rfl) ?_
  sym_steps; sym_branch hbr_ac
  · exact False.elim (adds_ofNat_hs_false (by omega) hbr_ac)
  · refine reaches_congr_regs (r2 := { rb with
        x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts),
        x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen polys), x10 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts),
        x11 := y11, x12 := y12, x13 := y13, x14 := y14, x15 := y15, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
      (by rw [ofNat_add_comm_eq]; try rfl) ?_
    cases isComplete <;> sym_steps <;> sym_branch hbr_b8
    · exact False.elim (adds_ofNat_hs_false (a := _ + _ + _) (b := 0) (by dsimp only [boolFieldEncodedLen] at hfit; omega) hbr_b8)
    · refine reaches_congr_regs (r2 := { rb with
          x0 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts + boolFieldEncodedLen false),
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts),
          x9 := 0#64, x10 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts), x11 := y11, x12 := y12, x13 := y13,
          x14 := y14, x15 := y15, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ }) (by rw [ld_bool_false_add]; try rfl) ?_
      sym_steps; sym_stack_free; unfold encLenRetPost; sym_ret
      sym_pack_post unfold [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn, pbToProtoPolyDecoder] [pad, cap, bufPtr]
    · exact False.elim (adds_ofNat_hs_false (a := _ + _ + _) (b := 2) (by dsimp only [boolFieldEncodedLen] at hfit; omega) hbr_b8)
    · refine reaches_congr_regs (r2 := { rb with
          x0 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts + boolFieldEncodedLen true),
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ptsNeeded + u32VarintFieldEncodedLen polys + repeatedBytesFieldEncodedLen pts),
          x9 := 1#64, x10 := BitVec.ofNat 64 (repeatedBytesFieldEncodedLen pts), x11 := y11, x12 := y12, x13 := y13,
          x14 := y14, x15 := y15, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ }) (by rw [ld_bool_true_add]; try rfl) ?_
      sym_steps; sym_stack_free; unfold encLenRetPost; sym_ret
      sym_pack_post unfold [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn, pbToProtoPolyDecoder] [pad, cap, bufPtr]

/-! ## 3. All 9 `v1_state::unchunked::*::encoded_len` Atoms -/

set_option hygiene false in
local macro "step_uc_epoch_to_2c" atom:ident : tactic => `(tactic| (
  sym_steps; sym_frame_keep as epFrame
  suffices h2c : ∀ (pst : PState), Reaches onExit (pl.atomAddr ($atom).id + 0x2c#64)
      (ctx ∗ regsOwn { rb with x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch), x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗ epFrame) retPost by
    sym_branch hbr_ep
    · exact reaches_congr_regs (by (conv_lhs => rw [u64_field_zero hbr_ep]); try rfl) (h2c rb.pstate)
    · sym_steps; exact reaches_congr_regs (by rw [ubfm_lsr6, u64_field_nonzero hbr_ep]; try rfl) (h2c rb.pstate)
  intro pst0; dsimp only [epFrame]))

set_option hygiene false in
local macro "step_uc_auth_some_to_b0" atom:ident "," authPtr:term : tactic => `(tactic| (
  sym_frame_keep [OptProtoAuthenticatorOwn] as authOuterRest
  suffices hb0 : ∀ (y10 y11 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr ($atom).id + 0xb0#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch), x9 := BitVec.ofNat 64 (optAuthenticatorFieldEncodedLen (some a)),
        x10 := y10, x11 := y11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
        OptProtoAuthenticatorOwn block ($authPtr) dq (some a) ∗ authOuterRest) retPost by
    rw [hauth] at hfit; dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv [ProtoAuthenticatorOwn, SpqrByteVecOwn]
    dsimp only [optAuthenticatorFieldEncodedLen, authenticatorPBEncodedLen] at hfit
    have hb_inner := (varintLen_bounds (BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey + bytesFieldEncodedLen a.macKey))).1
    sym_steps; sym_branch hbr_niche
    · exact False.elim (cmn_one_ofNat_false ‹cap < 2 ^ 63› hbr_niche)
    · sym_steps; sym_frame_keep as authFrame
      suffices h60 : ∀ (y11 : BitVec 64), Reaches onExit (pl.atomAddr ($atom).id + 0x60#64)
          (ctx ∗ regsOwn { rb with
            x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch), x9 := BitVec.ofNat 64 a.macKey.length,
            x10 := BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey), x11 := y11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64,
            pstate := AtomSep.addPState (BitVec.ofNat 64 cap) 1#64 } ∗ authFrame) retPost by
        sym_branch hbr_rk
        · exact reaches_congr_regs (by (conv_lhs => rw [bytes_field_zero (by omega) hbr_rk]); try rfl) (h60 rb.x11)
        · sym_steps; exact reaches_congr_regs (by rw [bytes_field_nonzero hbr_rk]; try rfl) (h60 _)
      intro y11_0
      suffices h80 : ∀ (y11 : BitVec 64), Reaches onExit (pl.atomAddr ($atom).id + 0x80#64)
          (ctx ∗ regsOwn { rb with
            x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch), x9 := BitVec.ofNat 64 (bytesFieldEncodedLen a.macKey),
            x10 := BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey), x11 := y11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64,
            pstate := AtomSep.addPState (BitVec.ofNat 64 cap) 1#64 } ∗ authFrame) retPost by
        sym_branch hbr_mk
        · exact reaches_congr_regs (by (conv_lhs => rw [bytes_field_zero (by omega) hbr_mk]); try rfl) (h80 y11_0)
        · sym_steps to 0x80; exact reaches_congr_regs (by rw [bytes_field_nonzero hbr_mk]; try rfl) (h80 _)
      intro y11_1; sym_steps; sym_branch hbr_84
      · exact False.elim (adds_ofNat_hs_false (by omega) hbr_84)
      · refine reaches_congr_regs (r2 := { rb with
            x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch), x9 := BitVec.ofNat 64 (authenticatorPBEncodedLen a),
            x10 := BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey), x11 := y11_1, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
          (by dsimp only [authenticatorPBEncodedLen]; rw [ofNat_add_comm_eq]; try rfl) ?_
        sym_steps; sym_branch hbr_ac
        · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hbr_ac
          exact False.elim (msg_wrap_ls_false (by dsimp only [authenticatorPBEncodedLen]; omega) hbr_ac)
        · dsimp only [authFrame]
          exact reaches_perm_congr (hb0 _ y11_1 _)
            (by dsimp only [optAuthenticatorFieldEncodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq]; try rfl)
            (by dsimp only [OptProtoAuthenticatorOwn]; sym_pack_post unfold [ProtoAuthenticatorOwn, SpqrByteVecOwn] [cap, bufPtr, cap_1, bufPtr_1])
  intro y10_b0 y11_b0 pst_b0; dsimp only [authOuterRest]; sym_steps))

set_option hygiene false in
local macro "prove_uc_0vec" atom:ident "," OwnPred:ident "," encLenId:ident "," encRawId:ident : term => `(by
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc_eq : $encLenId m = u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth := by
    unfold $encLenId $encRawId; simp only [List.length_append]
    rw [u64VarintFieldEncodedLen_eq_proto 1#32 m.epoch ⟨by decide, by decide⟩, optAuthenticatorFieldEncodedLen_eq_proto 2#32 m.auth ⟨by decide, by decide⟩]
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc_eq] at hfit
  let retPost := encLenRetPost rb ($OwnPred block rb.x0 dq m) ($encLenId m) 16
  change Reaches onExit _ _ retPost; sym_open_inv $OwnPred:ident; sym_stack_alloc 16; step_uc_epoch_to_2c $atom
  rcases hauth : m.auth with _ | a
  · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv; sym_steps; sym_branch hbr_c0
    · refine reaches_congr_regs (r2 := { rb with
          x0 := BitVec.ofNat 64 ($encLenId m), x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch),
          x9 := _, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
        (by rw [henc_eq, hauth]; dsimp only [optAuthenticatorFieldEncodedLen]; simp only [BitVec.zero_add, Nat.add_zero]; try rfl) ?_
      dsimp only [retPost]; unfold encLenRetPost; sym_steps; sym_stack_free; sym_ret
      dsimp only [$OwnPred:ident]; rw [hauth]; dsimp only [OptProtoAuthenticatorOwn]; sym_pack_post [tail]
    · exact False.elim (adds_xzr_lo_false hbr_c0)
  · step_uc_auth_some_to_b0 $atom, rb.x0
    have hfit_a := hfit; rw [hauth] at hfit_a; sym_branch hbr_b4
    · exact False.elim (adds_ofNat_hs_false (by omega) hbr_b4)
    · refine reaches_congr_regs (r2 := { rb with
          x0 := BitVec.ofNat 64 ($encLenId m), x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch),
          x9 := BitVec.ofNat 64 (optAuthenticatorFieldEncodedLen (some a)),
          x10 := y10_b0, x11 := y11_b0, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
        (by rw [henc_eq, hauth, ofNat_add_comm_eq]; try rfl) ?_
      dsimp only [retPost]; unfold encLenRetPost; sym_steps; sym_stack_free; sym_ret; dsimp only [$OwnPred:ident]; rw [hauth]; sym_pack_post [])

set_option hygiene false in
local macro "step_uc_epoch_auth_to_c4" atom:ident "," authOff:term : tactic => `(tactic| (
  step_uc_epoch_to_2c $atom; sym_frame_keep [OptProtoAuthenticatorOwn] as preAuthRest
  suffices hc4 : ∀ (y9 y10 y11 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr ($atom).id + 0xc4#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth),
        x9 := y9, x10 := y10, x11 := y11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
        OptProtoAuthenticatorOwn block (rb.x0 + $authOff) dq m.auth ∗ preAuthRest) retPost by
    rcases hauth : m.auth with _ | a
    · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv; sym_steps; sym_branch hbr_c0
      · exact False.elim (adds_xzr_hs_false hbr_c0)
      · exact reaches_perm_congr (hc4 _ rb.x10 rb.x11 _)
          (by rw [hauth]; dsimp only [optAuthenticatorFieldEncodedLen]; simp only [BitVec.zero_add, Nat.add_zero]; try rfl)
          (by rw [hauth]; dsimp only [OptProtoAuthenticatorOwn]; sym_pack_post [tail])
    · step_uc_auth_some_to_b0 $atom, (rb.x0 + $authOff)
      have hfit_a := hfit; rw [hauth] at hfit_a; sym_branch hbr_b4
      · exact reaches_perm_congr (hc4 _ y10_b0 y11_b0 _) (by rw [hauth, ofNat_add_comm_eq]; try rfl) (by rw [hauth]; sep_perm)
      · exact False.elim (adds_ofNat_lo_false (by omega) hbr_b4)
  intro y9_c4 y10_c4 y11_c4 pst_c4; dsimp only [preAuthRest]))

set_option hygiene false in
local macro "step_uc_mid_vec" atom:ident "," joinOff:num "," joinLit:term "," nextLit:term ","
    accExpr:term "," bsExpr:term : tactic => `(tactic| (
  sym_steps; sym_frame_keep as vf
  suffices hnext : ∀ (z9 z10 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr ($atom).id + $nextLit)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 ($accExpr + bytesFieldEncodedLen ($bsExpr)),
        x9 := z9, x10 := z10, x11 := y11_c4, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗ vf) retPost by
    suffices hjoin : ∀ (z10 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr ($atom).id + $joinLit)
        (ctx ∗ regsOwn { rb with
          x8 := BitVec.ofNat 64 ($accExpr), x9 := BitVec.ofNat 64 (bytesFieldEncodedLen ($bsExpr)),
          x10 := z10, x11 := y11_c4, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗ vf) retPost by
      sym_branch hbr_v
      · exact reaches_congr_regs (by (conv_lhs => rw [bytes_field_zero (by omega) hbr_v]); try rfl) (hjoin _ _)
      · sym_steps to $joinOff; exact reaches_congr_regs (by rw [bytes_field_nonzero hbr_v]; try rfl) (hjoin _ _)
    intro z10_j pst_j; sym_steps; sym_branch hbr_add
    · exact False.elim (adds_ofNat_hs_false (by omega) hbr_add)
    · exact reaches_congr_regs (by rw [ofNat_add_comm_eq]; try rfl) (hnext _ z10_j _)
  intro y9_c4 y10_c4 pst_c4; dsimp only [vf]))

set_option hygiene false in
local macro "finish_uc_last_vec" atom:ident "," OwnPred:ident "," encLenId:ident ","
    joinOff:num "," joinLit:term "," accExpr:term "," bsExpr:term "," "[" wits:term,* "]" : tactic => `(tactic| (
  sym_steps; sym_frame_keep as vf
  suffices hjoin : ∀ (z10 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr ($atom).id + $joinLit)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 ($accExpr), x9 := BitVec.ofNat 64 (bytesFieldEncodedLen ($bsExpr)),
        x10 := z10, x11 := y11_c4, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗ vf) retPost by
    sym_branch hbr_v
    · exact reaches_congr_regs (by (conv_lhs => rw [bytes_field_zero (by omega) hbr_v]); try rfl) (hjoin _ _)
    · sym_steps to $joinOff; exact reaches_congr_regs (by rw [bytes_field_nonzero hbr_v]; try rfl) (hjoin _ _)
  intro z10_j pst_j; sym_steps; sym_branch hbr_add
  · exact False.elim (adds_ofNat_hs_false (by omega) hbr_add)
  · refine reaches_congr_regs (r2 := { rb with
        x0 := BitVec.ofNat 64 ($encLenId m), x8 := BitVec.ofNat 64 ($accExpr), x9 := BitVec.ofNat 64 (bytesFieldEncodedLen ($bsExpr)),
        x10 := z10_j, x11 := y11_c4, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
      (by rw [henc_eq, ofNat_add_comm_eq]; try rfl) ?_
    dsimp only [vf, retPost]; unfold encLenRetPost; sym_steps; sym_stack_free; sym_ret
    sym_pack_post unfold [$OwnPred:ident, SpqrByteVecOwn] [$wits,*]))

set_option hygiene false in
local macro "prove_uc_1vec" atom:ident "," OwnPred:ident "," encLenId:ident "," encRawId:ident "," f0:ident : term => `(by
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc_eq : $encLenId m = u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth + bytesFieldEncodedLen m.$f0 := by
    unfold $encLenId $encRawId; simp only [List.length_append]
    rw [u64VarintFieldEncodedLen_eq_proto 1#32 m.epoch ⟨by decide, by decide⟩, optAuthenticatorFieldEncodedLen_eq_proto 2#32 m.auth ⟨by decide, by decide⟩, bytesFieldEncodedLen_eq_proto 3#32 m.$f0 ⟨by decide, by decide⟩]
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]; refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc_eq] at hfit; let retPost := encLenRetPost rb ($OwnPred block rb.x0 dq m) ($encLenId m) 16
  change Reaches onExit _ _ retPost; sym_open_inv $OwnPred:ident; sym_stack_alloc 16
  step_uc_epoch_auth_to_c4 $atom, 0x18#64; sym_open_inv SpqrByteVecOwn
  finish_uc_last_vec $atom, $OwnPred:ident, $encLenId, 0xe8, 0xe8#64,
    (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth), m.$f0, [cap, bufPtr])

set_option hygiene false in
local macro "prove_uc_2vec" atom:ident "," OwnPred:ident "," encLenId:ident "," encRawId:ident "," f0:ident "," f1:ident : term => `(by
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc_eq : $encLenId m = u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth + bytesFieldEncodedLen m.$f0 + bytesFieldEncodedLen m.$f1 := by
    unfold $encLenId $encRawId; simp only [List.length_append]
    rw [u64VarintFieldEncodedLen_eq_proto 1#32 m.epoch ⟨by decide, by decide⟩, optAuthenticatorFieldEncodedLen_eq_proto 2#32 m.auth ⟨by decide, by decide⟩, bytesFieldEncodedLen_eq_proto 3#32 m.$f0 ⟨by decide, by decide⟩, bytesFieldEncodedLen_eq_proto 4#32 m.$f1 ⟨by decide, by decide⟩]
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]; refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc_eq] at hfit; let retPost := encLenRetPost rb ($OwnPred block rb.x0 dq m) ($encLenId m) 16
  change Reaches onExit _ _ retPost; sym_open_inv $OwnPred:ident; sym_stack_alloc 16
  step_uc_epoch_auth_to_c4 $atom, 0x30#64; sym_open_inv SpqrByteVecOwn
  step_uc_mid_vec $atom, 0xe8, 0xe8#64, 0xf0#64, (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth), m.$f0
  finish_uc_last_vec $atom, $OwnPred:ident, $encLenId, 0x114, 0x114#64,
    (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth + bytesFieldEncodedLen m.$f0), m.$f1, [cap, bufPtr, cap_1, bufPtr_1])

set_option hygiene false in
local macro "prove_uc_3vec" atom:ident "," OwnPred:ident "," encLenId:ident "," encRawId:ident "," f0:ident "," f1:ident "," f2:ident : term => `(by
  have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc_eq : $encLenId m = u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth + bytesFieldEncodedLen m.$f0 + bytesFieldEncodedLen m.$f1 + bytesFieldEncodedLen m.$f2 := by
    unfold $encLenId $encRawId; simp only [List.length_append]
    rw [u64VarintFieldEncodedLen_eq_proto 1#32 m.epoch ⟨by decide, by decide⟩, optAuthenticatorFieldEncodedLen_eq_proto 2#32 m.auth ⟨by decide, by decide⟩, bytesFieldEncodedLen_eq_proto 3#32 m.$f0 ⟨by decide, by decide⟩, bytesFieldEncodedLen_eq_proto 4#32 m.$f1 ⟨by decide, by decide⟩, bytesFieldEncodedLen_eq_proto 5#32 m.$f2 ⟨by decide, by decide⟩]
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]; refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc_eq] at hfit; let retPost := encLenRetPost rb ($OwnPred block rb.x0 dq m) ($encLenId m) 16
  change Reaches onExit _ _ retPost; sym_open_inv $OwnPred:ident; sym_stack_alloc 16
  step_uc_epoch_auth_to_c4 $atom, 0x48#64; sym_open_inv SpqrByteVecOwn
  step_uc_mid_vec $atom, 0xe8, 0xe8#64, 0xf0#64, (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth), m.$f0
  step_uc_mid_vec $atom, 0x114, 0x114#64, 0x11c#64, (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth + bytesFieldEncodedLen m.$f0), m.$f1
  finish_uc_last_vec $atom, $OwnPred:ident, $encLenId, 0x140, 0x140#64,
    (u64VarintFieldEncodedLen m.epoch + optAuthenticatorFieldEncodedLen m.auth + bytesFieldEncodedLen m.$f0 + bytesFieldEncodedLen m.$f1), m.$f2, [cap, bufPtr, cap_1, bufPtr_1, cap_2, bufPtr_2])

theorem enc_len_uc_keys_unsampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.KeysUnsampled) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcKeysUnsampledAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedKeysUnsampledPBOwn block selfPtr dq m) (V1State.Unchunked.KeysUnsampled.encodedLen m) 16) :=
  prove_uc_0vec encLenUcKeysUnsampledAtom, UnchunkedKeysUnsampledPBOwn, V1State.Unchunked.KeysUnsampled.encodedLen, V1State.Unchunked.KeysUnsampled.encodeRaw

theorem enc_len_uc_no_header_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.NoHeaderReceived) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcNoHeaderRecvAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedNoHeaderReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.NoHeaderReceived.encodedLen m) 16) :=
  prove_uc_0vec encLenUcNoHeaderRecvAtom, UnchunkedNoHeaderReceivedPBOwn, V1State.Unchunked.NoHeaderReceived.encodedLen, V1State.Unchunked.NoHeaderReceived.encodeRaw

theorem enc_len_uc_ct2_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.Ct2Sent) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcCt2SentAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedCt2SentPBOwn block selfPtr dq m) (V1State.Unchunked.Ct2Sent.encodedLen m) 16) :=
  prove_uc_0vec encLenUcCt2SentAtom, UnchunkedCt2SentPBOwn, V1State.Unchunked.Ct2Sent.encodedLen, V1State.Unchunked.Ct2Sent.encodeRaw

theorem enc_len_uc_ek_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.EkSent) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcEkSentAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedEkSentPBOwn block selfPtr dq m) (V1State.Unchunked.EkSent.encodedLen m) 16) :=
  prove_uc_1vec encLenUcEkSentAtom, UnchunkedEkSentPBOwn, V1State.Unchunked.EkSent.encodedLen, V1State.Unchunked.EkSent.encodeRaw, dk

theorem enc_len_uc_header_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.HeaderReceived) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcHeaderRecvAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedHeaderReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.HeaderReceived.encodedLen m) 16) :=
  prove_uc_1vec encLenUcHeaderRecvAtom, UnchunkedHeaderReceivedPBOwn, V1State.Unchunked.HeaderReceived.encodedLen, V1State.Unchunked.HeaderReceived.encodeRaw, hdr

theorem enc_len_uc_header_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.HeaderSent) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcHeaderSentAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedHeaderSentPBOwn block selfPtr dq m) (V1State.Unchunked.HeaderSent.encodedLen m) 16) :=
  prove_uc_2vec encLenUcHeaderSentAtom, UnchunkedHeaderSentPBOwn, V1State.Unchunked.HeaderSent.encodedLen, V1State.Unchunked.HeaderSent.encodeRaw, ek, dk

theorem enc_len_uc_ek_sent_ct1_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.EkSentCt1Received) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcEkSentCt1RecvAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedEkSentCt1ReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.EkSentCt1Received.encodedLen m) 16) :=
  prove_uc_2vec encLenUcEkSentCt1RecvAtom, UnchunkedEkSentCt1ReceivedPBOwn, V1State.Unchunked.EkSentCt1Received.encodedLen, V1State.Unchunked.EkSentCt1Received.encodeRaw, dk, ct1

theorem enc_len_uc_ct1_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.Ct1Sent) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcCt1SentAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedCt1SentPBOwn block selfPtr dq m) (V1State.Unchunked.Ct1Sent.encodedLen m) 16) :=
  prove_uc_3vec encLenUcCt1SentAtom, UnchunkedCt1SentPBOwn, V1State.Unchunked.Ct1Sent.encodedLen, V1State.Unchunked.Ct1Sent.encodeRaw, hdr, es, ct1

theorem enc_len_uc_ct1_sent_ek_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.Ct1SentEkReceived) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenUcCt1SentEkRecvAtom.id) ctx (prostEncodedLenSpec selfPtr (UnchunkedCt1SentEkReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.Ct1SentEkReceived.encodedLen m) 16) :=
  prove_uc_3vec encLenUcCt1SentEkRecvAtom, UnchunkedCt1SentEkReceivedPBOwn, V1State.Unchunked.Ct1SentEkReceived.encodedLen, V1State.Unchunked.Ct1SentEkReceived.encodeRaw, es, ek, ct1

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
