/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
public import VerifiedLibraries.MuslRust

/-!
# SPQR v1.6.0 Pre-Reserved `prost::encoding::bytes::encode_repeated` (`LibsignalBinary.Proofs.Spqr.ProtoVarintBytes`)

Proves the `0-sorry` pre-reserved `AbiCallOk` contract `prost_bytes_encode_repeated_cap_atom_ok`
(`prostBytesEncodeRepeatedCapSpec`) and shared loop helpers for
`prost::encoding::bytes::encode_repeated<Vec<u8>, Vec<u8>>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintBytes

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeBytesUncond encodeRepeatedBytes
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrByteVecSliceOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom bytesEncodeRepeatedAtom ProtoEncodePlacement ProtoVarintCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at ptsTo_append_at
  prostBytesEncodeRepeatedCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  encodeVarint_len_pos reaches_perm_from_2nd prost_encode_varint_cap_atom_ok
)

/-! ## 1. Pure Arithmetic, BitVector, & Ownership Helpers -/

theorem ctx_code_rep {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoVarintCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded bytesEncodeRepeatedAtom pl :=
  Entails.trans hctx (by unfold ProtoVarintCodeCtx; sep_cancel)

theorem ctx_code_enc {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoVarintCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded encodeVarintAtom pl :=
  Entails.trans hctx (by unfold ProtoVarintCodeCtx; sep_cancel)

theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht
    exact ht
  · rintro rfl; rfl

theorem bv64_ofNat_ne_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n != 0#64) = true ↔ 1 ≤ n := by
  rw [bne_iff_ne]
  constructor
  · intro h; by_contra hle; have h0 : n = 0 := by omega
    subst h0; exact h rfl
  · intro hpos heq
    have := (bv64_ofNat_eq_zero_iff hn).mp (beq_iff_eq.mpr heq)
    omega

theorem key_orr_eq {x0 : BitVec 64} {tag : BitVec 32} (htag : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 x0 <<< 3))) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  rw [htag]
  change BitVec.zeroExtend 64 (BitVec.truncate 32 (2#64 ||| BitVec.zeroExtend 64 (tag <<< 3))) =
    BitVec.zeroExtend 64 ((tag <<< 3) ||| 2#32)
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_or]
  change (2 ||| (tag <<< 3).toNat) % 2 ^ 32 = (tag <<< 3).toNat ||| 2
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (tag <<< 3).isLt), Nat.or_comm]

theorem stride24_calc_eq {n : Nat} (hn24 : 24 * n ≤ 2 ^ 64) :
    (let x8 := BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)
     if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide (61 > 60) && (60 + 1 == 61)) = true then
       x8 <<< 3
     else x8 <<< 3) = BitVec.ofNat 64 (24 * n) := by
  dsimp only
  have hif : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide (61 > 60) && (60 + 1 == 61)) = true := by
    decide
  simp only [hif, ↓reduceIte]
  have hlt24 : 24 * n < 2 ^ 64 := by omega
  have hlt3 : 3 * n < 2 ^ 64 := by omega
  have hlt2 : 2 * n < 2 ^ 64 := by omega
  have hlt1 : n < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  have h2 : n * 2 ^ 1 = 2 * n := by omega
  rw [h2, Nat.mod_eq_of_lt hlt2, show n + 2 * n = 3 * n by omega, Nat.mod_eq_of_lt hlt3,
    show 3 * n * 2 ^ 3 = 24 * n by omega, Nat.mod_eq_of_lt hlt24,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt24]

theorem bv64_sub_lt_iff {used cap vlen : Nat}
    (hle : used ≤ cap) (hcap63 : cap < 2 ^ 63) (hv63 : vlen < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 vlen) ↔
      cap < used + vlen := by
  rw [BitVec.lt_def]
  have hc64 : cap < 2 ^ 64 := by omega
  have hu64 : used < 2 ^ 64 := by omega
  have hv64 : vlen < 2 ^ 64 := by omega
  have hsub : (BitVec.ofNat 64 cap - BitVec.ofNat 64 used).toNat = cap - used := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hu64]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hu64]
      exact hle
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
  omega

theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add]

theorem latch_sub24_eq {m : Nat} (hm : 24 * (m + 1) ≤ 2 ^ 64) :
    BitVec.ofNat 64 (24 * (m + 1)) - 24#64 = BitVec.ofNat 64 (24 * m) := by
  have hlt1 : 24 * (m + 1) < 2 ^ 64 := by omega
  have hlt0 : 24 * m < 2 ^ 64 := by omega
  have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · rw [h24, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]
    omega
  · rw [BitVec.le_def, h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
    omega

theorem latch_beq24_iff {m : Nat} (hm : 24 * (m + 1) ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (24 * (m + 1)) == 24#64) = true ↔ m = 0 := by
  have hlt1 : 24 * (m + 1) < 2 ^ 64 := by omega
  constructor
  · intro h
    have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at ht
    change 24 * (m + 1) = 24 at ht
    omega
  · rintro rfl; rfl

theorem ptr_step24_eq (p : BitVec 64) :
    p + BitVec.ofNat 64 (16 + 24) = (p + 24#64) + 16#64 := by
  rw [BitVec.add_assoc]; rfl

theorem next_slice_bound {p : BitVec 64} {m : Nat}
    (hm_pos : 1 ≤ m) (hbd : p.toNat + 24 * (m + 1) ≤ 2 ^ 64) :
    (p + 24#64).toNat + 24 * m ≤ 2 ^ 64 := by
  have hp24 : p.toNat + 24 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
    Nat.mod_eq_of_lt hp24]
  omega

theorem reaches_stack_bound {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {n : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ StackBelow sp n ∗ F)
    (hk : n ≤ sp.toNat → Reaches onExit pc (StackBelow sp n ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : StackBelow sp n ⊢ ⌜n ≤ sp.toNat⌝ ∗ StackBelow sp n := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  refine Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (by sep_perm)))
    (Reaches.pure_left hk)

theorem reaches_perm_after_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post)
    (hperm : A ∗ B ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (Entails.trans (by sep_perm :
      A ∗ B ∗ ctx ∗ regsOwn r ∗ rest ⊢ ctx ∗ regsOwn r ∗ (A ∗ B ∗ rest))
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hperm))) hk

/-! ## 2. Stack Frame, Callee-Saved Invariant, & Element Ownership Helpers -/

@[expose] def EncRepSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 80#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 80#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21, x22 := rCur.x22,
    x23 := rCur.x23, x24 := rCur.x24, x25 := rCur.x25, x29 := rCur.x29 } rCur

theorem encRepSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : EncRepSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 80#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with
        x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21, x22 := rNext.x22,
        x23 := rNext.x23, x24 := rNext.x24, x25 := rNext.x25, x29 := rNext.x29,
        sp := rNext.sp } rNext := by exact {}) :
    EncRepSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl,
    x26_eq := hnext.x26_eq.trans hcs.x26_eq,
    x27_eq := hnext.x27_eq.trans hcs.x27_eq,
    x28_eq := hnext.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem encRepSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : EncRepSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 80#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x29 := rMid.x29,
        sp := rMid.sp } rMid := by exact {}) :
    EncRepSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq,
    x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

@[expose] def EncRepStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 80#64) subStack ∗
  ptsTo (rb.sp - 80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 80#64 + 16#64) .full rb.x25 ∗
  ptsToUninit (rb.sp - 80#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 80#64 + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def VecElemTail (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if vCap = 0 then emp
  else ptsTo vPtr dq v ∗
    (if dq = .full then
       ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap
     else emp)

@[expose] def VecElemExtra (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) : SepProp :=
  if dq = .full then
    ptsToUninit (vPtr + BitVec.ofNat 64 v.length) (vCap - v.length) ∗ block vPtr vCap
  else emp

theorem unpack_vec_elem (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (v : List (BitVec 8)) :
    SpqrByteVecOwn block p dq v =
      (∃ₛ vCap : Nat, ∃ₛ vPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧
          vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (p + 8#64) dq vPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗
        VecElemTail block vPtr dq vCap v) := rfl

theorem vecElemTail_pos (block : BitVec 64 → Nat → SepProp)
    (vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8)) (hpos : 1 ≤ vCap) :
    VecElemTail block vPtr dq vCap v =
      (ptsTo vPtr dq v ∗ VecElemExtra block vPtr dq vCap v) := by
  have hc0 : vCap ≠ 0 := by omega
  unfold VecElemTail VecElemExtra
  simp only [hc0, ↓reduceIte]

theorem pack_vec_elem (block : BitVec 64 → Nat → SepProp)
    (p vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hv_le : v.length ≤ vCap) (hv63 : vCap < 2 ^ 63)
    (hvNe : vPtr ≠ 0#64) (hvBd : vPtr.toNat + vCap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (p + 8#64) dq vPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗
      VecElemTail block vPtr dq vCap v) ⊢
    SpqrByteVecOwn block p dq v := by
  rw [unpack_vec_elem]
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vPtr)
  exact pure_sepConj_intro_left ⟨hp24, hv_le, hv63, hvNe, hvBd⟩ (by sep_perm)

theorem pack_byteVecCapOwn (vecPtr bufPtr : BitVec 64) (cap : Nat) (fullBs : List (BitVec 8))
    (hpos : 1 ≤ cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : fullBs.length ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
      ptsTo bufPtr .full fullBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length)) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap fullBs := by
  have hc0 : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn
  simp only [hc0, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvec24, hlen, h63, hne, hbd⟩ (by sep_perm)

theorem pack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (fullBs : List (BitVec 8))
    (hpos : 1 ≤ cap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : fullBs.length ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 fullBs.length) ∗
      ptsTo bufPtr .full fullBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 fullBs.length) (cap - fullBs.length) ∗
      block bufPtr cap) ⊢
    SpqrByteVecOwn block vecPtr .full fullBs := by
  have hc0 : cap ≠ 0 := by omega
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hc0, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvec24, hlen, h63, hne, hbd⟩ (by sep_perm)

/-! ## 3. Pre-Reserved `bytes::encode_repeated` (`prost_bytes_encode_repeated_cap_atom_ok`) -/

private abbrev CapRepPost (block : BitVec 64 → Nat → SepProp)
    (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vssFull : List (List (BitVec 8))) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 128 ∗
      (SpqrByteVecSliceOwn block slicePtr dq vssFull ∗
       SpqrByteVecCapOwn vecPtr bufPtr cap outFull)

private theorem enc_rep_cap_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (vecPtr bufPtr curSlicePtr : BitVec 64) (dq : Dfrac)
    (vs : List (List (BitVec 8))) (v curBs : List (BitVec 8))
    (doneSlice : SepProp) (cap : Nat)
    (post : BitVec 64 → SepProp)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hfit_elem : curBs.length + (encodeBytesUncond tag v).length ≤ cap)
    (hs : EncRepSavedRegs rb rCur)
    (hx19 : rCur.x19 = vecPtr)
    (hx20 : rCur.x20 = ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)
    (hx24 : rCur.x24 = BitVec.ofNat 64 (24 * (v :: vs).length))
    (hx25 : rCur.x25 = curSlicePtr + 16#64)
    (hlatch : ∀ {rL : MachineRegs},
      EncRepSavedRegs rb rL →
      rL.x19 = vecPtr →
      rL.x20 = ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 →
      rL.x24 = BitVec.ofNat 64 (24 * (v :: vs).length) →
      rL.x25 = curSlicePtr + 16#64 →
      Reaches onExit (pl.atomAddr bytesEncodeRepeatedAtom.id + 0x54#64)
        (ctx ∗ regsOwn rL ∗ EncRepStackFrame rb 48 ∗ doneSlice ∗
          SpqrByteVecOwn block curSlicePtr dq v ∗
          SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v))
        post) :
    Reaches onExit (pl.atomAddr bytesEncodeRepeatedAtom.id + 0x60#64)
      (ctx ∗ regsOwn rCur ∗ EncRepStackFrame rb 48 ∗ doneSlice ∗
        SpqrByteVecOwn block curSlicePtr dq v ∗
        SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap curBs)
      post := by
  have hcode := ctx_code_rep hctx
  have hvarint := ctx_code_enc hctx
  have hv48 := veneer_none_of_all hpl.ven_bytes_enc_rep (off := 0x48)
  have hv6c := veneer_none_of_all hpl.ven_bytes_enc_rep (off := 0x6c)
  have hv78 := veneer_none_of_all hpl.ven_bytes_enc_rep (off := 0x78)
  dsimp only [EncRepStackFrame]
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x19 := vecPtr, x20 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
      x24 := BitVec.ofNat 64 (24 * (v :: vs).length), x25 := curSlicePtr + 16#64,
      sp := rb.sp - 80#64 } by
    cases rCur; dsimp at hx19 hx20 hx24 hx25 hsp_r
    subst hx19 hx20 hx24 hx25 hsp_r; rfl]
  have hfit_split :
      curBs.length + (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length + v.length ≤ cap := by
    simpa [encodeBytesUncond, List.length_append, Nat.add_assoc] using hfit_elem
  rw [unpack_vec_elem]
  sym_open_inv as ⟨vCap, vPtr, hv24, hv_le, hv63, hvNe, hvBd⟩
  sym_steps
  have hcall1 := prost_encode_varint_cap_atom_ok (onExit := onExit)
    (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)
    vecPtr bufPtr cap curBs hvarint
  have hkey_fit :
      curBs.length +
        (encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)).length ≤ cap := by
    change curBs.length + (encodeKey tag .lengthDelimited).length ≤ cap
    omega
  sym_call hcall1
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›
  have hs1 := encRepSavedRegs_after_call hs hcs1
  sym_steps
  have hcall2 := prost_encode_varint_cap_atom_ok (onExit := onExit)
    (BitVec.ofNat 64 v.length) vecPtr bufPtr cap (curBs ++ encodeKey tag .lengthDelimited) hvarint
  have hpure2 :
      BitVec.ofNat 64 v.length = BitVec.ofNat 64 v.length ∧
      vecPtr = vecPtr ∧
      (curBs ++ encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length ≤ cap :=
    ⟨rfl, rfl, by rw [List.length_append]; omega⟩
  sym_call hcall2
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›
  have hs2 := encRepSavedRegs_after_call hs1 hcs2
  generalize hmid_def :
      (curBs ++ encodeKey tag .lengthDelimited) ++ encodeVarint (BitVec.ofNat 64 v.length) = midBs
  have hmid_len : midBs.length =
      curBs.length + (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 v.length)).length := by
    rw [← hmid_def]; simp [List.length_append, Nat.add_assoc]
  have hnext_eq : midBs ++ v = curBs ++ encodeBytesUncond tag v := by
    rw [← hmid_def]; simp [encodeBytesUncond, List.append_assoc]
  have hpos_cap : 1 ≤ cap := by
    have := encodeVarint_len_pos (BitVec.ofNat 64 v.length); omega
  have hc0 : cap ≠ 0 := by omega
  sym_open_inv SpqrByteVecCapOwn as ⟨hvec24, hmid_le, hcap63, hbufNe, hbufBd⟩
  simp only [hc0, ↓reduceIte]
  sym_steps; sym_branch hhi
  · exfalso
    have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : v.length < 2 ^ 63)).mp (by simpa using hhi)
    omega
  · sym_branch hnz
    · have hv_pos : 1 ≤ v.length :=
        (bv64_ofNat_ne_zero_iff (by omega : v.length < 2 ^ 64)).mp (by simpa using hnz)
      rw [vecElemTail_pos block vPtr dq vCap v (by omega)]
      rw [uninit_split_at bufPtr midBs.length v.length cap (by omega) hbufBd]
      sym_steps
      have hm := hmemcpy v
      have hpure_m :
          v.length = (BitVec.ofNat 64 v.length).toNat ∧
          (bufPtr + BitVec.ofNat 64 midBs.length).toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 ∧
          vPtr.toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 := by
        have hv64 : v.length < 2 ^ 64 := by omega
        have hm64 : midBs.length < 2 ^ 64 := by omega
        have hadd : (bufPtr + BitVec.ofNat 64 midBs.length).toNat = bufPtr.toNat + midBs.length := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
            Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midBs.length < 2 ^ 64)]
        refine ⟨?_, ?_, ?_⟩
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]
        · rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; omega
      sym_call hm
      have hcs3 : CalleeSavedPreserved _ _ := ‹_›
      have hs3 := encRepSavedRegs_after_call hs2 hcs3
      sym_open_inv as ⟨_⟩
      sym_steps to 0x54
      have hpts := ptsTo_append_at bufPtr midBs v (by omega)
      sep_rw [Entails.of_eq hpts]
      rw [bv64_add_ofNat midBs.length v.length]
      have hml : (curBs ++ encodeBytesUncond tag v).length = midBs.length + v.length := by
        rw [← hnext_eq, List.length_append]
      rw [← hml, hnext_eq]
      have htail_eq := (vecElemTail_pos block vPtr dq vCap v (by omega)).symm
      sep_rw [Entails.of_eq htail_eq]
      have helem := pack_vec_elem block curSlicePtr vPtr dq vCap v hv24 hv_le hv63 hvNe hvBd
      sep_rw [helem]
      have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
        hpos_cap hvec24 (by omega) hcap63 hbufNe hbufBd
      sep_rw [hcap_close]
      apply reaches_perm_after_2
      · exact hlatch (encRepSavedRegs_step hs3) rfl rfl rfl rfl
      · dsimp only [EncRepStackFrame]; sep_perm
    · have hv0 : v.length = 0 :=
        (bv64_ofNat_eq_zero_iff (by omega : v.length < 2 ^ 64)).mp (by simpa using hnz)
      have hvnil : v = [] := List.eq_nil_of_length_eq_zero hv0
      have hm_eq : midBs = curBs ++ encodeBytesUncond tag v := by
        simpa [hvnil] using hnext_eq
      have hnext_le : (curBs ++ encodeBytesUncond tag v).length ≤ cap := by
        rw [← hm_eq]; exact hmid_le
      sym_steps to 0x54
      rw [hm_eq]
      have helem := pack_vec_elem block curSlicePtr vPtr dq vCap v hv24 hv_le hv63 hvNe hvBd
      sep_rw [helem]
      have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ encodeBytesUncond tag v)
        hpos_cap hvec24 hnext_le hcap63 hbufNe hbufBd
      sep_rw [hcap_close]
      apply reaches_perm_after_2
      · exact hlatch (encRepSavedRegs_step hs2) rfl rfl rfl rfl
      · dsimp only [EncRepStackFrame]; sep_perm

private theorem enc_rep_cap_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vssFull : List (List (BitVec 8))) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_full : 128 ≤ rb.sp.toNat)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (curSlicePtr : BitVec 64) (curBs : List (BitVec 8)) (doneSlice : SepProp)
      {rCur : MachineRegs},
      curSlicePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      curBs.length + (encodeRepeatedBytes tag (v :: vs)).length ≤ cap →
      curBs ++ encodeRepeatedBytes tag (v :: vs) = outFull →
      (doneSlice ∗ SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ⊢
        SpqrByteVecSliceOwn block slicePtr dq vssFull) →
      EncRepSavedRegs rb rCur →
      rCur.x19 = vecPtr →
      rCur.x20 = ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 →
      rCur.x24 = BitVec.ofNat 64 (24 * (v :: vs).length) →
      rCur.x25 = curSlicePtr + 16#64 →
      Reaches onExit (pl.atomAddr bytesEncodeRepeatedAtom.id + 0x60#64)
        (ctx ∗ regsOwn rCur ∗ EncRepStackFrame rb 48 ∗ doneSlice ∗
          SpqrByteVecOwn block curSlicePtr dq v ∗
          SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap curBs)
        (CapRepPost block slicePtr vecPtr bufPtr dq vssFull cap outFull rb) := by
  have hcode := ctx_code_rep hctx
  intro vs
  induction vs with
  | nil =>
    intro v curSlicePtr curBs doneSlice rCur hslice_bd hfit hout hclose hs hx19 hx20 hx24 hx25
    have hfit_elem : curBs.length + (encodeBytesUncond tag v).length ≤ cap := by
      simpa [encodeRepeatedBytes] using hfit
    have hout0 : curBs ++ encodeBytesUncond tag v = outFull := by
      simpa [encodeRepeatedBytes] using hout
    refine enc_rep_cap_iter block tag vecPtr bufPtr curSlicePtr dq [] v curBs doneSlice cap
      _ rb hsp hpl hctx hmemcpy hfit_elem hs hx19 hx20 hx24 hx25 ?_
    intro rL hsL hx19L hx20L hx24L hx25L
    dsimp only [EncRepStackFrame, CapRepPost]
    have hsp_r := hsL.1
    conv => arg 3; arg 2; arg 1; rw [show rL = { rL with
        x19 := vecPtr, x20 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
        x24 := BitVec.ofNat 64 (24 * [v].length), x25 := curSlicePtr + 16#64,
        sp := rb.sp - 80#64 } by
      cases rL; dsimp at hx19L hx20L hx24L hx25L hsp_r
      subst hx19L hx20L hx24L hx25L hsp_r; rfl]
    sym_steps
    sym_stack_free
    have hcs_cur := hsL.2
    rw [hout0]
    have hsl : (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v ∗ emp) ⊢
        SpqrByteVecSliceOwn block slicePtr dq vssFull :=
      Entails.trans (by dsimp [SpqrByteVecSliceOwn]; sep_perm) hclose
    sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    sep_rw [hsl]
    sep_frame
  | cons vNext vsRest ih =>
    intro v curSlicePtr curBs doneSlice rCur hslice_bd hfit hout hclose hs hx19 hx20 hx24 hx25
    have hm_bd : 24 * ((vNext :: vsRest).length + 1) ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hslice_bd ⊢; omega
    have hfit_split :
        curBs.length + (encodeBytesUncond tag v).length +
          (encodeRepeatedBytes tag (vNext :: vsRest)).length ≤ cap := by
      simpa [encodeRepeatedBytes, List.length_append, Nat.add_assoc] using hfit
    let nextBs := curBs ++ encodeBytesUncond tag v
    have hout_next : nextBs ++ encodeRepeatedBytes tag (vNext :: vsRest) = outFull := by
      simpa [nextBs, encodeRepeatedBytes, List.append_assoc] using hout
    have hnext_bd : (curSlicePtr + 24#64).toNat + 24 * (vNext :: vsRest).length ≤ 2 ^ 64 :=
      next_slice_bound (by simp) hslice_bd
    have hclose_next :
        (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v) ∗
          SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq (vNext :: vsRest) ⊢
          SpqrByteVecSliceOwn block slicePtr dq vssFull :=
      Entails.trans (by dsimp [SpqrByteVecSliceOwn]; sep_perm) hclose
    refine enc_rep_cap_iter block tag vecPtr bufPtr curSlicePtr dq (vNext :: vsRest) v curBs
      doneSlice cap _ rb hsp hpl hctx hmemcpy (by omega) hs hx19 hx20 hx24 hx25 ?_
    intro rL hsL hx19L hx20L hx24L hx25L
    dsimp only [EncRepStackFrame]
    have hsp_r := hsL.1
    conv => arg 3; arg 2; arg 1; rw [show rL = { rL with
        x19 := vecPtr, x20 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
        x24 := BitVec.ofNat 64 (24 * ((vNext :: vsRest).length + 1)), x25 := curSlicePtr + 16#64,
        sp := rb.sp - 80#64 } by
      cases rL; dsimp at hx19L hx20L hx24L hx25L hsp_r
      subst hx19L hx20L hx24L hx25L hsp_r; rfl]
    sym_steps; sym_branch heq24
    · exfalso
      have hm0 := (latch_beq24_iff hm_bd).mp (by simpa using heq24)
      simp at hm0
    · apply reaches_perm_from_2nd
      · refine ih vNext (curSlicePtr + 24#64) nextBs
          (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v)
          hnext_bd (by rw [List.length_append]; omega) hout_next hclose_next
          (encRepSavedRegs_step hsL) rfl rfl ?_ ?_
        · dsimp only; exact latch_sub24_eq hm_bd
        · dsimp only; exact ptr_step24_eq curSlicePtr
      · dsimp only [EncRepStackFrame, SpqrByteVecSliceOwn]; sep_perm

theorem prost_bytes_encode_repeated_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr bytesEncodeRepeatedAtom.id) ctx
      (prostBytesEncodeRepeatedCapSpec block tag slicePtr vecPtr bufPtr dq vss cap bs) := by
  have hcode := ctx_code_rep hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostBytesEncodeRepeatedCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = slicePtr ∧
        rb.x2 = BitVec.ofNat 64 vss.length ∧ rb.x3 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
        bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 128 ∗
        SpqrByteVecSliceOwn block slicePtr dq vss ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, _, _, hslice_bd, hfit⟩ => ?_)
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with
      x1 := slicePtr, x2 := BitVec.ofNat 64 vss.length, x3 := vecPtr } by
    cases rb; dsimp at hx1 hx2 hx3; subst hx1 hx2 hx3; rfl]
  cases vss with
  | nil =>
    sym_steps
    have hcs_cur : CalleeSavedPreserved rb rb := {}
    simp only [encodeRepeatedBytes, List.foldr_nil, List.append_nil]
    sym_ret
  | cons v0 vsRest =>
    refine reaches_stack_bound (sp := rb.sp) (n := 128)
      (by sep_frame; exact Entails.rfl) fun hsp_full => ?_
    sym_branch hcbz
    · exfalso
      have h0 := (bv64_ofNat_eq_zero_iff (by omega : (v0 :: vsRest).length < 2 ^ 64)).mp (by simpa using hcbz)
      simp at h0
    · sym_stack_alloc 80
      sym_steps to 0x60
      have hs0 : EncRepSavedRegs rb { rb with
          x1 := slicePtr, x2 := BitVec.ofNat 64 (v0 :: vsRest).length, x3 := vecPtr,
          x8 := BitVec.ofNat 64 (v0 :: vsRest).length + (BitVec.ofNat 64 (v0 :: vsRest).length <<< 1),
          x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 2#64),
          x19 := vecPtr,
          x20 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0 <<< 3))),
          x24 := (BitVec.ofNat 64 (v0 :: vsRest).length +
            (BitVec.ofNat 64 (v0 :: vsRest).length <<< 1)) <<< 3,
          x25 := slicePtr + 16#64,
          x29 := rb.sp - 80#64, sp := rb.sp - 80#64 } := ⟨rfl, {}⟩
      apply reaches_perm_from_2nd
      · refine enc_rep_cap_loop block tag slicePtr vecPtr bufPtr dq (v0 :: vsRest) cap
          (bs ++ encodeRepeatedBytes tag (v0 :: vsRest)) rb hsp hsp_full hpl hctx hmemcpy
          vsRest v0 slicePtr bs emp hslice_bd hfit rfl
          (by sep_perm) ?_ rfl ?_ ?_ rfl
        · exact encRepSavedRegs_step hs0
        · exact key_orr_eq hx0
        · exact stride24_calc_eq (by simp at hslice_bd ⊢; omega)
      · dsimp only [EncRepStackFrame, SpqrByteVecSliceOwn]; sep_perm

end LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
