/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
public import VerifiedLibraries.MuslRust
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5VarintBytes1Decomp

/-!
# SPQR v1.6.0 Pre-Reserved `prost::encoding::bytes::encode_repeated` (`LibsignalBinary.Proofs.Spqr.ProtoVarintBytes`)

Proves the `0-sorry` pre-reserved `AbiCallOk` contract `prost_bytes_encode_repeated_cap_atom_ok`
(`prostBytesEncodeRepeatedCapSpec`) and shared loop helpers for
`prost::encoding::bytes::encode_repeated<Vec<u8>, Vec<u8>>` in `LibsignalBinary`, using
ProofLib V5 (`Arm64ProgLinked` + `wpProgCall`) over `SpqrV5VarintBytes1Decomp`.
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
  prostEncodeVarintCapSpec prostBytesEncodeRepeatedCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (prost_encode_varint_cap_atom_ok)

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

/-! ## 3. Pre-Reserved `bytes::encode_repeated` (ProofLib V5) -/

section V5Proof

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open AtomSep.ABI.V2 (CallSig AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open GeneratedLean.VDec.SpqrV5VarintBytes1Decomp (
  spqrVarintBytes1_ccTable spqrVarintBytes1_hints spqrVarintBytes1_l2
  spqrVarintBytes1_lowerSoundWith
)

private def repSelfSym : SymId := 10
private def repStackOf : SymId → Nat | 0 => 0 | 1 => 48 | 10 => 128 | _ => 0

private def memcpyV4Pre (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
    ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def memcpyV4Post (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def encVarintV4Pre (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [x0, x1] => ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
  | _ => ⌜False⌝

private def encVarintV4Post (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)

private def repExt (pl : LinkPlacement) (dq : Dfrac) : Arm64EnvCtx where
  symAddr | 0 => pl.symAddr "memcpy" | 1 => pl.atomAddr encodeVarintAtom.id
          | 2 => pl.atomAddr { unit := "spqr", idx := 63 } | 10 => pl.atomAddr bytesEncodeRepeatedAtom.id | _ => 0#64
  calls s c sp :=
    (s = 0 ∧ c = 1 ∧ ∃ srcBs, sp = mkV4GprSpec 1 3 1 (memcpyV4Pre dq srcBs) (memcpyV4Post dq srcBs)) ∨
    (s = 1 ∧ c = 2 ∧ ∃ val vecPtr bufPtr cap bs,
      sp = mkV4GprSpec 2 2 1 (encVarintV4Pre val vecPtr bufPtr cap bs) (encVarintV4Post val vecPtr bufPtr cap bs))
  callsInd _ _ _ := False
  callConvs := spqrVarintBytes1_ccTable

private def repProg : MidProg :=
  MidProg.add MidProg.empty repSelfSym
    { fn := spqrVarintBytes1_l2, cc := 0,
      abPred := FrameChunksAbLayout spqrVarintBytes1_hints.frameSize spqrVarintBytes1_hints.chunks }

private theorem repExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac)
    (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ExtSound onExit ctx (repExt pl dq) repStackOf .sysv := by
  intro s cId c sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, srcBs, rfl⟩ | ⟨rfl, rfl, val, vecPtr, bufPtr, cap, bs, rfl⟩
  · have hcc : c = aapcs64CallConv 3 1 0 0 false := by
      have hL : spqrVarintBytes1_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      change spqrVarintBytes1_ccTable.lookup 1 = some c at hCc; rw [hL] at hCc; exact Option.some.inj hCc.symm
    subst hcc
    have hsig : sig = CallSig.c 3 1 0 .sysv :=
      Option.some.inj (hSig.symm.trans (rfl : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (repStackOf 0) .sysv = _))
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0) (ccId := 1)
      (le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hmemcpy srcBs)
  · have hcc : c = aapcs64CallConv 2 1 0 0 false := by
      have hL : spqrVarintBytes1_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
      change spqrVarintBytes1_ccTable.lookup 2 = some c at hCc; rw [hL] at hCc; exact Option.some.inj hCc.symm
    subst hcc
    have hsig : sig = CallSig.c 2 1 48 .sysv :=
      Option.some.inj (hSig.symm.trans (rfl : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) (repStackOf 1) .sysv = _))
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (stackNeed := 48) (ccId := 2)
      (le_refl 48) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap bs (ctx_code_enc hctx))

private theorem repProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ProgLinked onExit ctx repProg (repExt pl dq) repStackOf .sysv := by
  have hCc0 : (repExt pl dq).callConvs.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := by
    change spqrVarintBytes1_ccTable.lookup 0 = some (aapcs64CallConv 4 1 0 0 false); decide
  refine arm64ProgLinked_add (arm64ProgLinked_empty (repExt_sound dq hctx hmemcpy)) hCc0 ?_
  intro envCtx _ _ _ hCalls
  have hVen : ctx ⊢ AtomVeneersLoaded bytesEncodeRepeatedAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr hkind =>
      veneer_none_of_all hpl.ven_bytes_enc_rep (by revert r hr hkind; decide))
  exact spqrVarintBytes1_lowerSoundWith onExit pl ctx envCtx 48 (fun d => repStackOf d.sym)
    (ctx_code_rep hctx) hVen (by decide)
    (fun desc calleeCc sig spec hMem hCc hSig hEnvCall => by
      simp only [spqrVarintBytes1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      have h0 : (BitVec.ofInt 64 0 : BitVec 64) = 0#64 := rfl
      rcases hMem with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩
      · simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, h0, BitVec.add_zero]
        exact hCalls 0 1 calleeCc sig spec hCc hSig hEnvCall
      · simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, h0, BitVec.add_zero]
        exact hCalls 1 2 calleeCc sig spec hCc hSig hEnvCall
      · simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, h0, BitVec.add_zero]
        exact hCalls 2 3 calleeCc sig spec hCc hSig hEnvCall)

end V5Proof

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
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 in
  have hCc0 : (repExt pl dq).callConvs.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := by
    change GeneratedLean.VDec.SpqrV5VarintBytes1Decomp.spqrVarintBytes1_ccTable.lookup 0 =
      some (aapcs64CallConv 4 1 0 0 false); decide
  refine abiCallOk_of_wpProgCall_gpr (sym := repSelfSym) (ccId := 0) (nArgs := 4) (nRets := 1)
    (tp := 0#64) (repProg_linked dq hpl hctx hmemcpy) hCc0 (le_refl 128)
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
        ⌜x0.truncate 32 = tag ∧ x1 = slicePtr ∧
          x2 = BitVec.ofNat 64 vss.length ∧ x3 = vecPtr ∧
          1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
          bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
        SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hLen
  dsimp only
  refine Entails.trans (Entails.trans (sepConj_mono_left _ (by sep_cancel : ctx ⊢ emp)) (by sep_perm)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, _, _, hslice_bd, hfit⟩ => ?_
  subst hx1 hx2 hx3
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps_block
  cases vss with
  | nil =>
    prog_branch_true by rfl
    prog_steps_block
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    simp only [encodeRepeatedBytes, List.foldr_nil, List.append_nil]; sep_perm
  | cons v0 vsRest =>
    prog_branch_false by
      simpa using (bv64_ofNat_eq_zero_iff (by omega : (v0 :: vsRest).length < 2 ^ 64)).not.mpr (by simp)
    prog_steps_block
    let keyVal : BitVec 64 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
    let post : List Val → SepProp := fun rets =>
      ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ =>
        SpqrByteVecSliceOwn block x1 dq (v0 :: vsRest) ∗
        SpqrByteVecCapOwn x3 bufPtr cap (bs ++ encodeRepeatedBytes tag (v0 :: vsRest))
    let inv : Nat → List Val → SepProp := fun n args =>
      ∃ₛ v : List (BitVec 8), ∃ₛ vs : List (List (BitVec 8)),
        ∃ₛ curSlicePtr : BitVec 64, ∃ₛ curBs : List (BitVec 8), ∃ₛ doneSlice : SepProp,
        ⌜vs.length = n ∧
          args = [.int .w64 x3, .int .w64 keyVal,
                  .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length)),
                  .int .w64 (curSlicePtr + 16#64)] ∧
          curSlicePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 ∧
          curBs.length + (encodeRepeatedBytes tag (v :: vs)).length ≤ cap ∧
          curBs ++ encodeRepeatedBytes tag (v :: vs) = bs ++ encodeRepeatedBytes tag (v0 :: vsRest) ∧
          (doneSlice ∗ SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ⊢
            SpqrByteVecSliceOwn block x1 dq (v0 :: vsRest))⌝ ∗
        doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v ∗
        SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗ SpqrByteVecCapOwn x3 bufPtr cap curBs
    have hMkInv : ∀ (v : List (BitVec 8)) (vs : List (List (BitVec 8))) (curSlicePtr : BitVec 64)
        (curBs : List (BitVec 8)) (doneSlice : SepProp),
        curSlicePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
        curBs.length + (encodeRepeatedBytes tag (v :: vs)).length ≤ cap →
        curBs ++ encodeRepeatedBytes tag (v :: vs) = bs ++ encodeRepeatedBytes tag (v0 :: vsRest) →
        (doneSlice ∗ SpqrByteVecSliceOwn block curSlicePtr dq (v :: vs) ⊢
          SpqrByteVecSliceOwn block x1 dq (v0 :: vsRest)) →
        (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v ∗
          SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗ SpqrByteVecCapOwn x3 bufPtr cap curBs) ⊢
        inv vs.length [.int .w64 x3, .int .w64 keyVal,
          .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .int .w64 (curSlicePtr + 16#64)] := by
      intro v vs curSlicePtr curBs doneSlice hbd hf hout hd
      refine Entails.trans ?_ (sepExists_intro _ v); refine Entails.trans ?_ (sepExists_intro _ vs)
      refine Entails.trans ?_ (sepExists_intro _ curSlicePtr); refine Entails.trans ?_ (sepExists_intro _ curBs)
      refine Entails.trans ?_ (sepExists_intro _ doneSlice)
      exact pure_sepConj_intro_left ⟨rfl, rfl, hbd, hf, hout, hd⟩ Entails.rfl
    have hLoop : ∀ n args,
        inv n args ⊢
          wpBlockTerm (progArch arm64V4Arch .erased repProg (repExt pl dq) {} (fun o _ => onExit o))
            .erased (repExt pl dq) {}
            GeneratedLean.VDec.SpqrV5VarintBytes1Decomp.spqrVarintBytes1_l2 ab post post
            (fun o _ => onExit o) 4 args := by
      refine wpBlockTerm_loop_gen
        (A := progArch arm64V4Arch .erased repProg (repExt pl dq) {} (fun o _ => onExit o)) 4 inv ?_
      intro n args ih
      refine AtomSep.sepExists_elim fun v => AtomSep.sepExists_elim fun vs =>
        AtomSep.sepExists_elim fun curSlicePtr => AtomSep.sepExists_elim fun curBs =>
        AtomSep.sepExists_elim fun doneSlice =>
        pure_sepConj_elim_left fun ⟨hn, hargs, hcur_bd, hcur_fit, hcur_out, hdone⟩ => ?_
      subst hargs
      rw [unpack_vec_elem block curSlicePtr dq v]
      simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      refine AtomSep.sepExists_elim fun vCap => AtomSep.sepExists_elim fun vPtr => ?_
      let F_elem : SepProp :=
        doneSlice ∗ ptsToU64 curSlicePtr dq (BitVec.ofNat 64 vCap) ∗
        ptsToU64 (curSlicePtr + 8#64) dq vPtr ∗
        ptsToU64 (curSlicePtr + 16#64) dq (BitVec.ofNat 64 v.length) ∗
        VecElemTail block vPtr dq vCap v ∗ SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs
      refine Entails.trans (show _ ⊢
          ⌜curSlicePtr.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧
            vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
          (F_elem ∗ SpqrByteVecCapOwn x3 bufPtr cap curBs) by dsimp only [F_elem]; sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hcur24, hv_le, hv63, hvNe, hvBd⟩ => ?_
      have hfit_elem : curBs.length + (encodeBytesUncond tag v).length ≤ cap := by
        simp only [encodeRepeatedBytes, List.foldr_cons, List.length_append] at hcur_fit; omega
      have hfit_key : curBs.length + (encodeVarint keyVal).length ≤ cap := by
        simp only [keyVal, encodeBytesUncond, encodeKey, List.length_append] at hfit_elem ⊢; omega
      have hfit_len : (curBs ++ encodeVarint keyVal).length +
          (encodeVarint (BitVec.ofNat 64 v.length)).length ≤ cap := by
        simp only [keyVal, encodeBytesUncond, encodeKey, List.length_append] at hfit_elem ⊢; omega
      have hBlk3 : ∀ (rJunk : BitVec 64),
          (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v ∗
            SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
            SpqrByteVecCapOwn x3 bufPtr cap (curBs ++ encodeBytesUncond tag v)) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased repProg (repExt pl dq) {} (fun o _ => onExit o))
            .erased (repExt pl dq) {}
            GeneratedLean.VDec.SpqrV5VarintBytes1Decomp.spqrVarintBytes1_l2 ab post post
            (fun o _ => onExit o) 3
            [.int .w64 rJunk, .int .w64 x3, .int .w64 keyVal,
             .int .w64 (BitVec.ofNat 64 (24 * (v :: vs).length)), .int .w64 (curSlicePtr + 16#64)] := by
        intro rJunk; prog_enter; prog_steps_block
        cases vs with
        | nil =>
          prog_branch_true by rfl
          prog_steps; dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
          have hcur_out' : curBs ++ encodeBytesUncond tag v = bs ++ encodeRepeatedBytes tag (v0 :: vsRest) := by
            rw [← hcur_out]; simp [encodeRepeatedBytes]
          rw [hcur_out']
          exact Entails.trans (by dsimp only [SpqrByteVecSliceOwn]; sep_perm) (sepConj_mono_left _ hdone)
        | cons v' vs' =>
          have h24 : 24 * (v :: v' :: vs').length ≤ 2 ^ 64 := by omega
          prog_branch_false by
            simpa using (latch_beq24_iff (m := (v' :: vs').length) h24).not.mpr (by simp)
          have hsub : BitVec.ofNat 64 (24 * (v :: v' :: vs').length) - 24#64 =
              BitVec.ofNat 64 (24 * (v' :: vs').length) := latch_sub24_eq (m := (v' :: vs').length) h24
          rw [hsub, show curSlicePtr + 40#64 = (curSlicePtr + 24#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
          refine Entails.trans (by dsimp only [SpqrByteVecSliceOwn]; sep_perm)
            (Entails.trans (hMkInv v' vs' (curSlicePtr + 24#64) (curBs ++ encodeBytesUncond tag v)
              (doneSlice ∗ SpqrByteVecOwn block curSlicePtr dq v)
              (next_slice_bound (m := (v' :: vs').length) (by simp) hcur_bd)
              (by simp only [encodeRepeatedBytes, List.foldr_cons, List.length_append] at hcur_fit ⊢; omega)
              (by simpa [encodeRepeatedBytes, List.foldr_cons, List.append_assoc] using hcur_out)
              (Entails.trans (by dsimp only [SpqrByteVecSliceOwn]; sep_perm) hdone))
              (ih vs'.length _ (by simp at hn; omega)))
      -- Step BLK 4: load vPtr & v.length, call encode_varint(key) and encode_varint(v.length)
      dsimp only [F_elem]
      prog_enter; prog_steps_block
      refine wpProgOps_call_ext_gpr1 (P := repProg) (ext := repExt pl dq)
        (sym := 1) (cc := 2) (nArgs := 2)
        (preFn := encVarintV4Pre keyVal x3 bufPtr cap curBs)
        (postFn := encVarintV4Post keyVal x3 bufPtr cap curBs)
        (xs := [keyVal, x3]) (F := F_elem) rfl
        (Or.inr ⟨rfl, rfl, keyVal, x3, bufPtr, cap, curBs, rfl⟩) (by simp [envGetList]) rfl
        (Entails.trans (by dsimp only [F_elem]; sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit_key⟩ Entails.rfl)))
        (fun _ => ?_)
      dsimp only [encVarintV4Post]; prog_steps_block
      let curBs1 := curBs ++ encodeVarint keyVal
      refine wpProgOps_call_ext_gpr1 (P := repProg) (ext := repExt pl dq)
        (sym := 1) (cc := 2) (nArgs := 2)
        (preFn := encVarintV4Pre (BitVec.ofNat 64 v.length) x3 bufPtr cap curBs1)
        (postFn := encVarintV4Post (BitVec.ofNat 64 v.length) x3 bufPtr cap curBs1)
        (xs := [BitVec.ofNat 64 v.length, x3]) (F := F_elem) rfl
        (Or.inr ⟨rfl, rfl, BitVec.ofNat 64 v.length, x3, bufPtr, cap, curBs1, rfl⟩)
        (by simp [envGetList]) rfl
        (Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit_len⟩ Entails.rfl)))
        (fun rLen => ?_)
      dsimp only [encVarintV4Post]
      let midBs := curBs1 ++ encodeVarint (BitVec.ofNat 64 v.length)
      change SpqrByteVecCapOwn x3 bufPtr cap midBs ∗ F_elem ⊢ _
      unfold SpqrByteVecCapOwn
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hvec24, hmid_le, hcap63, hbufNe, hbufBd⟩ => ?_
      prog_steps_block
      have hmid_v_le : midBs.length + v.length ≤ cap := by
        simp only [midBs, curBs1, keyVal, encodeBytesUncond, encodeKey, List.length_append] at hfit_elem ⊢; omega
      have hugt_false : ¬ (BitVec.ofNat 64 cap - BitVec.ofNat 64 midBs.length < BitVec.ofNat 64 v.length) := by
        rw [bv64_sub_lt_iff hmid_le hcap63 (by omega : v.length < 2 ^ 63)]; omega
      prog_branch_false by simp [BitVec.ult, BitVec.lt_def] at hugt_false ⊢; omega
      prog_steps_block
      cases v with
      | nil =>
        prog_branch_false by rfl
        prog_steps_block
        have hmid_eq : midBs = curBs ++ encodeBytesUncond tag [] := by
          simp [midBs, curBs1, keyVal, encodeBytesUncond, encodeKey, List.append_assoc]
        refine Entails.trans ?_ (hBlk3 rLen)
        rw [← hmid_eq]
        refine Entails.trans (by dsimp only [F_elem]; sep_perm)
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono
            (pack_vec_elem block curSlicePtr vPtr dq vCap [] hcur24 hv_le hv63 hvNe hvBd)
            (AtomSep.sepConj_mono_right _ (by
              unfold SpqrByteVecCapOwn
              exact pure_sepConj_intro_left ⟨hvec24, hmid_le, hcap63, hbufNe, hbufBd⟩ Entails.rfl))))
      | cons b bs_v =>
        have hv_pos : 1 ≤ (b :: bs_v).length := by simp
        have hvCap_pos : 1 ≤ vCap := by omega
        have hcap_pos : 1 ≤ cap := by omega
        have hcap_ne0 : cap ≠ 0 := by omega
        prog_branch_true by
          simpa using (bv64_ofNat_ne_zero_iff (by omega : (b :: bs_v).length < 2 ^ 64)).mpr hv_pos
        dsimp only [F_elem]
        simp only [hcap_ne0, ↓reduceIte]
        rw [vecElemTail_pos block vPtr dq vCap (b :: bs_v) hvCap_pos,
          uninit_split_at bufPtr midBs.length (b :: bs_v).length cap hmid_v_le hbufBd]
        prog_steps_block
        have hv_toNat : (BitVec.ofNat 64 (b :: bs_v).length).toNat = (b :: bs_v).length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hdst_bd : (bufPtr + BitVec.ofNat 64 midBs.length).toNat + (b :: bs_v).length ≤ 2 ^ 64 := by
          have hadd : (bufPtr + BitVec.ofNat 64 midBs.length).toNat = bufPtr.toNat + midBs.length := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        refine wpProgOps_call_ext_gpr1 (P := repProg) (ext := repExt pl dq) (sym := 0) (cc := 1) (nArgs := 3)
          (preFn := memcpyV4Pre dq (b :: bs_v)) (postFn := memcpyV4Post dq (b :: bs_v))
          (xs := [bufPtr + BitVec.ofNat 64 midBs.length, vPtr, BitVec.ofNat 64 (b :: bs_v).length])
          (F := doneSlice ∗ ptsToU64 curSlicePtr dq (BitVec.ofNat 64 vCap) ∗
            ptsToU64 (curSlicePtr + 8#64) dq vPtr ∗ ptsToU64 (curSlicePtr + 16#64) dq (BitVec.ofNat 64 (b :: bs_v).length) ∗
            VecElemExtra block vPtr dq vCap (b :: bs_v) ∗ SpqrByteVecSliceOwn block (curSlicePtr + 24#64) dq vs ∗
            ptsToU64 x3 .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x3 + 8#64) .full bufPtr ∗
            ptsToU64 (x3 + 16#64) .full (BitVec.ofNat 64 midBs.length) ∗ ptsTo bufPtr .full midBs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (midBs.length + (b :: bs_v).length)) (cap - (midBs.length + (b :: bs_v).length)))
          rfl (Or.inl ⟨rfl, rfl, b :: bs_v, rfl⟩) (by simp [envGetList]) rfl
          (by dsimp only [memcpyV4Pre]; rw [hv_toNat]
              exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdst_bd, by omega⟩ Entails.rfl)))
          (fun rMem => ?_)
        dsimp only [memcpyV4Post]; prog_pure_n 3; prog_store; dsimp only [wpOps, wpTerm, envGetList]
        refine Entails.trans ?_ (hBlk3 rMem)
        have hfull_eq : midBs ++ (b :: bs_v) = curBs ++ encodeBytesUncond tag (b :: bs_v) := by
          simp [midBs, curBs1, keyVal, encodeBytesUncond, encodeKey, List.append_assoc]
        have hPackVec :
            (ptsToU64 curSlicePtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (curSlicePtr + 8#64) dq vPtr ∗
              ptsToU64 (curSlicePtr + 16#64) dq (BitVec.ofNat 64 (b :: bs_v).length) ∗
              ptsTo vPtr dq (b :: bs_v) ∗ VecElemExtra block vPtr dq vCap (b :: bs_v)) ⊢
            SpqrByteVecOwn block curSlicePtr dq (b :: bs_v) := by
          rw [← vecElemTail_pos block vPtr dq vCap (b :: bs_v) hvCap_pos]
          exact pack_vec_elem block curSlicePtr vPtr dq vCap (b :: bs_v) hcur24 hv_le hv63 hvNe hvBd
        rw [show BitVec.ofNat 64 midBs.length + BitVec.ofNat 64 (b :: bs_v).length =
            BitVec.ofNat 64 (midBs ++ (b :: bs_v)).length by rw [bv64_add_ofNat]; simp [List.length_append],
          ← hfull_eq]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono hPackVec
          (AtomSep.sepConj_mono_right _ (pack_byteVecCapOwn x3 bufPtr cap (midBs ++ (b :: bs_v))
            hcap_pos hvec24 (by simp; omega) hcap63 hbufNe hbufBd))))
        rw [← ptsTo_append_at bufPtr midBs (b :: bs_v) (by omega),
          show ptsToUninit (bufPtr + BitVec.ofNat 64 (midBs.length + (b :: bs_v).length))
              (cap - (midBs.length + (b :: bs_v).length)) =
            ptsToUninit (bufPtr + BitVec.ofNat 64 (midBs ++ (b :: bs_v)).length)
              (cap - (midBs ++ (b :: bs_v)).length) by simp [List.length_append]]
        sep_perm
    rw [show BitVec.zeroExtend 64 (2#32 ||| BitVec.truncate 32 x0 <<< 3) = keyVal by
          dsimp only [keyVal, WireType.toU32]; rw [hx0, BitVec.or_comm],
        show (BitVec.ofNat 64 (v0 :: vsRest).length + BitVec.ofNat 64 (v0 :: vsRest).length <<< 1) <<< 3 =
            BitVec.ofNat 64 (24 * (v0 :: vsRest).length) by
          simpa using stride24_calc_eq (n := (v0 :: vsRest).length) (by omega)]
    exact Entails.trans (by dsimp only [SpqrByteVecSliceOwn]; sep_perm)
      (Entails.trans (hMkInv v0 vsRest x1 bs emp hslice_bd hfit rfl (by sep_perm)) (hLoop vsRest.length _))

end LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
