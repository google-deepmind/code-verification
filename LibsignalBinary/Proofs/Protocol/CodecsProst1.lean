/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import

/-!
# `prost::encoding::varint::encode_varint` Pre-Reserved (`Protocol.CodecsProst1`)

Proves pure LEB128 helpers, shared `VecU8CapOwn` buffer-splitting lemmas, and the `0-sorry`
pre-reserved `AbiCallOk` contract `prost_encode_varint_cap_atom_ok` (`prostEncodeVarintCapSpec`)
for `prostEncodeVarintVecAtom` (`P039`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  ptsTo_append ptsToUninit_add sepConj_mono_right
  sepExists_sepConj_left sepExists_sepConj_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeVarintAux
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostEncodeVarintVecAtom VecU8CapOwn prostEncodeVarintCapSpec
)

/-! ## 1. Framing & Shared Buffer-Splitting Helpers -/

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right,
      sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem bv_add_ofNat_assoc (p : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  by_cases hlt : a + b < 2 ^ 64
  · have ha : a < 2 ^ 64 := by omega
    have hb : b < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt]
  · have heq : a + b = 2 ^ 64 := by omega
    by_cases ha0 : a = 0
    · subst ha0; simp at heq; subst heq; rfl
    · by_cases hb0 : b = 0
      · subst hb0; simp at heq; subst heq; rfl
      · have ha : a < 2 ^ 64 := by omega
        have hb : b < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, heq, Nat.mod_self]

theorem uninit_split_at (bufPtr : BitVec 64) (used k cap : Nat)
    (hle : used + k ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) k ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (used + k)) (cap - (used + k))) := by
  have hsub : cap - used = k + (cap - (used + k)) := by omega
  have hsum : k + (cap - (used + k)) ≤ 2 ^ 64 := by omega
  rw [hsub, ptsToUninit_add hsum, bv_add_ofNat_assoc bufPtr used k (by omega)]

theorem ptsTo_append_at (bufPtr : BitVec 64) (bs extra : List (BitVec 8))
    (hbd : bufPtr.toNat + (bs.length + extra.length) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full extra) =
      ptsTo bufPtr .full (bs ++ extra) := by
  have hsum : bs.length + extra.length ≤ 2 ^ 64 := by omega
  rw [ptsTo_append hsum]

/-! ## 2. Pure LEB128 BitVector & `Proto.encodeVarint` Unfolding Lemmas -/

theorem bv_shr_shr (v : BitVec 64) (a b : Nat) :
    (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem shr7_lt_80_iff (v : BitVec 64) : (v >>> 7) < 0x80#64 ↔ v < 0x4000#64 := by
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 128 < 128 ↔ v.toNat < 16384; omega

theorem shr14_lt_80_iff (v : BitVec 64) : (v >>> 14) < 0x80#64 ↔ v < 0x200000#64 := by
  simp only [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 16384 < 128 ↔ v.toNat < 2097152; omega

theorem shr_lt_80_iff_next_zero (v : BitVec 64) (k : Nat) (_hk : k + 7 ≤ 63) :
    (v >>> k) < 0x80#64 ↔ (v >>> (k + 7)) = 0#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    change v.toNat / 2 ^ k < 128 at h
    change (v.toNat / 2 ^ k) / 128 = 0
    generalize v.toNat / 2 ^ k = q at h ⊢; omega
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul] at ht
    change (v.toNat / 2 ^ k) / 128 = 0 at ht
    rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change v.toNat / 2 ^ k < 128
    generalize v.toNat / 2 ^ k = q at ht ⊢; omega

theorem shr56_lt_80_iff_msb_false (v : BitVec 64) :
    (v >>> 56) < 0x80#64 ↔ v.getLsbD 63 = false := by
  have hv := v.isLt
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat]
  change v.toNat / 2 ^ 56 < 128 ↔ v.toNat.testBit 63 = false
  by_cases hlt : v.toNat < 2 ^ 63
  · rw [Nat.testBit_lt_two_pow hlt]; simp; omega
  · have hdiv : v.toNat / 2 ^ 63 = 1 := by omega
    have htb : v.toNat.testBit 63 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    rw [htb]; simp; omega

theorem cont_w0_eq (v : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v) ||| 18446743528248704896#64))) =
      (v.truncate 8 ||| 0x80#8) := by
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cont_w32_shr_eq (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) >>> k))
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.truncate 32 v).sshiftRight k)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) >>> k &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 (32 - k) - 1))))) ||| 18446743528248704896#64))) =
      ((v >>> k).truncate 8 ||| 0x80#8) := by
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hk32 : k < 32 := by omega
  have hk64 : k < 64 := by omega
  simp only [hubfm, ↓reduceIte]
  ext i hi
  have h32 : k + i < 32 := by omega
  have h64 : k + i < 64 := by omega
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getElem_ushiftRight, hk32, hk64, h32, h64]

theorem lsr64_ubfm_eq (v : BitVec 64) (k : Nat) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then v >>> k
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then v.sshiftRight k
     else v >>> k &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (64 - k) - 1)) = v >>> k := rfl

theorem cont_x64_shr_eq (v : BitVec 64) (k : Nat) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (v >>> k)) ||| 18446743528248704896#64))) =
      ((v >>> k).truncate 8 ||| 0x80#8) :=
  cont_w0_eq (v >>> k)

theorem byte9_msb_true_eq (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    (v >>> 56).truncate 8 = ((v >>> 56).truncate 8 ||| 0x80#8) := by
  ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  simpa using hmsb

theorem shr63_of_msb_true (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    v >>> 63 = 1#64 := by
  have hv := v.isLt
  have hge : 2 ^ 63 ≤ v.toNat := by
    by_contra hlt
    have hf : v.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat] at hmsb
    rw [hmsb] at hf; cases hf
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 2 ^ 63 = 1; omega

theorem encodeVarint_len_pos (v : BitVec 64) : 1 ≤ (encodeVarint v).length := by
  unfold encodeVarint encodeVarintAux
  dsimp only; split <;> simp

private theorem encodeVarintAux_len_le : ∀ (f : Nat) (x : BitVec 64),
    1 ≤ f → x.toNat < 2 ^ (7 * f) → (encodeVarintAux f x).length ≤ f
  | 0, _, hf, _ => absurd hf (by decide)
  | 1, x, _, hx => by
    have hlt : x < 0x80#64 := by rw [BitVec.lt_def]; change x.toNat < 128; omega
    simp [encodeVarintAux, hlt]
  | f + 2, x, _, hx => by
    unfold encodeVarintAux
    split
    · simp
    · simp only [List.length_cons]
      have hx' : (x >>> 7).toNat < 2 ^ (7 * (f + 1)) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hp : 2 ^ (7 * (f + 2)) = 2 ^ (7 * (f + 1)) * 128 := by
          rw [show 7 * (f + 2) = 7 * (f + 1) + 7 by omega, Nat.pow_add]
        rw [hp] at hx; omega
      have ih := encodeVarintAux_len_le (f + 1) (x >>> 7) (by omega) hx'
      omega

theorem encodeVarint_len_le_10 (v : BitVec 64) : (encodeVarint v).length ≤ 10 := by
  unfold encodeVarint
  exact encodeVarintAux_len_le 10 v (by decide)
    (Nat.lt_trans v.isLt (by decide : 2 ^ 64 < 2 ^ (7 * 10)))

theorem encodeVarint_1 {v : BitVec 64} (h : v < 0x80#64) :
    encodeVarint v = [v.truncate 8] := by
  unfold encodeVarint encodeVarintAux
  simp [h]

theorem encodeVarint_step {f : Nat} {v : BitVec 64} (h : ¬ v < 0x80#64) :
    encodeVarintAux (f + 1) v = (v.truncate 8 ||| 0x80#8) :: encodeVarintAux f (v >>> 7) := by
  conv_lhs => unfold encodeVarintAux
  simp [h]

theorem encodeVarint_term {f : Nat} {v : BitVec 64} (h : v < 0x80#64) :
    encodeVarintAux (f + 1) v = [v.truncate 8] := by
  conv_lhs => unfold encodeVarintAux
  simp [h]

theorem hs_4000_iff (v : BitVec 64) : ¬ v < 0x4000#64 ↔ ¬ (v >>> 7) < 0x80#64 :=
  not_congr (shr7_lt_80_iff v).symm

theorem hs_200000_iff (v : BitVec 64) : ¬ v < 0x200000#64 ↔ ¬ (v >>> 14) < 0x80#64 :=
  not_congr (shr14_lt_80_iff v).symm

theorem rem_pos (f : Nat) (x : BitVec 64) : 1 ≤ (encodeVarintAux f x).length := by
  cases f with
  | zero => simp [encodeVarintAux]
  | succ k =>
    conv_rhs => arg 1; unfold encodeVarintAux
    split <;> simp

/-! ## 3. Pre-Reserved `prostEncodeVarintVecAtom` (`prost_encode_varint_cap_atom_ok`) -/

theorem bv64_cap_ne_len {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 n) = true → False := by
  intro heq
  have hbv : BitVec.ofNat 64 cap = BitVec.ofNat 64 n := beq_iff_eq.mp heq
  have ht := congrArg BitVec.toNat hbv
  have hc64 : cap < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hn64] at ht
  omega

theorem bv64_ofNat_add_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  have hn0 : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn0]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hr : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [h1, hr, Nat.mod_eq_of_lt hn]

theorem store_byte_merge (bufPtr : BitVec 64) (cur : List (BitVec 8)) (b : BitVec 8)
    (hbd : bufPtr.toNat + (cur.length + 1) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full cur ∗ ptsTo (bufPtr + BitVec.ofNat 64 cur.length) .full [b]) =
      ptsTo bufPtr .full (cur ++ [b]) :=
  ptsTo_append_at bufPtr cur [b] hbd

theorem swap_past_ctx_regs (P ctx : SepProp) (r : MachineRegs) (rest : SepProp) :
    (P ∗ ctx ∗ regsOwn r ∗ rest) = (ctx ∗ regsOwn r ∗ P ∗ rest) := by
  sep_perm

@[expose] def EncVarintSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 48#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 48#64, x19 := rCur.x19, x20 := rCur.x20, x29 := rCur.x29 } rCur

theorem encVarintSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : EncVarintSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 48#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x29 := rNext.x29, sp := rNext.sp } rNext := by
        exact {}) :
    EncVarintSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl,
    x21_eq := hnext.x21_eq.trans hcs.x21_eq, x22_eq := hnext.x22_eq.trans hcs.x22_eq,
    x23_eq := hnext.x23_eq.trans hcs.x23_eq, x24_eq := hnext.x24_eq.trans hcs.x24_eq,
    x25_eq := hnext.x25_eq.trans hcs.x25_eq, x26_eq := hnext.x26_eq.trans hcs.x26_eq,
    x27_eq := hnext.x27_eq.trans hcs.x27_eq, x28_eq := hnext.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

@[expose] def EncVarintStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 48#64) subStack ∗
  ptsToUninit (rb.sp - 48#64) 16 ∗
  ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private abbrev CapPost (vecPtr bufPtr : BitVec 64) (cap : Nat) (outFull : List (BitVec 8))
    (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
      VecU8CapOwn vecPtr bufPtr cap outFull

private theorem regs_norm_200 {rb rCur : MachineRegs} {bVal vecPtr : BitVec 64} {used cap : Nat}
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = bVal) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap) :
    rCur = { rCur with
      x0 := bVal, x1 := vecPtr, x8 := BitVec.ofNat 64 used,
      x9 := BitVec.ofNat 64 cap, sp := rb.sp - 48#64 } := by
  have hsp := hs.1
  cases rCur; dsimp at hx0 hx1 hx8 hx9 hsp; subst hx0 hx1 hx8 hx9 hsp; rfl

private theorem cap_at_200 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (bVal vecPtr bufPtr : BitVec 64) (cap used : Nat)
    (bs pref out : List (BitVec 8)) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap_pos : 0 < cap) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hfit : bs.length + out.length ≤ cap) (hlen : used + 1 ≤ cap)
    (hp_len : (bs ++ pref).length = used) (henc : out = pref ++ [bVal.truncate 8])
    (hctx : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl)
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = bVal) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap) :
    Reaches onExit (pl.atomAddr prostEncodeVarintVecAtom.id + 0x200#64)
      (ctx ∗ regsOwn rCur ∗ EncVarintStackFrame rb 0 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 used) ∗
        ptsTo bufPtr .full (bs ++ pref) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used))
      (CapPost vecPtr bufPtr cap (bs ++ out) rb) := by
  dsimp only [EncVarintStackFrame, CapPost]
  conv => arg 3; arg 2; arg 1; rw [regs_norm_200 hs hx0 hx1 hx8 hx9]
  have hout_len : (bs ++ out).length = used + 1 := by
    rw [henc, ← List.append_assoc, List.length_append, hp_len]; rfl
  have hcs_cur := hs.2
  sym_steps; sym_branch hcap
  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap
  · rw [uninit_split_at bufPtr used 1 cap hlen hbufBd]
    sym_steps
    rw [bv64_ofNat_add_one (by omega : used + 1 < 2 ^ 64)]
    sym_stack_free
    sym_ret
    unfold VecU8CapOwn
    simp only [List.length_append]
    have hout_sum : bs.length + out.length = used + 1 := by
      rw [← List.length_append, hout_len]
    rw [hout_sum, henc, ← List.append_assoc, ← hp_len]
    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ pref) (bVal.truncate 8) (by rw [hp_len]; omega))]
    rw [hp_len]
    sep_frame
    exact ⟨by omega, by omega, hcap_pos, hcap63, hbufNe, hbufBd⟩

private theorem regs_norm_1dc {rb rCur : MachineRegs} {val vecPtr bufPtr : BitVec 64} {used cap : Nat}
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = val) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 used) (hx9 : rCur.x9 = BitVec.ofNat 64 cap)
    (hx10 : rCur.x10 = bufPtr) (hx11 : rCur.x11 = val >>> 35) (hx12 : rCur.x12 = val >>> 28) :
    rCur = { rCur with
      x0 := val, x1 := vecPtr, x8 := BitVec.ofNat 64 used, x9 := BitVec.ofNat 64 cap,
      x10 := bufPtr, x11 := val >>> 35, x12 := val >>> 28, sp := rb.sp - 48#64 } := by
  have hsp := hs.1
  cases rCur; dsimp at hx0 hx1 hx8 hx9 hx10 hx11 hx12 hsp
  subst hx0 hx1 hx8 hx9 hx10 hx11 hx12 hsp; rfl

private theorem cap_at_1dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs p4 : List (BitVec 8)) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb.sp.toNat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap_pos : 0 < cap) (hcap63 : cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hp4_only : p4.length = 4) (hp4_len : (bs ++ p4).length = bs.length + 4)
    (henc5 : encodeVarint val =
      p4 ++ ((val >>> 28).truncate 8 ||| 0x80#8) :: encodeVarintAux 5 (val >>> 35))
    (hctx : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl)
    (hs : EncVarintSavedRegs rb rCur) (hx0 : rCur.x0 = val) (hx1 : rCur.x1 = vecPtr)
    (hx8 : rCur.x8 = BitVec.ofNat 64 (bs.length + 4)) (hx9 : rCur.x9 = BitVec.ofNat 64 cap)
    (hx10 : rCur.x10 = bufPtr) (hx11 : rCur.x11 = val >>> 35) (hx12 : rCur.x12 = val >>> 28) :
    Reaches onExit (pl.atomAddr prostEncodeVarintVecAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn rCur ∗ EncVarintStackFrame rb 0 ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 4)) ∗
        ptsTo bufPtr .full (bs ++ p4) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 4)) (cap - (bs.length + 4)))
      (CapPost vecPtr bufPtr cap (bs ++ encodeVarint val) rb) := by
  dsimp only [EncVarintStackFrame, CapPost]
  conv => arg 3; arg 2; arg 1; rw [regs_norm_1dc hs hx0 hx1 hx8 hx9 hx10 hx11 hx12]
  have hlen5 : bs.length + 6 ≤ cap := by
    have := rem_pos 5 (val >>> 35)
    rw [henc5, List.length_append, List.length_cons, hp4_only] at hfit; omega
  sym_steps; sym_branch hcap5
  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap5
  · rw [uninit_split_at bufPtr (bs.length + 4) 1 cap (by omega) hbufBd]; sym_steps
    try rw [lsr64_ubfm_eq]
    rw [cont_x64_shr_eq val 28, bv64_ofNat_add_one (by omega : (bs.length + 4) + 1 < 2 ^ 64), ← hp4_len]
    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p4)
      ((val >>> 28).truncate 8 ||| 0x80#8) (by rw [hp4_len]; omega))]
    rw [hp4_len, List.append_assoc]
    let p5 := p4 ++ [(val >>> 28).truncate 8 ||| 0x80#8]
    have hp5_only : p5.length = 5 := by simp [p5, hp4_only]
    have hp5_len : (bs ++ p5).length = bs.length + 5 := by rw [List.length_append, hp5_only]
    sym_branch hbr6; swap
    · have hv5_lt : (val >>> 35) < 0x80#64 :=
        (shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr6)
      have henc : encodeVarint val = p5 ++ [(val >>> 35).truncate 8] := by
        rw [henc5, encodeVarint_term hv5_lt]; simp [p5]
      sym_steps to 0x200
      apply reaches_perm_from_2nd
      · refine cap_at_200 (val >>> 35) vecPtr bufPtr cap (bs.length + 5) bs p5 (encodeVarint val) rb
          hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen5 hp5_len henc hctx ?_ ?_ ?_ ?_ ?_
        · exact encVarintSavedRegs_step hs
        all_goals rfl
      · dsimp only [EncVarintStackFrame]; sep_perm
    · have hv5_nlt : ¬ (val >>> 35) < 0x80#64 :=
        mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr6)
      have henc6 : encodeVarint val =
          p5 ++ ((val >>> 35).truncate 8 ||| 0x80#8) :: encodeVarintAux 4 (val >>> 42) := by
        rw [henc5, encodeVarint_step hv5_nlt, bv_shr_shr val 35 7]; simp [p5]
      have hlen6 : bs.length + 7 ≤ cap := by
        have := rem_pos 4 (val >>> 42)
        rw [henc6, List.length_append, List.length_cons, hp5_only] at hfit; omega
      sym_steps; sym_branch hcap6
      · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap6
      · rw [uninit_split_at bufPtr (bs.length + 5) 1 cap (by omega) hbufBd]; sym_steps
        try rw [lsr64_ubfm_eq]
        rw [cont_x64_shr_eq val 35, bv64_ofNat_add_one (by omega : (bs.length + 5) + 1 < 2 ^ 64), ← hp5_len]
        sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p5)
          ((val >>> 35).truncate 8 ||| 0x80#8) (by rw [hp5_len]; omega))]
        rw [hp5_len, List.append_assoc]
        let p6 := p5 ++ [(val >>> 35).truncate 8 ||| 0x80#8]
        have hp6_only : p6.length = 6 := by simp [p6, hp5_only]
        have hp6_len : (bs ++ p6).length = bs.length + 6 := by rw [List.length_append, hp6_only]
        sym_branch hbr7
        · have hv6_lt : (val >>> 42) < 0x80#64 :=
            (shr_lt_80_iff_next_zero val 42 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr7)
          have henc : encodeVarint val = p6 ++ [(val >>> 42).truncate 8] := by
            rw [henc6, encodeVarint_term hv6_lt]; simp [p6]
          sym_steps to 0x200
          apply reaches_perm_from_2nd
          · refine cap_at_200 (val >>> 42) vecPtr bufPtr cap (bs.length + 6) bs p6 (encodeVarint val) rb
              hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen6 hp6_len henc hctx ?_ ?_ ?_ ?_ ?_
            · exact encVarintSavedRegs_step hs
            all_goals rfl
          · dsimp only [EncVarintStackFrame]; sep_perm
        · have hv6_nlt : ¬ (val >>> 42) < 0x80#64 :=
            mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr7)
          have henc7 : encodeVarint val =
              p6 ++ ((val >>> 42).truncate 8 ||| 0x80#8) :: encodeVarintAux 3 (val >>> 49) := by
            rw [henc6, encodeVarint_step hv6_nlt, bv_shr_shr val 42 7]; simp [p6]
          have hlen7 : bs.length + 8 ≤ cap := by
            have := rem_pos 3 (val >>> 49)
            rw [henc7, List.length_append, List.length_cons, hp6_only] at hfit; omega
          sym_steps; sym_branch hcap7
          · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap7
          · rw [uninit_split_at bufPtr (bs.length + 6) 1 cap (by omega) hbufBd]; sym_steps
            try rw [lsr64_ubfm_eq]
            rw [cont_x64_shr_eq val 42, bv64_ofNat_add_one (by omega : (bs.length + 6) + 1 < 2 ^ 64), ← hp6_len]
            sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p6)
              ((val >>> 42).truncate 8 ||| 0x80#8) (by rw [hp6_len]; omega))]
            rw [hp6_len, List.append_assoc]
            let p7 := p6 ++ [(val >>> 42).truncate 8 ||| 0x80#8]
            have hp7_only : p7.length = 7 := by simp [p7, hp6_only]
            have hp7_len : (bs ++ p7).length = bs.length + 7 := by rw [List.length_append, hp7_only]
            sym_branch hbr8
            · have hv7_lt : (val >>> 49) < 0x80#64 :=
                (shr_lt_80_iff_next_zero val 49 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr8)
              have henc : encodeVarint val = p7 ++ [(val >>> 49).truncate 8] := by
                rw [henc7, encodeVarint_term hv7_lt]; simp [p7]
              sym_steps to 0x200
              apply reaches_perm_from_2nd
              · refine cap_at_200 (val >>> 49) vecPtr bufPtr cap (bs.length + 7) bs p7 (encodeVarint val) rb
                  hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen7 hp7_len henc hctx ?_ ?_ ?_ ?_ ?_
                · exact encVarintSavedRegs_step hs
                all_goals rfl
              · dsimp only [EncVarintStackFrame]; sep_perm
            · have hv7_nlt : ¬ (val >>> 49) < 0x80#64 :=
                mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr8)
              have henc8 : encodeVarint val =
                  p7 ++ ((val >>> 49).truncate 8 ||| 0x80#8) :: encodeVarintAux 2 (val >>> 56) := by
                rw [henc7, encodeVarint_step hv7_nlt, bv_shr_shr val 49 7]; simp [p7]
              have hlen8 : bs.length + 9 ≤ cap := by
                have := rem_pos 2 (val >>> 56)
                rw [henc8, List.length_append, List.length_cons, hp7_only] at hfit; omega
              sym_steps; sym_branch hcap8
              · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap8
              · rw [uninit_split_at bufPtr (bs.length + 7) 1 cap (by omega) hbufBd]; sym_steps
                rw [cont_x64_shr_eq val 49, bv64_ofNat_add_one (by omega : (bs.length + 7) + 1 < 2 ^ 64), ← hp7_len]
                sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p7)
                  ((val >>> 49).truncate 8 ||| 0x80#8) (by rw [hp7_len]; omega))]
                rw [hp7_len, List.append_assoc]
                let p8 := p7 ++ [(val >>> 49).truncate 8 ||| 0x80#8]
                have hp8_only : p8.length = 8 := by simp [p8, hp7_only]
                have hp8_len : (bs ++ p8).length = bs.length + 8 := by rw [List.length_append, hp8_only]
                sym_branch hbr9; swap
                · have hmsb_f : val.getLsbD 63 = false := by simpa using hbr9
                  have hv8_lt : (val >>> 56) < 0x80#64 := (shr56_lt_80_iff_msb_false val).mpr hmsb_f
                  have henc : encodeVarint val = p8 ++ [(val >>> 56).truncate 8] := by
                    rw [henc8, encodeVarint_term hv8_lt]; simp [p8]
                  sym_steps to 0x200
                  apply reaches_perm_from_2nd
                  · refine cap_at_200 (val >>> 56) vecPtr bufPtr cap (bs.length + 8) bs p8 (encodeVarint val) rb
                      hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen8 hp8_len henc hctx ?_ ?_ ?_ ?_ ?_
                    · exact encVarintSavedRegs_step hs
                    all_goals rfl
                  · dsimp only [EncVarintStackFrame]; sep_perm
                · have hmsb_t : val.getLsbD 63 = true := by simpa using hbr9
                  have hv8_nlt : ¬ (val >>> 56) < 0x80#64 := by
                    intro hlt; have hf := (shr56_lt_80_iff_msb_false val).mp hlt; rw [hmsb_t] at hf; cases hf
                  have henc : encodeVarint val = p8 ++ [(val >>> 56).truncate 8 ||| 0x80#8, 1#8] := by
                    rw [henc8, encodeVarint_step hv8_nlt, bv_shr_shr val 56 7,
                        shr63_of_msb_true val hmsb_t,
                        encodeVarint_term (by decide : (1#64 : BitVec 64) < 0x80#64)]
                    simp [p8]
                  have hlen9 : bs.length + 10 ≤ cap := by
                    rw [henc, List.length_append, hp8_only] at hfit
                    have : [(val >>> 56).truncate 8 ||| 0x80#8, 1#8].length = 2 := rfl; omega
                  sym_steps; sym_branch hcap9
                  · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap9
                  · rw [uninit_split_at bufPtr (bs.length + 8) 1 cap (by omega) hbufBd]
                    sym_steps to 0x200
                    rw [byte9_msb_true_eq val hmsb_t,
                        bv64_ofNat_add_one (by omega : (bs.length + 8) + 1 < 2 ^ 64), ← hp8_len]
                    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p8)
                      ((val >>> 56).truncate 8 ||| 0x80#8) (by rw [hp8_len]; omega))]
                    rw [hp8_len, List.append_assoc, swap_past_ctx_regs]
                    let p9 := p8 ++ [(val >>> 56).truncate 8 ||| 0x80#8]
                    have hp9_len : (bs ++ p9).length = bs.length + 9 := by simp [p9, hp8_only]
                    have henc9 : encodeVarint val = p9 ++ [(1#64 : BitVec 64).truncate 8] := by
                      rw [henc]; simp [p9]
                    apply reaches_perm_from_2nd
                    · refine cap_at_200 1#64 vecPtr bufPtr cap (bs.length + 9) bs p9 (encodeVarint val) rb
                        hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen9 hp9_len henc9 hctx ?_ ?_ ?_ ?_ ?_
                      · exact encVarintSavedRegs_step hs
                      all_goals rfl
                    · dsimp only [EncVarintStackFrame]; sep_perm

private theorem regs_set_x0_x1 {rb : MachineRegs} {v p : BitVec 64}
    (hx0 : rb.x0 = v) (hx1 : rb.x1 = p) :
    rb = { rb with x0 := v, x1 := p } := by
  cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl

/-- Core `CodeAtomLoaded` contract for `prostEncodeVarintVecAtom` (`P039`). -/
theorem prost_encode_varint_cap_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostEncodeVarintCapSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hfit⟩ => ?_
  conv => arg 3; unfold VecU8CapOwn
  refine reaches_pull_pure_4 fun ⟨hvec24, _, hcap_pos, hcap63, hbufNe, hbufBd⟩ => ?_
  conv => arg 3; arg 2; arg 1; rw [regs_set_x0_x1 hx0 hx1]
  sym_stack_alloc 48
  sym_steps
  have hs0 : EncVarintSavedRegs rb { rb with
      x0 := val, x1 := vecPtr, x8 := BitVec.ofNat 64 bs.length, x9 := BitVec.ofNat 64 cap,
      x29 := rb.sp - 48#64 + 16#64, sp := rb.sp - 48#64,
      pstate := Carbon.subPState val 128#64 } := ⟨rfl, {}⟩
  sym_branch hbr1
  · have hlt0 : val < 0x80#64 := by simpa using hbr1
    have henc : encodeVarint val = [] ++ [val.truncate 8] := encodeVarint_1 hlt0
    have hlen1 : bs.length + 1 ≤ cap := by rw [henc] at hfit; simpa using hfit
    have hnil : ptsTo bufPtr .full bs = ptsTo bufPtr .full (bs ++ []) := by rw [List.append_nil]
    rw [hnil]
    apply reaches_perm_from_2nd
    · refine cap_at_200 val vecPtr bufPtr cap bs.length bs [] (encodeVarint val) rb
        hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen1 (by simp) henc hctx ?_ ?_ ?_ ?_ ?_
      · exact hs0
      all_goals rfl
    · dsimp only [EncVarintStackFrame]; sep_perm
  · have hnlt0 : ¬ val < 0x80#64 := by simpa using hbr1
    have henc1 : encodeVarint val = (val.truncate 8 ||| 0x80#8) :: encodeVarintAux 9 (val >>> 7) := by
      unfold encodeVarint; exact encodeVarint_step hnlt0
    have hlen1 : bs.length + 2 ≤ cap := by
      have := rem_pos 9 (val >>> 7); rw [henc1, List.length_cons] at hfit; omega
    sym_steps; sym_branch hcap1
    · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap1
    · rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]; sym_steps
      rw [cont_w0_eq val, bv64_ofNat_add_one (by omega : bs.length + 1 < 2 ^ 64)]
      sep_rw [Entails.of_eq (store_byte_merge bufPtr bs (val.truncate 8 ||| 0x80#8) (by omega))]
      let p1 := [val.truncate 8 ||| 0x80#8]
      have hp1_len : (bs ++ p1).length = bs.length + 1 := by simp [p1]
      sym_branch hbr2; swap
      · have hv1_lt : (val >>> 7) < 0x80#64 := (shr7_lt_80_iff val).mpr (by simpa using hbr2)
        have henc : encodeVarint val = p1 ++ [(val >>> 7).truncate 8] := by
          rw [henc1, encodeVarint_term hv1_lt]; rfl
        sym_steps to 0x200
        apply reaches_perm_from_2nd
        · refine cap_at_200 (val >>> 7) vecPtr bufPtr cap (bs.length + 1) bs p1 (encodeVarint val) rb
            hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen1 hp1_len henc hctx ?_ ?_ ?_ ?_ ?_
          · exact encVarintSavedRegs_step hs0
          all_goals rfl
        · dsimp only [EncVarintStackFrame]; sep_perm
      · have hv1_nlt : ¬ (val >>> 7) < 0x80#64 := (hs_4000_iff val).mp (by simpa using hbr2)
        have henc2 : encodeVarint val =
            p1 ++ ((val >>> 7).truncate 8 ||| 0x80#8) :: encodeVarintAux 8 (val >>> 14) := by
          rw [henc1, encodeVarint_step hv1_nlt, bv_shr_shr val 7 7]; rfl
        have hlen2 : bs.length + 3 ≤ cap := by
          have := rem_pos 8 (val >>> 14)
          simp only [henc2, p1, List.length_append, List.length_cons, List.length_nil] at hfit; omega
        sym_steps; sym_branch hcap2
        · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap2
        · rw [uninit_split_at bufPtr (bs.length + 1) 1 cap (by omega) hbufBd]; sym_steps
          rw [cont_w32_shr_eq val 7 (by decide),
              bv64_ofNat_add_one (by omega : (bs.length + 1) + 1 < 2 ^ 64), ← hp1_len]
          sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p1)
            ((val >>> 7).truncate 8 ||| 0x80#8) (by rw [hp1_len]; omega))]
          rw [hp1_len, List.append_assoc]
          let p2 := p1 ++ [(val >>> 7).truncate 8 ||| 0x80#8]
          have hp2_len : (bs ++ p2).length = bs.length + 2 := by simp [p2, p1]
          sym_branch hbr3; swap
          · have hv2_lt : (val >>> 14) < 0x80#64 := (shr14_lt_80_iff val).mpr (by simpa using hbr3)
            have henc : encodeVarint val = p2 ++ [(val >>> 14).truncate 8] := by
              rw [henc2, encodeVarint_term hv2_lt]; rfl
            sym_steps to 0x200
            apply reaches_perm_from_2nd
            · refine cap_at_200 (val >>> 14) vecPtr bufPtr cap (bs.length + 2) bs p2 (encodeVarint val) rb
                hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen2 hp2_len henc hctx ?_ ?_ ?_ ?_ ?_
              · exact encVarintSavedRegs_step hs0
              all_goals rfl
            · dsimp only [EncVarintStackFrame]; sep_perm
          · have hv2_nlt : ¬ (val >>> 14) < 0x80#64 := (hs_200000_iff val).mp (by simpa using hbr3)
            have henc3 : encodeVarint val =
                p2 ++ ((val >>> 14).truncate 8 ||| 0x80#8) :: encodeVarintAux 7 (val >>> 21) := by
              rw [henc2, encodeVarint_step hv2_nlt, bv_shr_shr val 14 7]; simp [p2, p1]
            have hlen3 : bs.length + 4 ≤ cap := by
              have := rem_pos 7 (val >>> 21)
              simp only [henc3, p2, p1, List.length_append, List.length_cons, List.length_nil] at hfit
              omega
            sym_steps; sym_branch hcap3
            · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap3
            · rw [uninit_split_at bufPtr (bs.length + 2) 1 cap (by omega) hbufBd]; sym_steps
              try rw [lsr64_ubfm_eq]
              rw [cont_w32_shr_eq val 14 (by decide),
                  bv64_ofNat_add_one (by omega : (bs.length + 2) + 1 < 2 ^ 64), ← hp2_len]
              sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p2)
                ((val >>> 14).truncate 8 ||| 0x80#8) (by rw [hp2_len]; omega))]
              rw [hp2_len, List.append_assoc]
              let p3 := p2 ++ [(val >>> 14).truncate 8 ||| 0x80#8]
              have hp3_len : (bs ++ p3).length = bs.length + 3 := by simp [p3, p2, p1]
              sym_branch hbr4; swap
              · have hv3_lt : (val >>> 21) < 0x80#64 :=
                  (shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr4)
                have henc : encodeVarint val = p3 ++ [(val >>> 21).truncate 8] := by
                  rw [henc3, encodeVarint_term hv3_lt]; simp [p3]
                sym_steps to 0x200
                apply reaches_perm_from_2nd
                · refine cap_at_200 (val >>> 21) vecPtr bufPtr cap (bs.length + 3) bs p3 (encodeVarint val) rb
                    hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen3 hp3_len henc hctx ?_ ?_ ?_ ?_ ?_
                  · exact encVarintSavedRegs_step hs0
                  all_goals rfl
                · dsimp only [EncVarintStackFrame]; sep_perm
              · have hv3_nlt : ¬ (val >>> 21) < 0x80#64 :=
                  mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr4)
                have henc4 : encodeVarint val =
                    p3 ++ ((val >>> 21).truncate 8 ||| 0x80#8) :: encodeVarintAux 6 (val >>> 28) := by
                  rw [henc3, encodeVarint_step hv3_nlt, bv_shr_shr val 21 7]; simp [p3]
                have hlen4 : bs.length + 5 ≤ cap := by
                  have := rem_pos 6 (val >>> 28)
                  simp only [henc4, p3, p2, p1, List.length_append, List.length_cons, List.length_nil] at hfit
                  omega
                sym_steps; sym_branch hcap4
                · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hcap4
                · rw [uninit_split_at bufPtr (bs.length + 3) 1 cap (by omega) hbufBd]; sym_steps
                  try rw [lsr64_ubfm_eq]
                  rw [cont_w32_shr_eq val 21 (by decide),
                      bv64_ofNat_add_one (by omega : (bs.length + 3) + 1 < 2 ^ 64), ← hp3_len]
                  sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ p3)
                    ((val >>> 21).truncate 8 ||| 0x80#8) (by rw [hp3_len]; omega))]
                  rw [hp3_len, List.append_assoc]
                  let p4 := p3 ++ [(val >>> 21).truncate 8 ||| 0x80#8]
                  have hp4_only : p4.length = 4 := rfl
                  have hp4_len : (bs ++ p4).length = bs.length + 4 := by rw [List.length_append, hp4_only]
                  sym_branch hbr5; swap
                  · have hv4_lt : (val >>> 28) < 0x80#64 :=
                      (shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by simpa [lsr64_ubfm_eq] using hbr5)
                    have henc : encodeVarint val = p4 ++ [(val >>> 28).truncate 8] := by
                      rw [henc4, encodeVarint_term hv4_lt]; simp [p4]
                    sym_steps to 0x200
                    apply reaches_perm_from_2nd
                    · refine cap_at_200 (val >>> 28) vecPtr bufPtr cap (bs.length + 4) bs p4 (encodeVarint val) rb
                        hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hlen4 hp4_len henc hctx ?_ ?_ ?_ ?_ ?_
                      · exact encVarintSavedRegs_step hs0
                      all_goals rfl
                    · dsimp only [EncVarintStackFrame]; sep_perm
                  · have hv4_nlt : ¬ (val >>> 28) < 0x80#64 :=
                      mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (by simpa [lsr64_ubfm_eq] using hbr5)
                    have henc5 : encodeVarint val =
                        p4 ++ ((val >>> 28).truncate 8 ||| 0x80#8) :: encodeVarintAux 5 (val >>> 35) := by
                      rw [henc4, encodeVarint_step hv4_nlt, bv_shr_shr val 28 7]; simp [p4]
                    apply reaches_perm_from_2nd
                    · refine cap_at_1dc val vecPtr bufPtr cap bs p4 rb
                        hsp hsp_bound hvec24 hcap_pos hcap63 hbufNe hbufBd hfit hp4_only hp4_len henc5 hctx
                        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                      · exact encVarintSavedRegs_step hs0
                      all_goals rfl
                    · dsimp only [EncVarintStackFrame]; sep_perm

/-- `0-sorry` pre-reserved `prost::encoding::varint::encode_varint` (`prostEncodeVarintVecAtom`, `P039`)
under `ProtocolCodecsCtx`. -/
theorem prost_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) :=
  prost_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
    (Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel))

end LibsignalBinary.Proofs.Protocol.CodecsProst1
