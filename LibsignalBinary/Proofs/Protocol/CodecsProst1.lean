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
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.ProtoEncodeVarintDecomp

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
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  ptsTo_append ptsToUninit_add sepConj_mono_right pure_sepConj_intro_left
  sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList
  liftFnAtom_abi_sound_withMaxCalleeStack
)
open VDec.High (fuse_sub_CC fuse_sub_CS fuse_sub_EQ)
open GeneratedLean.VDec.ProtoEncodeVarintDecomp (
  protoEncodeVarintMachCFG protoEncodeVarintHints protoEncodeVarintIR protoEncodeVarint_decompiled
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeVarintAux
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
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


private theorem trunc8_of_or32 (w : BitVec 32) :
    (w ||| 0xffffff80#32).truncate 8 = w.truncate 8 ||| 0x80#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  have h : (0xffffff80#32 : BitVec 32).getLsbD i = (0x80#8 : BitVec 8).getLsbD i := by
    revert i hi; decide
  rw [h]

private theorem zext64_trunc8 (w : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 w) = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show i < 64 by omega]

private theorem cont_byte_eq (val : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 ((val.truncate 32 >>> k) ||| 0xffffff80#32)) =
      (val >>> k).truncate 8 ||| 0x80#8 := by
  rw [zext64_trunc8, trunc8_of_or32]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have h1 : k + i < 32 := by omega
  have h2 : k + i < 64 := by omega
  simp [h1, h2]

private theorem cont_byte64_eq (val : BitVec 64) (k : Nat) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (((val >>> k).truncate 32) ||| 0xffffff80#32)) =
      (val >>> k).truncate 8 ||| 0x80#8 := by
  rw [zext64_trunc8, trunc8_of_or32]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, show i < 32 by omega]


private theorem bv64_cap_beq_len {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 n) = false :=
  Bool.eq_false_iff.mpr (bv64_cap_ne_len hlt hcap)

/-- Core `CodeAtomLoaded` contract for `prostEncodeVarintVecAtom` (`P039`). -/
theorem prost_encode_varint_cap_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  let callees := calleeEnvOfList pl protoEncodeVarintMachCFG.symSigs []
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    prostEncodeVarintVecAtom protoEncodeVarintMachCFG protoEncodeVarintHints protoEncodeVarintIR
    callees (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) 2 1 0
    hctx protoEncodeVarint_decompiled (by decide) rfl (by decide) (by decide)
    (by rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun _ _ h => by cases h) ?_
  intro ab args
  rcases hpack : VDec.Lift.packArgsAux {} 0 2 args with _ | rb0
  · change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  rename_i x0Arg x1Arg
  change IRReaches _ _ _ _ _ _ ((prostEncodeVarintCapSpec val vecPtr bufPtr cap bs).pre { x0 := x0Arg, x1 := x1Arg } ∗ emp) _
  dsimp only [prostEncodeVarintCapSpec, VecU8CapOwn]
  ir_pure_left ⟨hx0, hx1, hfit⟩; subst x0Arg x1Arg
  ir_pure_left ⟨hvec24, _, hcap_pos, hcap63, hbufNe, hbufBd⟩
  let post := fun rv => (abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)).post [.i64 val, .i64 vecPtr] rv ∗ VDec.IR.allocasUninit ab protoEncodeVarintIR.allocas 0
  change IRReaches protoEncodeVarintIR callees ab post 0 _ _ post
  have hB20 : ∀ (bVal : BitVec 64) (pref : List (BitVec 8)),
      bs.length + pref.length + 1 ≤ cap →
      bs ++ encodeVarint val = bs ++ pref ++ [bVal.truncate 8] →
      IRReaches protoEncodeVarintIR callees ab post 20
        [.i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 (bs ++ pref).length), .i64 bVal, .i64 vecPtr]
        (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
         ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs ++ pref).length) ∗
         ptsTo bufPtr .full (bs ++ pref) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs ++ pref).length) (cap - (bs ++ pref).length)) post := by
    intro bVal pref hlt heq
    have hlen_p : (bs ++ pref).length = bs.length + pref.length := List.length_append
    ir_enter; rw [fuse_sub_EQ, bv64_cap_beq_len (by omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    refine IRReaches.conseq (by rw [uninit_split_at bufPtr (bs ++ pref).length 1 cap (by omega) hbufBd]; sep_perm) ?_
    ir_enter; ir_steps
    dsimp only [post, abiCallSpec, VDec.Lift.abiCallPost, prostEncodeVarintCapSpec, VDec.IR.allocasUninit, protoEncodeVarintIR, VecU8CapOwn]
    simp only []
    have h1 : BitVec.ofNat 64 (bs ++ pref).length + 1#64 = BitVec.ofNat 64 (bs ++ pref ++ [bVal.truncate 8]).length := by
      rw [bv64_ofNat_add_one (by omega)]; simp [Nat.add_assoc]
    have h2 : (bs ++ pref).length + 1 = (bs ++ pref ++ [bVal.truncate 8]).length := by simp; omega
    rw [heq, h1, h2]
    dsimp only [AtomSep.ptsToU8]
    sep_rw [Entails.of_eq (store_byte_merge bufPtr (bs ++ pref) (bVal.truncate 8) (by omega))]
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hvec24, by simp; omega, hcap_pos, hcap63, hbufNe, hbufBd⟩ Entails.rfl))
  have hStep : ∀ (pref : List (BitVec 8)) (b : BitVec 8), (bs ++ pref).length + 1 ≤ cap →
      BitVec.ofNat 64 (bs ++ pref).length + 1#64 = BitVec.ofNat 64 (bs ++ (pref ++ [b])).length ∧
      (bs ++ pref).length + 1 = (bs ++ (pref ++ [b])).length ∧
      (ptsTo bufPtr .full (bs ++ pref) ∗ AtomSep.ptsToU8 (bufPtr + BitVec.ofNat 64 (bs ++ pref).length) .full b) =
        ptsTo bufPtr .full (bs ++ (pref ++ [b])) := by
    intro pref b hlt
    refine ⟨by rw [bv64_ofNat_add_one (by omega)]; simp [Nat.add_assoc], by simp; omega,
      by dsimp only [AtomSep.ptsToU8]; rw [store_byte_merge bufPtr (bs ++ pref) b (by omega), List.append_assoc]⟩
  let finB20 := fun (sh k : Nat) (p : List (BitVec 8)) (hv : (val >>> sh) < 0x80#64)
      (hfit_k : bs.length + p.length + (encodeVarintAux (k + 1) (val >>> sh)).length ≤ cap)
      (henc_k : encodeVarint val = p ++ encodeVarintAux (k + 1) (val >>> sh)) =>
    hB20 (val >>> sh) p (by have := rem_pos (k + 1) (val >>> sh); omega)
      (by rw [henc_k, encodeVarint_term hv]; simp [List.append_assoc])
  -- B0: val < 0x80 ? B20 : B1
  refine IRReaches.conseq (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
  ir_enter; ir_steps; rw [fuse_sub_CC]; constructor <;> intro hlt0
  · rw [show bs = bs ++ [] by simp]
    exact IRReaches.conseq (by sep_perm) (hB20 val [] (by have := encodeVarint_len_pos val; simp; omega)
      (by rw [encodeVarint_1 (decide_eq_true_eq.mp hlt0)]; simp))
  · have hv0 : ¬ val < 0x80#64 := decide_eq_false_iff_not.mp hlt0
    let p1 := [val.truncate 8 ||| 0x80#8]
    have hp1l : p1.length = 1 := rfl
    have henc1 : encodeVarint val = p1 ++ encodeVarintAux 9 (val >>> 7) := by unfold encodeVarint; simp [p1, encodeVarint_step hv0]
    have hfit1 : bs.length + p1.length + (encodeVarintAux 9 (val >>> 7)).length ≤ cap := by
      have : (encodeVarint val).length = p1.length + (encodeVarintAux 9 (val >>> 7)).length := by rw [henc1, List.length_append]
      omega
    ir_enter; rw [fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 9 (val >>> 7); omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    obtain ⟨hl1, hp1, hm1⟩ := hStep [] (val.truncate 8 ||| 0x80#8) (by have := rem_pos 9 (val >>> 7); simp; omega)
    simp only [List.nil_append] at hl1 hp1 hm1
    refine IRReaches.conseq (by rw [uninit_split_at bufPtr bs.length 1 cap (by have := rem_pos 9 (val >>> 7); omega) hbufBd]; sep_perm) ?_
    ir_enter; ir_steps; rw [fuse_sub_CS, zext64_trunc8, trunc8_of_or32,
      show BitVec.truncate 8 (BitVec.truncate 32 val) = val.truncate 8 by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]]
    rw [show bs = bs ++ [] by simp]
    constructor <;> intro hge1
    · -- Byte 1 (sh=7, k=8)
      have hv1 : ¬ (val >>> 7) < 0x80#64 := (hs_4000_iff val).mp (Nat.not_lt.mpr (BitVec.le_def.mp (decide_eq_true_eq.mp hge1)))
      let p2 := p1 ++ [(val >>> 7).truncate 8 ||| 0x80#8]
      have hp2l : p2.length = 2 := by simp [p2, hp1l]
      have henc2 : encodeVarint val = p2 ++ encodeVarintAux 8 (val >>> 14) := by rw [henc1, encodeVarint_step hv1, bv_shr_shr val 7 7]; simp [p2]
      have hfit2 : bs.length + p2.length + (encodeVarintAux 8 (val >>> 14)).length ≤ cap := by
        have : (encodeVarint val).length = p2.length + (encodeVarintAux 8 (val >>> 14)).length := by rw [henc2, List.length_append]
        omega
      ir_enter; rw [hl1, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 8 (val >>> 14); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      obtain ⟨hl2, hp2, hm2⟩ := hStep p1 ((val >>> 7).truncate 8 ||| 0x80#8) (by have := rem_pos 8 (val >>> 14); simp [hp1l]; omega)
      refine IRReaches.conseq (by sep_rw [Entails.of_eq hm1]; rw [hp1, uninit_split_at bufPtr (bs ++ p1).length 1 cap (by have := rem_pos 8 (val >>> 14); simp [hp1l]; omega) hbufBd]; sep_perm) ?_
      ir_enter; ir_steps; rw [fuse_sub_CS, cont_byte_eq val 7 (by decide)]; constructor <;> intro hge2
      · -- Byte 2 (sh=14, k=7)
        have hv2 : ¬ (val >>> 14) < 0x80#64 := (hs_200000_iff val).mp (Nat.not_lt.mpr (BitVec.le_def.mp (decide_eq_true_eq.mp hge2)))
        let p3 := p2 ++ [(val >>> 14).truncate 8 ||| 0x80#8]
        have hp3l : p3.length = 3 := by simp [p3, hp2l]
        have henc3 : encodeVarint val = p3 ++ encodeVarintAux 7 (val >>> 21) := by rw [henc2, encodeVarint_step hv2, bv_shr_shr val 14 7]; simp [p3]
        have hfit3 : bs.length + p3.length + (encodeVarintAux 7 (val >>> 21)).length ≤ cap := by
          have : (encodeVarint val).length = p3.length + (encodeVarintAux 7 (val >>> 21)).length := by rw [henc3, List.length_append]
          omega
        ir_enter; rw [hl2, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 7 (val >>> 21); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        obtain ⟨hl3, hp3, hm3⟩ := hStep p2 ((val >>> 14).truncate 8 ||| 0x80#8) (by have := rem_pos 7 (val >>> 21); simp [hp2l]; omega)
        refine IRReaches.conseq (by sep_rw [Entails.of_eq hm2]; rw [hp2, uninit_split_at bufPtr (bs ++ p2).length 1 cap (by have := rem_pos 7 (val >>> 21); simp [hp2l]; omega) hbufBd]; sep_perm) ?_
        ir_enter; ir_steps; rw [cont_byte_eq val 14 (by decide)]; constructor <;> intro hnz3
        · -- Byte 3 (sh=21, k=6)
          have hv3 : ¬ (val >>> 21) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (bne_iff_ne.mp hnz3)
          let p4 := p3 ++ [(val >>> 21).truncate 8 ||| 0x80#8]
          have hp4l : p4.length = 4 := by simp [p4, hp3l]
          have henc4 : encodeVarint val = p4 ++ encodeVarintAux 6 (val >>> 28) := by rw [henc3, encodeVarint_step hv3, bv_shr_shr val 21 7]; simp [p4]
          have hfit4 : bs.length + p4.length + (encodeVarintAux 6 (val >>> 28)).length ≤ cap := by
            have : (encodeVarint val).length = p4.length + (encodeVarintAux 6 (val >>> 28)).length := by rw [henc4, List.length_append]
            omega
          ir_enter; rw [hl3, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 6 (val >>> 28); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          obtain ⟨hl4, hp4, hm4⟩ := hStep p3 ((val >>> 21).truncate 8 ||| 0x80#8) (by have := rem_pos 6 (val >>> 28); simp [hp3l]; omega)
          refine IRReaches.conseq (by sep_rw [Entails.of_eq hm3]; rw [hp3, uninit_split_at bufPtr (bs ++ p3).length 1 cap (by have := rem_pos 6 (val >>> 28); simp [hp3l]; omega) hbufBd]; sep_perm) ?_
          ir_enter; ir_steps; rw [cont_byte_eq val 21 (by decide)]; constructor <;> intro hnz4
          · -- Byte 4 (sh=28, k=5)
            have hv4 : ¬ (val >>> 28) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (bne_iff_ne.mp hnz4)
            let p5 := p4 ++ [(val >>> 28).truncate 8 ||| 0x80#8]
            have hp5l : p5.length = 5 := by simp [p5, hp4l]
            have henc5 : encodeVarint val = p5 ++ encodeVarintAux 5 (val >>> 35) := by rw [henc4, encodeVarint_step hv4, bv_shr_shr val 28 7]; simp [p5]
            have hfit5 : bs.length + p5.length + (encodeVarintAux 5 (val >>> 35)).length ≤ cap := by
              have : (encodeVarint val).length = p5.length + (encodeVarintAux 5 (val >>> 35)).length := by rw [henc5, List.length_append]
              omega
            ir_enter; rw [hl4, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 5 (val >>> 35); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
            obtain ⟨hl5, hp5, hm5⟩ := hStep p4 ((val >>> 28).truncate 8 ||| 0x80#8) (by have := rem_pos 5 (val >>> 35); simp [hp4l]; omega)
            refine IRReaches.conseq (by sep_rw [Entails.of_eq hm4]; rw [hp4, uninit_split_at bufPtr (bs ++ p4).length 1 cap (by have := rem_pos 5 (val >>> 35); simp [hp4l]; omega) hbufBd]; sep_perm) ?_
            ir_enter; ir_steps; rw [cont_byte64_eq val 28]; constructor <;> intro hnz5
            · -- Byte 5 (sh=35, k=4)
              have hv5 : ¬ (val >>> 35) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (bne_iff_ne.mp hnz5)
              let p6 := p5 ++ [(val >>> 35).truncate 8 ||| 0x80#8]
              have hp6l : p6.length = 6 := by simp [p6, hp5l]
              have henc6 : encodeVarint val = p6 ++ encodeVarintAux 4 (val >>> 42) := by rw [henc5, encodeVarint_step hv5, bv_shr_shr val 35 7]; simp [p6]
              have hfit6 : bs.length + p6.length + (encodeVarintAux 4 (val >>> 42)).length ≤ cap := by
                have : (encodeVarint val).length = p6.length + (encodeVarintAux 4 (val >>> 42)).length := by rw [henc6, List.length_append]
                omega
              ir_enter; rw [hl5, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 4 (val >>> 42); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
              obtain ⟨hl6, hp6, hm6⟩ := hStep p5 ((val >>> 35).truncate 8 ||| 0x80#8) (by have := rem_pos 4 (val >>> 42); simp [hp5l]; omega)
              refine IRReaches.conseq (by sep_rw [Entails.of_eq hm5]; rw [hp5, uninit_split_at bufPtr (bs ++ p5).length 1 cap (by have := rem_pos 4 (val >>> 42); simp [hp5l]; omega) hbufBd]; sep_perm) ?_
              ir_enter; ir_steps; rw [cont_byte64_eq val 35]; constructor <;> intro hz6
              · ir_enter; rw [hl6]
                exact IRReaches.conseq (by sep_rw [Entails.of_eq hm6]; rw [hp6]; sep_perm)
                  (finB20 42 3 p6 ((shr_lt_80_iff_next_zero val 42 (by decide)).mpr (beq_iff_eq.mp hz6)) hfit6 henc6)
              · -- Byte 6 (sh=42, k=3)
                have hv6 : ¬ (val >>> 42) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (beq_eq_false_iff_ne.mp hz6)
                let p7 := p6 ++ [(val >>> 42).truncate 8 ||| 0x80#8]
                have hp7l : p7.length = 7 := by simp [p7, hp6l]
                have henc7 : encodeVarint val = p7 ++ encodeVarintAux 3 (val >>> 49) := by rw [henc6, encodeVarint_step hv6, bv_shr_shr val 42 7]; simp [p7]
                have hfit7 : bs.length + p7.length + (encodeVarintAux 3 (val >>> 49)).length ≤ cap := by
                  have : (encodeVarint val).length = p7.length + (encodeVarintAux 3 (val >>> 49)).length := by rw [henc7, List.length_append]
                  omega
                ir_enter; rw [hl6, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 3 (val >>> 49); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                obtain ⟨hl7, hp7, hm7⟩ := hStep p6 ((val >>> 42).truncate 8 ||| 0x80#8) (by have := rem_pos 3 (val >>> 49); simp [hp6l]; omega)
                refine IRReaches.conseq (by sep_rw [Entails.of_eq hm6]; rw [hp6, uninit_split_at bufPtr (bs ++ p6).length 1 cap (by have := rem_pos 3 (val >>> 49); simp [hp6l]; omega) hbufBd]; sep_perm) ?_
                ir_enter; ir_steps; rw [cont_byte64_eq val 42]; constructor <;> intro hz7
                · ir_enter; rw [hl7]
                  exact IRReaches.conseq (by sep_rw [Entails.of_eq hm7]; rw [hp7]; sep_perm)
                    (finB20 49 2 p7 ((shr_lt_80_iff_next_zero val 49 (by decide)).mpr (beq_iff_eq.mp hz7)) hfit7 henc7)
                · -- Byte 7 (sh=49, k=2)
                  have hv7 : ¬ (val >>> 49) < 0x80#64 := mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (beq_eq_false_iff_ne.mp hz7)
                  let p8 := p7 ++ [(val >>> 49).truncate 8 ||| 0x80#8]
                  have hp8l : p8.length = 8 := by simp [p8, hp7l]
                  have henc8 : encodeVarint val = p8 ++ encodeVarintAux 2 (val >>> 56) := by rw [henc7, encodeVarint_step hv7, bv_shr_shr val 49 7]; simp [p8]
                  have hfit8 : bs.length + p8.length + (encodeVarintAux 2 (val >>> 56)).length ≤ cap := by
                    have : (encodeVarint val).length = p8.length + (encodeVarintAux 2 (val >>> 56)).length := by rw [henc8, List.length_append]
                    omega
                  ir_enter; rw [hl7, fuse_sub_EQ, bv64_cap_beq_len (by have := rem_pos 2 (val >>> 56); simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  obtain ⟨hl8, hp8, hm8⟩ := hStep p7 ((val >>> 49).truncate 8 ||| 0x80#8) (by have := rem_pos 2 (val >>> 56); simp [hp7l]; omega)
                  refine IRReaches.conseq (by sep_rw [Entails.of_eq hm7]; rw [hp7, uninit_split_at bufPtr (bs ++ p7).length 1 cap (by have := rem_pos 2 (val >>> 56); simp [hp7l]; omega) hbufBd]; sep_perm) ?_
                  ir_enter; ir_steps; rw [cont_byte64_eq val 49]; constructor <;> intro hmsb
                  · -- Byte 8 -> B20 (Byte 9 = 1)
                    have hv8 : ¬ (val >>> 56) < 0x80#64 := fun h => by have := (shr56_lt_80_iff_msb_false val).mp h; rw [hmsb] at this; exact Bool.noConfusion this
                    let p9 := p8 ++ [(val >>> 56).truncate 8 ||| 0x80#8]
                    have hp9l : p9.length = 9 := by simp [p9, hp8l]
                    have henc9 : encodeVarint val = p9 ++ [1#8] := by
                      rw [henc8, encodeVarint_step hv8, bv_shr_shr val 56 7, shr63_of_msb_true val hmsb, encodeVarint_term (by decide)]; simp [p9]
                    have hfit9 : bs.length + 10 ≤ cap := by
                      have : (encodeVarint val).length = 10 := by rw [henc9]; simp [hp9l]
                      omega
                    ir_enter; rw [hl8, fuse_sub_EQ, bv64_cap_beq_len (by simp; omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                    obtain ⟨hl9, hp9, hm9⟩ := hStep p8 ((val >>> 56).truncate 8 ||| 0x80#8) (by simp [hp8l]; omega)
                    refine IRReaches.conseq (by sep_rw [Entails.of_eq hm8]; rw [hp8, uninit_split_at bufPtr (bs ++ p8).length 1 cap (by simp [hp8l]; omega) hbufBd]; sep_perm) ?_
                    ir_enter; ir_steps; rw [byte9_msb_true_eq val hmsb, hl9, show BitVec.zeroExtend 64 1#32 = 1#64 by decide]
                    exact IRReaches.conseq (by sep_rw [Entails.of_eq hm9]; rw [hp9]; sep_perm)
                      (hB20 1#64 p9 (by omega) (by rw [henc9]; simp [List.append_assoc]))
                  · ir_enter; rw [hl8]
                    exact IRReaches.conseq (by sep_rw [Entails.of_eq hm8]; rw [hp8]; sep_perm)
                      (finB20 56 1 p8 ((shr56_lt_80_iff_msb_false val).mpr hmsb) hfit8 henc8)
            · ir_enter; rw [hl5]
              exact IRReaches.conseq (by sep_rw [Entails.of_eq hm5]; rw [hp5]; sep_perm)
                (finB20 35 4 p5 ((shr_lt_80_iff_next_zero val 35 (by decide)).mpr (bne_eq_false_iff_eq.mp hnz5)) hfit5 henc5)
          · ir_enter; rw [hl4]
            exact IRReaches.conseq (by sep_rw [Entails.of_eq hm4]; rw [hp4]; sep_perm)
              (finB20 28 5 p4 ((shr_lt_80_iff_next_zero val 28 (by decide)).mpr (bne_eq_false_iff_eq.mp hnz4)) hfit4 henc4)
        · ir_enter; rw [hl3]
          exact IRReaches.conseq (by sep_rw [Entails.of_eq hm3]; rw [hp3]; sep_perm)
            (finB20 21 6 p3 ((shr_lt_80_iff_next_zero val 21 (by decide)).mpr (bne_eq_false_iff_eq.mp hnz3)) hfit3 henc3)
      · ir_enter; rw [hl2]
        exact IRReaches.conseq (by sep_rw [Entails.of_eq hm2]; rw [hp2]; sep_perm)
          (finB20 14 7 p2 ((shr14_lt_80_iff val).mpr (by have h := decide_eq_false_iff_not.mp hge2; simp only [BitVec.le_def, BitVec.lt_def] at h ⊢; omega)) hfit2 henc2)
    · ir_enter; rw [hl1]
      exact IRReaches.conseq (by sep_rw [Entails.of_eq hm1]; rw [hp1]; sep_perm)
        (finB20 7 8 p1 ((shr7_lt_80_iff val).mpr (by have h := decide_eq_false_iff_not.mp hge1; simp only [BitVec.le_def, BitVec.lt_def] at h ⊢; omega)) hfit1 henc1)

/-- `0-sorry` pre-reserved `prost::encoding::varint::encode_varint` (`prostEncodeVarintVecAtom`, `P039`)
under `ProtocolCodecsCoreNoTryFromCtx`. -/
theorem prost_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) :=
  prost_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
    (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))

end LibsignalBinary.Proofs.Protocol.CodecsProst1
