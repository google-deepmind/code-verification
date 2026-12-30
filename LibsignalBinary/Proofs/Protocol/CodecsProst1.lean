/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5EncodeVarintDecomp

/-!
# `prost::encoding::varint::encode_varint` Pre-Reserved (`Protocol.CodecsProst1`)

Proves pure LEB128 helpers, shared `VecU8CapOwn` buffer-splitting lemmas, and the `0-sorry`
pre-reserved `AbiCallOk` contract `prost_encode_varint_cap_atom_ok` (`prostEncodeVarintCapSpec`)
for `prostEncodeVarintVecAtom` (`P039`) in [LibsignalBinary](../../../README.md), verified via
ProofLib V5 Tier-1 (`BufReaches` + `v5_cfg_cases` + `arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.CodecsProst1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  ptsTo_append ptsToUninit_add sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (V4Fn BlockId Val MemW V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidr
  checkArm64Atom fnUsesTlsBase AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers readCallConvArgs
)
open ProofLib.Core.V5 (
  BufCell BufMem BufReaches RegEnv Mem2RegPlan checkMem2Reg_empty
  promoteFn initRegs interpBufMem updateBytes
)
open ProofLib.Arm64.V5 (
  BufWitness bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr
)
open GeneratedLean.VDec.ProtoV5EncodeVarintDecomp (
  protoEncodeVarint_cc protoEncodeVarint_ccTable protoEncodeVarint_hints protoEncodeVarint_l1
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeVarintAux
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostEncodeVarintVecAtom VecU8CapOwn prostEncodeVarintCapSpec
)

public section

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

end

/-! ## 4. ProofLib V5 Tier-1 Helpers & Dead-Block Certificate -/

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

private theorem bv64_sub_ne_zero {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have h1 : BitVec.ofNat 64 cap = BitVec.ofNat 64 n := by
    rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 cap) (BitVec.ofNat 64 n), heq, BitVec.zero_add]
  exact bv64_cap_ne_len hlt hcap (beq_iff_eq.mpr h1)

private theorem ule_true_iff_not_lt {c v : BitVec 64} : c.ule v = true ↔ ¬ v < c := by
  rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.lt_def]; omega

private theorem not_ule_true_iff_lt {c v : BitVec 64} : ¬ c.ule v = true ↔ v < c := by
  rw [ule_true_iff_not_lt, Classical.not_not]

private theorem and_msb_bne_zero_iff (v : BitVec 64) :
    ((v &&& 9223372036854775808#64) != 0#64) = v.getLsbD 63 := by
  bv_solve

private theorem bufCell_read_u64 (base : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    (BufCell.init base dq (AsmCore.leBytes64 v)).read base .w64 = some (.int .w64 v) := by
  rw [BufCell.read_init_zero base dq (AsmCore.leBytes64 v) .w64 (by simp) (by simp)]
  have htake : (AsmCore.leBytes64 v).take MemW.w64.bytes = AsmCore.leBytes64 v :=
    List.take_of_length_le (by simp)
  rw [htake, ProofLib.V4.Tactics.val_decodeLE_w64]

private theorem bufCell_write_u64 (base vOld vNew : BitVec 64) :
    (BufCell.init base .full (AsmCore.leBytes64 vOld)).write base .w64 (.int .w64 vNew) =
      some [.init base .full (AsmCore.leBytes64 vNew)] := by
  rw [BufCell.write_init_zero base (AsmCore.leBytes64 vOld) .w64 (.int .w64 vNew) (by simp) (by simp)]
  simp [updateBytes, ProofLib.V4.Tactics.val_encodeLE_w64]

private def evRetVal (val : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 ((encodeVarint val).getLastD 0#8)

private def evTail (val : BitVec 64) (n : Nat) : List (BitVec 8) :=
  encodeVarintAux (10 - n) (val >>> (7 * n))

private def evAtByte (val : BitVec 64) (n : Nat) : Prop :=
  encodeVarint val = (encodeVarint val).take n ++ evTail val n ∧ n < (encodeVarint val).length

private theorem evAtByte_zero (val : BitVec 64) : evAtByte val 0 :=
  ⟨rfl, encodeVarint_len_pos val⟩

private theorem evAtByte_step {val : BitVec 64} {n : Nat} (hn : n < 9)
    (hat : evAtByte val n) (hcont : ¬ (val >>> (7 * n)) < 0x80#64) :
    evAtByte val (n + 1) ∧
      (encodeVarint val).take (n + 1) =
        (encodeVarint val).take n ++ [(val >>> (7 * n)).truncate 8 ||| 0x80#8] := by
  rcases hat with ⟨heq, hlt⟩
  have h10 : 10 - n = (10 - (n + 1)) + 1 := by omega
  have htail : evTail val n =
      ((val >>> (7 * n)).truncate 8 ||| 0x80#8) :: evTail val (n + 1) := by
    unfold evTail
    rw [h10, encodeVarint_step hcont, bv_shr_shr, show 7 * n + 7 = 7 * (n + 1) by omega]
  have htake_len : ((encodeVarint val).take n).length = n := List.length_take_of_le (by omega)
  have heq' : encodeVarint val =
      ((encodeVarint val).take n ++ [(val >>> (7 * n)).truncate 8 ||| 0x80#8]) ++
        evTail val (n + 1) := by
    conv_lhs => rw [heq, htail]
    simp [List.append_assoc]
  have htake1 : (encodeVarint val).take (n + 1) =
      (encodeVarint val).take n ++ [(val >>> (7 * n)).truncate 8 ||| 0x80#8] := by
    conv_lhs => rw [heq']
    rw [List.take_left' (by simp [htake_len])]
  have hlen_rem : 1 ≤ (evTail val (n + 1)).length := rem_pos _ _
  have hlen_gt : n + 1 < (encodeVarint val).length := by
    have := congrArg List.length heq'
    simp [htake_len] at this; omega
  exact ⟨⟨by rw [htake1]; exact heq', hlen_gt⟩, htake1⟩

private theorem evAtByte_term {val : BitVec 64} {n : Nat} (hn : n ≤ 9)
    (hat : evAtByte val n) (hterm : (val >>> (7 * n)) < 0x80#64) :
    (encodeVarint val).length - 1 = n ∧
      evRetVal val = val >>> (7 * n) := by
  rcases hat with ⟨heq, hlt⟩
  have h10 : 10 - n = (9 - n) + 1 := by omega
  have htail : evTail val n = [(val >>> (7 * n)).truncate 8] := by
    unfold evTail; rw [h10, encodeVarint_term hterm]
  have heq' : encodeVarint val = (encodeVarint val).take n ++ [(val >>> (7 * n)).truncate 8] := by
    conv_lhs => rw [heq, htail]
  have htake_len : ((encodeVarint val).take n).length = n := List.length_take_of_le (by omega)
  have hlen : (encodeVarint val).length = n + 1 := by
    have := congrArg List.length heq'
    simp [htake_len] at this; exact this
  refine ⟨by omega, ?_⟩
  unfold evRetVal
  rw [heq', List.getLastD_concat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.lt_def] at hterm
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  change (val >>> (7 * n)).toNat < 128 at hterm
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem buf_set_step {val : BitVec 64} {bs tail : List (BitVec 8)} {n : Nat} {b : BitVec 8}
    (htail : tail.length = (encodeVarint val).length)
    (hlt : n < (encodeVarint val).length)
    (htake : (encodeVarint val).take (n + 1) = (encodeVarint val).take n ++ [b]) :
    (bs ++ (encodeVarint val).take n ++ tail.drop n).set (bs.length + n) b =
      bs ++ (encodeVarint val).take (n + 1) ++ tail.drop (n + 1) := by
  have hdrop : tail.drop n = tail[n]'(by omega) :: tail.drop (n + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have htake_len : ((encodeVarint val).take n).length = n := List.length_take_of_le (by omega)
  have hlen_l : (bs ++ (encodeVarint val).take n).length = bs.length + n := by
    simp [htake_len]
  rw [hdrop, List.set_append, ite_eq_right (by omega), hlen_l, Nat.sub_self, List.set_cons_zero, htake]
  simp [List.append_assoc]

private theorem buf_set_final {val : BitVec 64} {bs tail : List (BitVec 8)}
    (htail : tail.length = (encodeVarint val).length) :
    (bs ++ (encodeVarint val).take ((encodeVarint val).length - 1) ++
      tail.drop ((encodeVarint val).length - 1)).set
      (bs.length + ((encodeVarint val).length - 1)) ((evRetVal val).truncate 8) =
      bs ++ encodeVarint val := by
  have hpos := encodeVarint_len_pos val
  have hne : encodeVarint val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hb : (evRetVal val).truncate 8 = (encodeVarint val).getLastD 0#8 := by
    unfold evRetVal
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hlastD : (encodeVarint val).getLastD 0#8 = (encodeVarint val).getLast hne := by
    generalize encodeVarint val = l at hne ⊢
    cases l with
    | nil => exact absurd rfl hne
    | cons x xs =>
      induction xs generalizing x with
      | nil => rfl
      | cons y ys ih => exact ih y (by simp)
  have hfull : (encodeVarint val).take ((encodeVarint val).length - 1) ++
      [(encodeVarint val).getLastD 0#8] = encodeVarint val := by
    rw [hlastD, ← List.dropLast_eq_take]
    exact List.dropLast_append_getLast hne
  have hstep := buf_set_step (val := val) (bs := bs) (tail := tail)
    (n := (encodeVarint val).length - 1) (b := (encodeVarint val).getLastD 0#8) htail (by omega)
    (by rw [show (encodeVarint val).length - 1 + 1 = (encodeVarint val).length by omega,
            List.take_length, hfull])
  rw [hb, hstep, show (encodeVarint val).length - 1 + 1 = (encodeVarint val).length by omega,
      List.take_length, List.drop_of_length_le (by omega), List.append_nil]

private def evDeadBlocks : List Nat := [4, 8, 12, 16, 22, 23, 31, 32, 33, 34, 35, 38]

private def evHintsDead : Arm64AtomHints :=
  { protoEncodeVarint_hints with
    callees := []
    blocks := protoEncodeVarint_hints.blocks.mapIdx fun i b =>
      if evDeadBlocks.contains i then { b with dead := true } else b }

private def evFnDead : V4Fn :=
  { protoEncodeVarint_l1 with
    blocks := protoEncodeVarint_l1.blocks.mapIdx fun i b =>
      if evDeadBlocks.contains i then { params := b.params, ops := [], term := .unreachable } else b }

private theorem evAtom_ok :
    checkArm64Atom prostEncodeVarintVecAtom protoEncodeVarint_ccTable evHintsDead evFnDead = true := by
  decide +kernel

private theorem evFn_noTls : fnUsesTlsBase evFnDead = false := by
  decide

private theorem evLiveVeneers_ok (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded prostEncodeVarintVecAtom evHintsDead pl := by
  apply atomLiveVeneersLoaded_of_relocs
  intro r hr _ hlive
  have hall : prostEncodeVarintVecAtom.relocs.all (fun r =>
      !(evHintsDead.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  have hnot := List.all_eq_true.mp hall r hr
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hnot
  rcases hlive with ⟨b, hbmem, hbdead, hlo, hhi⟩
  exact False.elim ((hnot b hbmem) ⟨⟨hbdead, hlo⟩, hhi⟩)

private theorem evLowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (Arm64EnvCtx.empty (fun _ => 0#64) protoEncodeVarint_ccTable)
      protoEncodeVarint_cc 48 .sysv evFnDead :=
  arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit prostEncodeVarintVecAtom pl ctx
    protoEncodeVarint_ccTable protoEncodeVarint_cc evHintsDead evFnDead
    (Arm64EnvCtx.empty (fun _ => 0#64) protoEncodeVarint_ccTable)
    rfl (fun _ h => h) evFn_noTls hCode
    (Entails.trans (by sep_cancel : ctx ⊢ emp) (evLiveVeneers_ok pl)) evAtom_ok
    (fun _ _ _ _ hmem => nomatch hmem)

private def evM (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs tail : List (BitVec 8)) (n : Nat) : BufMem :=
  [ .init vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)),
    .init (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr),
    .init (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bs.length + n))),
    .init bufPtr .full (bs ++ (encodeVarint val).take n ++ tail.drop n) ]

private theorem ev_step_mem {val vecPtr bufPtr : BitVec 64} {cap : Nat} {bs tail : List (BitVec 8)}
    {n : Nat} {b b' : BitVec 8}
    (hfit : bs.length + (encodeVarint val).length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (htail : tail.length = (encodeVarint val).length)
    (hlt : n < (encodeVarint val).length) (hb : b = b')
    (htake : (encodeVarint val).take (n + 1) = (encodeVarint val).take n ++ [b']) :
    [ .init vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)),
      .init (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr),
      .init (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bs.length + n) + 1#64)),
      .init bufPtr .full ((bs ++ (encodeVarint val).take n ++ tail.drop n).set (bs.length + n) b) ] =
      evM val vecPtr bufPtr cap bs tail (n + 1) := by
  unfold evM
  rw [bv64_ofNat_add_one (by omega), hb, buf_set_step htail hlt htake, Nat.add_assoc]

private def evInv (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs tail : List (BitVec 8))
    (b : BlockId) (vs : List Val) (_rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  let vCap : Val := .int .w64 (BitVec.ofNat 64 cap)
  let vVec : Val := .int .w64 vecPtr
  let vBuf : Val := .int .w64 bufPtr
  let vVal : Val := .int .w64 val
  let vLen := fun n => Val.int .w64 (BitVec.ofNat 64 (bs.length + n))
  let vC := fun (x : BitVec 64) => Val.int .w64 (BitVec.zeroExtend 64 (x.truncate 32 ||| 0xffffff80#32))
  let vC32 := fun (sh : Nat) => Val.int .w64 (BitVec.zeroExtend 64 ((val.truncate 32 >>> sh) ||| 0xffffff80#32))
  let finLen := (encodeVarint val).length - 1
  match b with
  | 0  => k = 20 ∧ vs = [vVal, vVec] ∧ m = evM val vecPtr bufPtr cap bs tail 0
  | 1  => k = 19 ∧ vs = [vVal, vVec, vLen 0, vCap] ∧ m = evM val vecPtr bufPtr cap bs tail 0 ∧ ¬ val < 0x80#64
  | 2  => k = 18 ∧ vs = [vVal, vVec, vLen 0, vCap, vC val] ∧ m = evM val vecPtr bufPtr cap bs tail 0 ∧ ¬ val < 0x80#64
  | 3  => k = 2  ∧ vs = [vVal, vVec, vLen 1, vCap] ∧ m = evM val vecPtr bufPtr cap bs tail 1 ∧ evAtByte val 1 ∧ (val >>> 7) < 0x80#64
  | 5  => k = 17 ∧ vs = [vVal, vVec, vLen 1, vCap, vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 1 ∧ evAtByte val 1 ∧ ¬ (val >>> 7) < 0x80#64
  | 6  => k = 16 ∧ vs = [vVal, vVec, vLen 1, vCap, vBuf, vC32 7] ∧ m = evM val vecPtr bufPtr cap bs tail 1 ∧ evAtByte val 1 ∧ ¬ (val >>> 7) < 0x80#64
  | 7  => k = 2  ∧ vs = [vVal, vVec, vLen 2, vCap] ∧ m = evM val vecPtr bufPtr cap bs tail 2 ∧ evAtByte val 2 ∧ (val >>> 14) < 0x80#64
  | 9  => k = 15 ∧ vs = [vVal, vVec, vLen 2, vCap, vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 2 ∧ evAtByte val 2 ∧ ¬ (val >>> 14) < 0x80#64
  | 10 => k = 14 ∧ vs = [vVal, vVec, vLen 2, vC32 14, vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 2 ∧ evAtByte val 2 ∧ ¬ (val >>> 14) < 0x80#64
  | 11 => k = 2  ∧ vs = [vVal, vVec, vLen 3, vCap] ∧ m = evM val vecPtr bufPtr cap bs tail 3 ∧ evAtByte val 3 ∧ (val >>> 21) < 0x80#64
  | 13 => k = 13 ∧ vs = [vVal, vVec, vLen 3, vCap, .int .w64 (val >>> 28)] ∧ m = evM val vecPtr bufPtr cap bs tail 3 ∧ evAtByte val 3 ∧ ¬ (val >>> 21) < 0x80#64
  | 14 => k = 12 ∧ vs = [vVal, vVec, vLen 3, vCap, vC32 21, .int .w64 (val >>> 28)] ∧ m = evM val vecPtr bufPtr cap bs tail 3 ∧ evAtByte val 3 ∧ ¬ (val >>> 21) < 0x80#64
  | 15 => k = 2  ∧ vs = [vVec, vLen finLen, vCap, .int .w64 (evRetVal val)] ∧ m = evM val vecPtr bufPtr cap bs tail finLen
  | 17 => k = 11 ∧ vs = [vVal, vVec, vLen 4, vCap, vBuf, .int .w64 (val >>> 35), .int .w64 (val >>> 28)] ∧ m = evM val vecPtr bufPtr cap bs tail 4 ∧ evAtByte val 4 ∧ ¬ (val >>> 28) < 0x80#64
  | 18 => k = 10 ∧ vs = [vVal, vVec, vLen 4, vCap, vC (val >>> 28), vBuf, .int .w64 (val >>> 35)] ∧ m = evM val vecPtr bufPtr cap bs tail 4 ∧ evAtByte val 4 ∧ ¬ (val >>> 28) < 0x80#64
  | 19 => k = 2  ∧ vs = [vVec, vLen finLen, vCap, .int .w64 (evRetVal val)] ∧ m = evM val vecPtr bufPtr cap bs tail finLen
  | 20 => k = 1  ∧ vs = [.int .w64 (evRetVal val), vVec, vLen finLen, vCap] ∧ m = evM val vecPtr bufPtr cap bs tail finLen
  | 21 => k = 0  ∧ vs = [.int .w64 (evRetVal val), vVec, vLen finLen] ∧ m = evM val vecPtr bufPtr cap bs tail finLen
  | 24 => k = 9  ∧ vs = [vVal, vVec, vLen 5, vCap, vBuf, .int .w64 (val >>> 35), .int .w64 (val >>> 42)] ∧ m = evM val vecPtr bufPtr cap bs tail 5 ∧ evAtByte val 5 ∧ ¬ (val >>> 35) < 0x80#64
  | 25 => k = 8  ∧ vs = [vVal, vVec, vLen 5, vC (val >>> 35), vBuf, .int .w64 (val >>> 42)] ∧ m = evM val vecPtr bufPtr cap bs tail 5 ∧ evAtByte val 5 ∧ ¬ (val >>> 35) < 0x80#64
  | 26 => k = 7  ∧ vs = [vVal, vVec, vLen 6, vCap, .int .w64 (val >>> 49), .int .w64 (val >>> 42)] ∧ m = evM val vecPtr bufPtr cap bs tail 6 ∧ evAtByte val 6 ∧ ¬ (val >>> 42) < 0x80#64
  | 27 => k = 6  ∧ vs = [vVal, vVec, vLen 6, vCap, vC (val >>> 42), .int .w64 (val >>> 49)] ∧ m = evM val vecPtr bufPtr cap bs tail 6 ∧ evAtByte val 6 ∧ ¬ (val >>> 42) < 0x80#64
  | 28 => k = 5  ∧ vs = [vVal, vVec, vLen 7, vCap, .int .w64 (val >>> 56), .int .w64 (val >>> 49), vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 7 ∧ evAtByte val 7 ∧ ¬ (val >>> 49) < 0x80#64
  | 29 => k = 4  ∧ vs = [vVal, vVec, vLen 7, vCap, vC (val >>> 49), .int .w64 (val >>> 56), vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 7 ∧ evAtByte val 7 ∧ ¬ (val >>> 49) < 0x80#64
  | 30 => k = 2  ∧ vs = [vVec, vLen 8, vCap, .int .w64 (val >>> 56)] ∧ m = evM val vecPtr bufPtr cap bs tail 8 ∧ evAtByte val 8 ∧ (val >>> 56) < 0x80#64
  | 36 => k = 3  ∧ vs = [vVec, vLen 8, vCap, .int .w64 (val >>> 56), vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 8 ∧ evAtByte val 8 ∧ val.getLsbD 63 = true
  | 37 => k = 2  ∧ vs = [vVec, vLen 8, .int .w64 (val >>> 56), vBuf] ∧ m = evM val vecPtr bufPtr cap bs tail 8 ∧ evAtByte val 8 ∧ val.getLsbD 63 = true
  | _  => False

private theorem ev_bufReaches (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs tail : List (BitVec 8)) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hcap63 : cap < 2 ^ 63)
    (htail : tail.length = (encodeVarint val).length) :
    BufReaches (promoteFn evFnDead Mem2RegPlan.empty) (fun _ => 0#64) ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (evRetVal val)] nrs) ∧
        m' = evM val vecPtr bufPtr cap bs tail (encodeVarint val).length)
      0 [.int .w64 val, .int .w64 vecPtr] (initRegs Mem2RegPlan.empty)
      (evM val vecPtr bufPtr cap bs tail 0) := by
  have hpos := encodeVarint_len_pos val
  have hlen_buf : ∀ n, n ≤ (encodeVarint val).length →
      (bs ++ (encodeVarint val).take n ++ tail.drop n).length = bs.length + (encodeVarint val).length := by
    intro n hn; simp [List.length_take_of_le hn, htail]; omega
  have hw8 : ∀ n < (encodeVarint val).length, ∀ b : BitVec 8,
      (BufCell.init bufPtr .full (bs ++ (encodeVarint val).take n ++ tail.drop n)).write
        (bufPtr + BitVec.ofNat 64 (bs.length + n)) .w8 (.int .w8 b) =
        some [.init bufPtr .full ((bs ++ (encodeVarint val).take n ++ tail.drop n).set (bs.length + n) b)] :=
    fun n hn b => BufCell.write_init_w8 _ _ (bs.length + n) b
      (by rw [hlen_buf n (by omega)]; omega) (by rw [hlen_buf n (by omega)]; omega)
  have hstep : ∀ {n : Nat} {b b' : BitVec 8}, n < (encodeVarint val).length → b = b' →
      (encodeVarint val).take (n + 1) = (encodeVarint val).take n ++ [b'] →
      [ .init vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)),
        .init (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr),
        .init (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (bs.length + n) + 1#64)),
        .init bufPtr .full ((bs ++ (encodeVarint val).take n ++ tail.drop n).set (bs.length + n) b) ] =
        evM val vecPtr bufPtr cap bs tail (n + 1) :=
    fun hlt hb htake => ev_step_mem (vecPtr := vecPtr) (bufPtr := bufPtr) hfit hcap63 htail hlt hb htake
  have hlen1 : ∀ {n : Nat}, n < (encodeVarint val).length →
      BitVec.ofNat 64 (bs.length + n) + 1#64 = BitVec.ofNat 64 (bs.length + (n + 1)) :=
    fun hn => bv64_ofNat_add_one (by omega)
  refine BufReaches.of_cfgTable_blocks
    [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 36, 37]
    (evInv val vecPtr bufPtr cap bs tail) ?_ 0 (by decide) _ _ _ 20 ⟨rfl, rfl, rfl⟩
  v5_cfg_cases [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 36, 37]
  · -- block 0
    rcases hInv with ⟨rfl, rfl, rfl⟩
    buf_enter; buf_pure
    buf_load 2; · exact bufCell_read_u64 _ _ _
    buf_load 0; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_branch
    · rename_i hlt0
      obtain ⟨hfin, hret⟩ := evAtByte_term (n := 0) (by decide) (evAtByte_zero val)
        (not_ule_true_iff_lt.mp (by simpa [Bool.not_eq_true'] using hlt0))
      exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp [hfin, hret], by simp [hfin]⟩
    · rename_i hge0
      exact hJump 1 (by decide) _ _ _ 19 (by omega)
        ⟨rfl, rfl, rfl, ule_true_iff_not_lt.mp (by simpa [Bool.not_eq_true'] using hge0)⟩
  · -- block 1
    rcases hInv with ⟨rfl, rfl, rfl, hv0⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 2 (by decide) _ _ _ 18 (by omega) ⟨rfl, rfl, rfl, hv0⟩
  · -- block 2
    rcases hInv with ⟨rfl, rfl, rfl, hv0⟩
    obtain ⟨hat1, htake1⟩ := evAtByte_step (n := 0) (by decide) (evAtByte_zero val) hv0
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 3; · exact hw8 0 (by omega) _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm1 := hstep (n := 0) (b := BitVec.truncate 8 (BitVec.zeroExtend 64 (val.truncate 32 ||| 4294967168#32)))
      (b' := val.truncate 8 ||| 0x80#8) (by omega) (by simp) (by simpa using htake1)
    buf_branch
    · rename_i hge1
      exact hJump 5 (by decide) _ _ _ 17 (by omega) ⟨rfl, by rw [hlen1 (n := 0) (by omega)], hm1, hat1, (hs_4000_iff val).mp (ule_true_iff_not_lt.mp hge1)⟩
    · rename_i hlt1
      exact hJump 3 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 (n := 0) (by omega)], hm1, hat1, (shr7_lt_80_iff val).mpr (not_ule_true_iff_lt.mp hlt1)⟩
  · -- block 3
    rcases hInv with ⟨rfl, rfl, rfl, hat1, hv1⟩
    obtain ⟨hfin, hret⟩ := evAtByte_term (n := 1) (by decide) hat1 hv1
    buf_enter; buf_pure; exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp [hfin, hret], by simp [hfin]⟩
  · -- block 5
    rcases hInv with ⟨rfl, rfl, rfl, hat1, hv1⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat1.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 6 (by decide) _ _ _ 16 (by omega) ⟨rfl, by simp, rfl, hat1, hv1⟩
  · -- block 6
    rcases hInv with ⟨rfl, rfl, rfl, hat1, hv1⟩
    obtain ⟨hat2, htake2⟩ := evAtByte_step (n := 1) (by decide) hat1 hv1
    buf_enter; buf_pure; buf_store 3; · exact hw8 1 hat1.2 _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm2 := hstep hat1.2 (cont_byte_eq val 7 (by decide)) (by simpa using htake2)
    buf_branch
    · rename_i hge2
      exact hJump 9 (by decide) _ _ _ 15 (by omega) ⟨rfl, by rw [hlen1 hat1.2], hm2, hat2, (hs_200000_iff val).mp (ule_true_iff_not_lt.mp hge2)⟩
    · rename_i hlt2
      exact hJump 7 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat1.2], hm2, hat2, (shr14_lt_80_iff val).mpr (not_ule_true_iff_lt.mp hlt2)⟩
  · -- block 7
    rcases hInv with ⟨rfl, rfl, rfl, hat2, hv2⟩
    obtain ⟨hfin, hret⟩ := evAtByte_term (n := 2) (by decide) hat2 hv2
    buf_enter; buf_pure; exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp [hfin, hret], by simp [hfin]⟩
  · -- block 9
    rcases hInv with ⟨rfl, rfl, rfl, hat2, hv2⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat2.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 10 (by decide) _ _ _ 14 (by omega) ⟨rfl, by simp, rfl, hat2, hv2⟩
  · -- block 10
    rcases hInv with ⟨rfl, rfl, rfl, hat2, hv2⟩
    obtain ⟨hat3, htake3⟩ := evAtByte_step (n := 2) (by decide) hat2 hv2
    buf_enter; buf_pure; buf_store 3; · exact hw8 2 hat2.2 _
    buf_pure; buf_load 0; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm3 := hstep hat2.2 (cont_byte_eq val 14 (by decide)) (by simpa using htake3)
    buf_pure; buf_branch
    · rename_i hnz3
      exact hJump 13 (by decide) _ _ _ 13 (by omega) ⟨rfl, by rw [hlen1 hat2.2], hm3, hat3, mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (bne_iff_ne.mp hnz3)⟩
    · rename_i hz3
      exact hJump 11 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat2.2], hm3, hat3, (shr_lt_80_iff_next_zero val 21 (by decide)).mpr (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hz3))⟩
  · -- block 11
    rcases hInv with ⟨rfl, rfl, rfl, hat3, hv3⟩
    obtain ⟨hfin, hret⟩ := evAtByte_term (n := 3) (by decide) hat3 hv3
    buf_enter; buf_pure; exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp [hfin, hret], by simp [hfin]⟩
  · -- block 13
    rcases hInv with ⟨rfl, rfl, rfl, hat3, hv3⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat3.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 14 (by decide) _ _ _ 12 (by omega) ⟨rfl, by simp, rfl, hat3, hv3⟩
  · -- block 14
    rcases hInv with ⟨rfl, rfl, rfl, hat3, hv3⟩
    obtain ⟨hat4, htake4⟩ := evAtByte_step (n := 3) (by decide) hat3 hv3
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 3; · exact hw8 3 hat3.2 _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm4 := hstep hat3.2 (cont_byte_eq val 21 (by decide)) (by simpa using htake4)
    buf_pure; buf_branch
    · rename_i hnz4
      exact hJump 17 (by decide) _ _ _ 11 (by omega) ⟨rfl, by rw [hlen1 hat3.2], hm4, hat4, mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (bne_iff_ne.mp hnz4)⟩
    · rename_i hz4
      obtain ⟨hfin, hret⟩ := evAtByte_term (n := 4) (by decide) hat4 ((shr_lt_80_iff_next_zero val 28 (by decide)).mpr (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hz4)))
      exact hJump 15 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat3.2, hfin, hret], by rw [hfin]; exact hm4⟩
  · -- block 15
    rcases hInv with ⟨rfl, rfl, rfl⟩; buf_enter; buf_pure
    exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp, rfl⟩
  · -- block 17
    rcases hInv with ⟨rfl, rfl, rfl, hat4, hv4⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat4.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 18 (by decide) _ _ _ 10 (by omega) ⟨rfl, rfl, rfl, hat4, hv4⟩
  · -- block 18
    rcases hInv with ⟨rfl, rfl, rfl, hat4, hv4⟩
    obtain ⟨hat5, htake5⟩ := evAtByte_step (n := 4) (by decide) hat4 hv4
    buf_enter; buf_pure; buf_store 3; · exact hw8 4 hat4.2 _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm5 := hstep hat4.2 (cont_byte64_eq val 28) (by simpa using htake5)
    buf_pure; buf_branch
    · rename_i hnz5
      exact hJump 24 (by decide) _ _ _ 9 (by omega) ⟨rfl, by rw [hlen1 hat4.2], hm5, hat5, mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (bne_iff_ne.mp hnz5)⟩
    · rename_i hz5
      obtain ⟨hfin, hret⟩ := evAtByte_term (n := 5) (by decide) hat5 ((shr_lt_80_iff_next_zero val 35 (by decide)).mpr (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hz5)))
      exact hJump 19 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat4.2, hfin, hret], by rw [hfin]; exact hm5⟩
  · -- block 19
    rcases hInv with ⟨rfl, rfl, rfl⟩; buf_enter; buf_pure
    exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp, rfl⟩
  · -- block 20
    rcases hInv with ⟨rfl, rfl, rfl⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 21 (by decide) _ _ _ 0 (by omega) ⟨rfl, rfl, rfl⟩
  · -- block 21
    rcases hInv with ⟨rfl, rfl, rfl⟩
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 3; · exact hw8 ((encodeVarint val).length - 1) (by omega) _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_ret
    refine ⟨⟨_, rfl⟩, ?_⟩
    unfold evM
    simp only [ProofLib.Core.V5.BufMem.replaceAt_singleton_succ,
      ProofLib.Core.V5.BufMem.replaceAt_singleton_zero]
    rw [bv64_ofNat_add_one (by omega),
        show bs.length + ((encodeVarint val).length - 1) + 1 = bs.length + (encodeVarint val).length by omega,
        buf_set_final htail, List.take_length, List.drop_of_length_le (Nat.le_of_eq htail), List.append_nil]
  · -- block 24
    rcases hInv with ⟨rfl, rfl, rfl, hat5, hv5⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat5.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 25 (by decide) _ _ _ 8 (by omega) ⟨rfl, rfl, rfl, hat5, hv5⟩
  · -- block 25
    rcases hInv with ⟨rfl, rfl, rfl, hat5, hv5⟩
    obtain ⟨hat6, htake6⟩ := evAtByte_step (n := 5) (by decide) hat5 hv5
    buf_enter; buf_pure; buf_store 3; · exact hw8 5 hat5.2 _
    buf_pure; buf_load 0; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm6 := hstep hat5.2 (cont_byte64_eq val 35) (by simpa using htake6)
    buf_pure; buf_branch
    · rename_i hz6
      obtain ⟨hfin, hret⟩ := evAtByte_term (n := 6) (by decide) hat6 ((shr_lt_80_iff_next_zero val 42 (by decide)).mpr (beq_iff_eq.mp hz6))
      exact hJump 15 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat5.2, hfin, hret], by rw [hfin]; exact hm6⟩
    · rename_i hnz6
      exact hJump 26 (by decide) _ _ _ 7 (by omega) ⟨rfl, by rw [hlen1 hat5.2], hm6, hat6, mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hnz6))⟩
  · -- block 26
    rcases hInv with ⟨rfl, rfl, rfl, hat6, hv6⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat6.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 27 (by decide) _ _ _ 6 (by omega) ⟨rfl, rfl, rfl, hat6, hv6⟩
  · -- block 27
    rcases hInv with ⟨rfl, rfl, rfl, hat6, hv6⟩
    obtain ⟨hat7, htake7⟩ := evAtByte_step (n := 6) (by decide) hat6 hv6
    buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 3; · exact hw8 6 hat6.2 _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm7 := hstep hat6.2 (cont_byte64_eq val 42) (by simpa using htake7)
    buf_pure; buf_branch
    · rename_i hz7
      obtain ⟨hfin, hret⟩ := evAtByte_term (n := 7) (by decide) hat7 ((shr_lt_80_iff_next_zero val 49 (by decide)).mpr (beq_iff_eq.mp hz7))
      exact hJump 19 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat6.2, hfin, hret], by rw [hfin]; exact hm7⟩
    · rename_i hnz7
      exact hJump 28 (by decide) _ _ _ 5 (by omega) ⟨rfl, by rw [hlen1 hat6.2], hm7, hat7, mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hnz7))⟩
  · -- block 28
    rcases hInv with ⟨rfl, rfl, rfl, hat7, hv7⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat7.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 29 (by decide) _ _ _ 4 (by omega) ⟨rfl, rfl, rfl, hat7, hv7⟩
  · -- block 29
    rcases hInv with ⟨rfl, rfl, rfl, hat7, hv7⟩
    obtain ⟨hat8, htake8⟩ := evAtByte_step (n := 7) (by decide) hat7 hv7
    buf_enter; buf_pure; buf_store 3; · exact hw8 7 hat7.2 _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    have hm8 := hstep hat7.2 (cont_byte64_eq val 49) (by simpa using htake8)
    buf_pure; buf_branch
    · rename_i hnz8
      exact hJump 36 (by decide) _ _ _ 3 (by omega) ⟨rfl, by rw [hlen1 hat7.2], hm8, hat8, by rwa [and_msb_bne_zero_iff] at hnz8⟩
    · rename_i hz8
      exact hJump 30 (by decide) _ _ _ 2 (by omega) ⟨rfl, by rw [hlen1 hat7.2], hm8, hat8, (shr56_lt_80_iff_msb_false val).mpr (Bool.eq_false_iff.mpr (by rwa [and_msb_bne_zero_iff] at hz8))⟩
  · -- block 30
    rcases hInv with ⟨rfl, rfl, rfl, hat8, hv8⟩
    obtain ⟨hfin, hret⟩ := evAtByte_term (n := 8) (by decide) hat8 hv8
    buf_enter; buf_pure; exact hJump 20 (by decide) _ _ _ 1 (by omega) ⟨rfl, by simp [hfin, hret], by simp [hfin]⟩
  · -- block 36
    rcases hInv with ⟨rfl, rfl, rfl, hat8, hmsb⟩; buf_enter; buf_pure; buf_branch
    · rename_i hEq; rw [bv64_sub_ne_zero (by have := hat8.2; omega) hcap63] at hEq; exact Bool.noConfusion hEq
    · exact hJump 37 (by decide) _ _ _ 2 (by omega) ⟨rfl, rfl, rfl, hat8, hmsb⟩
  · -- block 37
    rcases hInv with ⟨rfl, rfl, rfl, hat8, hmsb⟩
    have hv8 : ¬ (val >>> 56) < 0x80#64 := fun h => by
      have := (shr56_lt_80_iff_msb_false val).mp h; rw [hmsb] at this; exact Bool.noConfusion this
    obtain ⟨hat9, htake9⟩ := evAtByte_step (n := 8) (by decide) hat8 hv8
    obtain ⟨hfin, hret⟩ := evAtByte_term (n := 9) (by decide) hat9 (by rw [shr63_of_msb_true val hmsb]; decide)
    rw [shr63_of_msb_true val hmsb] at hret
    buf_enter; buf_pure; buf_store 3; · exact hw8 8 hat8.2 _
    buf_pure; buf_load 0; · exact bufCell_read_u64 _ _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_br
    exact hJump 20 (by decide) _ _ _ 1 (by omega)
      ⟨rfl, by rw [hlen1 hat8.2, hfin, hret],
       by rw [hfin]; exact hstep hat8.2 (byte9_msb_true_eq val hmsb) (by simpa using htake9)⟩

private def evMatV4Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs tail : List (BitVec 8)) : V4CallSpec SepProp :=
  { cc := 0
    pre := fun args =>
      ⌜args = [.int .w64 val, .int .w64 vecPtr] ∧
        bs.length + (encodeVarint val).length ≤ cap ∧
        cap < 2 ^ 63 ∧ tail.length = (encodeVarint val).length⌝ ∗
      interpBufMem ProofLib.Arm64.V4.arm64V4Arch.logic (evM val vecPtr bufPtr cap bs tail 0)
    post := fun _ _ =>
      interpBufMem ProofLib.Arm64.V4.arm64V4Arch.logic
        (evM val vecPtr bufPtr cap bs tail (encodeVarint val).length) }

private theorem ev_mat_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs tail : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoEncodeVarint_cc 48
        (evMatV4Spec val vecPtr bufPtr cap bs tail)) .sysv := by
  refine abiCallOk_of_funcIR_buf_noTpidr (checkMem2Reg_empty evFnDead) rfl
    (evLowerSound hctx) (evMatV4Spec val vecPtr bufPtr cap bs tail) ?_
  intro args ab
  dsimp only [evMatV4Spec]
  refine pure_sepConj_elim_left ?_
  rintro ⟨rfl, hfit, hcap63, htail⟩
  exact bufWitness_intro (F := emp) (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
    (ev_bufReaches val vecPtr bufPtr cap bs tail ab hfit hcap63 htail)
    (by sep_perm) (by sep_perm)

/-- Core `CodeAtomLoaded` contract for `prostEncodeVarintVecAtom` (`P039`). -/
public theorem prost_encode_varint_cap_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [prostEncodeVarintCapSpec, VecU8CapOwn]
  apply reaches_pull_pure_4; intro ⟨hx0, hx1, hfit⟩
  apply reaches_pull_pure_4; intro ⟨hvec24, hlen_le, hcap_pos, hcap63, hbufNe, hbufBd⟩
  have hsplit := uninit_split_at bufPtr bs.length (encodeVarint val).length cap hfit hbufBd
  refine Reaches.mono_pre (by rw [hsplit]; sep_perm : _ ⊢
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (encodeVarint val).length ∗
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 48 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + (encodeVarint val).length))
        (cap - (bs.length + (encodeVarint val).length)))) ?_
  apply Reaches.materialize_uninit
  intro tail htailLen
  let F := ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + (encodeVarint val).length))
    (cap - (bs.length + (encodeVarint val).length))
  have hmat := AbiCallOk.def_iff.mp
    ((ev_mat_ok (onExit := onExit) val vecPtr bufPtr cap bs tail hctx).frame F)
    rb0 48 hsp (le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hmat)
  · dsimp only [AbiSpec.frame, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, evMatV4Spec, evM, F]
    simp only [Nat.add_zero, List.take_zero, List.drop_zero, List.append_nil,
      ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
    have hargs : readCallConvArgs protoEncodeVarint_cc rb0 = [.int .w64 val, .int .w64 vecPtr] := by
      simp [readCallConvArgs, protoEncodeVarint_cc, Arm64Loc.readMachineRegs,
        MachineRegs.readGpr, hx0, hx1]
    have hmerge := ptsTo_append_at bufPtr bs tail (by omega)
    dsimp only [ptsToU64]
    refine Entails.trans (by sep_rw [Entails.of_eq hmerge]; sep_perm : _ ⊢
      ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 48 ∗
        ((ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
          ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo bufPtr .full (bs ++ tail) ∗ emp) ∗ F)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hargs, hfit, hcap63, htailLen⟩ Entails.rfl)
  · intro pc'
    dsimp only [AbiSpec.frame, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, evMatV4Spec, evM, F]
    simp only [List.take_length, List.drop_of_length_le (Nat.le_of_eq htailLen), List.append_nil,
      ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    dsimp only [ptsToU64]
    rw [show (bs ++ encodeVarint val).length = bs.length + (encodeVarint val).length by simp]
    exact Entails.trans (by sep_perm)
      (pure_sepConj_intro_left ⟨hvec24, by omega, hcap_pos, hcap63, hbufNe, hbufBd⟩ Entails.rfl)

/-- `0-sorry` pre-reserved `prost::encoding::varint::encode_varint` (`prostEncodeVarintVecAtom`, `P039`)
under `ProtocolCodecsCoreNoTryFromCtx`. -/
public theorem prost_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    AbiCallOk onExit (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) :=
  prost_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
    (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel))

end LibsignalBinary.Proofs.Protocol.CodecsProst1
