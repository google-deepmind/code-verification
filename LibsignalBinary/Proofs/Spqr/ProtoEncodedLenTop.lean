/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf

/-!
# Mid-Level Composite `prost::Message::encoded_len` Proofs (`ProtoEncodedLenTop`)

Proves `0-sorry` `AbiCallOk` contracts (`prostEncodedLenSpec`) for `chain::Epoch::encoded_len`
(`encLenEpochAtom`, `stackNeed = 16`) and `Chain::encoded_len` (`encLenChainAtom`, `stackNeed = 96`)
in `GeneratedLean.SpqrAtoms` (`LibsignalBinary`),
plus shared callee-saved and
`Dfrac`-polymorphic niche-peek helpers used by `ProtoEncodedLen`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pure_sepConj_intro_left sepConj_emp sepConj_mono_left sepExists_sepConj_left sepExists_intro
  word32OfBytesLE_append_leBytes32_zero word32OfBytesLE_append_leBytes32_four word32OfBytesLE_leBytes32
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight word64OfBytesLE_leBytes64)
open Carbon.Pure (readSlice readSlice_zero_exact)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB ChainEpochPB ChainParamsPB ChainPB
  PolynomialEncoder PolynomialDecoder pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen u32VarintFieldEncodedLen u64VarintFieldEncodedLen
  i32VarintFieldEncodedLen bytesFieldEncodedLen epochDirectionPBEncodedLen
  optEpochDirectionPBFieldEncodedLen chainEpochPBEncodedLen chainEpochPBBodyEncodedLen
  chainLinksBodiesEncodedLen chainLinksFieldEncodedLen chainParamsPBEncodedLen
  optChainParamsPBFieldEncodedLen chainPBEncodedLen varintLen_bounds
  chainLinksBodiesEncodedLen_cons optChainParamsPBFieldEncodedLen_some
  chainEpochPBEncodedLen_eq_proto chainPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainPBOwn reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodePlacement ProtoEncodedLenCodeCtx
  encLenEpochAtom encLenChainAtom)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (encLenRetPost ubfm_lsr6
  hw_clz_lsr6_eq_varintLen u64_field_zero u64_field_nonzero u32_field_zero_eq u32_field_nonzero
  u32_field_ne_false_eq u32_field_ne_true bytes_field_zero bytes_field_nonzero msg_wrap_eq
  ofNat_add_comm_eq ofNat_add_eq ofNat_add2_sub_one cmn_one_ofNat_false
  ofNat_pos_eq_zero_false ofNat_pos_ne_zero_false subs_one_ne_cons_false adds_xzr_lo_false
  adds_ofNat_hs_false msg_wrap_ls_false reaches_congr_regs reaches_perm_congr)

/-! ## 1. Arithmetic, Callee-Saved, & `Dfrac`-Polymorphic Peek/Unpeek Helpers -/

theorem reaches_perm_rfl {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx R R' : SepProp}
    {r : MachineRegs} {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ R') post)
    (hperm : R ⊢ R') : Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post :=
  Reaches.mono_pre (by sep_frame; exact hperm) hk
theorem sp_sub_align16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (k : Nat) (hk : 16 * k < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 (16 * k)).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega
private theorem ite_cap_ne_zero {cap : Nat} (P : SepProp) (h : cap ≠ 0) : (if cap = 0 then emp else P) = P := by simp [h]
private theorem epoch_slice_cons {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} (p : BitVec 64)
    (e : ChainEpochPB) (es : List ChainEpochPB) :
    ChainEpochPBSliceOwn block p dq (e :: es) = (ChainEpochPBOwn block p dq e ∗ ChainEpochPBSliceOwn block (p + 0x70#64) dq es) := rfl
private theorem opt_dir_none {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} (p : BitVec 64) :
    OptEpochDirectionPBOwn block p dq none = (∃ₛ tail : List (BitVec 8), ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) := rfl
private theorem opt_dir_some {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} (p : BitVec 64) (d : EpochDirectionPB) :
    OptEpochDirectionPBOwn block p dq (some d) = EpochDirectionPBOwn block p dq d := rfl
private theorem trunc32_sext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp only [hi, show i < 64 by omega, ↓reduceIte]; rfl
private theorem i32_field_zero {v : BitVec 32} (h : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = true) :
    BitVec.ofNat 64 (i32VarintFieldEncodedLen v) = 0#64 := by
  rw [trunc32_sext64] at h; have hv : v = 0#32 := by simpa using h
  subst hv; rfl
private theorem i32_field_nonzero {v : BitVec 32} (h : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  rw [trunc32_sext64] at h; have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.signExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]; simp only [i32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem u32_maxjump_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 3#64 =
      BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.zeroExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]; simp only [u32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem bytes_ne_true {bs : List (BitVec 8)} (h : (BitVec.ofNat 64 bs.length != 0#64) = true) :
    BitVec.ofNat 64 bs.length + ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs) :=
  bytes_field_nonzero (Bool.eq_false_iff.mpr (by simpa using h))
private theorem u32_field_zero_nat {v : BitVec 32} (h : (v == 0#32) = true) : u32VarintFieldEncodedLen v = 0 := by
  have hv : v = 0#32 := by simpa using h
  subst hv; rfl
private theorem bytes_eq_zero_nat {bs : List (BitVec 8)} (hlen : bs.length < 2 ^ 63) (h : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    bytesFieldEncodedLen bs = 0 := by
  have hnat := congrArg BitVec.toNat (by simpa using h : BitVec.ofNat 64 bs.length = 0#64)
  simp only [BitVec.toNat_ofNat] at hnat; have h0 : bs.length = 0 := by omega
  simp [bytesFieldEncodedLen, List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0)]
private theorem bytes_ne_zero_nat {bs : List (BitVec 8)} (hlen : bs.length < 2 ^ 63) (h : (BitVec.ofNat 64 bs.length != 0#64) = false) :
    bytesFieldEncodedLen bs = 0 := bytes_eq_zero_nat hlen (by simpa using h)
private theorem bv_eq_zero_of_beq {v : BitVec 64} (h : (v == 0#64) = true) : v = 0#64 := by simpa using h
private theorem bv_eq_zero_of_bne_false {v : BitVec 64} (h : (v != 0#64) = false) : v = 0#64 := by simpa using h
private theorem u64_zero_of_beq {v : BitVec 64} (h : (v == 0#64) = true) : 0#64 = BitVec.ofNat 64 (u64VarintFieldEncodedLen v) := by
  rw [← bv_eq_zero_of_beq h]; exact u64_field_zero h
private theorem u64_zero_of_bne_false {v : BitVec 64} (h : (v != 0#64) = false) : 0#64 = BitVec.ofNat 64 (u64VarintFieldEncodedLen v) :=
  u64_zero_of_beq (by simpa using h)
private theorem u64_ne_true {v : BitVec 64} (h : (v != 0#64) = true) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u64VarintFieldEncodedLen v) := u64_field_nonzero (Bool.eq_false_iff.mpr (by simpa using h))
theorem msg_wrap_hi_false {inner : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 inner) + inner < 2 ^ 64)
    (h : decide (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) <
      BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64) = false) : False := by
  simp only [decide_eq_false_iff_not, msg_wrap_eq, BitVec.lt_def, BitVec.toNat_ofNat] at h
  have := (varintLen_bounds (BitVec.ofNat 64 inner)).2; omega
private theorem epoch_body_step (inner : Nat) :
    BitVec.ofNat 64 inner + ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 inner ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 inner ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner) + inner) := by rw [hw_clz_lsr6_eq_varintLen, ofNat_add_comm_eq]
theorem cmn_one_ne_false {cap : Nat} (hcap : cap < 2 ^ 63) (h : (BitVec.ofNat 64 cap + 1#64 != 0#64) = false) : False :=
  cmn_one_ofNat_false hcap (by simpa using h)

private abbrev CsFrom25 (rb r : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb with sp := r.sp, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23, x24 := r.x24, x25 := r.x25, x29 := r.x29 } r
private theorem cs25_step {rb r1 r2 : MachineRegs} (h1 : CsFrom25 rb r1) (h2 : CsFrom25 r1 r2 := by exact {}) : CsFrom25 rb r2 := by
  cases h1; cases h2; constructor <;> simp_all
private theorem cs25_after_call {rb r1 rMid rRet r2 : MachineRegs} (h1 : CsFrom25 rb r1) (hcall : CalleeSavedPreserved rMid rRet)
    (hmid : CsFrom25 r1 rMid := by exact {})
    (h2 : CalleeSavedPreserved { r1 with sp := r2.sp, x19 := r2.x19, x20 := r2.x20, x21 := r2.x21, x22 := r2.x22, x23 := r2.x23, x24 := r2.x24, x25 := r2.x25, x29 := r2.x29, simd := rRet.simd } r2 := by exact {}) :
    CsFrom25 rb r2 := by cases h1; cases hmid; cases hcall; cases h2; constructor <;> simp_all
private theorem reaches_unpeek {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Whole Word Rest Frame : SepProp}
    {post : BitVec 64 → SepProp} (hrepack : (Word ∗ Rest) ⊢ Whole) (hperm : P ⊢ (Word ∗ Rest) ∗ Frame)
    (hk : Reaches onExit pc (Whole ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left Frame hrepack)) hk
structure SepElim (Q : SepProp → Prop) : Prop where
  mono : ∀ {A B}, (A ⊢ B) → Q B → Q A
  ex : ∀ {α : Type} {Φ : α → SepProp}, (∀ x, Q (Φ x)) → Q (∃ₛ x, Φ x)
  pure : ∀ {φ : Prop} {P : SepProp}, (φ → Q P) → Q (⌜φ⌝ ∗ P)

theorem peek_byteVec {Q : SepProp → Prop} (hQ : SepElim Q) {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p dq bs) →
      Q (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame)) : Q P := by
  refine hQ.mono hperm ?_; dsimp only [SpqrByteVecOwn]
  rw [sepExists_sepConj_left]; refine hQ.ex fun cap => ?_
  rw [sepExists_sepConj_left]; refine hQ.ex fun bufPtr => ?_
  rw [Carbon.sepConj_assoc]; refine hQ.pure fun hpure => ?_
  let tailOwn : SepProp := ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr dq bs ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
  refine hQ.mono (by dsimp only [tailOwn]; sep_perm) (hk cap tailOwn (by omega) ?_)
  dsimp only [SpqrByteVecOwn, tailOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hpure (by sep_perm)

private theorem peek_nestedVec {Q : SepProp → Prop} (hQ : SepElim Q) {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8)))
    (hperm : P ⊢ SpqrNestedByteVecOwn block p dq vecs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrNestedByteVecOwn block p dq vecs) →
      Q (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame)) : Q P := by
  refine hQ.mono hperm ?_; dsimp only [SpqrNestedByteVecOwn]
  rw [sepExists_sepConj_left]; refine hQ.ex fun cap => ?_
  rw [sepExists_sepConj_left]; refine hQ.ex fun bufPtr => ?_
  rw [Carbon.sepConj_assoc]; refine hQ.pure fun hpure => ?_
  let tailOwn : SepProp := ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr dq vecs ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24) else emp)
  refine hQ.mono (by dsimp only [tailOwn]; sep_perm) (hk cap tailOwn (by omega) ?_)
  dsimp only [SpqrNestedByteVecOwn, tailOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hpure (by sep_perm)

theorem peek_polyEncoder {Q : SepProp → Prop} (hQ : SepElim Q) {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder)
    (hperm : P ⊢ PolynomialEncoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb) →
      Q (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame)) : Q P := by
  refine hQ.mono hperm ?_; dsimp only [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
  rw [sepExists_sepConj_left]; refine hQ.ex fun pad => ?_
  rw [Carbon.sepConj_assoc]; refine hQ.pure fun hp => ?_
  refine peek_nestedVec hQ p dq (pbToProtoPolyEncoder pb).pts (by sep_frame; exact Entails.rfl)
    fun cap vrest hcap hvrep => ?_
  let rest : SepProp := vrest ∗ SpqrNestedByteVecOwn block (p + 0x18#64) dq (pbToProtoPolyEncoder pb).polys ∗
    ptsToU32 (p + 0x30#64) dq (pbToProtoPolyEncoder pb).idx ∗ ptsTo (p + 0x34#64) dq pad
  refine hQ.mono (by dsimp only [rest]; sep_perm) (hk cap rest hcap ?_)
  dsimp only [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn, rest]
  refine Entails.trans ?_ (sepExists_intro _ pad); refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)

theorem peek_polyDecoder {Q : SepProp → Prop} (hQ : SepElim Q) {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder)
    (hperm : P ⊢ PolynomialDecoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb) →
      Q (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame)) : Q P := by
  refine hQ.mono hperm ?_; dsimp only [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn]
  rw [sepExists_sepConj_left]; refine hQ.ex fun pad => ?_
  rw [Carbon.sepConj_assoc]; refine hQ.pure fun hp => ?_
  refine peek_nestedVec hQ p dq (pbToProtoPolyDecoder pb).pts (by sep_frame; exact Entails.rfl)
    fun cap vrest hcap hvrep => ?_
  let rest : SepProp := vrest ∗ ptsToU32 (p + 0x18#64) dq (pbToProtoPolyDecoder pb).ptsNeeded ∗
    ptsToU32 (p + 0x1c#64) dq (pbToProtoPolyDecoder pb).polys ∗
    ptsToU8 (p + 0x20#64) dq (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) ∗ ptsTo (p + 0x21#64) dq pad
  refine hQ.mono (by dsimp only [rest]; sep_perm) (hk cap rest hcap ?_)
  dsimp only [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, rest]
  refine Entails.trans ?_ (sepExists_intro _ pad); refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)

theorem reaches_peek_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) {post : BitVec 64 → SepProp} (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p dq bs) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  peek_byteVec ⟨Reaches.mono_pre, Reaches.exists_left, Reaches.pure_left⟩ p dq bs hperm hk

theorem reaches_peek_polyEncoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac)
    (pb : PolynomialEncoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolynomialEncoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  peek_polyEncoder ⟨Reaches.mono_pre, Reaches.exists_left, Reaches.pure_left⟩ p dq pb hperm hk

theorem reaches_peek_polyDecoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac)
    (pb : PolynomialDecoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolynomialDecoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  peek_polyDecoder ⟨Reaches.mono_pre, Reaches.exists_left, Reaches.pure_left⟩ p dq pb hperm hk

/-! ## 2. `chain::Epoch::encoded_len` (`encLenEpochAtom`, `stackNeed = 16`) -/

set_option hygiene false in
local macro "epoch_dir_branches" hJoin:ident "," joinOff:num : tactic => `(tactic| (
  sym_branch hctr <;> sym_steps <;> sym_branch hnext
  · sym_steps; sym_branch hprev
    · exact reaches_perm_congr ($hJoin _ _) (by rw [u32_field_zero_nat hctr, Nat.zero_add, bytes_eq_zero_nat (by omega) hprev, bv_eq_zero_of_beq hprev, bytes_ne_true hnext]; try rfl) (by sep_perm)
    · sym_steps to $joinOff; exact reaches_perm_congr ($hJoin _ _) (by rw [u32_field_zero_nat hctr, Nat.zero_add, bytes_ne_true hnext, bytes_field_nonzero hprev]; try rfl) (by sep_perm)
  · sym_steps; sym_branch hprev
    · sym_steps to $joinOff; exact reaches_perm_congr ($hJoin _ _) (by rw [u32_field_zero_nat hctr, bytes_ne_zero_nat (by omega) hnext, bytes_ne_true hprev]; try rfl) (by sep_perm)
    · sym_steps to $joinOff; exact reaches_perm_congr ($hJoin _ _) (by rw [u32_field_zero_nat hctr, bytes_ne_zero_nat (by omega) hnext, bytes_ne_zero_nat (by omega) hprev, bv_eq_zero_of_bne_false hprev]; try rfl) (by sep_perm)
  · sym_steps; sym_branch hprev
    · sym_steps to $joinOff; exact reaches_perm_congr ($hJoin _ _) (by rw [bytes_eq_zero_nat (by omega) hnext, Nat.add_zero]; simp only [ubfm_lsr6, u32_field_nonzero hctr, bytes_ne_true hprev]; try rfl) (by sep_perm)
    · sym_steps to $joinOff; exact reaches_perm_congr ($hJoin _ _) (by rw [bytes_eq_zero_nat (by omega) hnext, Nat.add_zero, bytes_ne_zero_nat (by omega) hprev, bv_eq_zero_of_bne_false hprev]; simp only [ubfm_lsr6, u32_field_nonzero hctr]; try rfl) (by sep_perm)
  · sym_steps; sym_branch hprev
    · exact reaches_perm_congr ($hJoin _ _) (by rw [bytes_eq_zero_nat (by omega) hprev, bv_eq_zero_of_beq hprev]; simp only [ubfm_lsr6, u32_field_nonzero hctr, bytes_field_nonzero hnext, ofNat_add_comm_eq]; try rfl) (by sep_perm)
    · sym_steps to $joinOff; exact reaches_perm_congr ($hJoin _ _) (by simp only [ubfm_lsr6, u32_field_nonzero hctr, bytes_field_nonzero hnext, bytes_field_nonzero hprev, ofNat_add_comm_eq]; try rfl) (by sep_perm)))

private theorem step_epoch_send_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (rb : MachineRegs)
    (dq : Dfrac) (ds : EpochDirectionPB) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encLenEpochAtom pl)
    (hfit_s : optEpochDirectionPBFieldEncodedLen (some ds) < 2 ^ 63)
    (hk : ∀ (y9 y10 : BitVec 64) (pst : PState),
      Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0xb4#64)
        (ctx ∗ regsOwn { rb with
          x8 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen (some ds)),
          x9 := y9, x10 := y10, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
          OptEpochDirectionPBOwn block rb.x0 dq (some ds) ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x08#64)
      (ctx ∗ regsOwn { rb with x29 := rb.sp - 16#64, sp := rb.sp - 16#64 } ∗
        OptEpochDirectionPBOwn block rb.x0 dq (some ds) ∗ rest) post := by
  rw [opt_dir_some rb.x0]; sym_open_inv [EpochDirectionPBOwn, SpqrByteVecOwn]
  sym_steps; sym_branch hsn
  · exact False.elim (cmn_one_ofNat_false ‹cap < 2 ^ 63› hsn)
  · sym_steps; sym_frame_keep [rb.x0 + 16#64, rb.x0 + 24#64 + 16#64] as dsFrame
    suffices h84 : ∀ (y10 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x84#64)
        (ctx ∗ regsOwn { rb with
          x8 := BitVec.ofNat 64 (u32VarintFieldEncodedLen ds.ctr + bytesFieldEncodedLen ds.next),
          x9 := BitVec.ofNat 64 (bytesFieldEncodedLen ds.prev), x10 := y10,
          x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
          ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 ds.next.length) ∗
          ptsToU64 (rb.x0 + 24#64 + 16#64) dq (BitVec.ofNat 64 ds.prev.length) ∗ dsFrame) post by
      epoch_dir_branches h84, 0x84
    intro y10_84 pst_84
    dsimp only [optEpochDirectionPBFieldEncodedLen, epochDirectionPBEncodedLen] at hfit_s
    have hb_ds := (varintLen_bounds (BitVec.ofNat 64 (epochDirectionPBEncodedLen ds))).1
    sym_steps; sym_branch hbr_88
    · exact False.elim (adds_ofNat_hs_false (by omega) hbr_88)
    · refine reaches_congr_regs (r2 := { rb with
          x8 := BitVec.ofNat 64 (epochDirectionPBEncodedLen ds),
          x9 := BitVec.ofNat 64 (bytesFieldEncodedLen ds.prev), x10 := y10_84,
          x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
        (by dsimp only [epochDirectionPBEncodedLen]; rw [ofNat_add_comm_eq]) ?_
      sym_steps; sym_branch hbr_b0
      · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hbr_b0
        exact False.elim (msg_wrap_ls_false (by dsimp only [epochDirectionPBEncodedLen]; omega) hbr_b0)
      · dsimp only [dsFrame]
        exact reaches_perm_congr (hk _ y10_84 _)
          (by dsimp only [optEpochDirectionPBFieldEncodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq])
          (by rw [opt_dir_some rb.x0]; sym_pack_post unfold [EpochDirectionPBOwn, SpqrByteVecOwn] [pad, cap, bufPtr, cap_1, bufPtr_1])

private theorem off_56_48 (p : BitVec 64) : p + 0x38#64 + 0x30#64 = p + 104#64 := by rw [BitVec.add_assoc]; rfl
private theorem off_56_16 (p : BitVec 64) : p + 0x38#64 + 16#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
private theorem off_56_24_16 (p : BitVec 64) : p + 0x38#64 + 0x18#64 + 16#64 = p + 96#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; rfl

set_option maxHeartbeats 350000 in
private theorem step_epoch_recv_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (rb : MachineRegs)
    (dq : Dfrac) (sLen : Nat) (dr : EpochDirectionPB) (y9 y10 : BitVec 64) (pst : PState)
    (rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encLenEpochAtom pl)
    (hfit : sLen + optEpochDirectionPBFieldEncodedLen (some dr) < 2 ^ 63)
    (hk : ∀ (rMid : MachineRegs),
      rMid = { rb with
        x0 := BitVec.ofNat 64 (sLen + optEpochDirectionPBFieldEncodedLen (some dr)),
        x8 := BitVec.ofNat 64 sLen, x9 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen (some dr)),
        x10 := BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (epochDirectionPBEncodedLen dr))),
        x11 := rMid.x11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := rMid.pstate } →
      Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x168#64)
        (ctx ∗ regsOwn rMid ∗ EpochDirectionPBOwn block (rb.x0 + 0x38#64) dq dr ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0xc0#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 sLen, x9 := y9, x10 := y10,
        x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
        EpochDirectionPBOwn block (rb.x0 + 0x38#64) dq dr ∗ rest) post := by
  sym_open_inv [EpochDirectionPBOwn, SpqrByteVecOwn]
  rw [off_56_48 rb.x0, off_56_16 rb.x0, off_56_24_16 rb.x0]; sym_steps
  sym_frame_keep [rb.x0 + 72#64, rb.x0 + 96#64] as drFrame
  suffices h130 : ∀ (z11 : BitVec 64) (pst' : PState), Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x130#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 sLen,
        x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen dr.ctr + bytesFieldEncodedLen dr.next),
        x10 := BitVec.ofNat 64 (bytesFieldEncodedLen dr.prev), x11 := z11,
        x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst' } ∗
        ptsToU64 (rb.x0 + 72#64) dq (BitVec.ofNat 64 dr.next.length) ∗
        ptsToU64 (rb.x0 + 96#64) dq (BitVec.ofNat 64 dr.prev.length) ∗ drFrame) post by
    epoch_dir_branches h130, 0x130
  intro z11 pst'; have hfit_dr := hfit
  dsimp only [optEpochDirectionPBFieldEncodedLen, epochDirectionPBEncodedLen] at hfit_dr
  have hb_dr := (varintLen_bounds (BitVec.ofNat 64 (epochDirectionPBEncodedLen dr))).1
  sym_steps; sym_branch hbr_134
  · exact False.elim (adds_ofNat_hs_false (by omega) hbr_134)
  · refine reaches_congr_regs (r2 := { rb with
        x8 := BitVec.ofNat 64 sLen, x9 := BitVec.ofNat 64 (epochDirectionPBEncodedLen dr),
        x10 := BitVec.ofNat 64 (bytesFieldEncodedLen dr.prev), x11 := z11,
        x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
      (by dsimp only [epochDirectionPBEncodedLen]; rw [ofNat_add_comm_eq]) ?_
    sym_steps; sym_branch hbr_15c
    · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hbr_15c
      exact False.elim (msg_wrap_ls_false (by dsimp only [epochDirectionPBEncodedLen]; omega) hbr_15c)
    · refine reaches_congr_regs (r2 := { rb with
          x8 := BitVec.ofNat 64 sLen, x9 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen (some dr)),
          x10 := BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (epochDirectionPBEncodedLen dr))),
          x11 := z11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
        (by dsimp only [optEpochDirectionPBFieldEncodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq]) ?_
      sym_steps; sym_branch hbr_164
      · exact False.elim (adds_ofNat_hs_false (by omega) hbr_164)
      · dsimp only [drFrame]
        exact reaches_perm_congr (hk _ rfl) (by rw [ofNat_add_comm_eq])
          (by rw [← off_56_48 rb.x0, ← off_56_16 rb.x0, ← off_56_24_16 rb.x0]; sym_pack_post unfold [EpochDirectionPBOwn, SpqrByteVecOwn] [pad, cap, bufPtr, cap_1, bufPtr_1])

theorem enc_len_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ep : ChainEpochPB) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenEpochAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainEpochPBOwn block selfPtr dq ep)
        (ChainEpochPB.encodedLen ep) 16) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenEpochAtom pl :=
    Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc := chainEpochPBEncodedLen_eq_proto ep
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc] at hfit ⊢
  let ⟨send, recv⟩ := ep
  let retPost := encLenRetPost rb (ChainEpochPBOwn block rb.x0 dq ⟨send, recv⟩)
    (chainEpochPBEncodedLen ⟨send, recv⟩) 16
  change Reaches onExit _ _ retPost
  sym_open_inv ChainEpochPBOwn as ⟨h70⟩; dsimp only; sym_stack_alloc 16; sym_steps to 0x8
  sym_frame_keep [OptEpochDirectionPBOwn] as epStFrame
  cases recv with
  | none =>
    rw [opt_dir_none (rb.x0 + 0x38#64)]; sym_open_inv as ⟨tail_r, hr38, htr⟩
    sym_frame_keep [OptEpochDirectionPBOwn, ptsToU64] as recvNoneRest
    suffices h180 : ∀ (y9 y10 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x180#64)
        (ctx ∗ regsOwn { rb with
          x8 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen send),
          x9 := y9, x10 := y10, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
          OptEpochDirectionPBOwn block rb.x0 dq send ∗
          ptsToU64 (rb.x0 + 56#64) dq vecNoneNicheWord ∗ recvNoneRest) retPost by
      cases send with
      | none =>
        rw [opt_dir_none rb.x0]; sym_open_inv; sym_steps to 0x180
        exact reaches_perm_congr (h180 _ rb.x10 _) (by rfl)
          (by rw [opt_dir_none rb.x0]; sym_pack_post [tail])
      | some ds =>
        refine reaches_perm_congr
          (step_epoch_send_some block rb dq ds (ptsToU64 (rb.x0 + 56#64) dq vecNoneNicheWord ∗ recvNoneRest) hcode
            (by dsimp only [chainEpochPBEncodedLen] at hfit; omega) fun y9_b4 y10_b4 pst_b4 => ?_) (by rfl) (by sep_perm)
        sym_steps to 0x180; exact reaches_perm_congr (h180 _ y10_b4 _) (by rfl) (by sep_perm)
    intro y9 y10 pst; dsimp only [recvNoneRest, epStFrame]; sym_steps; sym_branch hbr_184
    · refine reaches_congr_regs (r2 := { rb with
          x0 := BitVec.ofNat 64 (chainEpochPBEncodedLen ⟨send, none⟩),
          x8 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen send),
          x9 := y9, x10 := y10, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := _ })
        (by dsimp only [chainEpochPBEncodedLen, optEpochDirectionPBFieldEncodedLen]; rw [Nat.add_zero]) ?_
      dsimp only [retPost]; unfold encLenRetPost; sym_steps; sym_stack_free; sym_ret
      dsimp only [ChainEpochPBOwn]; rw [opt_dir_none (rb.x0 + 0x38#64)]; sym_pack_post [tail_r]
    · exact False.elim (adds_xzr_lo_false hbr_184)
  | some dr =>
    rw [opt_dir_some (rb.x0 + 0x38#64)]; dsimp only [EpochDirectionPBOwn]
    sym_open_inv as ⟨pad_r, hr_sz, hpad_r⟩
    refine reaches_peek_byteVec (rb.x0 + 56#64) dq dr.next (by sep_frame; exact Entails.rfl)
      fun cap_rn rest_rn hrn_lt hrep_rn => ?_
    sym_frame_keep [OptEpochDirectionPBOwn, ptsToU64] as recvSomeRest
    suffices hc0 : ∀ (y9 y10 : BitVec 64) (pst : PState), Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0xc0#64)
        (ctx ∗ regsOwn { rb with
          x8 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen send), x9 := y9, x10 := y10,
          x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst } ∗
          OptEpochDirectionPBOwn block rb.x0 dq send ∗
          ptsToU64 (rb.x0 + 56#64) dq (BitVec.ofNat 64 cap_rn) ∗ recvSomeRest) retPost by
      cases send with
      | none =>
        rw [opt_dir_none rb.x0]; sym_open_inv; sym_steps; sym_branch hbr_17c
        · exact reaches_perm_congr (hc0 _ rb.x10 _) (by rfl) (by rw [opt_dir_none rb.x0]; sym_pack_post [tail])
        · exact False.elim (cmn_one_ne_false hrn_lt hbr_17c)
      | some ds =>
        refine reaches_perm_congr
          (step_epoch_send_some block rb dq ds (ptsToU64 (rb.x0 + 56#64) dq (BitVec.ofNat 64 cap_rn) ∗ recvSomeRest) hcode
            (by dsimp only [chainEpochPBEncodedLen] at hfit; omega) fun y9_b4 y10_b4 pst_b4 => ?_) (by rfl) (by sep_perm)
        sym_steps; sym_branch hbr_bc
        · exact False.elim (cmn_one_ofNat_false hrn_lt hbr_bc)
        · exact reaches_perm_congr (hc0 _ y10_b4 _) (by rfl) (by sep_perm)
    intro y9 y10 pst; dsimp only [recvSomeRest]
    refine reaches_unpeek hrep_rn (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ EpochDirectionPBOwn block (rb.x0 + 0x38#64) dq dr ∗
      (OptEpochDirectionPBOwn block rb.x0 dq send ∗ epStFrame)) (by dsimp only [EpochDirectionPBOwn]; sym_pack_post [pad_r]) ?_
    refine step_epoch_recv_some block rb dq (optEpochDirectionPBFieldEncodedLen send) dr y9 y10 pst
      (OptEpochDirectionPBOwn block rb.x0 dq send ∗ epStFrame) hcode
      (by dsimp only [chainEpochPBEncodedLen] at hfit; exact hfit) fun rMid hrMid => ?_
    (conv in regsOwn rMid => rw [hrMid])
    dsimp only [epStFrame, retPost]; unfold encLenRetPost; sym_steps; sym_stack_free; sym_ret
    dsimp only [ChainEpochPBOwn]; rw [opt_dir_some (rb.x0 + 0x38#64)]; sym_pack_post []

/-! ## 3. `Chain::encoded_len` (`encLenChainAtom`, `stackNeed = 96`) -/

private theorem chain_links_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {post : BitVec 64 → SepProp} (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (selfPtr v21 v22 v23 : BitVec 64) (hpl : ProtoEncodePlacement pl)
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) (e : ChainEpochPB) (es : List ChainEpochPB)
    (curPtr : BitVec 64) (acc : Nat) (rest : SepProp) (rCur : MachineRegs)
    (hs : CsFrom25 rb rCur) (hsp_cur : rCur.sp = rb.sp - 80#64)
    (hx19 : rCur.x19 = selfPtr) (hx20 : rCur.x20 = curPtr) (hx21 : rCur.x21 = v21)
    (hx22 : rCur.x22 = v22) (hx23 : rCur.x23 = v23) (hx24 : rCur.x24 = BitVec.ofNat 64 acc)
    (hx25 : rCur.x25 = BitVec.ofNat 64 (e :: es).length) (hlen_lt : (e :: es).length < 2 ^ 64)
    (hfit : acc + chainLinksBodiesEncodedLen (e :: es) < 2 ^ 63)
    (hk : ∀ rOut : MachineRegs, CsFrom25 rb rOut → rOut.sp = rb.sp - 80#64 →
      rOut.x19 = selfPtr → rOut.x21 = v21 → rOut.x22 = v22 → rOut.x23 = v23 →
      rOut.x24 = BitVec.ofNat 64 (acc + chainLinksBodiesEncodedLen (e :: es)) →
      Reaches onExit (pl.atomAddr encLenChainAtom.id + 0xb0#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb.sp - 80#64) 16 ∗
          ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x78#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow (rb.sp - 80#64) 16 ∗
        ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl :=
    Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have hven := hpl.ven_enc_len_chain; have _ : (rb.sp - 80#64).toNat % 16 = 0 := sp_sub_align16 hsp 5
  revert curPtr acc rest rCur hs hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 hlen_lt hfit hk
  induction es generalizing e with
  | nil =>
    intro curPtr acc rest rCur hs hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 _ hfit hk
    rw [chainLinksBodiesEncodedLen_cons] at hfit hk
    simp only [chainLinksBodiesEncodedLen, List.foldl_nil, Nat.add_zero] at hfit hk
    have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by
      rw [chainEpochPBEncodedLen_eq_proto]; dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega
    have hr : rCur = { rCur with
        sp := rb.sp - 80#64, x19 := selfPtr, x20 := curPtr, x21 := v21,
        x22 := v22, x23 := v23, x24 := BitVec.ofNat 64 acc, x25 := 1#64 } := by
      simp only [List.length_singleton] at hx25
      cases rCur; dsimp at hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25
      subst hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
    (conv in regsOwn rCur => rw [hr]); dsimp only [ChainEpochPBSliceOwn]
    sym_steps; sym_call (enc_len_epoch_ok block curPtr dq e hctx)
    sym_open_inv as ⟨hx0_ret⟩; (conv in regsOwn _ => rw [hx0_ret, chainEpochPBEncodedLen_eq_proto e])
    sym_steps; sym_branch hbr_98
    · rw [hw_clz_lsr6_eq_varintLen] at hbr_98
      exact False.elim (adds_ofNat_hs_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hbr_98)
    · (conv in regsOwn _ => rw [epoch_body_step])
      sym_steps; sym_branch hbr_a0
      · exact False.elim (adds_ofNat_hs_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hbr_a0)
      · sym_steps to 0xb0
        exact reaches_perm_rfl
          (hk _ (cs25_after_call hs ‹CalleeSavedPreserved _ _›) rfl rfl rfl rfl rfl
            (by dsimp only [chainEpochPBBodyEncodedLen]; rw [ofNat_add_comm_eq]))
          (by dsimp only [ChainEpochPBSliceOwn]; rw [sepConj_emp]; sep_perm)
  | cons e2 es' ih =>
    intro curPtr acc rest rCur hs hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 hlen_lt hfit hk
    rw [chainLinksBodiesEncodedLen_cons] at hfit hk
    have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by
      rw [chainEpochPBEncodedLen_eq_proto]; dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega
    have hr : rCur = { rCur with
        sp := rb.sp - 80#64, x19 := selfPtr, x20 := curPtr, x21 := v21,
        x22 := v22, x23 := v23, x24 := BitVec.ofNat 64 acc, x25 := BitVec.ofNat 64 (es'.length + 2) } := by
      simp only [List.length_cons] at hx25
      cases rCur; dsimp at hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25
      subst hsp_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
    (conv in regsOwn rCur => rw [hr]); rw [epoch_slice_cons]
    sym_steps; sym_call (enc_len_epoch_ok block curPtr dq e hctx)
    sym_open_inv as ⟨hx0_ret⟩; (conv in regsOwn _ => rw [hx0_ret, chainEpochPBEncodedLen_eq_proto e])
    sym_steps; sym_branch hbr_98
    · rw [hw_clz_lsr6_eq_varintLen] at hbr_98
      exact False.elim (adds_ofNat_hs_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hbr_98)
    · (conv in regsOwn _ => rw [epoch_body_step])
      sym_steps; sym_branch hbr_a0
      · exact False.elim (adds_ofNat_hs_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hbr_a0)
      · sym_steps; sym_branch hbr_ac
        · exact reaches_perm_rfl
            (ih e2 (curPtr + 0x70#64) (acc + chainEpochPBBodyEncodedLen e)
              (ChainEpochPBOwn block curPtr dq e ∗ rest) _
              (cs25_after_call hs ‹CalleeSavedPreserved _ _›) rfl rfl rfl rfl rfl rfl
              (by dsimp only [chainEpochPBBodyEncodedLen]; rw [ofNat_add_comm_eq])
              (by simp only [List.length_cons, ofNat_add2_sub_one])
              (by simp only [List.length_cons] at hlen_lt ⊢; omega) (by omega)
              fun rOut hsO hspO h19O h21O h22O h23O h24O =>
                reaches_perm_rfl (hk rOut hsO hspO h19O h21O h22O h23O (by rw [← Nat.add_assoc]; exact h24O))
                  (by rw [epoch_slice_cons curPtr]; sep_perm))
            (by sep_perm)
        · exact False.elim (subs_one_ne_cons_false (by simp only [List.length_cons] at hlen_lt; omega) hbr_ac)

private theorem ldp_u32_fst (a b : BitVec 32) :
    word32OfBytesLE (readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a := by
  rw [readSlice_zero_exact (by simp [leBytes32]), word32OfBytesLE_append_leBytes32_zero]
private theorem ldp_u32_snd (a b : BitVec 32) : word32OfBytesLE (readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b := by
  rw [readSlice_zero_exact (by simp [leBytes32]), word32OfBytesLE_append_leBytes32_four, word32OfBytesLE_leBytes32]
theorem ldp_u64_fst (a b : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_zero_exact (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]
theorem ldp_u64_snd (a b : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_zero_exact (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
theorem eq_or_ldp64 {x y : BitVec 64} (h : (x = y) = True := by simp only [ldp_u64_fst, ldp_u64_snd, eq_self]) : x = y := of_eq_true h
private theorem reaches_cs25_ret {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {S ctx R : SepProp}
    {rb r1 r : MachineRegs} {post : BitVec 64 → SepProp} (hs1 : CsFrom25 rb r1)
    (h : CsFrom25 r1 r ∧ r.sp = rb.sp ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧
      r.x22 = rb.x22 ∧ r.x23 = rb.x23 ∧ r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x29 = rb.x29)
    (hk : CalleeSavedPreserved rb r → Reaches onExit pc (S ∗ ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (S ∗ ctx ∗ regsOwn r ∗ R) post := by
  rcases h with ⟨hs2, hsp, h19, h20, h21, h22, h23, h24, h25, h29⟩
  cases hs1; cases hs2; dsimp at *
  exact hk (by constructor <;> first | assumption | exact Eq.trans ‹_› ‹_›)

private theorem step_chain_after_links {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb : MachineRegs) (dq : Dfrac) (direction : BitVec 32)
    (currentEpoch : BitVec 64) (links : List ChainEpochPB) (nextRoot : List (BitVec 8))
    (sendEpoch : BitVec 64) (params : Option ChainParamsPB) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hfit : chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩ < 2 ^ 63)
    (hnext_lt : nextRoot.length < 2 ^ 63)
    (hk : ∀ rEnd : MachineRegs, CsFrom25 rb rEnd → rEnd.sp = rb.sp - 80#64 →
      rEnd.x0 = BitVec.ofNat 64 (chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩) →
      Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x1bc#64)
        (ctx ∗ regsOwn rEnd ∗ ptsToU64 (rb.x0 + 24#64 + 16#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
          ptsToU64 (rb.x0 + 56#64) dq sendEpoch ∗ OptChainParamsPBOwn (rb.x0 + 0x40#64) dq params ∗ rest) post)
    (rb8 : MachineRegs) (hsb8 : CsFrom25 rb rb8) (hspb8 : rb8.sp = rb.sp - 80#64) (h19b8 : rb8.x19 = rb.x0)
    (h21b8 : rb8.x21 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))
    (h22b8 : rb8.x22 = BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch))
    (h8b8 : rb8.x8 = BitVec.ofNat 64 (chainLinksFieldEncodedLen links)) :
    Reaches onExit (pl.atomAddr encLenChainAtom.id + 0xb8#64)
      (ctx ∗ regsOwn rb8 ∗ ptsToU64 (rb.x0 + 24#64 + 16#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
        ptsToU64 (rb.x0 + 56#64) dq sendEpoch ∗ OptChainParamsPBOwn (rb.x0 + 0x40#64) dq params ∗ rest) post := by
  have hrb8 : rb8 = { rb8 with sp := rb.sp - 80#64, x19 := rb.x0, x21 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction), x22 := BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch), x8 := BitVec.ofNat 64 (chainLinksFieldEncodedLen links) } := by
    cases rb8; dsimp at hspb8 h19b8 h21b8 h22b8 h8b8; subst hspb8 h19b8 h21b8 h22b8 h8b8; rfl
  (conv in regsOwn rb8 => rw [hrb8]); dsimp only [chainPBEncodedLen] at hfit hk
  sym_steps; sym_branch hbr_c0
  · rw [ofNat_add_comm_eq] at hbr_c0; exact False.elim (adds_ofNat_hs_false (by omega) hbr_c0)
  · (conv in regsOwn _ => rw [ofNat_add_comm_eq (i32VarintFieldEncodedLen direction) (u64VarintFieldEncodedLen currentEpoch), ofNat_add_comm_eq])
    sym_steps; sym_frame_keep as nrFrame
    suffices he8 : ∀ (r : MachineRegs), CsFrom25 rb r → r.sp = rb.sp - 80#64 → r.x19 = rb.x0 →
        r.x8 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links) →
        r.x9 = BitVec.ofNat 64 (bytesFieldEncodedLen nextRoot) →
        Reaches onExit (pl.atomAddr encLenChainAtom.id + 0xe8#64) (ctx ∗ regsOwn r ∗ nrFrame) post by
      sym_branch hnr
      · exact he8 _ (cs25_step hsb8) rfl rfl rfl (bytes_field_zero hnext_lt hnr)
      · sym_steps to 0xe8; exact he8 _ (cs25_step hsb8) rfl rfl rfl (bytes_field_nonzero hnr)
    intro re8 hse8 hspe8 h19e8 h8e8 h9e8
    have hre8 : re8 = { re8 with sp := rb.sp - 80#64, x19 := rb.x0, x8 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links), x9 := BitVec.ofNat 64 (bytesFieldEncodedLen nextRoot) } := by
      cases re8; dsimp at hspe8 h19e8 h8e8 h9e8; subst hspe8 h19e8 h8e8 h9e8; rfl
    (conv in regsOwn re8 => rw [hre8]); dsimp only [nrFrame]; sym_steps; sym_branch hbr_ec
    · exact False.elim (adds_ofNat_hs_false (by omega) hbr_ec)
    · (conv in regsOwn _ => rw [ofNat_add_comm_eq]); sym_steps; sym_frame_keep as seFrame
      suffices h114 : ∀ (r : MachineRegs), CsFrom25 rb r → r.sp = rb.sp - 80#64 → r.x19 = rb.x0 →
          r.x8 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links + bytesFieldEncodedLen nextRoot) →
          r.x9 = BitVec.ofNat 64 (u64VarintFieldEncodedLen sendEpoch) →
          Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x114#64) (ctx ∗ regsOwn r ∗ seFrame) post by
        sym_branch hse
        · exact h114 _ (cs25_step hse8) rfl rfl rfl (u64_field_zero hse)
        · sym_steps to 0x114; exact h114 _ (cs25_step hse8) rfl rfl rfl (u64_field_nonzero hse)
      intro r114 hs114 hsp114 h19_114 h8_114 h9_114
      have hr114 : r114 = { r114 with sp := rb.sp - 80#64, x19 := rb.x0, x8 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links + bytesFieldEncodedLen nextRoot), x9 := BitVec.ofNat 64 (u64VarintFieldEncodedLen sendEpoch) } := by
        cases r114; dsimp at hsp114 h19_114 h8_114 h9_114; subst hsp114 h19_114 h8_114 h9_114; rfl
      (conv in regsOwn r114 => rw [hr114]); dsimp only [seFrame]; sym_steps; sym_branch hbr_118
      · exact False.elim (adds_ofNat_hs_false (by omega) hbr_118)
      · (conv in regsOwn _ => rw [ofNat_add_comm_eq]); sym_frame_keep [OptChainParamsPBOwn] as cpRest
        suffices h1b4 : ∀ (r : MachineRegs), CsFrom25 rb r → r.sp = rb.sp - 80#64 →
            r.x8 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links + bytesFieldEncodedLen nextRoot + u64VarintFieldEncodedLen sendEpoch) →
            r.x9 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen params) →
            Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x1b4#64)
              (ctx ∗ regsOwn r ∗ OptChainParamsPBOwn (rb.x0 + 0x40#64) dq params ∗ cpRest) post by
          cases params with
          | none =>
            dsimp only [OptChainParamsPBOwn]; sym_open_inv; sym_steps to 0x1b4
            exact reaches_perm_rfl (h1b4 _ (cs25_step hs114) rfl rfl rfl)
              (by dsimp only [OptChainParamsPBOwn]; sym_pack_post [tail])
          | some p =>
            dsimp only [OptChainParamsPBOwn]; sym_open_inv; sym_steps
            (conv in regsOwn _ => rw [ldp_u32_fst, ldp_u32_snd])
            have hcp_some := optChainParamsPBFieldEncodedLen_some p
            dsimp only [chainParamsPBEncodedLen] at hcp_some
            sym_branch hmj <;> sym_steps <;> sym_branch hmo <;> sym_steps to 0x1b4
            · exact reaches_perm_rfl (h1b4 _ (cs25_step hs114) rfl rfl (by dsimp only; rw [hcp_some, u32_field_zero_nat hmj, Nat.zero_add, u32_field_ne_true hmo, show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = BitVec.ofNat 64 2 from rfl, ofNat_add_comm_eq])) (by dsimp only [OptChainParamsPBOwn]; sym_pack_post [])
            · exact reaches_perm_rfl (h1b4 _ (cs25_step hs114) rfl rfl (by dsimp only; rw [hcp_some, u32_field_zero_nat hmj, Nat.zero_add, show u32VarintFieldEncodedLen p.maxOooKeys = 0 from u32_field_zero_nat (by simpa using hmo)]; rfl)) (by dsimp only [OptChainParamsPBOwn]; sym_pack_post [])
            · exact reaches_perm_rfl (h1b4 _ (cs25_step hs114) rfl rfl (by dsimp only; rw [hcp_some, u32_maxjump_nonzero hmj, u32_field_zero_nat hmo, Nat.add_zero])) (by dsimp only [OptChainParamsPBOwn]; sym_pack_post [])
            · exact reaches_perm_rfl (h1b4 _ (cs25_step hs114) rfl rfl (by dsimp only; rw [hcp_some, u32_maxjump_nonzero hmj, u32_field_nonzero hmo, ofNat_add_comm_eq, Nat.add_assoc])) (by dsimp only [OptChainParamsPBOwn]; sym_pack_post [])
        intro r1b4 hs1b4 hsp1b4 h8_1b4 h9_1b4
        have hr1b4 : r1b4 = { r1b4 with sp := rb.sp - 80#64, x8 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links + bytesFieldEncodedLen nextRoot + u64VarintFieldEncodedLen sendEpoch), x9 := BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen params) } := by
          cases r1b4; dsimp at hsp1b4 h8_1b4 h9_1b4; subst hsp1b4 h8_1b4 h9_1b4; rfl
        (conv in regsOwn r1b4 => rw [hr1b4]); dsimp only [cpRest]; sym_steps; sym_branch hbr_1b8
        · exact False.elim (adds_ofNat_hs_false (by omega) hbr_1b8)
        · exact reaches_perm_rfl (hk _ (cs25_step hs1b4) rfl (by rw [ofNat_add_comm_eq])) (by sep_perm)

private theorem step_chain_head {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (dq : Dfrac) (cap : Nat) (bufPtr : BitVec 64)
    (direction : BitVec 32) (currentEpoch : BitVec 64) (links : List ChainEpochPB)
    (rest : SepProp) {post : BitVec 64 → SepProp} (hpl : ProtoEncodePlacement pl)
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) (hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hcap_le : links.length ≤ cap) (hcap_lt : cap * 112 < 2 ^ 63) (hfit_l : chainLinksFieldEncodedLen links < 2 ^ 63)
    (hk : ∀ r : MachineRegs, CsFrom25 rb r → r.sp = rb.sp - 80#64 → r.x19 = rb.x0 →
      r.x21 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction) →
      r.x22 = BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch) →
      r.x8 = BitVec.ofNat 64 (chainLinksFieldEncodedLen links) →
      Reaches onExit (pl.atomAddr encLenChainAtom.id + 0xb8#64)
        (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 80#64) 16 ∗ ptsToU32 (rb.x0 + 76#64) dq direction ∗
          ptsToU64 (rb.x0 + 48#64) dq currentEpoch ∗ ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗
          ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 links.length) ∗
          (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq links ∗
            if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (links.length * 112)) ((cap - links.length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗ rest) post)
    (r0 : MachineRegs) (hs0 : CsFrom25 rb r0) (hsp0 : r0.sp = rb.sp - 80#64) (hx0 : r0.x0 = rb.x0) :
    Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x18#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 80#64) 16 ∗ ptsToU32 (rb.x0 + 76#64) dq direction ∗
        ptsToU64 (rb.x0 + 48#64) dq currentEpoch ∗ ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗
        ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 links.length) ∗
        (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq links ∗
          if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (links.length * 112)) ((cap - links.length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗ rest) post := by
  have hr0 : r0 = { r0 with sp := rb.sp - 80#64, x0 := rb.x0 } := by cases r0; dsimp at hsp0 hx0; subst hsp0 hx0; rfl
  (conv in regsOwn r0 => rw [hr0]); sym_steps; rcases links with _ | ⟨e0, es0⟩
  · dsimp only [List.length]
    suffices h190 : ∀ r : MachineRegs, CsFrom25 rb r → r.sp = rb.sp - 80#64 → r.x19 = rb.x0 →
        r.x21 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction) →
        r.x22 = BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch) → r.x23 = 0#64 →
        Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x190#64)
          (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 80#64) 16 ∗ ptsToU32 (rb.x0 + 76#64) dq direction ∗
            ptsToU64 (rb.x0 + 48#64) dq currentEpoch ∗ ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗ ptsToU64 (rb.x0 + 16#64) dq 0#64 ∗
            (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq [] ∗
              if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (0 * 112)) ((cap - 0) * 112) ∗ block bufPtr (cap * 112) else emp) ∗ rest) post by
      sym_branch hdir <;> sym_steps <;> sym_branch hcur <;> sym_steps to 0x190
      · exact reaches_perm_rfl (h190 _ (cs25_step hs0) rfl rfl (i32_field_zero hdir).symm (u64_ne_true hcur) rfl) (by sep_perm)
      · exact reaches_perm_rfl (h190 _ (cs25_step hs0) rfl rfl (i32_field_zero hdir).symm (u64_zero_of_bne_false hcur) rfl) (by sep_perm)
      · exact reaches_perm_rfl (h190 _ (cs25_step hs0) rfl rfl (i32_field_nonzero hdir) (u64_zero_of_beq hcur) rfl) (by sep_perm)
      · exact reaches_perm_rfl (h190 _ (cs25_step hs0) rfl rfl (i32_field_nonzero hdir) (u64_field_nonzero hcur) rfl) (by sep_perm)
    intro r190 hs190 hsp190 h19_190 h21_190 h22_190 h23_190
    have hr190 : r190 = { r190 with sp := rb.sp - 80#64, x19 := rb.x0, x21 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction), x22 := BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch), x23 := 0#64 } := by
      cases r190; dsimp at hsp190 h19_190 h21_190 h22_190 h23_190; subst hsp190 h19_190 h21_190 h22_190 h23_190; rfl
    (conv in regsOwn r190 => rw [hr190]); sym_steps to 0xb8
    exact hk _ (cs25_step hs190) rfl rfl rfl rfl rfl
  · have hcap0 : cap ≠ 0 := by simp only [List.length_cons] at *; omega
    have hlen_lt : (e0 :: es0).length < 2 ^ 64 := by simp only [List.length_cons] at *; omega
    suffices h6c : ∀ r : MachineRegs, CsFrom25 rb r → r.sp = rb.sp - 80#64 → r.x19 = rb.x0 →
        r.x21 = BitVec.ofNat 64 (i32VarintFieldEncodedLen direction) →
        r.x22 = BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch) →
        r.x23 = BitVec.ofNat 64 (e0 :: es0).length →
        Reaches onExit (pl.atomAddr encLenChainAtom.id + 0x6c#64)
          (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 80#64) 16 ∗ ptsToU32 (rb.x0 + 76#64) dq direction ∗
            ptsToU64 (rb.x0 + 48#64) dq currentEpoch ∗ ptsToU64 (rb.x0 + 8#64) dq bufPtr ∗
            ptsToU64 (rb.x0 + 16#64) dq (BitVec.ofNat 64 (e0 :: es0).length) ∗
            (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq (e0 :: es0) ∗
              if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 ((e0 :: es0).length * 112)) ((cap - (e0 :: es0).length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗ rest) post by
      sym_branch hdir <;> sym_steps <;> sym_branch hcur <;> sym_steps <;> sym_branch hbr_l
      · exact False.elim (ofNat_pos_eq_zero_false (by simp) hlen_lt hbr_l)
      · exact reaches_perm_rfl (h6c _ (cs25_step hs0) rfl rfl (i32_field_zero hdir).symm (u64_ne_true hcur) rfl) (by sep_perm)
      · exact reaches_perm_rfl (h6c _ (cs25_step hs0) rfl rfl (i32_field_zero hdir).symm (u64_zero_of_bne_false hcur) rfl) (by sep_perm)
      · exact False.elim (ofNat_pos_ne_zero_false (by simp) hlen_lt hbr_l)
      · exact reaches_perm_rfl (h6c _ (cs25_step hs0) rfl rfl (i32_field_nonzero hdir) (u64_zero_of_beq hcur) rfl) (by sep_perm)
      · exact False.elim (ofNat_pos_ne_zero_false (by simp) hlen_lt hbr_l)
      · exact False.elim (ofNat_pos_eq_zero_false (by simp) hlen_lt hbr_l)
      · exact reaches_perm_rfl (h6c _ (cs25_step hs0) rfl rfl (i32_field_nonzero hdir) (u64_field_nonzero hcur) rfl) (by sep_perm)
    intro r6c hs6c hsp6c h19_6c h21_6c h22_6c h23_6c
    have hr6c : r6c = { r6c with sp := rb.sp - 80#64, x19 := rb.x0, x21 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction), x22 := BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch), x23 := BitVec.ofNat 64 (e0 :: es0).length } := by
      cases r6c; dsimp at hsp6c h19_6c h21_6c h22_6c h23_6c; subst hsp6c h19_6c h21_6c h22_6c h23_6c; rfl
    (conv in regsOwn r6c => rw [hr6c]); rw [ite_cap_ne_zero _ hcap0]; sym_steps to 0x78
    refine reaches_perm_rfl (chain_links_loop rb hsp rb.x0 _ _ _ hpl hctx e0 es0 bufPtr 0 _ _
      (cs25_step hs6c) rfl rfl rfl rfl rfl rfl rfl rfl hlen_lt (by simp only [chainLinksFieldEncodedLen, List.length_cons] at hfit_l; omega) ?_)
      (by sep_frame; exact Entails.rfl)
    intro rOut hsO hspO h19O h21O h22O h23O h24O; rw [Nat.zero_add] at h24O
    have hrO : rOut = { rOut with sp := rb.sp - 80#64, x19 := rb.x0, x21 := BitVec.ofNat 64 (i32VarintFieldEncodedLen direction), x22 := BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch), x23 := BitVec.ofNat 64 (e0 :: es0).length, x24 := BitVec.ofNat 64 (chainLinksBodiesEncodedLen (e0 :: es0)) } := by
      cases rOut; dsimp at hspO h19O h21O h22O h23O h24O; subst hspO h19O h21O h22O h23O h24O; rfl
    (conv in regsOwn rOut => rw [hrO]); sym_steps; sym_branch hbr_b4
    · exact False.elim (adds_ofNat_hs_false (by simp only [chainLinksFieldEncodedLen, List.length_cons] at hfit_l; omega) hbr_b4)
    · exact reaches_perm_rfl (hk _ (cs25_step hsO) rfl rfl rfl rfl (by apply BitVec.eq_of_toNat_eq; simp only [chainLinksFieldEncodedLen, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
        (by rw [ite_cap_ne_zero _ hcap0]; sep_perm)

theorem enc_len_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ch : ChainPB) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch) (ChainPB.encodedLen ch) 96) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc := chainPBEncodedLen_eq_proto ch
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostEncodedLenSpec]; refine reaches_pull_pure_4 fun ⟨hx0, hfit⟩ => ?_
  subst hx0; rw [henc] at hfit ⊢; rcases ch with ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩
  let retPost := encLenRetPost rb (ChainPBOwn block rb.x0 dq ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩)
    (chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩) 96
  change Reaches onExit _ _ retPost; sym_open_inv [ChainPBOwn, SpqrByteVecOwn]; dsimp only at *; sym_stack_alloc 80; sym_steps to 0x18
  refine reaches_perm_rfl (step_chain_head (block := block) rb hsp dq cap bufPtr direction currentEpoch links _
    hpl hctx hcode (by omega) (by omega) (by dsimp only [chainPBEncodedLen] at hfit; omega) ?_ _ (cs25_step {}) rfl rfl) (by sep_frame; exact Entails.rfl)
  intro rb8 hsb8 hspb8 h19b8 h21b8 h22b8 h8b8
  refine reaches_perm_rfl (step_chain_after_links rb dq direction currentEpoch links nextRoot sendEpoch params _ hcode hfit (by omega) ?_
    rb8 hsb8 hspb8 h19b8 h21b8 h22b8 h8b8) (by sep_frame; exact Entails.rfl)
  intro rEnd hsEnd hspEnd hx0End
  have hrEnd : rEnd = { rEnd with sp := rb.sp - 80#64, x0 := BitVec.ofNat 64 (chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩) } := by
    cases rEnd; dsimp at hspEnd hx0End; subst hspEnd hx0End; rfl
  (conv in regsOwn rEnd => rw [hrEnd]); dsimp only [retPost]; unfold encLenRetPost; sym_steps; sym_stack_free
  refine reaches_cs25_ret hsEnd ?_ fun _ => ?_
  · exact ⟨{}, rfl, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64, eq_or_ldp64⟩
  · sym_ret; sym_pack_post unfold [ChainPBOwn, SpqrByteVecOwn] [cap, bufPtr, cap_1, bufPtr_1]

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
