/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import GeneratedLean.VDec.SpqrV5ChainEncLenDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.FastSep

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
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pers_dup pure_sepConj_intro_left pure_sepConj_elim_left sepConj_emp sepConj_elim_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepExists_sepConj_left
  sepExists_intro sepExists_elim sepForall_intro sepImp_intro sepImp_mp
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight word64OfBytesLE_leBytes64)
open AtomSep.Pure (readSlice readSlice_zero_exact)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open GeneratedLean.VDec.SpqrV5ChainEncLenDecomp (spqrChainEncLen_ccTable spqrChainEncLen_hints
  spqrChainEncLen_l1 spqrChainEncLen_l2)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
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
  rw [AtomSep.sepConj_assoc]; refine hQ.pure fun hpure => ?_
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
  rw [AtomSep.sepConj_assoc]; refine hQ.pure fun hpure => ?_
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
  rw [AtomSep.sepConj_assoc]; refine hQ.pure fun hp => ?_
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
  rw [AtomSep.sepConj_assoc]; refine hQ.pure fun hp => ?_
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

private theorem step_epoch_recv_join {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (rb : MachineRegs)
    (dq : Dfrac) (sLen : Nat) (dr : EpochDirectionPB) (z11 : BitVec 64) (pst' : PState)
    (drFrame rest : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encLenEpochAtom pl)
    (hfit : sLen + optEpochDirectionPBFieldEncodedLen (some dr) < 2 ^ 63)
    (hrepack : (ptsToU64 (rb.x0 + 72#64) dq (BitVec.ofNat 64 dr.next.length) ∗
      ptsToU64 (rb.x0 + 96#64) dq (BitVec.ofNat 64 dr.prev.length) ∗ drFrame) ⊢
      EpochDirectionPBOwn block (rb.x0 + 0x38#64) dq dr ∗ rest)
    (hk : ∀ (rMid : MachineRegs),
      rMid = { rb with
        x0 := BitVec.ofNat 64 (sLen + optEpochDirectionPBFieldEncodedLen (some dr)),
        x8 := BitVec.ofNat 64 sLen, x9 := BitVec.ofNat 64 (optEpochDirectionPBFieldEncodedLen (some dr)),
        x10 := BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (epochDirectionPBEncodedLen dr))),
        x11 := rMid.x11, x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := rMid.pstate } →
      Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x168#64)
        (ctx ∗ regsOwn rMid ∗ EpochDirectionPBOwn block (rb.x0 + 0x38#64) dq dr ∗ rest) post) :
    Reaches onExit (pl.atomAddr encLenEpochAtom.id + 0x130#64)
      (ctx ∗ regsOwn { rb with
        x8 := BitVec.ofNat 64 sLen,
        x9 := BitVec.ofNat 64 (u32VarintFieldEncodedLen dr.ctr + bytesFieldEncodedLen dr.next),
        x10 := BitVec.ofNat 64 (bytesFieldEncodedLen dr.prev), x11 := z11,
        x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := pst' } ∗
        ptsToU64 (rb.x0 + 72#64) dq (BitVec.ofNat 64 dr.next.length) ∗
        ptsToU64 (rb.x0 + 96#64) dq (BitVec.ofNat 64 dr.prev.length) ∗ drFrame) post := by
  have hfit_dr := hfit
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
      · exact reaches_perm_congr (hk _ rfl) (by rw [ofNat_add_comm_eq]) hrepack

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
  intro z11 pst'
  refine step_epoch_recv_join block rb dq sLen dr z11 pst' drFrame rest hcode hfit ?_ hk
  dsimp only [drFrame]
  rw [← off_56_48 rb.x0, ← off_56_16 rb.x0, ← off_56_24_16 rb.x0]
  sym_pack_post unfold [EpochDirectionPBOwn, SpqrByteVecOwn] [pad, cap, bufPtr, cap_1, bufPtr_1]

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

theorem ldp_u64_fst (a b : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_zero_exact (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]
theorem ldp_u64_snd (a b : BitVec 64) : word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_zero_exact (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
theorem eq_or_ldp64 {x y : BitVec 64} (h : (x = y) = True := by simp only [ldp_u64_fst, ldp_u64_snd, eq_self]) : x = y := of_eq_true h

/-! ## 3. `Chain::encoded_len` (`encLenChainAtom`, ProofLib V5 `SpqrV5ChainEncLenDecomp`) -/

private def chainDeadBlks : List Nat := [23, 29, 30, 31]

private def chainHintsDead : Arm64AtomHints :=
  { spqrChainEncLen_hints with
    blocks := spqrChainEncLen_hints.blocks.zipIdx.map fun (h, i) =>
      if i ∈ chainDeadBlks then { h with dead := true } else h
    callees := spqrChainEncLen_hints.callees.filter (·.sym == 0)
    syms := [] }

private def chainL1Dead : V4Fn :=
  { spqrChainEncLen_l1 with
    blocks := spqrChainEncLen_l1.blocks.zipIdx.map fun (b, i) =>
      if i ∈ chainDeadBlks then { b with ops := [], term := .unreachable } else b }

private def chainL2Dead : V4Fn :=
  { spqrChainEncLen_l2 with
    blocks := spqrChainEncLen_l2.blocks.zipIdx.map fun (b, i) =>
      if i ∈ chainDeadBlks then { b with ops := [], term := .unreachable } else b }

private theorem chainL2Dead_raise_ok :
    ProofLib.V4.L2.checkRaise .erased chainL1Dead {} chainL2Dead = true := by
  decide +kernel

private theorem chainL1Dead_atom_ok :
    checkArm64Atom encLenChainAtom spqrChainEncLen_ccTable chainHintsDead chainL1Dead = true := by
  decide +kernel

private theorem chainL1Dead_noTls : fnUsesTlsBase chainL1Dead = false := by
  decide +kernel

private theorem chainHintsDead_liveVen {pl : LinkPlacement} (hpl : ProtoEncodePlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded encLenChainAtom chainHintsDead pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have h7c : r.offset = 0x7c := by
    unfold isLiveAtomOffset at hlive
    revert r hr hkind hlive; decide +kernel
  rw [h7c]; exact hpl.ven_enc_len_chain

private theorem ctx_entails_of_emp {ctx Q : SepProp} [SepPersistent ctx] (h : emp ⊢ Q) : ctx ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_emp ctx).symm)
    (Entails.trans (sepConj_mono_right ctx h) (by sep_cancel))

private def chainSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr encLenEpochAtom.id
  | 1 => pl.atomAddr encLenChainAtom.id
  | _ => 0#64

private def chainStackOf : SymId → Nat
  | 0 => 16
  | 1 => 96
  | _ => 0

private def epochV4Spec (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (p : BitVec 64 × ChainEpochPB) : V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1
    (fun xs => ⌜xs = [p.1] ∧ ChainEpochPB.encodedLen p.2 < 2 ^ 63⌝ ∗ ChainEpochPBOwn block p.1 dq p.2)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 (ChainEpochPB.encodedLen p.2)]⌝ ∗ ChainEpochPBOwn block p.1 dq p.2)

private def chainExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    Arm64EnvCtx :=
  (Arm64EnvCtx.empty (chainSymAddr pl) spqrChainEncLen_ccTable).withCallFam 0 1 (epochV4Spec block dq)

private def chainProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := chainL2Dead, cc := 0, abPred := fun _ => True }

private theorem chainExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    Arm64ExtSound onExit ctx (chainExt pl block dq) chainStackOf .sysv := by
  dsimp only [chainExt, epochV4Spec]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × ChainEpochPB)
    (abiSpec := fun p => prostEncodedLenSpec p.1 (ChainEpochPBOwn block p.1 dq p.2) (ChainEpochPB.encodedLen p.2) 16)
    (arm64ExtSound_empty (chainSymAddr pl) spqrChainEncLen_ccTable chainStackOf)
    (by simp only [Arm64EnvCtx.empty]; decide) (fun _ => Nat.le_refl 16)
    (fun p rb => by
      simp only [prostEncodedLenSpec, aapcs64GprVals, List.cons.injEq, and_true]
      exact Entails.rfl)
    (fun p rb rb' => by
      simp only [prostEncodedLenSpec, aapcs64GprVals, List.cons.injEq, and_true]
      exact Entails.rfl)
    (fun p => enc_len_epoch_ok block p.1 dq p.2 hctx)

private theorem chainProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    Arm64ProgLinked onExit ctx chainProg (chainExt pl block dq) chainStackOf .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl :=
    Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have hCc0 : spqrChainEncLen_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ (aapcs64CallConv 1 1 0 0 false).preservedLocs := by
    intro l hl; exact hl
  have hOnlyCallee : ∀ desc ∈ chainHintsDead.callees,
      desc = Arm64AtomCalleeDesc.mk 0 (.atom encLenEpochAtom.id 0) 0 1 0 .sysv [] := by
    decide +kernel
  refine (arm64ProgLinked_empty (chainExt_sound block dq hctx)).add
    (cc := aapcs64CallConv 1 1 0 0 false)
    (by simp only [chainExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; exact hCc0)
    fun envCtx hSym hInd hConv hEnv => ?_
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit encLenChainAtom pl ctx spqrChainEncLen_ccTable
    (aapcs64CallConv 1 1 0 0 false) chainHintsDead chainL1Dead envCtx 16 (fun _ => 16)
    hCc0 hPres chainL1Dead_noTls hcode
    (ctx_entails_of_emp (chainHintsDead_liveVen hpl))
    chainL1Dead_atom_ok (fun _ _ => Nat.le_refl 16)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      have hDesc := hOnlyCallee desc hMem
      subst hDesc
      refine ⟨rfl, ?_⟩
      have hAddr : pl.resolveTarget (.atom encLenEpochAtom.id 0) 0 =
          (chainExt pl block dq).symAddr 0 := by
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, chainExt, Arm64EnvCtx.empty, chainSymAddr]
      rw [hAddr]
      exact hEnv 0 1 calleeCc sig spec
        (by simpa [chainExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty] using hLk)
        hSig hCall)
    (by intro _ h; cases h)
  have hPersEmp : arm64V4Arch.logic.Persistent emp := by
    change SepPersistent emp; infer_instance
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPersEmp chainL2Dead chainL1Dead :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPersEmp chainL1Dead chainL2Dead {}
      (by simp [ProofLib.V4.L2.RodataCtxOk]) (by intro _ _ h; cases h) chainL2Dead_raise_ok
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (by rfl)
    (ctx_entails_of_emp Entails.rfl) hRef hL1
  have hSn : (chainHintsDead.frameSize + 16) ≤ chainStackOf 1 := by decide
  exact arm64NoTpidrWith_mono_stackNeed hSn (arm64NoTpidr_to_with hL2.forget)

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    ProofLib.V4.bvClz v = Arm64.countLeadingZeros v := by
  suffices ∀ k, ProofLib.V4.bvClz.go v k = Arm64.countLeadingZeros.loop v k from this n
  intro k; induction k with
  | zero => rfl
  | succ k ih => unfold ProofLib.V4.bvClz.go Arm64.countLeadingZeros.loop; split <;> simp [ih]

private theorem resolveAlias_nil (n : Nat) : ProofLib.V4.L2.Fact.resolveAlias [] n = n := rfl

private theorem v5_clz_varintLen (v : BitVec 64) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact hw_clz_lsr6_eq_varintLen v

private theorem v5_ovf_addU_ofNat_false {a b : Nat} (hfit : a + b < 2 ^ 64) :
    evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega

private theorem v5_i32_field_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v.signExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v.signExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact i32_field_nonzero (by rwa [trunc32_sext64])

private theorem v5_u64_field_nonzero {v : BitVec 64} (h : (v == 0#64) = false) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u64VarintFieldEncodedLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact u64_field_nonzero h

private theorem v5_bytes_field_nonzero {bs : List (BitVec 8)} (h : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    BitVec.ofNat 64 bs.length + ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  rw [bvClz_eq_countLeadingZeros]; exact bytes_field_nonzero h

private theorem v5_u32_field_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact u32_field_nonzero h

private theorem v5_u32_maxjump_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 3#64 =
      BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact u32_maxjump_nonzero h

private def chainBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := chainProg
  ext := chainExt pl block dq
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := chainL2Dead
  ab := ab
  post := post
  tailPost := post

private theorem chain_links_v5_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (selfPtr vdir vcur vlen : BitVec 64) (e : ChainEpochPB) (es : List ChainEpochPB)
    (curPtr : BitVec 64) (acc : Nat) (rest : SepProp)
    (hlen_lt : (e :: es).length < 2 ^ 64) (hfit : acc + chainLinksBodiesEncodedLen (e :: es) < 2 ^ 63)
    (hk : (ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ rest) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 7
        [.int .w64 selfPtr, .int .w64 vdir, .int .w64 vcur, .int .w64 vlen,
         .int .w64 (BitVec.ofNat 64 (acc + chainLinksBodiesEncodedLen (e :: es)))]) :
    (ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ rest) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 4
        [.int .w64 selfPtr, .int .w64 vdir, .int .w64 vcur, .int .w64 vlen,
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 acc),
         .int .w64 (BitVec.ofNat 64 (e :: es).length)] := by
  induction es generalizing e curPtr acc rest with
  | nil =>
    rw [chainLinksBodiesEncodedLen_cons] at hfit hk
    simp only [chainLinksBodiesEncodedLen, List.foldl_nil, Nat.add_zero] at hfit hk
    have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by
      rw [chainEpochPBEncodedLen_eq_proto]; dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega
    dsimp only [ChainEpochPBSliceOwn, chainBlkCtx]
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (xs := [curPtr]) rfl
      (Arm64EnvCtx.withCallFam_self _ 0 1 _ (curPtr, e))
      (by simp [envGetList, envGet]) rfl
      (F := emp ∗ rest)
      (by
        refine Entails.trans (pure_sepConj_intro_left (φ := [curPtr] = [curPtr] ∧ ChainEpochPB.encodedLen e < 2 ^ 63) ⟨rfl, hep_fit⟩ Entails.rfl) ?_
        sep_perm)
      fun epLen => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hEq => ?_
    have hEp : epLen = BitVec.ofNat 64 (ChainEpochPB.encodedLen e) := by simpa using hEq
    subst hEp; rw [chainEpochPBEncodedLen_eq_proto e]
    prog_steps_block
    rw [v5_clz_varintLen, ofNat_add_comm_eq,
      v5_ovf_addU_ofNat_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega)]
    prog_branch_false
    prog_enter; prog_steps_block
    simp only [resolveAlias_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
    rw [ofNat_add_comm_eq,
      v5_ovf_addU_ofNat_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega)]
    prog_branch_false
    prog_enter; prog_steps_block
    exact Entails.trans (by dsimp only [ChainEpochPBSliceOwn]; sep_perm) hk
  | cons e2 es' ih =>
    rw [chainLinksBodiesEncodedLen_cons] at hfit hk
    have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by
      rw [chainEpochPBEncodedLen_eq_proto]; dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega
    rw [epoch_slice_cons curPtr e (e2 :: es')]
    dsimp only [chainBlkCtx]
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (xs := [curPtr]) rfl
      (Arm64EnvCtx.withCallFam_self _ 0 1 _ (curPtr, e))
      (by simp [envGetList, envGet]) rfl
      (F := ChainEpochPBSliceOwn block (curPtr + 0x70#64) dq (e2 :: es') ∗ rest)
      (by
        refine Entails.trans (pure_sepConj_intro_left (φ := [curPtr] = [curPtr] ∧ ChainEpochPB.encodedLen e < 2 ^ 63) ⟨rfl, hep_fit⟩ Entails.rfl) ?_
        sep_perm)
      fun epLen => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hEq => ?_
    have hEp : epLen = BitVec.ofNat 64 (ChainEpochPB.encodedLen e) := by simpa using hEq
    subst hEp; rw [chainEpochPBEncodedLen_eq_proto e]
    prog_steps_block
    rw [v5_clz_varintLen, ofNat_add_comm_eq,
      v5_ovf_addU_ofNat_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega)]
    prog_branch_false
    prog_enter; prog_steps_block
    simp only [resolveAlias_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
    rw [ofNat_add_comm_eq,
      v5_ovf_addU_ofNat_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega)]
    prog_branch_false
    prog_enter; prog_steps_block
    have hne : (BitVec.ofNat 64 (e :: e2 :: es').length != 1#64) = true := by
      cases h : (BitVec.ofNat 64 (e :: e2 :: es').length != 1#64)
      · exact False.elim (subs_one_ne_cons_false (by simp only [List.length_cons] at hlen_lt; omega) (by simpa [List.length_cons] using h))
      · rfl
    dsimp only [ProofLib.V4.L2.cmpPredInvert, evalCmpPred]
    simp only [hne, ↓reduceIte]
    simp only [List.length_cons, ofNat_add2_sub_one]
    refine Entails.trans (by sep_perm)
      (ih e2 (curPtr + 0x70#64) (acc + chainEpochPBBodyEncodedLen e)
        (ChainEpochPBOwn block curPtr dq e ∗ rest)
        (by simp only [List.length_cons] at hlen_lt ⊢; omega) (by omega) ?_)
    rw [Nat.add_assoc]; exact Entails.trans (by rw [epoch_slice_cons curPtr]; sep_perm) hk

private theorem chain_params_v5_b15 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (selfPtr : BitVec 64) (params : Option ChainParamsPB) (s5 : Nat) (R : SepProp)
    (hB27 : ∀ u : Val, (OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 27
        [.int .w64 (BitVec.ofNat 64 s5), u,
         .int .w64 (BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen params))]) :
    (OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 15
        [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 s5)] := by
  cases params with
  | none =>
    dsimp only [OptChainParamsPBOwn]
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
      (sepExists_elim fun tail => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun htail => ?_))
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    refine Entails.trans ?_ (hB27 _)
    dsimp only [OptChainParamsPBOwn]
    have hopt : (ptsToU32 (selfPtr + 0x40#64) dq 0#32 ∗ ptsTo (selfPtr + 0x40#64 + 4#64) dq tail) ⊢
        (∃ₛ t : List (BitVec 8), ⌜(selfPtr + 0x40#64).toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
          ptsToU32 (selfPtr + 0x40#64) dq 0#32 ∗ ptsTo (selfPtr + 0x40#64 + 4#64) dq t) :=
      Entails.trans (pure_sepConj_intro_left htail Entails.rfl)
        (sepExists_intro (fun t : List (BitVec 8) => ⌜(selfPtr + 0x40#64).toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
          ptsToU32 (selfPtr + 0x40#64) dq 0#32 ∗ ptsTo (selfPtr + 0x40#64 + 4#64) dq t) tail)
    sep_rw [hopt]; sep_perm
  | some p =>
    dsimp only [OptChainParamsPBOwn]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hp12 => ?_)
    have hoff44 : selfPtr + 0x40#64 + 4#64 = selfPtr + 0x44#64 := by bv_solve
    have hoff48 : selfPtr + 0x40#64 + 8#64 = selfPtr + 0x44#64 + 4#64 := by bv_solve
    have hcp_some := optChainParamsPBFieldEncodedLen_some p
    dsimp only [chainParamsPBEncodedLen] at hcp_some
    have hopt : (ptsToU32 (selfPtr + 0x40#64) dq 1#32 ∗
        ptsToU32 (selfPtr + 0x44#64) dq p.maxJump ∗
        ptsToU32 (selfPtr + 0x44#64 + 4#64) dq p.maxOooKeys) ⊢
        OptChainParamsPBOwn (selfPtr + 0x40#64) dq (some p) := by
      dsimp only [OptChainParamsPBOwn]
      rw [hoff44, hoff48]
      exact pure_sepConj_intro_left hp12 Entails.rfl
    have hB26 : ∀ (a b : Nat) (P : SepProp), a + b = optChainParamsPBFieldEncodedLen (some p) →
        (P ⊢ OptChainParamsPBOwn (selfPtr + 0x40#64) dq (some p) ∗ R) →
        P ⊢ (chainBlkCtx onExit pl block dq ab post).wpBlk 26
          [.int .w64 (BitVec.ofNat 64 s5), .int .w64 (BitVec.ofNat 64 b), .int .w64 (BitVec.ofNat 64 a)] := by
      intro a b P hab hP
      prog_enter; prog_steps_block
      rw [ofNat_add_comm_eq, hab]
      exact Entails.trans hP (hB27 _)
    rw [hoff44, hoff48]
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    split_ifs with hmj
    · prog_enter; prog_steps_block
      split_ifs with hmo
      · prog_enter; prog_steps_block
        rw [v5_u32_field_nonzero (by simpa using hmo)]
        exact hB26 2 (u32VarintFieldEncodedLen p.maxOooKeys) _
          (by rw [hcp_some, u32_field_zero_nat hmj]; omega) (by sep_rw [hopt]; sep_perm)
      · prog_enter; prog_steps_block
        exact hB26 2 0 _
          (by rw [hcp_some, u32_field_zero_nat hmj, u32_field_zero_nat (by simpa using hmo)])
          (by sep_rw [hopt]; sep_perm)
    · have hmj' : (p.maxJump == 0#32) = false := Bool.eq_false_iff.mpr hmj
      prog_enter; prog_steps_block
      rw [v5_u32_maxjump_nonzero hmj']
      split_ifs with hmo
      · prog_enter; prog_steps_block
        exact hB26 (2 + u32VarintFieldEncodedLen p.maxJump) 0 _
          (by rw [hcp_some, u32_field_zero_nat hmo]; omega) (by sep_rw [hopt]; sep_perm)
      · have hmo' : (p.maxOooKeys == 0#32) = false := Bool.eq_false_iff.mpr hmo
        prog_enter; prog_steps_block
        rw [v5_u32_field_nonzero hmo']
        exact hB26 (2 + u32VarintFieldEncodedLen p.maxJump) (u32VarintFieldEncodedLen p.maxOooKeys) _
          (by rw [hcp_some]; omega) (by sep_rw [hopt]; sep_perm)

private theorem chain_tail_v5_b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (selfPtr : BitVec 64) (direction : BitVec 32) (currentEpoch sendEpoch : BitVec 64)
    (links : List ChainEpochPB) (nextRoot : List (BitVec 8)) (params : Option ChainParamsPB)
    (u0 : Val) (R : SepProp)
    (hnr_lt : nextRoot.length < 2 ^ 63)
    (hfit : i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch +
      chainLinksFieldEncodedLen links + bytesFieldEncodedLen nextRoot +
      u64VarintFieldEncodedLen sendEpoch + optChainParamsPBFieldEncodedLen params < 2 ^ 63)
    (hret : (ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
        ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
        OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢
      post [.int .w64 (BitVec.ofNat 64 (chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩))]) :
    (ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
     ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
     OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 8
        [.int .w64 selfPtr,
         .int .w64 (BitVec.ofNat 64 (chainLinksFieldEncodedLen links)),
         .int .w64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)),
         .int .w64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)), u0] := by
  let P4 : SepProp := ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
    ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
    OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R
  change P4 ⊢ _
  prog_enter; prog_steps_block
  simp only [resolveAlias_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
  rw [ofNat_add_comm_eq, ofNat_add_comm_eq, v5_ovf_addU_ofNat_false (by omega)]
  prog_branch_false
  let s3 := i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links
  have hB11 : ∀ u1 : Val, P4 ⊢ (chainBlkCtx onExit pl block dq ab post).wpBlk 11
      [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 s3), u1,
       .int .w64 (BitVec.ofNat 64 (bytesFieldEncodedLen nextRoot))] := by
    intro u1
    prog_enter; prog_steps_block
    simp only [resolveAlias_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
    rw [ofNat_add_comm_eq, v5_ovf_addU_ofNat_false (by omega)]
    prog_branch_false
    let s4 := s3 + bytesFieldEncodedLen nextRoot
    have hB14 : ∀ u2 : Val, P4 ⊢ (chainBlkCtx onExit pl block dq ab post).wpBlk 14
        [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 s4), u2,
         .int .w64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen sendEpoch))] := by
      intro u2
      prog_enter; prog_steps_block
      simp only [resolveAlias_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
      rw [ofNat_add_comm_eq, v5_ovf_addU_ofNat_false (by omega)]
      prog_branch_false
      let s5 := s4 + u64VarintFieldEncodedLen sendEpoch
      have hB27 : ∀ u3 : Val, P4 ⊢ (chainBlkCtx onExit pl block dq ab post).wpBlk 27
          [.int .w64 (BitVec.ofNat 64 s5), u3,
           .int .w64 (BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen params))] := by
        intro u3
        prog_enter; prog_steps_block
        simp only [resolveAlias_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, ↓reduceDIte]
        rw [ofNat_add_comm_eq, v5_ovf_addU_ofNat_false (by omega)]
        prog_branch_false
        prog_enter; prog_steps_block
        exact (show s5 + optChainParamsPBFieldEncodedLen params =
            chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩ by
          simp only [s5, s4, s3, chainPBEncodedLen]) ▸ hret
      refine Entails.trans (by dsimp only [P4]; sep_perm)
        (chain_params_v5_b15 selfPtr params s5
          (ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
           ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗ R)
          fun u3 => Entails.trans (by dsimp only [P4]; sep_perm) (hB27 u3))
    dsimp only [P4]
    prog_enter; prog_steps_block
    split_ifs with hse
    · have h0 := u64_field_zero hse
      conv_rhs => rw [h0]
      exact Entails.trans (by dsimp only [P4]; sep_perm) (hB14 _)
    · have hse' : (sendEpoch == 0#64) = false := Bool.eq_false_iff.mpr hse
      prog_enter; prog_steps_block
      rw [v5_u64_field_nonzero hse']
      exact Entails.trans (by dsimp only [P4]; sep_perm) (hB14 _)
  dsimp only [P4]
  prog_enter; prog_steps_block
  split_ifs with hnr
  · have h0 := bytes_field_zero (by omega) hnr
    conv_rhs => rw [h0]
    exact Entails.trans (by dsimp only [P4]; sep_perm) (hB11 _)
  · have hnr' : (BitVec.ofNat 64 nextRoot.length == 0#64) = false := Bool.eq_false_iff.mpr hnr
    prog_enter; prog_steps_block
    rw [v5_bytes_field_nonzero hnr']
    exact Entails.trans (by dsimp only [P4]; sep_perm) (hB11 _)

theorem enc_len_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ch : ChainPB) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch) (ChainPB.encodedLen ch) 96) := by
  have henc := chainPBEncodedLen_eq_proto ch
  have hCc0 : (chainExt pl block dq).callConvs.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by
    simp only [chainExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.empty]; decide
  have hRes := abiCallOk_of_wpProgCall_gpr (onExit := onExit) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 1) (tp := 0#64)
    (abiSpec := prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch) (ChainPB.encodedLen ch) 96)
    (chainProg_linked block dq hpl hctx) hCc0 (Nat.le_refl 96)
    (fun xs => ⌜xs = [selfPtr] ∧ ChainPB.encodedLen ch < 2 ^ 63⌝ ∗ ChainPBOwn block selfPtr dq ch)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 (ChainPB.encodedLen ch)]⌝ ∗ ChainPBOwn block selfPtr dq ch)
    (fun rb => by
      simp only [prostEncodedLenSpec, aapcs64GprVals, List.cons.injEq, and_true]
      exact Entails.rfl)
    (fun rb rb' => by
      simp only [prostEncodedLenSpec, aapcs64GprVals, List.cons.injEq, and_true]
      exact Entails.rfl)
    fun xs hLen => by
      match xs with
      | [x0] =>
        refine Entails.trans (by sep_perm :
          (ctx ∗ ⌜[x0] = [selfPtr] ∧ ChainPB.encodedLen ch < 2 ^ 63⌝ ∗ ChainPBOwn block selfPtr dq ch) ⊢
          ⌜[x0] = [selfPtr] ∧ ChainPB.encodedLen ch < 2 ^ 63⌝ ∗ (ctx ∗ ChainPBOwn block selfPtr dq ch)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hfit⟩ => ?_
        have hx0' : x0 = selfPtr := by simpa using hx0
        subst x0
        refine Entails.trans (by sep_cancel : (ctx ∗ ChainPBOwn block selfPtr dq ch) ⊢ ChainPBOwn block selfPtr dq ch) ?_
        prog_inline; intro ab _
        rw [henc] at hfit
        rcases ch with ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩
        let postFn : List Val → SepProp := fun rets =>
          matchGprList 1 rets (fun rs =>
            ⌜rs = [BitVec.ofNat 64 (ChainPB.encodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩)]⌝ ∗
              ChainPBOwn block selfPtr dq ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩)
        let bCtx := chainBlkCtx onExit pl block dq ab postFn
        dsimp only [List.map]
        change ChainPBOwn block selfPtr dq ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩ ⊢
          bCtx.wpFn [.int .w64 selfPtr]
        dsimp only [chainPBEncodedLen] at hfit
        dsimp only [ChainPBOwn]
        refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
          pure_sepConj_elim_left fun ⟨hsp50, hcap_le, hcap_lt, hbuf_nz, hbuf_al, hbuf_bd⟩ => ?_
        refine Entails.trans (Q := SpqrByteVecOwn block (selfPtr + 0x18#64) dq nextRoot ∗
          (ptsToU64 selfPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) dq bufPtr ∗
           ptsToU64 (selfPtr + 0x10#64) dq (BitVec.ofNat 64 links.length) ∗
           (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq links ∗
             if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (links.length * 112)) ((cap - links.length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗
           ptsToU64 (selfPtr + 0x30#64) dq currentEpoch ∗ ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
           OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ ptsToU32 (selfPtr + 0x4c#64) dq direction)) (by sep_perm) ?_
        dsimp only [SpqrByteVecOwn]
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
          (sepExists_elim fun cap_nr => Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
            (sepExists_elim fun buf_nr => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
              (pure_sepConj_elim_left fun ⟨hnr24, hnr_le, hnr_lt, hbnr_nz, hbnr_bd⟩ => ?_)))
        have hoff28 : selfPtr + 0x18#64 + 16#64 = selfPtr + 0x28#64 := by bv_solve
        rw [hoff28]
        let restMem : SepProp :=
          ptsToU64 selfPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) dq bufPtr ∗ ptsToU64 (selfPtr + 0x10#64) dq (BitVec.ofNat 64 links.length) ∗
          (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq links ∗
            if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (links.length * 112)) ((cap - links.length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗
          ptsToU64 (selfPtr + 0x18#64) dq (BitVec.ofNat 64 cap_nr) ∗ ptsToU64 (selfPtr + 0x18#64 + 8#64) dq buf_nr ∗
          ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
          (if cap_nr = 0 then emp else ptsTo buf_nr dq nextRoot ∗
            if dq = .full then ptsToUninit (buf_nr + BitVec.ofNat 64 nextRoot.length) (cap_nr - nextRoot.length) ∗ block buf_nr cap_nr else emp) ∗
          ptsToU64 (selfPtr + 0x30#64) dq currentEpoch ∗ ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
          OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ ptsToU32 (selfPtr + 0x4c#64) dq direction
        have hpack_ch : restMem ⊢ ChainPBOwn block selfPtr dq ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩ := by
          dsimp only [restMem, ChainPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          refine pure_sepConj_intro_left ⟨hsp50, hcap_le, hcap_lt, hbuf_nz, hbuf_al, hbuf_bd⟩ ?_
          have hnr :
              (ptsToU64 (selfPtr + 0x18#64) dq (BitVec.ofNat 64 cap_nr) ∗
               ptsToU64 (selfPtr + 0x18#64 + 8#64) dq buf_nr ∗
               ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
               (if cap_nr = 0 then emp else ptsTo buf_nr dq nextRoot ∗
                 if dq = .full then ptsToUninit (buf_nr + BitVec.ofNat 64 nextRoot.length) (cap_nr - nextRoot.length) ∗ block buf_nr cap_nr else emp)) ⊢
              SpqrByteVecOwn block (selfPtr + 0x18#64) dq nextRoot := by
            dsimp only [SpqrByteVecOwn]
            refine Entails.trans ?_ (sepExists_intro _ cap_nr); refine Entails.trans ?_ (sepExists_intro _ buf_nr)
            refine pure_sepConj_intro_left ⟨hnr24, hnr_le, hnr_lt, hbnr_nz, hbnr_bd⟩ ?_
            rw [hoff28]; sep_perm
          sep_rw [hnr]; sep_perm
        have hB8 : ∀ u0 : Val, restMem ⊢ bCtx.wpBlk 8
            [.int .w64 selfPtr,
             .int .w64 (BitVec.ofNat 64 (chainLinksFieldEncodedLen links)),
             .int .w64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)),
             .int .w64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)), u0] := by
          intro u0
          refine Entails.trans (by dsimp only [restMem]; sep_perm)
            (chain_tail_v5_b8 selfPtr direction currentEpoch sendEpoch links nextRoot params u0
              (ptsToU64 selfPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) dq bufPtr ∗ ptsToU64 (selfPtr + 0x10#64) dq (BitVec.ofNat 64 links.length) ∗
               (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq links ∗
                 if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (links.length * 112)) ((cap - links.length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗
               ptsToU64 (selfPtr + 0x18#64) dq (BitVec.ofNat 64 cap_nr) ∗ ptsToU64 (selfPtr + 0x18#64 + 8#64) dq buf_nr ∗
               (if cap_nr = 0 then emp else ptsTo buf_nr dq nextRoot ∗
                 if dq = .full then ptsToUninit (buf_nr + BitVec.ofNat 64 nextRoot.length) (cap_nr - nextRoot.length) ∗ block buf_nr cap_nr else emp) ∗
               ptsToU64 (selfPtr + 0x30#64) dq currentEpoch ∗ ptsToU32 (selfPtr + 0x4c#64) dq direction)
              (by omega) hfit ?_)
          dsimp only [postFn, matchGprList]
          rw [henc]
          exact Entails.trans (by dsimp only [restMem]; sep_perm) (pure_sepConj_intro_left rfl hpack_ch)
        have hB22 : links = [] → restMem ⊢ bCtx.wpBlk 22
            [.int .w64 selfPtr,
             .int .w64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)),
             .int .w64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)),
             .int .w64 0#64] := by
          intro hnil; subst hnil
          prog_enter; prog_steps_block
          exact hB8 _
        have hB3 : ∀ e0 es0, links = e0 :: es0 → restMem ⊢ bCtx.wpBlk 3
            [.int .w64 selfPtr,
             .int .w64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)),
             .int .w64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)),
             .int .w64 (BitVec.ofNat 64 (e0 :: es0).length)] := by
          intro e0 es0 hcons; subst hcons
          have hcap0 : cap ≠ 0 := by simp only [List.length_cons] at hcap_le; omega
          have hlen_lt : (e0 :: es0).length < 2 ^ 64 := by simp only [List.length_cons] at hcap_le ⊢; omega
          dsimp only [restMem]; rw [ite_cap_ne_zero _ hcap0]
          prog_enter; prog_steps_block
          refine Entails.trans (by sep_perm)
            (chain_links_v5_loop selfPtr
              (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))
              (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch))
              (BitVec.ofNat 64 (e0 :: es0).length)
              e0 es0 bufPtr 0 _ hlen_lt (by dsimp only [chainLinksFieldEncodedLen] at hfit; omega) ?_)
          rw [Nat.zero_add]
          prog_enter; prog_steps_block
          rw [ofNat_add_comm_eq, v5_ovf_addU_ofNat_false (by dsimp only [chainLinksFieldEncodedLen] at hfit; omega)]
          prog_branch_false
          rw [show BitVec.ofNat 64 ((e0 :: es0).length + chainLinksBodiesEncodedLen (e0 :: es0)) =
              BitVec.ofNat 64 (chainLinksFieldEncodedLen (e0 :: es0)) by unfold chainLinksFieldEncodedLen; congr 1; omega]
          exact Entails.trans (by dsimp only [restMem]; rw [ite_cap_ne_zero _ hcap0]; sep_perm) (hB8 _)
        have hB21 : currentEpoch = 0#64 → restMem ⊢ bCtx.wpBlk 21
            [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))] := by
          intro hce; subst hce
          dsimp only [restMem]
          prog_enter; prog_steps_block
          rcases links with _ | ⟨e0, es0⟩
          · prog_branch_false; exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB22 rfl)
          · have hne : (BitVec.ofNat 64 (e0 :: es0).length != 0#64) = true := by
              cases h : (BitVec.ofNat 64 (e0 :: es0).length != 0#64)
              · exact False.elim (ofNat_pos_ne_zero_false (by simp) (by simp only [List.length_cons] at hcap_le ⊢; omega) h)
              · rfl
            rw [hne]; prog_branch_true
            exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB3 e0 es0 rfl)
        have hB2 : currentEpoch ≠ 0#64 → restMem ⊢ bCtx.wpBlk 2
            [.int .w64 selfPtr, .int .w64 currentEpoch,
             .int .w64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))] := by
          intro hce
          dsimp only [restMem]
          prog_enter; prog_steps_block
          rw [v5_u64_field_nonzero (by simpa using hce)]
          rcases links with _ | ⟨e0, es0⟩
          · prog_branch_true; exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB22 rfl)
          · have hze : (BitVec.ofNat 64 (e0 :: es0).length == 0#64) = false := by
              cases h : (BitVec.ofNat 64 (e0 :: es0).length == 0#64)
              · rfl
              · exact False.elim (ofNat_pos_eq_zero_false (by simp) (by simp only [List.length_cons] at hcap_le ⊢; omega) h)
            rw [hze]; prog_branch_false
            exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB3 e0 es0 rfl)
        refine Entails.trans (Q := restMem) (by dsimp only [restMem]; sep_perm) ?_
        dsimp only [restMem]
        prog_enter; prog_steps_block
        by_cases hdir : (direction == 0#32) = true
        · simp only [hdir, ↓reduceIte]
          prog_enter; prog_steps_block
          by_cases hce : (currentEpoch != 0#64) = true
          · simp only [hce, ↓reduceIte, BitVec.or_zero]
            rw [← i32_field_zero (by rwa [trunc32_sext64])]
            exact hB2 (by simpa using hce)
          · simp only [hce, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
            rw [← i32_field_zero (by rwa [trunc32_sext64])]
            exact hB21 (by simpa using hce)
        · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
          have hdir' : (direction == 0#32) = false := Bool.eq_false_iff.mpr hdir
          prog_enter; prog_steps_block
          rw [v5_i32_field_nonzero hdir']
          by_cases hce : (currentEpoch == 0#64) = true
          · simp only [hce, ↓reduceIte]
            exact hB21 (by simpa using hce)
          · simp only [hce, Bool.false_eq_true, ↓reduceIte]
            exact hB2 (by simpa using hce)
  simpa [chainExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, chainSymAddr] using hRes

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
