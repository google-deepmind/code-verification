/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import GeneratedLean.VDec.SpqrChainEncLenDecomp
import ProofLib.ABI.V2
import ProofLib.VDec.V2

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
open AtomSep (AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pers_dup pure_sepConj_intro_left pure_sepConj_elim_left sepConj_emp sepConj_elim_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepExists_sepConj_left
  sepExists_intro sepExists_elim sepForall_intro sepImp_intro sepImp_mp
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight word64OfBytesLE_leBytes64)
open AtomSep.Pure (readSlice readSlice_zero_exact)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_of_abiCallOk)
open GeneratedLean.VDec.SpqrChainEncLenDecomp (spqrChainEncLenMachCFG spqrChainEncLenHints
  spqrChainEncLenIR spqrChainEncLen_decompiled)
open VDec.IR (IRFn BlockId Op Val envGet envGetList allocasUninit)
open VDec.V2 (CallCfg wpBlock wpBlock_step wpOps wpOps_pure wpOps_load wpOps_call_1 wpOps_nil
  wpTerm wpTerm_jump wpTerm_condBr wpTerm_ret abiValsOfVals abiValOfVal)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  liftFn_abiCallOk_liveVen encLenV2Spec
  v2_wpBlock_enter v2_wpOps_pure v2_wpOps_load64 v2_wpOps_load32_u32 v2_wpOps_load32_s64
  v2_wpOps_nil_jump v2_wpOps_nil_condBr v2_wpOps_nil_ret v2_wpOps_call_encLen
)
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

/-! ## 3. `Chain::encoded_len` (`encLenChainAtom`, VDec V2 `SpqrChainEncLenDecomp`) -/

private abbrev chainEncLenCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl spqrChainEncLenMachCFG spqrChainEncLenHints 16

private def dummyChainCfg : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs spqrChainEncLenMachCFG.symSigs
  maxCalleeStack := 16
  maxTailStack := 96
  sretSyms := spqrChainEncLenMachCFG.sretSyms
  flavor := .sysv
  retCount := 1
  symSimdSig := VDec.Lift.symSimdSigOf spqrChainEncLenMachCFG.symSimdSigs
  vretCount := 0

private theorem chain_checkCall0 {pl : LinkPlacement} :
    (chainEncLenCfg pl).checkCall (some 0) 1 1 (.c 1 1 16) false ((chainEncLenCfg pl).symSimdSig 0).1 0 = true := by
  have hsimd : ((chainEncLenCfg pl).symSimdSig 0).1 = 0 := by
    simp [chainEncLenCfg, CallCfg.ofFn, spqrChainEncLenMachCFG, VDec.Lift.symSimdSigOf]
  rw [hsimd]; exact (by decide : dummyChainCfg.checkCall (some 0) 1 1 (.c 1 1 16) false 0 0 = true)

private theorem ch_call_epoch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {ab : Nat → BitVec 64} {argIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {P R : SepProp} {ptr : BitVec 64} {ep : ChainEpochPB}
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (harg : envGet env argIdx = .i64 ptr) (hfit : ChainEpochPB.encodedLen ep < 2 ^ 63)
    (hP : P ⊢ ChainEpochPBOwn block ptr dq ep ∗ R)
    (hk : (ChainEpochPBOwn block ptr dq ep ∗ R) ⊢ ctx -∗
      wpOps onExit (chainEncLenCfg pl) ab rest (.i64 (BitVec.ofNat 64 (ChainEpochPB.encodedLen ep)) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit (chainEncLenCfg pl) ab (.call 0 [argIdx] 1 0 :: rest) env K := by
  have hsym : (chainEncLenCfg pl).symAddr 0 = pl.atomAddr encLenEpochAtom.id := by
    simp only [chainEncLenCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrChainEncLenMachCFG,
      List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl
  have hfn : ctx ⊢ FnSpecAt onExit ((chainEncLenCfg pl).symAddr 0)
      (encLenV2Spec ptr (ChainEpochPBOwn block ptr dq ep) (ChainEpochPB.encodedLen ep) 16) := by
    rw [hsym]
    exact fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (enc_len_epoch_ok block ptr dq ep hctx))
  exact v2_wpOps_call_encLen chain_checkCall0 hfn harg hfit hP hk

local macro "ch_pure_steps" : tactic => `(tactic| (
  repeat (
    apply v2_wpOps_pure
    simp only [VDec.IR.evalPureOp, VDec.IR.envGet, VDec.IR.envGetList,
      VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.asFlags,
      VDec.V2.bv_ofInt_zero, BitVec.zero_or, BitVec.or_zero, BitVec.add_zero])
  try (
    (first | apply v2_wpOps_nil_jump | apply v2_wpOps_nil_condBr | apply v2_wpOps_nil_ret)
    simp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
      VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.asFlags])))

local macro "ch_enter" : tactic => `(tactic| (
  refine v2_wpBlock_enter (by rfl) ?_
  dsimp only [VDec.IR.BasicBlock.ops, VDec.IR.BasicBlock.term, List.reverse, List.reverseAux, List.append]
  ch_pure_steps))

private theorem u32_pair_eq_u64 (p : BitVec 64) (dq : Dfrac) (a b : BitVec 32) :
    (ptsToU32 p dq a ∗ ptsToU32 (p + 4#64) dq b) =
      ptsToU64 p dq (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) := by
  unfold ptsToU32 ptsToU64
  have hb : leBytes32 a ++ leBytes32 b = leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) := by
    simp only [leBytes32, leBytes64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve
  rw [← hb, AtomSep.ptsTo_append (by simp [leBytes32])]; rfl

private theorem sh6_eq (v : BitVec 64) : v >>> (6 % 64) = v >>> 6 := rfl
private theorem add_ofNat_carry_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : (AtomSep.addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).c = true) : False := by
  simp [AtomSep.addPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide] at h; omega

private theorem chain_links_ir_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl)
    (selfPtr vdir vcur vlen : BitVec 64) (e : ChainEpochPB) (es : List ChainEpochPB)
    (curPtr : BitVec 64) (acc : Nat) (rest : SepProp)
    (hlen_lt : (e :: es).length < 2 ^ 64) (hfit : acc + chainLinksBodiesEncodedLen (e :: es) < 2 ^ 63)
    (hk : (ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ rest) ⊢ ctx -∗
      wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 7
        [.i64 (BitVec.ofNat 64 (acc + chainLinksBodiesEncodedLen (e :: es))), .i64 vlen, .i64 vcur, .i64 vdir, .i64 selfPtr] tailPost) :
    (ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ rest) ⊢ ctx -∗
      wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 4
        [.i64 curPtr, .i64 (BitVec.ofNat 64 acc), .i64 (BitVec.ofNat 64 (e :: es).length),
         .i64 vlen, .i64 vcur, .i64 vdir, .i64 selfPtr] tailPost := by
  induction es generalizing e curPtr acc rest with
  | nil =>
    rw [chainLinksBodiesEncodedLen_cons] at hfit hk; simp only [chainLinksBodiesEncodedLen, List.foldl_nil, Nat.add_zero] at hfit hk
    have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by rw [chainEpochPBEncodedLen_eq_proto]; dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega
    dsimp only [ChainEpochPBSliceOwn]; ch_enter
    refine ch_call_epoch (block := block) (dq := dq) hctx rfl hep_fit (by sep_perm) ?_
    rw [chainEpochPBEncodedLen_eq_proto e]
    ch_pure_steps; refine ⟨fun hov1 => ?_, fun _ => ?_⟩
    · rw [sh6_eq, hw_clz_lsr6_eq_varintLen] at hov1
      simp only [ConditionHolds] at hov1
      exact False.elim (add_ofNat_carry_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hov1)
    · rw [sh6_eq, hw_clz_lsr6_eq_varintLen, ofNat_add_comm_eq]
      ch_enter; refine ⟨fun hov2 => ?_, fun _ => ?_⟩
      · simp only [ConditionHolds] at hov2
        exact False.elim (add_ofNat_carry_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hov2)
      · rw [ofNat_add_comm_eq]; ch_enter; refine ⟨fun hne => ?_, fun _ => ?_⟩
        · exfalso; simp at hne
        · exact Entails.trans (by dsimp only [ChainEpochPBSliceOwn]; sep_perm) hk
  | cons e2 es' ih =>
    rw [chainLinksBodiesEncodedLen_cons] at hfit hk
    have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by rw [chainEpochPBEncodedLen_eq_proto]; dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega
    rw [epoch_slice_cons curPtr e (e2 :: es')]; ch_enter
    refine ch_call_epoch (block := block) (dq := dq) hctx rfl hep_fit (by sep_perm) ?_
    rw [chainEpochPBEncodedLen_eq_proto e]
    ch_pure_steps; refine ⟨fun hov1 => ?_, fun _ => ?_⟩
    · rw [sh6_eq, hw_clz_lsr6_eq_varintLen] at hov1
      simp only [ConditionHolds] at hov1
      exact False.elim (add_ofNat_carry_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hov1)
    · rw [sh6_eq, hw_clz_lsr6_eq_varintLen, ofNat_add_comm_eq]
      ch_enter; refine ⟨fun hov2 => ?_, fun _ => ?_⟩
      · simp only [ConditionHolds] at hov2
        exact False.elim (add_ofNat_carry_false (by dsimp only [chainEpochPBBodyEncodedLen] at hfit; omega) hov2)
      · rw [ofNat_add_comm_eq]; ch_enter; refine ⟨fun _ => ?_, fun hne => ?_⟩
        · simp only [List.length_cons, ofNat_add2_sub_one]
          refine Entails.trans (by sep_perm)
            (ih e2 (curPtr + 0x70#64) (acc + chainEpochPBBodyEncodedLen e) (ChainEpochPBOwn block curPtr dq e ∗ rest)
              (by simp only [List.length_cons] at hlen_lt ⊢; omega) (by omega) ?_)
          rw [Nat.add_assoc]; exact Entails.trans (by rw [epoch_slice_cons curPtr]; sep_perm) hk
        · exact False.elim (subs_one_ne_cons_false (by simp only [List.length_cons] at hlen_lt; omega) (by simpa [ConditionHolds] using hne))

private theorem bv_trunc32_u32pair_lo (a b : BitVec 32) :
    BitVec.truncate 32 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = a := by bv_solve

private theorem bv_trunc32_u32pair_hi (a b : BitVec 32) :
    BitVec.truncate 32 ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (32 % 64)) = b := by bv_solve

private theorem chain_params_b15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {dq : Dfrac} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (selfPtr : BitVec 64) (params : Option ChainParamsPB) (s5 : Nat) (R : SepProp)
    (hB27 : (OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢ ctx -∗
      wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 27
        [.i64 (BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen params)), .i64 (BitVec.ofNat 64 s5)] tailPost) :
    (OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢ ctx -∗
      wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 15
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 s5)] tailPost := by
  ch_enter
  cases params with
  | none =>
    dsimp only [OptChainParamsPBOwn]
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _))
      (sepExists_elim fun tail => Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun htail => ?_))
    refine v2_wpOps_load32_u32 dq 0#32 rfl (hnext := ?_)
    ch_pure_steps; refine ⟨fun _ => ?_, fun hne15 => ?_⟩
    · ch_enter; refine Entails.trans ?_ hB27
      dsimp only [OptChainParamsPBOwn]
      have hopt : (ptsToU32 (selfPtr + 0x40#64) dq 0#32 ∗ ptsTo (selfPtr + 0x40#64 + 4#64) dq tail) ⊢
          (∃ₛ t : List (BitVec 8), ⌜(selfPtr + 0x40#64).toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
            ptsToU32 (selfPtr + 0x40#64) dq 0#32 ∗ ptsTo (selfPtr + 0x40#64 + 4#64) dq t) :=
        Entails.trans (pure_sepConj_intro_left htail Entails.rfl)
          (sepExists_intro (fun t : List (BitVec 8) => ⌜(selfPtr + 0x40#64).toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
            ptsToU32 (selfPtr + 0x40#64) dq 0#32 ∗ ptsTo (selfPtr + 0x40#64 + 4#64) dq t) tail)
      sep_rw [hopt]; sep_perm
    · exfalso; simp [ConditionHolds] at hne15
  | some p =>
    dsimp only [OptChainParamsPBOwn]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hp12 => ?_)
    refine v2_wpOps_load32_u32 dq 1#32 rfl (hnext := ?_)
    ch_pure_steps; refine ⟨fun hne15 => ?_, fun _ => ?_⟩
    · exfalso; simp [ConditionHolds] at hne15
    · ch_enter
      have hoff44 : selfPtr + 0x40#64 + 4#64 = selfPtr + 0x44#64 := by bv_solve
      have hoff48 : selfPtr + 0x40#64 + 8#64 = selfPtr + 0x44#64 + 4#64 := by bv_solve
      have hpair : (ptsToU32 (selfPtr + 0x40#64 + 4#64) dq p.maxJump ∗
          ptsToU32 (selfPtr + 0x40#64 + 8#64) dq p.maxOooKeys) =
          ptsToU64 (selfPtr + 0x44#64) dq (p.maxJump.zeroExtend 64 ||| (p.maxOooKeys.zeroExtend 64 <<< 32)) := by
        rw [hoff44, hoff48, u32_pair_eq_u64]
      refine Entails.trans (by
          have hrew : (ptsToU32 (selfPtr + 0x40#64) dq 1#32 ∗
              ptsToU32 (selfPtr + 0x40#64 + 4#64) dq p.maxJump ∗
              ptsToU32 (selfPtr + 0x40#64 + 8#64) dq p.maxOooKeys) =
              (ptsToU32 (selfPtr + 0x40#64) dq 1#32 ∗
                ptsToU64 (selfPtr + 0x44#64) dq (p.maxJump.zeroExtend 64 ||| (p.maxOooKeys.zeroExtend 64 <<< 32))) := by
            rw [← hpair]
          sep_rw [hrew]; sep_perm :
          _ ⊢ ptsToU64 (selfPtr + 0x44#64) dq (p.maxJump.zeroExtend 64 ||| (p.maxOooKeys.zeroExtend 64 <<< 32)) ∗
            ptsToU32 (selfPtr + 0x40#64) dq 1#32 ∗ R) ?_
      refine v2_wpOps_load64 dq (p.maxJump.zeroExtend 64 ||| (p.maxOooKeys.zeroExtend 64 <<< 32)) rfl Entails.rfl ?_
      ch_pure_steps
      have hcp_some := optChainParamsPBFieldEncodedLen_some p; dsimp only [chainParamsPBEncodedLen] at hcp_some
      have hopt : (ptsToU32 (selfPtr + 0x40#64) dq 1#32 ∗ ptsToU64 (selfPtr + 0x44#64) dq (p.maxJump.zeroExtend 64 ||| (p.maxOooKeys.zeroExtend 64 <<< 32))) ⊢
          OptChainParamsPBOwn (selfPtr + 0x40#64) dq (some p) := by
        dsimp only [OptChainParamsPBOwn]
        rw [hoff44, hoff48, u32_pair_eq_u64 (selfPtr + 0x44#64) dq p.maxJump p.maxOooKeys]
        exact pure_sepConj_intro_left hp12 Entails.rfl
      have hfinish : ∀ (a b : Nat) (P : SepProp), a + b = optChainParamsPBFieldEncodedLen (some p) →
          (P ⊢ OptChainParamsPBOwn (selfPtr + 0x40#64) dq (some p) ∗ R) →
          P ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 26
            [.i64 (BitVec.ofNat 64 b), .i64 (BitVec.ofNat 64 a), .i64 (BitVec.ofNat 64 s5)] tailPost := by
        intro a b P hab hP; ch_enter; rw [ofNat_add_comm_eq, hab]; exact Entails.trans hP hB27
      rw [bv_trunc32_u32pair_lo, bv_trunc32_u32pair_hi]
      refine ⟨fun hmj => ?_, fun hmj => ?_⟩
      · ch_enter; refine ⟨fun hmo => ?_, fun hmo => ?_⟩
        · ch_enter; rw [sh6_eq, u32_field_ne_true (by simpa using hmo)]
          exact hfinish 2 (u32VarintFieldEncodedLen p.maxOooKeys) _ (by rw [hcp_some, u32_field_zero_nat (v := p.maxJump) (by simpa using hmj)]; omega) (by sep_rw [hopt]; sep_perm)
        · ch_enter
          exact hfinish 2 0 _ (by rw [hcp_some, u32_field_zero_nat (v := p.maxJump) (by simpa using hmj), u32_field_zero_nat (v := p.maxOooKeys) (by simpa using hmo)]) (by sep_rw [hopt]; sep_perm)
      · ch_enter; rw [sh6_eq, u32_maxjump_nonzero (by simpa using hmj)]; refine ⟨fun hmo => ?_, fun hmo => ?_⟩
        · ch_enter
          exact hfinish (2 + u32VarintFieldEncodedLen p.maxJump) 0 _ (by rw [hcp_some, u32_field_zero_nat (v := p.maxOooKeys) (by simpa using hmo)]; omega) (by sep_rw [hopt]; sep_perm)
        · ch_enter; rw [sh6_eq, u32_field_nonzero (by simpa using hmo)]
          exact hfinish (2 + u32VarintFieldEncodedLen p.maxJump) (u32VarintFieldEncodedLen p.maxOooKeys) _ (by rw [hcp_some]; omega) (by sep_rw [hopt]; sep_perm)

private theorem chain_tail_b8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {dq : Dfrac} {ab : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (selfPtr : BitVec 64) (direction : BitVec 32) (currentEpoch sendEpoch : BitVec 64)
    (links : List ChainEpochPB) (nextRoot : List (BitVec 8)) (params : Option ChainParamsPB)
    (R : SepProp)
    (hnr_lt : nextRoot.length < 2 ^ 63)
    (hfit : i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch +
      chainLinksFieldEncodedLen links + bytesFieldEncodedLen nextRoot +
      u64VarintFieldEncodedLen sendEpoch + optChainParamsPBFieldEncodedLen params < 2 ^ 63)
    (hret : (ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
        ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
        OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢
      post [.i64 (BitVec.ofNat 64 (chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩))]) :
    (ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
     ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
     OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R) ⊢ ctx -∗
      wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 8
        [.i64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)),
         .i64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)),
         .i64 (BitVec.ofNat 64 (chainLinksFieldEncodedLen links)), .i64 selfPtr] tailPost := by
  let P4 : SepProp := ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
    ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗
    OptChainParamsPBOwn (selfPtr + 0x40#64) dq params ∗ R
  change P4 ⊢ _
  ch_enter; refine ⟨fun hov8 => ?_, fun _ => ?_⟩
  · rw [ofNat_add_comm_eq] at hov8; simp only [ConditionHolds] at hov8; exact False.elim (add_ofNat_carry_false (by omega) hov8)
  · rw [ofNat_add_comm_eq, ofNat_add_comm_eq]
    let s3 := i32VarintFieldEncodedLen direction + u64VarintFieldEncodedLen currentEpoch + chainLinksFieldEncodedLen links
    have hB11 : P4 ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 11
        [.i64 (BitVec.ofNat 64 (bytesFieldEncodedLen nextRoot)), .i64 (BitVec.ofNat 64 s3), .i64 selfPtr] tailPost := by
      ch_enter; refine ⟨fun hov11 => ?_, fun _ => ?_⟩
      · simp only [ConditionHolds] at hov11; exact False.elim (add_ofNat_carry_false (by omega) hov11)
      · rw [ofNat_add_comm_eq]; let s4 := s3 + bytesFieldEncodedLen nextRoot
        have hB14 : P4 ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 14
            [.i64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen sendEpoch)), .i64 (BitVec.ofNat 64 s4), .i64 selfPtr] tailPost := by
          ch_enter; refine ⟨fun hov14 => ?_, fun _ => ?_⟩
          · simp only [ConditionHolds] at hov14; exact False.elim (add_ofNat_carry_false (by omega) hov14)
          · rw [ofNat_add_comm_eq]; let s5 := s4 + u64VarintFieldEncodedLen sendEpoch
            have hB27 : P4 ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 27
                [.i64 (BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen params)), .i64 (BitVec.ofNat 64 s5)] tailPost := by
              ch_enter; refine ⟨fun hov27 => ?_, fun _ => ?_⟩
              · simp only [ConditionHolds] at hov27; exact False.elim (add_ofNat_carry_false (by omega) hov27)
              · ch_enter; rw [ofNat_add_comm_eq]
                exact (show s5 + optChainParamsPBFieldEncodedLen params =
                    chainPBEncodedLen ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩ by
                  simp only [s5, s4, s3, chainPBEncodedLen]) ▸ hret
            refine Entails.trans (by dsimp only [P4]; sep_perm)
              (chain_params_b15_ok (dq := dq) selfPtr params s5
                (ptsToU64 (selfPtr + 0x28#64) dq (BitVec.ofNat 64 nextRoot.length) ∗
                 ptsToU64 (selfPtr + 0x38#64) dq sendEpoch ∗ R)
                (Entails.trans (by dsimp only [P4]; sep_perm) hB27))
        dsimp only [P4]; ch_enter; refine v2_wpOps_load64 dq sendEpoch rfl (hnext := ?_)
        ch_pure_steps; refine ⟨fun hse => ?_, fun hse => ?_⟩
        · exact (congrArg (fun v => _ ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 14
              [.i64 v, .i64 (BitVec.ofNat 64 s4), .i64 selfPtr] tailPost)
            (u64_field_zero (by simpa using hse))).mpr (Entails.trans (by dsimp only [P4]; sep_perm) hB14)
        · ch_enter; rw [sh6_eq, u64_field_nonzero (by simpa using hse)]
          exact Entails.trans (by dsimp only [P4]; sep_perm) hB14
    dsimp only [P4]; ch_enter; refine v2_wpOps_load64 dq (BitVec.ofNat 64 nextRoot.length) rfl (hnext := ?_)
    ch_pure_steps; refine ⟨fun hnr => ?_, fun hnr => ?_⟩
    · exact (congrArg (fun v => _ ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab post 11
          [.i64 v, .i64 (BitVec.ofNat 64 s3), .i64 selfPtr] tailPost)
        (bytes_field_zero (by omega) (by simpa using hnr))).mpr (Entails.trans (by dsimp only [P4]; sep_perm) hB11)
    · ch_enter; rw [sh6_eq, bytes_field_nonzero (by simpa using hnr)]
      exact Entails.trans (by dsimp only [P4]; sep_perm) hB11

theorem enc_len_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ch : ChainPB) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodedLenCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch) (ChainPB.encodedLen ch) 96) := by
  have hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl := Entails.trans hctx (by unfold ProtoEncodedLenCodeCtx; sep_cancel)
  have henc := chainPBEncodedLen_eq_proto ch
  let v2Spec := encLenV2Spec selfPtr (ChainPBOwn block selfPtr dq ch) (ChainPB.encodedLen ch) 96
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen encLenChainAtom spqrChainEncLenMachCFG spqrChainEncLenHints
      spqrChainEncLenIR v2Spec 16 hcode
      (fun off hoff => by
        have h7c : off = 0x7c := by revert off hoff; decide
        rw [h7c]; exact hpl.ven_enc_len_chain)
      spqrChainEncLen_decompiled ?_ (hstack := rfl)
        (hchkShape := by dsimp only [v2Spec, encLenV2Spec, CallSpec.fn1, AtomSep.ABI.V2.CallSig.c]; decide))
  intro ab args hmatch
  have hlocs : v2Spec.sig.argLocs = [.x 0] := rfl
  dsimp only [VDec.V2.ArgsMatchSig] at hmatch; rw [hlocs] at hmatch
  rcases args with _ | ⟨v0, _ | _⟩
  · exact False.elim hmatch
  · cases v0 with
    | i64 x0 =>
      simp only [v2Spec, encLenV2Spec, CallSpec.fn1, abiValsOfVals, abiValOfVal,
        CallSpec.a64, CallSpec.listGetD, List.map, allocasUninit, spqrChainEncLenIR]
      refine Entails.trans (by sep_perm : (ctx ∗ (⌜x0 = selfPtr ∧ ChainPB.encodedLen ch < 2 ^ 63⌝ ∗ ChainPBOwn block selfPtr dq ch) ∗ emp) ⊢
          ⌜x0 = selfPtr ∧ ChainPB.encodedLen ch < 2 ^ 63⌝ ∗ (ChainPBOwn block selfPtr dq ch ∗ ctx)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hfit⟩ => ?_
      subst x0
      let tailPost : List Val → SepProp := fun rv =>
        (⌜CallSpec.a64 (abiValsOfVals rv) 0 = BitVec.ofNat 64 (ChainPB.encodedLen ch)⌝ ∗
          ChainPBOwn block selfPtr dq ch)
      refine Entails.trans (sepConj_mono_left ctx (P1 := ChainPBOwn block selfPtr dq ch)
          (P2 := ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab
            (fun rv => tailPost rv ∗ emp) 0 [.i64 selfPtr] tailPost) ?_) (sepImp_mp _ _)
      rw [henc] at hfit
      rcases ch with ⟨direction, currentEpoch, links, nextRoot, sendEpoch, params⟩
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
      have hB8 : restMem ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab
          (fun rv => tailPost rv ∗ emp) 8
          [.i64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)),
           .i64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)),
           .i64 (BitVec.ofNat 64 (chainLinksFieldEncodedLen links)), .i64 selfPtr] tailPost := by
        refine Entails.trans (by dsimp only [restMem]; sep_perm)
          (chain_tail_b8_ok (dq := dq) selfPtr direction currentEpoch sendEpoch links nextRoot params
            (ptsToU64 selfPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) dq bufPtr ∗ ptsToU64 (selfPtr + 0x10#64) dq (BitVec.ofNat 64 links.length) ∗
             (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq links ∗
               if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (links.length * 112)) ((cap - links.length) * 112) ∗ block bufPtr (cap * 112) else emp) ∗
             ptsToU64 (selfPtr + 0x18#64) dq (BitVec.ofNat 64 cap_nr) ∗ ptsToU64 (selfPtr + 0x18#64 + 8#64) dq buf_nr ∗
             (if cap_nr = 0 then emp else ptsTo buf_nr dq nextRoot ∗
               if dq = .full then ptsToUninit (buf_nr + BitVec.ofNat 64 nextRoot.length) (cap_nr - nextRoot.length) ∗ block buf_nr cap_nr else emp) ∗
             ptsToU64 (selfPtr + 0x30#64) dq currentEpoch ∗ ptsToU32 (selfPtr + 0x4c#64) dq direction)
            (by omega) hfit ?_)
        dsimp only [tailPost, CallSpec.a64, abiValsOfVals, abiValOfVal, CallSpec.listGetD, List.map]
        rw [sepConj_emp, henc]
        exact Entails.trans (by dsimp only [restMem]; sep_perm) (pure_sepConj_intro_left rfl hpack_ch)
      have hB22 : links = [] → restMem ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab
          (fun rv => tailPost rv ∗ emp) 22
          [.i64 0#64, .i64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)), .i64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction)), .i64 selfPtr] tailPost := by
        intro hnil; subst hnil; ch_enter; refine ⟨fun _ => ?_, fun hcc => ?_⟩
        · exact Entails.trans (by dsimp only [restMem]; sep_perm) hB8
        · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hcc
      have hB3 : ∀ e0 es0, links = e0 :: es0 →
          restMem ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab
            (fun rv => tailPost rv ∗ emp) 3
            [.i64 selfPtr, .i64 (BitVec.ofNat 64 (e0 :: es0).length), .i64 (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)), .i64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))] tailPost := by
        intro e0 es0 hcons; subst hcons
        have hcap0 : cap ≠ 0 := by simp only [List.length_cons] at hcap_le; omega
        have hlen_lt : (e0 :: es0).length < 2 ^ 64 := by simp only [List.length_cons] at hcap_le ⊢; omega
        dsimp only [restMem]; rw [ite_cap_ne_zero _ hcap0]; ch_enter
        refine v2_wpOps_load64 dq bufPtr rfl (hnext := ?_)
        ch_pure_steps
        refine Entails.trans (by sep_perm)
          (chain_links_ir_loop (block := block) (dq := dq) hctx selfPtr (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))
            (BitVec.ofNat 64 (u64VarintFieldEncodedLen currentEpoch)) (BitVec.ofNat 64 (e0 :: es0).length)
            e0 es0 bufPtr 0 _ hlen_lt (by dsimp only [chainLinksFieldEncodedLen] at hfit; omega) ?_)
        rw [Nat.zero_add]; ch_enter; refine ⟨fun hov7 => ?_, fun _ => ?_⟩
        · simp only [ConditionHolds] at hov7
          exact False.elim (add_ofNat_carry_false (by dsimp only [chainLinksFieldEncodedLen] at hfit; omega) hov7)
        · rw [ofNat_add_comm_eq, show BitVec.ofNat 64 ((e0 :: es0).length + chainLinksBodiesEncodedLen (e0 :: es0)) =
            BitVec.ofNat 64 (chainLinksFieldEncodedLen (e0 :: es0)) by unfold chainLinksFieldEncodedLen; congr 1; omega]
          exact Entails.trans (by dsimp only [restMem]; rw [ite_cap_ne_zero _ hcap0]; sep_perm) hB8
      have hB21 : currentEpoch = 0#64 → restMem ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab
          (fun rv => tailPost rv ∗ emp) 21 [.i64 selfPtr, .i64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))] tailPost := by
        intro hce; subst hce; dsimp only [restMem]; ch_enter
        refine v2_wpOps_load64 dq (BitVec.ofNat 64 links.length) rfl (hnext := ?_)
        ch_pure_steps
        rcases links with _ | ⟨e0, es0⟩
        · refine ⟨fun hne => ?_, fun _ => ?_⟩
          · exfalso; simp at hne
          · exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB22 rfl)
        · refine ⟨fun _ => ?_, fun hne => ?_⟩
          · exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB3 e0 es0 rfl)
          · exact False.elim (ofNat_pos_ne_zero_false (n := (e0 :: es0).length) (by simp) (by simp only [List.length_cons] at hcap_le ⊢; omega) (by simpa using hne))
      have hB2 : currentEpoch ≠ 0#64 → restMem ⊢ ctx -∗ wpBlock onExit (chainEncLenCfg pl) spqrChainEncLenIR ab
          (fun rv => tailPost rv ∗ emp) 2 [.i64 currentEpoch, .i64 selfPtr, .i64 (BitVec.ofNat 64 (i32VarintFieldEncodedLen direction))] tailPost := by
        intro hce; dsimp only [restMem]; ch_enter
        refine v2_wpOps_load64 dq (BitVec.ofNat 64 links.length) rfl (hnext := ?_)
        ch_pure_steps; rw [sh6_eq, u64_field_nonzero (by simpa using hce)]
        rcases links with _ | ⟨e0, es0⟩
        · refine ⟨fun _ => ?_, fun hze => ?_⟩
          · exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB22 rfl)
          · exfalso; simp at hze
        · refine ⟨fun hze => ?_, fun _ => ?_⟩
          · exact False.elim (ofNat_pos_eq_zero_false (n := (e0 :: es0).length) (by simp) (by simp only [List.length_cons] at hcap_le ⊢; omega) (by simpa using hze))
          · exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB3 e0 es0 rfl)
      refine Entails.trans (Q := restMem) (by dsimp only [restMem]; sep_perm) ?_
      dsimp only [restMem]; ch_enter
      refine v2_wpOps_load32_s64 dq direction rfl (hnext := ?_)
      ch_pure_steps
      refine ⟨fun hdir => ?_, fun hdir => ?_⟩
      · ch_enter; refine v2_wpOps_load64 dq currentEpoch rfl (hnext := ?_)
        ch_pure_steps; refine ⟨fun hce => ?_, fun hce => ?_⟩
        · rw [← i32_field_zero (by simpa using hdir)]; exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB2 (by simpa using hce))
        · rw [← i32_field_zero (by simpa using hdir)]; exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB21 (by simpa using hce))
      · ch_enter; refine v2_wpOps_load64 dq currentEpoch rfl (hnext := ?_)
        ch_pure_steps; rw [sh6_eq, i32_field_nonzero (by simpa using hdir)]; refine ⟨fun hce => ?_, fun hce => ?_⟩
        · exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB21 (by simpa using hce))
        · exact Entails.trans (by dsimp only [restMem]; sep_perm) (hB2 (by simpa using hce))
    | _ => exact False.elim hmatch.1
  · exact False.elim hmatch.2

end LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
