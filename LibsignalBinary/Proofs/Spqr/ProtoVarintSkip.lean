/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase

/-!
# SPQR v1.6.0 `prost::encoding::skip_field` Contract (`ProtoVarintSkip`)

Proves the `0-sorry` `AbiCallOk` contract `prost_skip_field_atom_ok` for `skipFieldAtom`
against `prostSkipFieldSpec` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintSkip

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType MIN_TAG decodeVarint decodeKey
  dropExact skipGroupLoop skipFieldNonGroup skipFieldAux skipField)
open LibsignalBinary.Proofs.Spqr.Defs (extProstDecodeErrorFromSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn
  prostDecodeVarintSpec prostSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (decodeVarintAtom skipFieldAtom skipFieldOffs
  veneersNone ProtoEncodePlacement ProtoVarintCodeCtx veneer_none_of_all reaches_pull_exists_4)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (Saved22 ErrFromHyp cursor_advance_bound
  ptsToU64_pair_eq trunc32_ze64 reaches_pull_pure_4 reaches_perm_from_2nd
  reaches_materialize_uninit_4th decodeVarintAux_ok_drop)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDec (prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase (SkipSavedStack SkipPost drop_chain
  suffix_of_drop_k skipFieldAux_ok_suffix skipGroupLoop_fuel_irrel skipGroupLoop_of_decodeVarint_err
  cursor_chain_ptr ptsTo_split_at_drop merge_sp16_pad32 prostDecodeErrOwn_peek_nz and_w0_ff_wt
  wireType_ofU64_of_lt6 wireType_ofU64_of_ge6 key_hi32_iff lsr_w_3_eq_innerTag
  skip_field_ret_err_at_7c skip_field_err_at_c4 skip_field_err_at_c0 skip_field_ok_at_170
  skip_field_drop_at_ac)
open LibsignalBinary.Proofs.Wire.Prost (prostDecodeErrorFromSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)

/-! ## `.startGroup` Loop (`+0xe8..0x170`) & Main `prost_skip_field_atom_ok` Theorem -/

private theorem reaches_to_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (k : ∃ Q_rest, Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post ∧ (rest ⊢ Q_rest)) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  let ⟨_, hh, hp⟩ := k; reaches_perm_from_2nd hh hp

private theorem reaches_materialize_uninit_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {addr : BitVec 64} {len : Nat} {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsToUninit addr len ∗ rest) post :=
  Reaches.mono_pre
    (by sep_perm : (A ∗ B ∗ C ∗ D ∗ ptsToUninit addr len ∗ rest) ⊢
      (A ∗ B ∗ (C ∗ D) ∗ ptsToUninit addr len ∗ rest))
    (reaches_materialize_uninit_4th fun bs hlen => Reaches.mono_pre (by sep_perm) (hk bs hlen))

private theorem reaches_peek_err_7th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E F rest : SepProp} {block : BitVec 64 → Nat → SepProp} {errPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hk : errPtr ≠ 0#64 →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ProstDecodeErrOwn block errPtr 0 ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ProstDecodeErrOwn block errPtr 0 ∗ rest) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
      (sepConj_mono_right D (sepConj_mono_right E (sepConj_mono_right F
        (sepConj_mono_left rest (prostDecodeErrOwn_peek_nz block errPtr)))))))) ?_
  refine Reaches.mono_pre
    (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ (⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr 0) ∗ rest) ⊢
      (⌜errPtr ≠ 0#64⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ProstDecodeErrOwn block errPtr 0 ∗ rest)))
    (Reaches.pure_left hk)

private theorem prostBufCursorOwn_intro (bufPtrPtr slicePtr curPtr : BitVec 64) (curBs : List (BitVec 8))
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs := by
  dsimp only [ProstBufCursorOwn]
  exact AtomSep.pure_sepConj_intro_left hbnd Entails.rfl

private theorem reaches_fold_cursor_9th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E F G H tail : SepProp} {post : BitVec 64 → SepProp}
    (bufPtrPtr slicePtr curPtr : BitVec 64) (curBs : List (BitVec 8))
    (hbnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr curBs ∗ tail) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗ tail) post :=
  Reaches.mono_pre (Entails.trans (by sep_perm)
    (sepConj_mono_right A (sepConj_mono_right B (sepConj_mono_right C
      (sepConj_mono_right D (sepConj_mono_right E (sepConj_mono_right F
        (sepConj_mono_right G (sepConj_mono_right H
          (sepConj_mono_left tail (prostBufCursorOwn_intro bufPtrPtr slicePtr curPtr curBs hbnd))))))))))) hk

private theorem and_w0_ff_wt' {x0 : BitVec 64} {wt : WireType} (hx0 : x0.truncate 8 = wt.toU32.truncate 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (x0.truncate 32) &&& 1095216660735#64)) =
      wt.toU32.zeroExtend 64 := by
  apply and_w0_ff_wt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [← hx0, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp [hi, show i < 32 by omega, show i < 64 by omega]

private theorem saved22_cast {rb r1 r2 : MachineRegs} (h : Saved22 rb r1)
    (heq : r2.x22 = r1.x22 ∧ r2.x23 = r1.x23 ∧ r2.x24 = r1.x24 ∧ r2.x25 = r1.x25 ∧
      r2.x26 = r1.x26 ∧ r2.x27 = r1.x27 ∧ r2.x28 = r1.x28 ∧
      r2.simd.v8.truncate 64 = r1.simd.v8.truncate 64 ∧
      r2.simd.v9.truncate 64 = r1.simd.v9.truncate 64 ∧
      r2.simd.v10.truncate 64 = r1.simd.v10.truncate 64 ∧
      r2.simd.v11.truncate 64 = r1.simd.v11.truncate 64 ∧
      r2.simd.v12.truncate 64 = r1.simd.v12.truncate 64 ∧
      r2.simd.v13.truncate 64 = r1.simd.v13.truncate 64 ∧
      r2.simd.v14.truncate 64 = r1.simd.v14.truncate 64 ∧
      r2.simd.v15.truncate 64 = r1.simd.v15.truncate 64 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Saved22 rb r2 := by
  rcases h with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases heq with ⟨q22, q23, q24, q25, q26, q27, q28, s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact ⟨q22.trans e22, q23.trans e23, q24.trans e24, q25.trans e25,
    q26.trans e26, q27.trans e27, q28.trans e28, s8.trans d8, s9.trans d9, s10.trans d10,
    s11.trans d11, s12.trans d12, s13.trans d13, s14.trans d14, s15.trans d15⟩

private theorem orr_wzr_eq (w : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 w)) =
      w.zeroExtend 64 := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
    BitVec.zero_or, trunc32_ze64]

private theorem ubfm3_lsr3_tag {key : BitVec 64} (hle : ¬ (key > 0xffffffff#64)) :
    BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 ((key.truncate 32).sshiftRight 3)
    else BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (key.truncate 32) >>> 3 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) =
      (key >>> 3).truncate 32 := by
  change BitVec.truncate 32 (BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3))) = (key >>> 3).truncate 32
  rw [trunc32_ze64, ← lsr_w_3_eq_innerTag hle]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_trans (key.truncate 32).isLt (by omega)),
    Nat.mod_eq_of_lt (by have := (key.truncate 32).isLt; omega)]

set_option maxRecDepth 2048 in
private theorem step_self_bl_12c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {cap : Nat}
    {spec : AtomSep.AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr skipFieldAtom.id + 0x130#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr skipFieldAtom.id + 0x12c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R) post := by
  have hw := Entails.trans hcode
    (AtomSep.ObjLink.codeAtomLoaded_word_noReloc (atom := skipFieldAtom) (pl := pl) (off := 0x12c)
      (hoff_align := rfl)
      (hoff_bound := of_decide_eq_true (rfl : decide (0x12c + 4 ≤ skipFieldAtom.bytes.length) = true))
      (hnone := rfl) (halign_atom := rfl))
  have hdup : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R) ⊢
      ⌜(pl.atomAddr skipFieldAtom.id + 0x12c#64).toNat % 4 = 0⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R) := by
    conv => lhs; rw [AtomSep.pers_dup_left ctx]
    exact sepConj_mono_left _ (Entails.trans hw (sepConj_elim_left _ _))
  refine Reaches.mono_pre hdup (Reaches.pure_left fun halign => ?_)
  have hcode_at := Entails.trans hw (sepConj_elim_right _ _)
  have hsub : pl.atomAddr skipFieldAtom.id - (pl.atomAddr skipFieldAtom.id + 0x12c#64) = -0x12c#64 := by
    have hb : pl.atomAddr skipFieldAtom.id = -0x12c#64 + (pl.atomAddr skipFieldAtom.id + 0x12c#64) := by
      rw [BitVec.add_comm _ 0x12c#64, ← BitVec.add_assoc,
        show (-0x12c#64 + 0x12c#64 : BitVec 64) = 0#64 from rfl, BitVec.zero_add]
    conv => lhs; arg 1; rw [hb]
    exact BitVec.add_sub_cancel (-0x12c#64) _
  have hpc4 : (pl.atomAddr skipFieldAtom.id + 0x12c#64) + 4#64 = pl.atomAddr skipFieldAtom.id + 0x130#64 := by
    rw [BitVec.add_assoc]; rfl
  exact AbiCallOk.step_bl_frameX30 hx30 hcode_at halign (by rw [hsub]; rfl) hsp hcap hok
    (fun rb' hcs => by rw [hpc4]; exact hcont rb' hcs)

private theorem saved22_post {rb r1 rPre rRet rCur : MachineRegs}
    (h1 : Saved22 rb r1) (hcal : CalleeSavedPreserved rPre rRet)
    (hgpr : rCur.x22 = r1.x22 ∧ rCur.x23 = r1.x23 ∧ rCur.x24 = r1.x24 ∧
      rCur.x25 = r1.x25 ∧ rCur.x26 = r1.x26 ∧ rCur.x27 = r1.x27 ∧ rCur.x28 = r1.x28 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hsimd_pre : rPre.simd.v8 = r1.simd.v8 ∧ rPre.simd.v9 = r1.simd.v9 ∧
      rPre.simd.v10 = r1.simd.v10 ∧ rPre.simd.v11 = r1.simd.v11 ∧
      rPre.simd.v12 = r1.simd.v12 ∧ rPre.simd.v13 = r1.simd.v13 ∧
      rPre.simd.v14 = r1.simd.v14 ∧ rPre.simd.v15 = r1.simd.v15 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hsimd_cur : rCur.simd.v8 = rRet.simd.v8 ∧ rCur.simd.v9 = rRet.simd.v9 ∧
      rCur.simd.v10 = rRet.simd.v10 ∧ rCur.simd.v11 = rRet.simd.v11 ∧
      rCur.simd.v12 = rRet.simd.v12 ∧ rCur.simd.v13 = rRet.simd.v13 ∧
      rCur.simd.v14 = rRet.simd.v14 ∧ rCur.simd.v15 = rRet.simd.v15 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Saved22 rb rCur := by
  rcases h1 with ⟨e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases hgpr with ⟨q22, q23, q24, q25, q26, q27, q28⟩
  rcases hsimd_pre with ⟨p8, p9, p10, p11, p12, p13, p14, p15⟩
  rcases hsimd_cur with ⟨c8, c9, c10, c11, c12, c13, c14, c15⟩
  exact ⟨q22.trans e22, q23.trans e23, q24.trans e24, q25.trans e25,
    q26.trans e26, q27.trans e27, q28.trans e28,
    by rw [c8, hcal.d8_eq, p8, d8], by rw [c9, hcal.d9_eq, p9, d9],
    by rw [c10, hcal.d10_eq, p10, d10], by rw [c11, hcal.d11_eq, p11, d11],
    by rw [c12, hcal.d12_eq, p12, d12], by rw [c13, hcal.d13_eq, p13, d13],
    by rw [c14, hcal.d14_eq, p14, d14], by rw [c15, hcal.d15_eq, p15, d15]⟩

private theorem skip_group_loop_at_e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (tag : BitVec 32) (depth' : Nat) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa sn : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hdepth'_lt : depth' < 2 ^ 32)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hven_ec : pl.veneerAt skipFieldAtom.id 0xec = none)
    (hven_c8 : pl.veneerAt skipFieldAtom.id 0xc8 = none)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl) (herr_from : ErrFromHyp onExit pl ctx heap block sn)
    (hdec_varint : ∀ (curPtr : BitVec 64) (s : List (BitVec 8)), s.length < 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
        (prostDecodeVarintSpec heap block bufPtrPtr slicePtr curPtr dq s
          pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (160 + sn)))
    (ih_depth : ∀ (wtI : WireType) (tagI : BitVec 32) (curPtr : BitVec 64) (s : List (BitVec 8)),
      s.length < 2 ^ 64 → AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
        (prostSkipFieldSpec heap block wtI tagI depth' bufPtrPtr slicePtr curPtr dq s
          pa sa (mallocPhysCost 72) (mallocSlotsCost 72) (96 * (depth' + 1) + 160 + sn))) :
    ∀ (n : Nat) (curBs : List (BitVec 8)) (rbCur : MachineRegs),
      curBs.length = n → curBs.length ≤ bs.length → curBs = bs.drop (bs.length - curBs.length) →
      skipField .startGroup tag bs (depth' + 1) = skipGroupLoop (skipFieldAux depth') curBs.length tag curBs →
      Saved22 rb rbCur →
      (rbCur.x19 = bufPtrPtr ∧ rbCur.x20.truncate 32 = BitVec.ofNat 32 depth' ∧
        rbCur.x21.truncate 32 = tag ∧ rbCur.sp = rb.sp - 96#64) →
      Reaches onExit (pl.atomAddr skipFieldAtom.id + 0xe8#64)
        (ctx ∗ regsOwn rbCur ∗ (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) sn rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
        (SkipPost heap block .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rbCur hlen_n hcur_le hcur_drop hgoal_eq hcs_in ⟨hx19, hx20, hx21, hspCur⟩
    cases rbCur; dsimp only at hx19 hx20 hx21 hspCur; rw [hx19, hspCur]
    have hcur_lt : curBs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt
    have hsplit := ptsTo_split_at_drop (dq := dq) hbnd_ptr.2.2 hcur_le hcur_drop
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)
    have hcur_bnd : curPtr.toNat + curBs.length ≤ 2 ^ 64 := by
      have hc := cursor_advance_bound hbnd_ptr.2.2 (k := bs.length - curBs.length) (by omega)
      rw [show bs.length - (bs.length - curBs.length) = curBs.length by omega] at hc
      exact hc
    dsimp only [SkipSavedStack]; conv => arg 3; rw [hsplit]
    sym_steps
    have hpure_dec : bufPtrPtr = bufPtrPtr ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
      ⟨rfl, hbudget.1, hbudget.2⟩
    have hpure_cur : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + curBs.length ≤ 2 ^ 64 := ⟨hbnd_ptr.1, hbnd_ptr.2.1, hcur_bnd⟩
    refine reaches_fold_cursor_9th bufPtrPtr slicePtr curPtr curBs hpure_cur ?_
    sym_call (hdec_varint curPtr curBs hcur_lt)
    have hcal_d : CalleeSavedPreserved _ _ := ‹_›
    cases hdec : decodeVarint curBs with
    | error err =>
      obtain ⟨e', he'⟩ := skipGroupLoop_of_decodeVarint_err (d := depth') (tag := tag) hdec
      conv => arg 3; simp only [sepConj_assoc]
      refine reaches_pull_exists_4 fun pa' => reaches_pull_exists_4 fun sa' => ?_
      conv => arg 3; simp only [sepConj_assoc]
      refine reaches_pull_pure_4 fun ⟨hx0, hpa', hsa'⟩ => ?_
      rw [hx0]; sym_steps to 0x7c; apply reaches_to_frame
      refine ⟨_, skip_field_ret_err_at_7c (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
        (dataPtr := dataPtr) (dq := dq) (bs := bs) (pa' := pa') (sa' := sa')
        hsp hsp_bound hpa' hsa' (hgoal_eq.trans he') (saved22_post hcs_in hcal_d) hcode ⟨rfl, rfl⟩,
        by dsimp only [SkipSavedStack]; rw [hsplit]; sep_perm⟩
    | ok p =>
      obtain ⟨key, rest⟩ := p
      obtain ⟨kd, hkd1, hkd_le, hrest_drop⟩ := decodeVarintAux_ok_drop 10 0 0#64 curBs hdec
      obtain ⟨f0, hlen_succ⟩ : ∃ f0, curBs.length = f0 + 1 := ⟨curBs.length - 1, by omega⟩
      have hsuf_c := suffix_of_drop_k hkd_le hrest_drop
      have hsuf_bs := drop_chain hcur_le hcur_drop hsuf_c.1 hsuf_c.2
      have hrest_lt : rest.length < n := by rw [← hlen_n, hrest_drop, List.length_drop]; omega
      let nextPtr := curPtr + BitVec.ofNat 64 (curBs.length - rest.length)
      have hptr_rest : curPtr + BitVec.ofNat 64 (curBs.length - rest.length) =
          dataPtr + BitVec.ofNat 64 (bs.length - rest.length) :=
        cursor_chain_ptr dataPtr hbs_lt hcur_le hsuf_c.1
      conv => arg 3; dsimp only [ProstBufCursorOwn]; simp only [sepConj_assoc]
      refine reaches_pull_pure_4 fun ⟨hx0, hx1⟩ => reaches_pull_pure_4 fun _ => ?_
      rw [hx0, hx1]; sym_steps; sym_branch hkey_hi
      · have hgt32 : key > 0xffffffff#64 := key_hi32_iff.mp hkey_hi
        have hloop_err : skipField .startGroup tag bs (depth' + 1) = .error (.invalidKey key) := by
          rw [hgoal_eq, hlen_succ]
          simp [skipGroupLoop, decodeKey, hdec, hgt32, Bind.bind, Except.bind]
        sym_steps to 0xc4
        refine reaches_materialize_uninit_5th fun pad32 hpad32 => ?_
        have hm16 : (ptsTo (rb.sp - 96#64) .full (leBytes64 0x8000000000000004#64) ∗
            ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes64 key) ∗
            ptsTo (rb.sp - 96#64 + 16#64) .full pad32) =
            ptsTo (rb.sp - 96#64) .full (leBytes64 0x8000000000000004#64 ++ (leBytes64 key ++ pad32)) := by
          rw [← sepConj_assoc]
          change (ptsToU64 (rb.sp - 96#64) .full 0x8000000000000004#64 ∗
            ptsToU64 (rb.sp - 96#64 + 8#64) .full key) ∗ ptsTo (rb.sp - 96#64 + 16#64) .full pad32 = _
          rw [← ptsToU64_pair_eq (rb.sp - 96#64) 0x8000000000000004#64 key]
          exact merge_sp16_pad32 (rb.sp - 96#64) 0x8000000000000004#64 key pad32 hpad32
        apply reaches_to_frame
        refine ⟨_, skip_field_err_at_c4 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
          (dataPtr := dataPtr) (curPtr := nextPtr) (curLenWord := BitVec.ofNat 64 rest.length)
          (tagWord := 0x8000000000000004#64) (dq := dq) (bs := bs) (tail40 := leBytes64 key ++ pad32)
          hsp hsp_bound hbudget (k := 4) (by omega) rfl
          (by rw [List.length_append, hpad32]; rfl) hloop_err (saved22_post hcs_in hcal_d)
          hcode hven_c8 herr_from rfl, by dsimp only [SkipSavedStack]; rw [← hm16, hsplit]; sep_perm⟩
      · have hle32 : ¬ (key > 0xffffffff#64) :=
          fun h => Bool.false_ne_true (hkey_hi.symm.trans (key_hi32_iff.mpr h))
        sym_steps; sym_branch hwt_ge6
        · have hwt_none := wireType_ofU64_of_ge6 (of_decide_eq_true hwt_ge6)
          have hloop_err : skipField .startGroup tag bs (depth' + 1) =
              .error (.invalidWireType (key &&& 0x7#64)) := by
            rw [hgoal_eq, hlen_succ]
            simp [skipGroupLoop, decodeKey, hdec, hle32, hwt_none, Bind.bind, Except.bind]
          sym_steps to 0xc4
          refine reaches_materialize_uninit_4th fun pad32 hpad32 => ?_
          have hm16 := merge_sp16_pad32 (rb.sp - 96#64) 0x8000000000000003#64 (key &&& 0x7#64) pad32 hpad32
          apply reaches_to_frame
          refine ⟨_, skip_field_err_at_c4 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
            (dataPtr := dataPtr) (curPtr := nextPtr) (curLenWord := BitVec.ofNat 64 rest.length)
            (tagWord := 0x8000000000000003#64) (dq := dq) (bs := bs)
            (tail40 := leBytes64 (key &&& 0x7#64) ++ pad32)
            hsp hsp_bound hbudget (k := 3) (by omega) rfl
            (by rw [List.length_append, hpad32]; rfl) hloop_err (saved22_post hcs_in hcal_d)
            hcode hven_c8 herr_from rfl, by dsimp only [SkipSavedStack]; rw [← hm16, hsplit]; sep_perm⟩
        · have hlt6 : key &&& 0x7#64 < 6#64 := by
            by_contra hge; exact (of_decide_eq_false hwt_ge6) (BitVec.not_lt.mp hge)
          obtain ⟨innerWt, hwt_some, hwt_val⟩ := wireType_ofU64_of_lt6 hlt6
          let innerTag : BitVec 32 := (key >>> 3).truncate 32
          sym_steps; sym_branch htag0
          · have htag_eq0 : innerTag = 0#32 := by
              have h := beq_iff_eq.mp htag0; rw [ubfm3_lsr3_tag hle32] at h; exact h
            have hlt_min : innerTag < MIN_TAG := by rw [htag_eq0]; decide
            have hloop_err : skipField .startGroup tag bs (depth' + 1) = .error (.invalidTag innerTag) := by
              rw [hgoal_eq, hlen_succ]
              simp [skipGroupLoop, decodeKey, hdec, hle32, hwt_some, innerTag, hlt_min, Bind.bind, Except.bind]
            sym_steps to 0xc0; apply reaches_to_frame
            refine ⟨_, skip_field_err_at_c0 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
              (dataPtr := dataPtr) (curPtr := nextPtr) (curLenWord := BitVec.ofNat 64 rest.length)
              (dq := dq) (bs := bs) hsp hsp_bound hbudget (k := 5) (by omega) rfl
              hloop_err (saved22_post hcs_in hcal_d) hcode hven_c8 herr_from ⟨rfl, rfl⟩,
              by dsimp only [SkipSavedStack]; rw [hsplit]; sep_perm⟩
          · have htag_ne0 : innerTag ≠ 0#32 := fun hz => by
              rw [ubfm3_lsr3_tag hle32] at htag0
              exact absurd (beq_iff_eq.mpr hz) (by rw [htag0]; decide)
            have hge_min : ¬ (innerTag < MIN_TAG) := fun hlt => by
              have h : innerTag.toNat < 1 := BitVec.lt_def.mp hlt
              exact htag_ne0 (BitVec.eq_of_toNat_eq (show innerTag.toNat = 0 by omega))
            have hdk_ok : decodeKey curBs = .ok ((innerTag, innerWt), rest) := by
              simp [decodeKey, hdec, hle32, hwt_some, innerTag, hge_min, Bind.bind, Except.bind]
            conv => arg 3; rw [hwt_val]
            have hnon_end : ∀ (hw_ne : (innerWt == .endGroup) = false) (w20 w21 : BitVec 64)
                (hw20 : w20.truncate 32 = BitVec.ofNat 32 depth') (hw21 : w21.truncate 32 = tag)
                (rbStep : MachineRegs) (hcs_step : Saved22 rb rbStep)
                (hr_step : rbStep.x0 = innerWt.toU32.zeroExtend 64 ∧ rbStep.x1.truncate 32 = innerTag ∧
                  rbStep.x2 = bufPtrPtr ∧ rbStep.x3 = (w20.truncate 32).zeroExtend 64 ∧
                  rbStep.x19 = bufPtrPtr ∧ rbStep.x20 = w20 ∧ rbStep.x21 = w21 ∧ rbStep.sp = rb.sp - 96#64)
                {S_mem : SepProp}
                (hS_eq : S_mem ⊢ ptsToU64 bufPtrPtr .full slicePtr ∗
                  ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
                  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
                  ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (rb.sp - 96#64) 48 ∗
                  SkipSavedStack (depth' + 1) sn rb),
                Reaches onExit (pl.atomAddr skipFieldAtom.id + 0x12c#64)
                  (ctx ∗ regsOwn rbStep ∗ S_mem)
                  (SkipPost heap block .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs pa sa sn rb) := by
              intro hw_ne w20 w21 hw20 hw21 rbStep hcs_step
                ⟨hx0_s, hx1_s, hx2_s, hx3_s, hx19_s, hx20_s, hx21_s, hsp_s⟩ S_mem hS_eq
              refine reaches_perm_from_2nd ?_ hS_eq; dsimp only [SkipSavedStack]
              cases rbStep with
              | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15 rx16 rx17
                  rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp rp rf rsimd =>
                dsimp only at hx0_s hx1_s hx2_s hx3_s hx19_s hx20_s hx21_s hsp_s
                rw [hx0_s, hx2_s, hx3_s, hx19_s, hx20_s, hx21_s, hsp_s]
                let restPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
                have hsplit_rest := ptsTo_split_at_drop (dq := dq) hbnd_ptr.2.2 hsuf_bs.1 hsuf_bs.2
                have hrest_bnd : restPtr.toNat + rest.length ≤ 2 ^ 64 := by
                  have hc := cursor_advance_bound hbnd_ptr.2.2 (k := bs.length - rest.length) (by omega)
                  rw [show bs.length - (bs.length - rest.length) = rest.length by omega] at hc
                  exact hc
                have hpure_rec : (innerWt.toU32.zeroExtend 64).truncate 8 = innerWt.toU32.truncate 8 ∧
                    rx1.truncate 32 = innerTag ∧ bufPtrPtr = bufPtrPtr ∧
                    ((w20.truncate 32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 depth' ∧
                    depth' < 2 ^ 32 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa := by
                  refine ⟨?_, hx1_s, rfl, by rw [trunc32_ze64, hw20], hdepth'_lt, hbudget.1, hbudget.2⟩
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 32 by omega]
                have hpure_rcur : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
                    restPtr.toNat + rest.length ≤ 2 ^ 64 := ⟨hbnd_ptr.1, hbnd_ptr.2.1, hrest_bnd⟩
                have hsp96 : (rb.sp - 96#64).toNat % 16 = 0 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))]
                  change (rb.sp.toNat - 96) % 16 = 0; omega
                apply reaches_to_frame
                refine ⟨_, step_self_bl_12c (cap := 96 * (depth' + 1 + 1) + 160 + sn - 96)
                  (R := ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
                    ptsToUninit (rb.sp - 96#64) 48 ∗
                    ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                    ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x21) ∗
                    ptsToUninit (rb.sp - 96#64 + 72#64) 8 ∗
                    ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19))
                  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ hcode hsp96
                  (by dsimp only [prostSkipFieldSpec]; omega)
                  (ih_depth innerWt innerTag restPtr rest (Nat.lt_of_le_of_lt hsuf_bs.1 hbs_lt))
                  (fun rb_ret hcal_r => ?_),
                  by dsimp only [prostSkipFieldSpec]; rw [hsplit_rest]
                     refine Entails.trans (by sep_perm)
                       (sepConj_mono_right _ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hpure_rec
                         (sepConj_mono_left _
                           (prostBufCursorOwn_intro bufPtrPtr slicePtr restPtr rest hpure_rcur)))))⟩
                have e19 := hcal_r.x19_eq; have e20 := hcal_r.x20_eq; have e21 := hcal_r.x21_eq
                have e22 := hcal_r.x22_eq; have e23 := hcal_r.x23_eq; have e24 := hcal_r.x24_eq
                have e25 := hcal_r.x25_eq; have e26 := hcal_r.x26_eq; have e27 := hcal_r.x27_eq
                have e28 := hcal_r.x28_eq; have esp := hcal_r.sp_eq
                cases rb_ret
                dsimp only at e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 esp
                rw [e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, esp]
                conv => arg 3; dsimp only [prostSkipFieldSpec, skipField]
                cases hsi : skipFieldAux depth' innerWt innerTag rest with
                | error errI =>
                  have hloop_err : skipField .startGroup tag bs (depth' + 1) = .error errI := by
                    rw [hgoal_eq, hlen_succ]
                    simp [skipGroupLoop, hdk_ok, hw_ne, hsi, Bind.bind, Except.bind]
                  conv => arg 3; simp only [sepConj_assoc]
                  refine reaches_pull_exists_4 fun pa' => reaches_pull_exists_4 fun sa' => ?_
                  conv => arg 3; simp only [sepConj_assoc]
                  refine reaches_pull_pure_4 fun ⟨hpa', hsa'⟩ => ?_
                  refine reaches_peek_err_7th fun herr_nz => ?_
                  sym_branch hcbz_err
                  · exact absurd (beq_iff_eq.mp hcbz_err) herr_nz
                  · sym_steps to 0x7c; apply reaches_to_frame
                    refine ⟨_, skip_field_ret_err_at_7c (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
                      (dataPtr := dataPtr) (dq := dq) (bs := bs) (pa' := pa') (sa' := sa')
                      hsp hsp_bound hpa' hsa' hloop_err (saved22_post hcs_step hcal_r) hcode ⟨rfl, rfl⟩,
                      by dsimp only [SkipSavedStack]; rw [hsplit_rest]; sep_perm⟩
                | ok rest' =>
                  have hsuf_r' := skipFieldAux_ok_suffix depth' innerWt innerTag rest rest' hsi
                  have hsuf_bs' := drop_chain hsuf_bs.1 hsuf_bs.2 hsuf_r'.1 hsuf_r'.2
                  have hptr_r' : restPtr + BitVec.ofNat 64 (rest.length - rest'.length) =
                      dataPtr + BitVec.ofNat 64 (bs.length - rest'.length) :=
                    cursor_chain_ptr dataPtr hbs_lt hsuf_bs.1 hsuf_r'.1
                  have hgoal_eq' : skipField .startGroup tag bs (depth' + 1) =
                      skipGroupLoop (skipFieldAux depth') rest'.length tag rest' := by
                    rw [hgoal_eq, hlen_succ]
                    simp only [skipGroupLoop, hdk_ok, hw_ne, Bool.false_eq_true, ↓reduceIte, hsi,
                      Bind.bind, Except.bind]
                    exact skipGroupLoop_fuel_irrel
                      (fun w t s s' h => (skipFieldAux_ok_suffix depth' w t s s' h).1)
                      f0 rest' f0 tag (by omega) (by omega)
                  conv => arg 3; dsimp only [ProstBufCursorOwn]; simp only [sepConj_assoc]
                  refine reaches_pull_pure_4 fun hx0_z => reaches_pull_pure_4 fun _ => ?_
                  rw [hx0_z]; sym_steps to 0xe8; apply reaches_to_frame
                  refine ⟨_, ih rest'.length (by omega) rest' _ rfl hsuf_bs'.1 hsuf_bs'.2 hgoal_eq'
                    (saved22_post hcs_step hcal_r) ⟨rfl, hw20, hw21, rfl⟩,
                    by dsimp only [SkipSavedStack]; rw [hptr_r', hsplit_rest]; sep_perm⟩
            cases innerWt with
            | endGroup =>
              sym_steps; sym_branch htag_ne
              · have hne_tag : (innerTag != tag) = true := by
                  have h := htag_ne; rw [ubfm3_lsr3_tag hle32, hx21] at h; exact h
                have hloop_err : skipField .startGroup tag bs (depth' + 1) =
                    .error .unexpectedEndGroupTag := by
                  rw [hgoal_eq, hlen_succ]; simp [skipGroupLoop, hdk_ok, hne_tag, Bind.bind, Except.bind]
                sym_steps to 0xc0; apply reaches_to_frame
                refine ⟨_, skip_field_err_at_c0 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
                  (dataPtr := dataPtr) (curPtr := nextPtr) (curLenWord := BitVec.ofNat 64 rest.length)
                  (dq := dq) (bs := bs) hsp hsp_bound hbudget (k := 9) (by omega) rfl
                  hloop_err (saved22_post hcs_in hcal_d) hcode hven_c8 herr_from ⟨rfl, rfl⟩,
                  by dsimp only [SkipSavedStack]; rw [hsplit]; sep_perm⟩
              · have heq_tag : (innerTag != tag) = false := by
                  have hd := htag_ne; rw [ubfm3_lsr3_tag hle32, hx21] at hd; exact hd
                have hloop_ok : skipField .startGroup tag bs (depth' + 1) = .ok rest := by
                  rw [hgoal_eq, hlen_succ]; simp [skipGroupLoop, hdk_ok, heq_tag, Bind.bind, Except.bind]
                apply reaches_to_frame
                refine ⟨_, skip_field_ok_at_170 (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
                  (dataPtr := dataPtr) (dq := dq) (bs := bs) (curBs := rest)
                  hsp hsp_bound hbnd_ptr hsuf_bs.1 hloop_ok (saved22_post hcs_in hcal_d) hcode ⟨rfl, rfl⟩,
                  by dsimp only [SkipSavedStack]; rw [hptr_rest, hsplit]; sep_perm⟩
            | _ =>
              sym_steps to 0x12c; apply reaches_to_frame
              refine ⟨_, hnon_end rfl _ _ hx20 hx21 _ (saved22_post hcs_in hcal_d)
                ⟨by dsimp only; exact orr_wzr_eq _,
                  by dsimp only; rw [trunc32_ze64, ubfm3_lsr3_tag hle32],
                  rfl, by dsimp only; exact orr_wzr_eq _, rfl, rfl, rfl, rfl⟩ Entails.rfl,
                by dsimp only [SkipSavedStack]; rw [hptr_rest, hsplit]; sep_perm⟩

/-- Single-atom `0-sorry` `AbiCallOk` contract for `prost::encoding::skip_field::<&[u8]>`, taking
only `skipFieldAtom`'s `CodeAtomLoaded`, its veneer checks, and direct `AbiCallOk` contracts for
`decode_varint` and `DecodeError::from`. -/
theorem prost_skip_field_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hbs_lt : bs.length < 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded skipFieldAtom pl)
    (hven : veneersNone pl skipFieldAtom.id skipFieldOffs = true)
    (hdec_varint : ∀ (curPtr : BitVec 64) (s : List (BitVec 8)), s.length < 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
        (prostDecodeVarintSpec heap block bufPtrPtr slicePtr curPtr dq s
          physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
        (96 * (depth + 1) + 160 + allocStackNeed)) := by
  have hven_6c : pl.veneerAt skipFieldAtom.id 0x6c = none := veneer_none_of_all hven
  have hven_9c : pl.veneerAt skipFieldAtom.id 0x9c = none := veneer_none_of_all hven
  have hven_c8 : pl.veneerAt skipFieldAtom.id 0xc8 = none := veneer_none_of_all hven
  have hven_ec : pl.veneerAt skipFieldAtom.id 0xec = none := veneer_none_of_all hven
  revert wt tag dataPtr bs hbs_lt
  induction depth using Nat.strongRecOn with
  | ind depth ih_depth =>
    intro wt tag dataPtr bs hbs_lt; apply AbiCallOk.of_exact_stack; intro rb hsp
    conv => arg 3; dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]; simp only [sepConj_assoc]
    refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, hdepth_lt, hp_le, hs_le⟩ =>
      reaches_pull_pure_4 fun hbnd_ptr => ?_
    subst hx2; cases depth with
    | zero =>
      sym_stack_alloc 96; have hsp_bound : 96 ≤ rb.sp.toNat := ‹_›
      sym_steps; sym_branch hcbz0
      · sym_steps to 0xc0; apply reaches_to_frame
        refine ⟨_, skip_field_err_at_c0 (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
          (dataPtr := dataPtr) (curPtr := dataPtr) (curLenWord := BitVec.ofNat 64 bs.length)
          (dq := dq) (bs := bs) (pa := physAvail) (sa := slotsAvail) (sn := allocStackNeed)
          hsp hsp_bound ⟨hp_le, hs_le⟩ (k := 2) (by omega) rfl
          (show skipField wt tag bs 0 = .error .recursionLimitExceeded from rfl)
          (saved22_cast (Saved22.refl rb)) hcode hven_c8 herr_from ⟨rfl, rfl⟩,
          by dsimp only [SkipSavedStack]; sep_perm⟩
      · exfalso; rw [hx3] at hcbz0; simp at hcbz0
    | succ depth' =>
      sym_stack_alloc 96; have hsp_bound : 96 ≤ rb.sp.toNat := ‹_›
      sym_steps; sym_branch hcbz_s
      · exfalso; have hz := beq_iff_eq.mp hcbz_s; rw [hx3] at hz
        have ht := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt] at ht
        exact Nat.succ_ne_zero depth' ht
      · sym_steps to 0x20
        conv => arg 3; rw [and_w0_ff_wt' hx0]
        have hpure_dec : rb.x2 = rb.x2 ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail :=
          ⟨rfl, hp_le, hs_le⟩
        have hpure_cur := hbnd_ptr
        have hd0 : dataPtr = dataPtr + BitVec.ofNat 64 (bs.length - bs.length) := by simp
        cases wt with
        | varint =>
          conv => arg 3; rw [show WireType.varint.toU32 = 0#32 from rfl]
          sym_steps
          refine reaches_fold_cursor_9th rb.x2 slicePtr dataPtr bs hpure_cur ?_
          sym_call (hdec_varint dataPtr bs hbs_lt)
          have hcal_d : CalleeSavedPreserved _ _ := ‹_›
          cases hdec : decodeVarint bs with
          | error err =>
            have hskip_err : skipField .varint tag bs (depth' + 1) = .error err := by
              simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind]
            conv => arg 3; simp only [sepConj_assoc]
            refine reaches_pull_exists_4 fun pa' => reaches_pull_exists_4 fun sa' => ?_
            conv => arg 3; simp only [sepConj_assoc]
            refine reaches_pull_pure_4 fun ⟨hx0_e, hpa', hsa'⟩ => ?_
            rw [hx0_e]; sym_steps to 0x7c; apply reaches_to_frame
            refine ⟨_, skip_field_ret_err_at_7c (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
              (dataPtr := dataPtr) (dq := dq) (bs := bs) (pa := physAvail) (sa := slotsAvail)
              (pa' := pa') (sa' := sa') (sn := allocStackNeed)
              hsp hsp_bound hpa' hsa' hskip_err (saved22_post (Saved22.refl rb) hcal_d) hcode ⟨rfl, rfl⟩,
              by dsimp only [SkipSavedStack]; sep_perm⟩
          | ok p =>
            obtain ⟨_, rest⟩ := p; obtain ⟨kd, _, hkd_le, hd⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
            have hskip_ok : skipField .varint tag bs (depth' + 1) = .ok rest := by
              simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind]
            conv => arg 3; dsimp only [ProstBufCursorOwn]; simp only [sepConj_assoc]
            refine reaches_pull_pure_4 fun ⟨hx0_ok, _⟩ => reaches_pull_pure_4 fun _ => ?_
            rw [hx0_ok]; sym_steps to 0x170; apply reaches_to_frame
            refine ⟨_, skip_field_ok_at_170 (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
              (dataPtr := dataPtr) (dq := dq) (bs := bs) (curBs := rest)
              (pa := physAvail) (sa := slotsAvail) (sn := allocStackNeed)
              hsp hsp_bound hbnd_ptr (suffix_of_drop_k hkd_le hd).1
              hskip_ok (saved22_post (Saved22.refl rb) hcal_d) hcode ⟨rfl, rfl⟩,
              by dsimp only [SkipSavedStack]; sep_perm⟩
        | SixtyFourBit =>
          conv => arg 3; rw [show WireType.SixtyFourBit.toU32 = 1#32 from rfl]
          sym_steps to 0xac; apply reaches_to_frame
          refine ⟨_, skip_field_drop_at_ac (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
            (dataPtr := dataPtr) (dq := dq) (bs := bs) (n := 8) (curBs := bs)
            (pa := physAvail) (sa := slotsAvail) (sn := allocStackNeed)
            hsp hsp_bound hbs_lt hbnd_ptr ⟨hp_le, hs_le⟩ (by omega) (Nat.le_refl _) rfl
            (saved22_cast (Saved22.refl rb)) hcode hven_c8 herr_from ⟨rfl, rfl, rfl⟩,
            by dsimp only [SkipSavedStack]; conv => rhs; arg 2; arg 2; arg 2; arg 1; rw [← hd0]
               sep_perm⟩
        | ThirtyTwoBit =>
          conv => arg 3; rw [show WireType.ThirtyTwoBit.toU32 = 5#32 from rfl]
          sym_steps to 0xac; apply reaches_to_frame
          refine ⟨_, skip_field_drop_at_ac (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
            (dataPtr := dataPtr) (dq := dq) (bs := bs) (n := 4) (curBs := bs)
            (pa := physAvail) (sa := slotsAvail) (sn := allocStackNeed)
            hsp hsp_bound hbs_lt hbnd_ptr ⟨hp_le, hs_le⟩ (by omega) (Nat.le_refl _) rfl
            (saved22_cast (Saved22.refl rb)) hcode hven_c8 herr_from ⟨rfl, rfl, rfl⟩,
            by dsimp only [SkipSavedStack]; conv => rhs; arg 2; arg 2; arg 2; arg 1; rw [← hd0]
               sep_perm⟩
        | lengthDelimited =>
          conv => arg 3; rw [show WireType.lengthDelimited.toU32 = 2#32 from rfl]
          sym_steps
          refine reaches_fold_cursor_9th rb.x2 slicePtr dataPtr bs hpure_cur ?_
          sym_call (hdec_varint dataPtr bs hbs_lt)
          have hcal_d : CalleeSavedPreserved _ _ := ‹_›
          cases hdec : decodeVarint bs with
          | error err =>
            have hskip_err : skipField .lengthDelimited tag bs (depth' + 1) = .error err := by
              simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind]
            conv => arg 3; simp only [sepConj_assoc]
            refine reaches_pull_exists_4 fun pa' => reaches_pull_exists_4 fun sa' => ?_
            conv => arg 3; simp only [sepConj_assoc]
            refine reaches_pull_pure_4 fun ⟨hx0_e, hpa', hsa'⟩ => ?_
            rw [hx0_e]; sym_steps to 0x7c; apply reaches_to_frame
            refine ⟨_, skip_field_ret_err_at_7c (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
              (dataPtr := dataPtr) (dq := dq) (bs := bs) (pa := physAvail) (sa := slotsAvail)
              (pa' := pa') (sa' := sa') (sn := allocStackNeed)
              hsp hsp_bound hpa' hsa' hskip_err (saved22_post (Saved22.refl rb) hcal_d) hcode ⟨rfl, rfl⟩,
              by dsimp only [SkipSavedStack]; sep_perm⟩
          | ok p =>
            obtain ⟨len, rest⟩ := p; obtain ⟨kd, _, hkd_le, hd⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec
            have hskip_drop : skipField .lengthDelimited tag bs (depth' + 1) = dropExact len.toNat rest := by
              simp [skipField, skipFieldAux, skipFieldNonGroup, hdec, Bind.bind, Except.bind]
            conv => arg 3; dsimp only [ProstBufCursorOwn]; simp only [sepConj_assoc]
            refine reaches_pull_pure_4 fun ⟨hx0_ok, hx1_ok⟩ => reaches_pull_pure_4 fun _ => ?_
            rw [hx0_ok, hx1_ok]; sym_steps to 0xac; apply reaches_to_frame
            refine ⟨_, skip_field_drop_at_ac (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
              (dataPtr := dataPtr) (dq := dq) (bs := bs) (n := len.toNat) (curBs := rest)
              (pa := physAvail) (sa := slotsAvail) (sn := allocStackNeed)
              hsp hsp_bound hbs_lt hbnd_ptr ⟨hp_le, hs_le⟩ len.isLt (suffix_of_drop_k hkd_le hd).1
              hskip_drop (saved22_post (Saved22.refl rb) hcal_d) hcode hven_c8 herr_from ⟨by simp, rfl, rfl⟩,
              by dsimp only [SkipSavedStack]; sep_perm⟩
        | endGroup =>
          conv => arg 3; rw [show WireType.endGroup.toU32 = 4#32 from rfl]
          sym_steps to 0xc0; apply reaches_to_frame
          refine ⟨_, skip_field_err_at_c0 (rb := rb) (bufPtrPtr := rb.x2) (slicePtr := slicePtr)
            (dataPtr := dataPtr) (curPtr := dataPtr) (curLenWord := BitVec.ofNat 64 bs.length)
            (dq := dq) (bs := bs) (pa := physAvail) (sa := slotsAvail) (sn := allocStackNeed)
            hsp hsp_bound ⟨hp_le, hs_le⟩ (k := 9) (by omega) rfl rfl
            (saved22_cast (Saved22.refl rb)) hcode hven_c8 herr_from ⟨rfl, rfl⟩,
            by dsimp only [SkipSavedStack]; sep_perm⟩
        | startGroup =>
          conv => arg 3; rw [show WireType.startGroup.toU32 = 3#32 from rfl]
          sym_steps to 0xe8
          have hx20_init : (BitVec.zeroExtend 64 (rb.x3.truncate 32 - BitVec.truncate 32 1#64)).truncate 32 =
              BitVec.ofNat 32 depth' := by
            rw [trunc32_ze64]; change rb.x3.truncate 32 - 1#32 = BitVec.ofNat 32 depth'
            rw [hx3]; apply BitVec.eq_of_toNat_eq
            have hle1 : 1#32 ≤ BitVec.ofNat 32 (depth' + 1) := by
              rw [BitVec.le_def, show (1#32).toNat = 1 from rfl, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hdepth_lt]; omega
            rw [BitVec.toNat_sub_of_le hle1, show (1#32).toNat = 1 from rfl, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt,
              Nat.mod_eq_of_lt (by omega : depth' < 2 ^ 32)]; omega
          have hx21_init : (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x1)))).truncate 32 = tag := by
            rw [trunc32_ze64, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
              BitVec.zero_or, trunc32_ze64]
            exact hx1
          apply reaches_to_frame
          refine ⟨_, skip_group_loop_at_e8 tag depth' rb.x2 slicePtr dataPtr dq bs
            physAvail slotsAvail allocStackNeed rb hsp hsp_bound hbs_lt (by omega) hbnd_ptr
            ⟨hp_le, hs_le⟩ hven_ec hven_c8 hcode herr_from hdec_varint
            (fun wtI tagI curPtr s hs_lt => ih_depth depth' (Nat.lt_succ_self depth') wtI tagI curPtr s hs_lt)
            bs.length bs _ rfl (Nat.le_refl _) (by simp) rfl (saved22_cast (Saved22.refl rb))
            ⟨rfl, hx20_init, hx21_init, rfl⟩,
            by dsimp only [SkipSavedStack]; conv => rhs; arg 2; arg 2; arg 2; arg 1; rw [← hd0]
               sep_perm⟩

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::skip_field::<&[u8]>`. -/
theorem prost_skip_field_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hbs_lt : bs.length < 2 ^ 64) (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
        (96 * (depth + 1) + 160 + allocStackNeed)) :=
  prost_skip_field_of_code heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
    physAvail slotsAvail allocStackNeed hbs_lt
    (Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))))))
    hpl.ven_skip_field
    (fun curPtr s hs_lt => prost_decode_varint_atom_ok heap block bufPtrPtr slicePtr curPtr dq s
      physAvail slotsAvail allocStackNeed hs_lt hpl hctx herr_from)
    herr_from

end LibsignalBinary.Proofs.Spqr.ProtoVarintSkip
