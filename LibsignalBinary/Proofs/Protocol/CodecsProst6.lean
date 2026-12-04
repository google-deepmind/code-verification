/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst5 -- proof-setup: allow-public-import

/-!
# `prost::encoding::skip_field` Self-Call & `.startGroup` Post-Key Dispatch (`Protocol.CodecsProst6`)

Proves `sret` stack-frame cleanup helpers, the intra-atom `bl +0x0` (`+0x158`) step lemma, and the
`.startGroup` post-varint key dispatch (`+0x128`) for `prostSkipFieldAtom` (`P042`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists_sepConj_left
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  bupd_frame_r ptsTo_uninit_of_full ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint skipField skipGroup)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostSkipFieldAtom ProstBufCursorOwn
  prostDecodeErr0Own_peek_nz prostSkipFieldSpec prostSkipFieldSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  Saved23 cursor_advance_bound ptsToU64_pair_eq
  reaches_to_frame
  reaches_materialize_uninit_from_2nd reaches_replace_from_2nd
)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (
  drop_chain skipField_some_suffix
  skipGroup_of_key_ge32 skipGroup_of_wt_none skipGroup_of_tag_zero
  skipGroup_endGroup skipGroup_nonEndGroup
  cursor_chain_ptr ptsTo_split_at_drop
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff
  SkipSavedStack SkipPost
  skip_ret_err_at_1fc skip_err_at_284 skip_err_at_280 skip_ok_at_1c4
)

/-! ## 1. Framing, `sret` Cleanup, & Self-Call (`+0x158`) Helpers -/

theorem reaches_pull_exists_from_2nd {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp} (hextract : rest ⊢ (∃ₛ x, Φ x) ∗ F)
    (hk : ∀ x, Reaches onExit pc (ctx ∗ regsOwn r ∗ (Φ x ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ∃ₛ x, Φ x ∗ (ctx ∗ regsOwn r ∗ F))
    (by rw [← sepExists_sepConj_left]
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x))

theorem reaches_pull_pure_from_2nd {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp} (hextract : rest ⊢ ⌜P⌝ ∗ F)
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ F) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn r ∗ F))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.pure_left hk)

theorem reaches_pull_pure_head2 {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {A B : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ (A ∗ B)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ ((⌜P⌝ ∗ A) ∗ B)) post :=
  reaches_pull_pure_from_2nd (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) hk

theorem reaches_pull_pure_after_sb {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {SB A B : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ (SB ∗ A ∗ B)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ (SB ∗ (⌜P⌝ ∗ A) ∗ B)) post :=
  reaches_pull_pure_from_2nd (by sep_perm) hk

theorem ptsToU64_0_split32 (p : BitVec 64) (_hbd : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32)
    (by simp [leBytes32])
  change ptsTo p .full (leBytes64 0#64) = _
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from rfl, h,
    show (leBytes32 0#32).length = 4 from rfl]; rfl

theorem ptsToU64_1_split32 (p : BitVec 64) (_hbd : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32)
    (by simp [leBytes32])
  change ptsTo p .full (leBytes64 1#64) = _
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl, h,
    show (leBytes32 1#32).length = 4 from rfl]; rfl

theorem sret24_ok_to_uninit48 (sp0 a b : BitVec 64) (w0 w1 : BitVec 32)
    (_hbd : sp0.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU32 sp0 .full w0 ∗ ptsToU32 (sp0 + 4#64) .full w1 ∗
      ptsToU64 (sp0 + 8#64) .full a ∗ ptsToU64 (sp0 + 16#64) .full b ∗
      ptsToUninit (sp0 + 24#64) 24) ⊢ Carbon.bupd (ptsToUninit sp0 48) := by
  have h04 : (ptsToU32 sp0 .full w0 ∗ ptsToU32 (sp0 + 4#64) .full w1) =
      ptsTo sp0 .full (leBytes32 w0 ++ leBytes32 w1) := by
    have h := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1)
      (by simp [leBytes32])
    rw [show (leBytes32 w0).length = 4 by simp [leBytes32]] at h; exact h.symm
  have h824 : (ptsToU64 (sp0 + 8#64) .full a ∗ ptsToU64 (sp0 + 16#64) .full b) =
      ptsTo (sp0 + 8#64) .full (leBytes64 a ++ leBytes64 b) := by
    rw [ptsToU64_pair_eq (sp0 + 8#64) a b,
      show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by rw [BitVec.add_assoc]; rfl]
  have h024 : (ptsTo sp0 .full (leBytes32 w0 ++ leBytes32 w1) ∗
      ptsTo (sp0 + 8#64) .full (leBytes64 a ++ leBytes64 b)) =
      ptsTo sp0 .full ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ leBytes64 b)) := by
    have hl8 : (leBytes32 w0 ++ leBytes32 w1).length = 8 := by simp [leBytes32]
    have h := ptsTo_append (addr := sp0) (dq := .full)
      (bs1 := leBytes32 w0 ++ leBytes32 w1) (bs2 := leBytes64 a ++ leBytes64 b)
      (by simp [leBytes32, leBytes64])
    rw [hl8] at h; exact h.symm
  have hl24 : ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ leBytes64 b)).length = 24 := by
    simp [leBytes32, leBytes64]
  have hu48 := ptsToUninit_add (addr := sp0) (m := 24) (n := 24) (by decide)
  refine Entails.trans (show _ ⊢
      ptsTo sp0 .full ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ leBytes64 b)) ∗
      ptsToUninit (sp0 + 24#64) 24 by
    rw [← h024, ← h04, ← h824]; sep_perm) ?_
  rw [hu48, ← hl24]
  exact Entails.trans
    (sepConj_mono_left _ (ptsTo_uninit_of_full sp0 _))
    (bupd_frame_r _ _)

theorem sret24_err_to_uninit48 (sp0 boxPtr : BitVec 64) (pad8 : List (BitVec 8))
    (hpad8 : pad8.length = 8) (hbd : sp0.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU32 sp0 .full 1#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗
      ptsToU64 (sp0 + 8#64) .full boxPtr ∗ ptsTo (sp0 + 16#64) .full pad8 ∗
      ptsToUninit (sp0 + 24#64) 24) ⊢ Carbon.bupd (ptsToUninit sp0 48) := by
  have h1 : (ptsToU32 sp0 .full 1#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32) =
      ptsToU64 sp0 .full 1#64 := (ptsToU64_1_split32 sp0 (by omega)).symm
  have h2 : (ptsToU64 sp0 .full 1#64 ∗ ptsToU64 (sp0 + 8#64) .full boxPtr) =
      ptsTo sp0 .full (leBytes64 1#64 ++ leBytes64 boxPtr) := (ptsToU64_pair_eq sp0 1#64 boxPtr).symm
  have h3 : (ptsTo sp0 .full (leBytes64 1#64 ++ leBytes64 boxPtr) ∗
      ptsTo (sp0 + 16#64) .full pad8) =
      ptsTo sp0 .full ((leBytes64 1#64 ++ leBytes64 boxPtr) ++ pad8) := by
    have hl16 : (leBytes64 1#64 ++ leBytes64 boxPtr).length = 16 := by simp [leBytes64]
    have h := ptsTo_append (addr := sp0) (dq := .full)
      (bs1 := leBytes64 1#64 ++ leBytes64 boxPtr) (bs2 := pad8) (by rw [hl16, hpad8]; decide)
    rw [hl16] at h; exact h.symm
  have hl24 : ((leBytes64 1#64 ++ leBytes64 boxPtr) ++ pad8).length = 24 := by
    simp [leBytes64, hpad8]
  refine Entails.trans (show _ ⊢
      ptsTo sp0 .full ((leBytes64 1#64 ++ leBytes64 boxPtr) ++ pad8) ∗
      ptsToUninit (sp0 + 24#64) 24 by
    rw [← h3, ← h2, ← h1]; sep_perm) ?_
  rw [ptsToUninit_add (addr := sp0) (m := 24) (n := 24) (by decide), ← hl24]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full sp0 _)) (bupd_frame_r _ _)

theorem saved23_post {rb r1 rPre rRet rCur : MachineRegs}
    (h1 : Saved23 rb r1) (hcal : CalleeSavedPreserved rPre rRet)
    (hgpr : rCur.x23 = r1.x23 ∧ rCur.x24 = r1.x24 ∧
      rCur.x25 = r1.x25 ∧ rCur.x26 = r1.x26 ∧ rCur.x27 = r1.x27 ∧ rCur.x28 = r1.x28 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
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
    Saved23 rb rCur := by
  rcases h1 with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases hgpr with ⟨q23, q24, q25, q26, q27, q28⟩
  rcases hsimd_pre with ⟨p8, p9, p10, p11, p12, p13, p14, p15⟩
  rcases hsimd_cur with ⟨c8, c9, c10, c11, c12, c13, c14, c15⟩
  exact ⟨q23.trans e23, q24.trans e24, q25.trans e25,
    q26.trans e26, q27.trans e27, q28.trans e28,
    by rw [c8, hcal.d8_eq, p8, d8], by rw [c9, hcal.d9_eq, p9, d9],
    by rw [c10, hcal.d10_eq, p10, d10], by rw [c11, hcal.d11_eq, p11, d11],
    by rw [c12, hcal.d12_eq, p12, d12], by rw [c13, hcal.d13_eq, p13, d13],
    by rw [c14, hcal.d14_eq, p14, d14], by rw [c15, hcal.d15_eq, p15, d15]⟩

set_option maxRecDepth 8192 in
theorem step_self_bl_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {cap : Nat}
    {spec : Carbon.AbiSpec} {post : BitVec 64 → SepProp}
    (hpre_perm : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
    (hx30 : spec.FrameX30) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x15c#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ hpre_perm)) ?_
  have hw := Entails.trans hcode
    (Carbon.ObjLink.codeAtomLoaded_word_noReloc (atom := prostSkipFieldAtom) (pl := pl) (off := 0x158)
      (hoff_align := rfl)
      (hoff_bound := of_decide_eq_true (rfl : decide (0x158 + 4 ≤ prostSkipFieldAtom.bytes.length) = true))
      (hnone := rfl) (halign_atom := rfl))
  have hdup : (ctx ∗ regsOwn rb ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) ⊢
      ⌜(pl.atomAddr prostSkipFieldAtom.id + 0x158#64).toNat % 4 = 0⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R) := by
    conv => lhs; rw [Carbon.pers_dup_left ctx]
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hw (sepConj_elim_left _ _))) ?_
    sep_perm
  refine Reaches.mono_pre hdup (Reaches.pure_left fun halign => ?_)
  have hcode_at := Entails.trans hw (sepConj_elim_right _ _)
  have hsub : pl.atomAddr prostSkipFieldAtom.id - (pl.atomAddr prostSkipFieldAtom.id + 0x158#64) = -0x158#64 := by
    have hb : pl.atomAddr prostSkipFieldAtom.id = -0x158#64 + (pl.atomAddr prostSkipFieldAtom.id + 0x158#64) := by
      rw [BitVec.add_comm _ 0x158#64, ← BitVec.add_assoc,
        show (-0x158#64 + 0x158#64 : BitVec 64) = 0#64 from rfl, BitVec.zero_add]
    conv => lhs; arg 1; rw [hb]
    exact BitVec.add_sub_cancel (-0x158#64) _
  have hpc4 : (pl.atomAddr prostSkipFieldAtom.id + 0x158#64) + 4#64 =
      pl.atomAddr prostSkipFieldAtom.id + 0x15c#64 := by
    rw [BitVec.add_assoc]; rfl
  exact AbiCallOk.step_bl_frameX30 hx30 hcode_at halign (by rw [hsub]; rfl) hsp hcap hok
    (fun rb' hcs => by rw [hpc4]; exact hcont rb' hcs)

theorem truncate32_zeroExtend64 (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 32 = w := by
  simp [BitVec.truncate, BitVec.zeroExtend]

theorem ubfm3_lsr3_tag {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    (BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 ((key.truncate 32).sshiftRight 3)
    else BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (key.truncate 32) >>> 3 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1))))).toNat =
      key.toNat / 8 := by
  change (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3)))).toNat = _
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-! ## 2. `.startGroup` Post-Key Dispatch (`+0x128`) -/

theorem skip_group_after_key_at_128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr key : BitVec 64}
    {dq : Dfrac} {bs curBs rest : List (BitVec 8)} {pa sa : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hdepth'_lt : depth' < 2 ^ 32)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hcur_le : curBs.length ≤ bs.length)
    (hrest_lt_cur : rest.length < curBs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hdv : decodeVarint curBs = some (key, rest))
    (hinv : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
      skipGroup (2 * curBs.length + 1) (depth' + 1) tag.toNat curBs)
    (hcs : Saved23 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hven288 : pl.veneerAt prostSkipFieldAtom.id 0x288 = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (ih_depth : ∀ (wtI : WireType) (tagI : BitVec 32) (curPtr : BitVec 64) (s : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
        (prostSkipFieldSpec m.Heap m.Block wtI tagI depth' bufPtrPtr slicePtr curPtr dq s
          pa sa m.mallocStackNeed))
    (hloop : ∀ (rest' : List (BitVec 8)) (rbNext : MachineRegs),
      rest'.length < curBs.length → rest'.length ≤ bs.length →
      rest' = bs.drop (bs.length - rest'.length) →
      skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
        skipGroup (2 * rest'.length + 1) (depth' + 1) tag.toNat rest' →
      Saved23 rb rbNext →
      (rbNext.x19 = bufPtrPtr ∧ rbNext.x20.truncate 32 = BitVec.ofNat 32 depth' ∧
        rbNext.x21.truncate 32 = tag ∧ rbNext.sp = rb.sp - 96#64) →
      Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x0c0#64)
        (ctx ∗ regsOwn rbNext ∗
          (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest'.length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest'.length) ∗
            ptsTo dataPtr dq bs ∗ m.Heap pa sa))
        (SkipPost m.Heap m.Block .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
          pa sa m.mallocStackNeed rb))
    (hr : rbCur.x0 = key ∧ rbCur.x19 = bufPtrPtr ∧
      rbCur.x20.truncate 32 = BitVec.ofNat 32 depth' ∧
      rbCur.x21.truncate 32 = tag ∧ rbCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x128#64)
      (ctx ∗ regsOwn rbCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx0, hx19, hx20, hx21, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hcs0 : Saved23 rb rbCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur; dsimp only at hx0 hx19 hx20 hx21 hspCur e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx0, hx19, hspCur]
  sym_steps; sym_branch hhi32
  · have hge32 : 2 ^ 32 ≤ key.toNat := by
      change (key >>> 32 != 0#64) = true at hhi32
      have hne32 : key >>> 32 ≠ 0#64 := bne_iff_ne.mp hhi32
      by_contra hlt
      exact hne32 (eq_of_beq ((key_hi32_iff (key := key)).mpr (by omega)))
    have hnone := hinv.trans (skipGroup_of_key_ge32 hdv hge32)
    rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := rb.sp - 96#64 + 8#64) (m := 8) (n := 32) (by decide)]
    sym_steps to 0x284
    refine reaches_materialize_uninit_from_2nd (rb.sp - 96#64 + 8#64 + 8#64) 32
      (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
    have m2 : (ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes64 key) ∗
        ptsTo (rb.sp - 96#64 + 8#64 + 8#64) .full pad32) =
        ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes64 key ++ pad32) := by
      have h := ptsTo_append (addr := rb.sp - 96#64 + 8#64) (dq := .full)
        (bs1 := leBytes64 key) (bs2 := pad32) (by simp [leBytes64, hpad32])
      rw [show (leBytes64 key).length = 8 by simp [leBytes64]] at h; exact h.symm
    have m1 : (ptsTo (rb.sp - 96#64) .full (leBytes64 0x8000000000000004#64) ∗
        ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes64 key ++ pad32)) =
        ptsTo (rb.sp - 96#64) .full (leBytes64 0x8000000000000004#64 ++ (leBytes64 key ++ pad32)) := by
      have h := ptsTo_append (addr := rb.sp - 96#64) (dq := .full)
        (bs1 := leBytes64 0x8000000000000004#64) (bs2 := leBytes64 key ++ pad32)
        (by simp [leBytes64, hpad32])
      rw [show (leBytes64 0x8000000000000004#64).length = 8 by simp [leBytes64]] at h; exact h.symm
    have hm48 : (ptsTo (rb.sp - 96#64) .full (leBytes64 0x8000000000000004#64) ∗
        (ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes64 key) ∗
          ptsTo (rb.sp - 96#64 + 8#64 + 8#64) .full pad32)) ⊢
        ptsTo (rb.sp - 96#64) .full (leBytes64 0x8000000000000004#64 ++ (leBytes64 key ++ pad32)) := by
      rw [m2, m1]; exact Entails.rfl
    refine reaches_replace_from_2nd hm48 (by sep_frame; exact Entails.rfl) ?_
    apply reaches_to_frame
    refine ⟨_, skip_err_at_284 m (tail40 := leBytes64 key ++ pad32) (k := 4) hsp hsp_bound hbudget
      (by omega) rfl (by rw [List.length_append, hpad32]; rfl) hnone
      ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
      hcode hven288 hwire rfl, by sep_cancel⟩
  · have hlt32 : key.toNat < 2 ^ 32 := by
      change (key >>> 32 != 0#64) = false at hhi32
      exact (key_hi32_iff (key := key)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hhi32))
    sym_steps; sym_branch hhs6
    · have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
        rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 (of_decide_eq_true hhs6)
      have hnone := hinv.trans (skipGroup_of_wt_none hdv hlt32 hwt_none)
      rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 16) (n := 32) (by decide)]
      sym_steps to 0x284
      refine reaches_materialize_uninit_from_2nd (rb.sp - 96#64 + 16#64) 32
        (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
      have hm48 : (ptsTo (rb.sp - 96#64) .full
          (leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)) ∗
          ptsTo (rb.sp - 96#64 + 16#64) .full pad32) =
          ptsTo (rb.sp - 96#64) .full
            (leBytes64 0x8000000000000003#64 ++ (leBytes64 (key &&& 7#64) ++ pad32)) := by
        have h := ptsTo_append (addr := rb.sp - 96#64) (dq := .full)
          (bs1 := leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)) (bs2 := pad32)
          (by simp [leBytes64, hpad32])
        rw [show (leBytes64 0x8000000000000003#64 ++ leBytes64 (key &&& 7#64)).length = 16 by
          simp [leBytes64]] at h
        rw [← List.append_assoc]; exact h.symm
      refine reaches_replace_from_2nd (Entails.of_eq hm48) (by sep_frame; exact Entails.rfl) ?_
      apply reaches_to_frame
      refine ⟨_, skip_err_at_284 m (tail40 := leBytes64 (key &&& 7#64) ++ pad32) (k := 3)
        hsp hsp_bound hbudget (by omega) rfl (by rw [List.length_append, hpad32]; rfl) hnone
        ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
        hcode hven288 hwire rfl, by sep_cancel⟩
    · have hlt6 : (key &&& 7#64) < 6#64 := BitVec.not_le.mp (of_decide_eq_false hhs6)
      obtain ⟨iwt, hiwt, hk7_eq⟩ := wireType_ofNat_of_lt6 hlt6
      rw [key_and7_toNat] at hiwt
      sym_steps; sym_branch htag0
      · have hdiv0 : key.toNat / 8 = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp htag0)
          rw [ubfm3_lsr3_tag hlt32] at ht; exact ht
        have hnone := hinv.trans (skipGroup_of_tag_zero hdv hlt32 hiwt hdiv0)
        sym_steps to 0x280
        apply reaches_to_frame
        refine ⟨_, skip_err_at_280 m (k := 5) hsp hsp_bound hbudget (by omega) rfl hnone
          ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
          hcode hven288 hwire ⟨rfl, rfl⟩, by sep_cancel⟩
      · have htag_pos : 1 ≤ key.toNat / 8 := by
          by_contra hz
          have h0 : key.toNat / 8 = 0 := by omega
          apply (beq_eq_false_iff_ne.mp htag0); apply BitVec.eq_of_toNat_eq
          rw [ubfm3_lsr3_tag hlt32, h0]; rfl
        sym_steps; sym_branch hend
        · have hiwt_end : iwt = .endGroup := by
            have he := beq_iff_eq.mp hend; rw [hk7_eq] at he
            cases iwt <;> simp [WireType.toNat] at he; rfl
          subst hiwt_end
          have hsg := hinv.trans (skipGroup_endGroup hdv hlt32 hiwt htag_pos)
          sym_steps; sym_branch hne_tag
          · have htag_ne : key.toNat / 8 ≠ tag.toNat := by
              intro heq; apply (of_decide_eq_false (by simpa using hne_tag))
              apply BitVec.eq_of_toNat_eq
              change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
                (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3)))).toNat = _
              have h21 : (BitVec.setWidth 32 _).toNat = tag.toNat := congrArg BitVec.toNat hx21
              rw [BitVec.toNat_setWidth] at h21
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              rw [h21]; omega
            have hsg' : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = none := by
              simpa [htag_ne] using hsg
            sym_steps to 0x280
            apply reaches_to_frame
            refine ⟨_, skip_err_at_280 m (k := 9) hsp hsp_bound hbudget (by omega) rfl hsg'
              ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
              hcode hven288 hwire ⟨rfl, rfl⟩, by sep_cancel⟩
          · have htag_eq : key.toNat / 8 = tag.toNat := by
              have he := congrArg BitVec.toNat (of_decide_eq_true (by simpa using hne_tag))
              change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
                (BitVec.setWidth 64 (BitVec.setWidth 32 key) >>> 3)))).toNat = _ at he
              have h21 : (BitVec.setWidth 32 _).toNat = tag.toNat := congrArg BitVec.toNat hx21
              rw [BitVec.toNat_setWidth] at h21
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow] at he
              rw [h21] at he; omega
            have hsg' : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = some rest := by
              simpa [htag_eq] using hsg
            sym_steps to 0x1c4
            apply reaches_to_frame
            refine ⟨_, skip_ok_at_1c4 hsp hsp_bound hbs_lt hbnd_ptr (by omega) hsg'
              ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
              hcode ⟨rfl, rfl⟩, by sep_perm⟩
        · have hiwt_ne : iwt ≠ .endGroup := by
            intro he; subst he; exact (beq_eq_false_iff_ne.mp hend) (by rw [hk7_eq]; rfl)
          have hsg := hinv.trans (skipGroup_nonEndGroup hdv hlt32 hiwt hiwt_ne htag_pos)
          let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
          let tagI : BitVec 32 := BitVec.ofNat 32 (key.toNat / 8)
          have htagI_toNat : tagI.toNat = key.toNat / 8 := by
            dsimp only [tagI]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hsplit := ptsTo_split_at_drop (dq := dq) hbnd_ptr.2.2 (by omega) hrest_drop
          have hcur_bd : curPtr.toNat + rest.length ≤ 2 ^ 64 := by
            have hc := cursor_advance_bound hbnd_ptr.2.2 (Nat.sub_le bs.length rest.length)
            rw [show bs.length - (bs.length - rest.length) = rest.length by omega] at hc
            exact hc
          sym_steps to 0x158
          dsimp only [SkipSavedStack]
          rw [hsplit]
          have hsp_sub : (rb.sp - 96#64).toNat % 16 = 0 := by
            have := rb.sp.isLt
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))]
            simp only [BitVec.toNat_ofNat]; omega
          refine step_self_bl_158
            (cap := 96 * ((depth' + 1) + 1) + 192 + m.mallocStackNeed - 96)
            (R := ptsToUninit (rb.sp - 96#64) 48 ∗
              ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
              ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
              ptsTo dataPtr dq (bs.take (bs.length - rest.length)))
            (spec := prostSkipFieldSpec m.Heap m.Block iwt tagI depth'
              bufPtrPtr slicePtr curPtr dq rest pa sa m.mallocStackNeed)
            ?_
            (prostSkipFieldSpec_frameX30 _ _ _ _ _ _ _ _ _ _ _ _ _)
            hcode hsp_sub
            (by dsimp only [prostSkipFieldSpec]; omega)
            (ih_depth iwt tagI curPtr rest) ?_
          · dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]
            refine Entails.trans ?_
              (Carbon.sepConj_mono_right _
                (sepConj_mono_left _
                  (Carbon.pure_sepConj_intro_left
                    ⟨?_, ?_, rfl, ?_, hdepth'_lt, by omega, hbudget.1, hbudget.2⟩
                    (sepConj_mono_left _
                      (Carbon.pure_sepConj_intro_left ⟨hbnd_ptr.1, hbnd_ptr.2.1, hcur_bd⟩
                        Entails.rfl)))))
            · sep_perm
            · rw [hk7_eq]; cases iwt <;> rfl
            · rw [truncate32_zeroExtend64]; apply BitVec.eq_of_toNat_eq
              rw [ubfm3_lsr3_tag hlt32, htagI_toNat]
            · rw [truncate32_zeroExtend64,
                show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
                BitVec.zero_or, truncate32_zeroExtend64]
              exact hx20
          · intro rb' hcal
            dsimp only [prostSkipFieldSpec]
            rw [htagI_toNat]
            cases hsf : skipField (2 * rest.length + 2) depth' (key.toNat / 8) iwt rest with
            | none =>
              rw [hsf] at hsg
              dsimp only
              refine reaches_replace_from_2nd (prostDecodeErr0Own_peek_nz m.Block rb'.x0)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_pull_pure_from_2nd (P := rb'.x0 ≠ 0#64)
                (by sep_frame; exact Entails.rfl) fun hnz => ?_
              refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              sym_branch hcbz_ret
              · exact absurd (beq_iff_eq.mp hcbz_ret) hnz
              · sym_steps to 0x1fc
                have hcs_ret : Saved23 rb rb' := saved23_post hcs0 hcal
                  ⟨hcal.x23_eq, hcal.x24_eq, hcal.x25_eq, hcal.x26_eq, hcal.x27_eq, hcal.x28_eq⟩
                apply reaches_to_frame
                refine ⟨_, skip_ret_err_at_1fc hsp hsp_bound hsg hcs_ret hcode
                  ⟨rfl, hcal.sp_eq⟩, by dsimp only [SkipSavedStack]; sep_perm⟩
            | some rest' =>
              rw [hsf] at hsg
              obtain ⟨hle_r', hdrop_r'⟩ := skipField_some_suffix hsf
              obtain ⟨hle_bs', hdrop_bs'⟩ := drop_chain (by omega) hrest_drop hle_r' hdrop_r'
              dsimp only [ProstBufCursorOwn]
              refine reaches_pull_pure_from_2nd (P := rb'.x0 = 0#64)
                (by sep_frame; exact Entails.rfl) fun hr0 => ?_
              refine reaches_pull_pure_from_2nd
                (P := bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
                  (curPtr + BitVec.ofNat 64 (rest.length - rest'.length)).toNat + rest'.length ≤ 2 ^ 64)
                (by sep_frame; exact Entails.rfl) fun _ => ?_
              refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              conv => arg 3; arg 2; arg 1; rw [show rb' = { rb' with x0 := 0#64 } by
                cases rb'; dsimp at hr0; subst hr0; rfl]
              sym_steps to 0x0c0
              have hptr_eq : curPtr + BitVec.ofNat 64 (rest.length - rest'.length) =
                  dataPtr + BitVec.ofNat 64 (bs.length - rest'.length) :=
                cursor_chain_ptr dataPtr hbs_lt (by omega) hle_r'
              rw [hptr_eq]
              have hcs_ret : Saved23 rb { rb' with x0 := 0#64 } := saved23_post hcs0 hcal
                ⟨hcal.x23_eq, hcal.x24_eq, hcal.x25_eq, hcal.x26_eq, hcal.x27_eq, hcal.x28_eq⟩
              apply reaches_to_frame
              refine ⟨_, hloop rest' _ (by omega) hle_bs' hdrop_bs' hsg hcs_ret
                ⟨hcal.x19_eq, by dsimp; rw [hcal.x20_eq]; exact hx20,
                  by dsimp; rw [hcal.x21_eq]; exact hx21, hcal.sp_eq⟩,
                by dsimp only [SkipSavedStack]; sep_perm⟩

end LibsignalBinary.Proofs.Protocol.CodecsProst6
