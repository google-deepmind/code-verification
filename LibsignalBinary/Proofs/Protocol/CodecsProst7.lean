/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst5 -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst6

/-!
# `prost::encoding::skip_field` Scalar `.varint` & `.lengthDelimited` Branches (`Protocol.CodecsProst7`)

Proves `skip_varint_at_068` (`+0x068`) and `skip_len_delim_at_094` (`+0x094`) for
`prostSkipFieldAtom` (`P042`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst7

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  decodeVarint skipBytes skipScalar skipField
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn DecodeVarintSlowPost
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (prostSkipFieldAtom)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  Saved23 prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq slice16_to_uninit
  reaches_to_frame reaches_replace_from_2nd reaches_bupd_from_2nd
  decodeVarintAux_suffix varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31 signExtend64_of_bit7_false
  decAux decAux_false ptsTo_peel_at ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (
  SkipSavedStack SkipPost skipPost_none sp96_bound_48
  skip_ret_err_at_1fc skip_err_at_280 skip_ok_at_1c4 skip_drop_at_26c
)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (
  reaches_pull_exists_from_2nd reaches_pull_pure_from_2nd
  reaches_pull_pure_head2 reaches_pull_pure_after_sb
  ptsToU64_0_split32 ptsToU64_1_split32
  sret24_ok_to_uninit48 sret24_err_to_uninit48 saved23_post
)

/-! ## 1. Pure Varint-Advance Helpers -/

private theorem csp_of_saved23_epilogue {rb rEnd : MachineRegs} (hs : Saved23 rb rEnd)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact CalleeSavedPreserved.mk hx19 hx20 hx21 hx22
    e23 e24 e25 e26 e27 e28 hx29 hsp d8 d9 d10 d11 d12 d13 d14 d15

theorem cursor_adv1 (b0 : BitVec 8) (rest0 : List (BitVec 8))
    (hbs_lt : (b0 :: rest0).length < 2 ^ 64) :
    BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length ∧
      (b0 :: rest0).length - rest0.length = 1 := by
  have hl : (b0 :: rest0).length = rest0.length + 1 := rfl
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  have hle : 1#64 ≤ BitVec.ofNat 64 (b0 :: rest0).length := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]; omega
  rw [BitVec.toNat_sub_of_le hle]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
    Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)]
  omega

theorem decodeVarint_1byte_ok {b0 : BitVec 8} (rest0 : List (BitVec 8))
    (hb0 : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) := by
  have h0 : decodeVarint (b0 :: rest0) = decAux 0 0 (b0 :: rest0) := rfl
  rw [h0, decAux_false (by omega) (by omega) hb0, signExtend64_of_bit7_false hb0]; simp

theorem decodeVarint_some_adv {bs bs' : List (BitVec 8)} {val : BitVec 64}
    (hdec : decodeVarint bs = some (val, bs')) (hbs_lt : bs.length < 2 ^ 64) :
    let k := bs.length - bs'.length
    bs'.length ≤ bs.length ∧
      ¬ (BitVec.ofNat 64 bs.length < BitVec.ofNat 64 k) ∧
      BitVec.ofNat 64 bs.length - BitVec.ofNat 64 k = BitVec.ofNat 64 bs'.length := by
  obtain ⟨k0, _, hk0_le, rfl⟩ := decodeVarintAux_suffix bs 0 0 val bs' hdec
  have hdlen : (bs.drop k0).length = bs.length - k0 := List.length_drop
  dsimp only; rw [show bs.length - (bs.drop k0).length = k0 by rw [hdlen]; omega, hdlen]
  have hk0_lt : k0 < 2 ^ 64 := by omega
  have hle_bv : BitVec.ofNat 64 k0 ≤ BitVec.ofNat 64 bs.length := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt hbs_lt]
    exact hk0_le
  refine ⟨by omega, fun hlt => ?_, ?_⟩
  · have h1 := BitVec.lt_def.mp hlt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hk0_lt] at h1; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt (by omega : bs.length - k0 < 2 ^ 64)]

/-! ## 2. Scalar `.varint` (`+0x068`) & `.lengthDelimited` (`+0x094`) -/

private theorem skip_varint_slice_at_198 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hcs : Saved23 rb rCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rCur.x1 = dataPtr ∧ rCur.x2 = BitVec.ofNat 64 bs.length ∧
      rCur.x19 = bufPtrPtr ∧ rCur.x20 = slicePtr ∧ rCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x198#64)
      (ctx ∗ regsOwn rCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block .varint tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx1, hx2, hx19, hx20, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hcs0 : Saved23 rb rCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rCur; dsimp only at hx1 hx2 hx19 hx20 hspCur
  rw [hx1, hx2, hx19, hx20, hspCur]
  have hven19c := hpl.no_veneers prostSkipFieldAtom.id 0x19c
  have hsp48 := sp96_bound_48 hsp_bound
  rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 24) (n := 24) (by decide)]
  dsimp only [SkipSavedStack]
  sym_steps
  have hsp24 : (rb.sp - 96#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hd_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64 := hbnd_ptr.2.2
  have hp72 : mallocPhysCost 72 ≤ pa := hbudget.1
  have hs72 : mallocSlotsCost 72 ≤ sa := hbudget.2
  sym_call (decode_varint_slice_atom_ok m (rb.sp - 96#64) dataPtr dq bs pa sa hpl hcodecs hwire)
  cases hdec : decodeVarint bs with
  | none =>
    dsimp only
    have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .varint bs = none := by
      unfold skipField; simp [skipScalar, hdec]
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    rw [ptsToU64_1_split32 (rb.sp - 96#64) (by omega)]
    sym_steps to 0x1fc
    refine reaches_bupd_from_2nd (sret24_err_to_uninit48 (rb.sp - 96#64) boxPtr pad8 hpad8 hsp48)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_to_frame
    refine ⟨_, skip_ret_err_at_1fc hsp hsp_bound hnone (saved23_post hcs0 ‹_›) hcode ⟨rfl, rfl⟩,
      by dsimp only [SkipSavedStack]; sep_perm⟩
  | some p =>
    obtain ⟨val, bs'⟩ := p
    dsimp only
    have hok : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .varint bs = some bs' := by
      unfold skipField; simp [skipScalar, hdec]
    obtain ⟨hle', hnlt, hsub_bv⟩ := decodeVarint_some_adv hdec hbs_lt
    rw [ptsToU64_0_split32 (rb.sp - 96#64) (by omega)]
    refine reaches_replace_from_2nd
      (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 bs.length)).symm)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps to 0x1c4
      rw [hsub_bv, ptsToU64_pair_eq slicePtr]
      refine reaches_bupd_from_2nd (sret24_ok_to_uninit48 (rb.sp - 96#64) val _ 0#32 0#32 hsp48)
        (by sep_frame; exact Entails.rfl) ?_
      apply reaches_to_frame
      refine ⟨_, skip_ok_at_1c4 hsp hsp_bound hbs_lt hbnd_ptr hle' hok (saved23_post hcs0 ‹_›) hcode
        ⟨rfl, rfl⟩, by dsimp only [SkipSavedStack]; sep_perm⟩

theorem skip_varint_at_068 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hcs : Saved23 rb rCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rCur.x19 = bufPtrPtr ∧ rCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x068#64)
      (ctx ∗ regsOwn rCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block .varint tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx19, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hcs0 : Saved23 rb rCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rCur; dsimp only at hx19 hspCur
  rw [hx19, hspCur]
  have hven288 := hpl.no_veneers prostSkipFieldAtom.id 0x288
  have hven2d8 := hpl.no_veneers prostSkipFieldAtom.id 0x2d8
  sym_steps; sym_branch hcbz
  · have hbs_nil : bs = [] := by
      cases bs with
      | nil => rfl
      | cons b rest =>
        exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht; simp at ht
    subst hbs_nil
    have hnone : skipField (2 * ([] : List (BitVec 8)).length + 2) (depth' + 1) tag.toNat .varint [] = none := rfl
    sym_steps to 0x280
    apply reaches_to_frame
    refine ⟨_, skip_err_at_280 m (k := 1) hsp hsp_bound hbudget (by omega) rfl hnone
      hcs0 hcode hven288 hwire ⟨rfl, rfl⟩, by sep_cancel⟩
  · cases bs with
    | nil => exfalso; simp at hcbz
    | cons b0 rest0 =>
      have hne : b0 :: rest0 ≠ [] := by simp
      have hp0_raw := ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hbnd_ptr ⊢; omega)
      have hp0 : ptsTo dataPtr dq (b0 :: rest0) =
          (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
        simpa [BitVec.add_zero] using hp0_raw
      rw [hp0]
      sym_steps; sym_branch hb0_br
      · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_branch hhi10
        · have hge11 : 11 ≤ (b0 :: rest0).length := by
            have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
            simp only [BitVec.toNat_ofNat] at h; simp at hbs_lt ⊢; omega
          apply reaches_to_frame
          refine ⟨_, skip_varint_slice_at_198 m hsp hsp_bound hbs_lt hbnd_ptr hbudget
            ⟨hne, .inl hge11⟩ hpl hcodecs hwire hcs0 hcode ⟨rfl, rfl, rfl, rfl, rfl⟩, by sep_perm⟩
        · obtain ⟨pLast, hpLast, hsplit⟩ :=
            ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hne hbs_lt
          simp only [List.length_cons] at hpLast
          sym_steps to 0x190
          conv => arg 3; arg 2; arg 1; simp only [hpLast]
          refine reaches_replace_from_2nd (Entails.of_eq hsplit)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hlast_br
          · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
              (by sep_frame; exact Entails.rfl) ?_
            dsimp only [SkipSavedStack]
            sym_steps
            have hd_bd : dataPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := hbnd_ptr.2.2
            have herr_pre : m.Heap pa sa ⊢
                ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa :=
              Carbon.pure_sepConj_intro_left hbudget Entails.rfl
            refine reaches_replace_from_2nd herr_pre (by sep_frame; exact Entails.rfl) ?_
            have hsref : (ptsToU64 slicePtr .full dataPtr ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                SliceRefOwn slicePtr dataPtr (rest0.length + 1) := rfl
            refine reaches_replace_from_2nd (Entails.of_eq hsref)
              (by sep_frame; exact Entails.rfl) ?_
            sym_call (hslow bufPtrPtr slicePtr dataPtr .full dq (b0 :: rest0) pa sa)
            dsimp only [DecodeVarintSlowPost]
            cases hvs : varintSlow (b0 :: rest0) with
            | some vk =>
              obtain ⟨val, k⟩ := vk
              obtain ⟨_, hk_le, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
              have hok : skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat .varint
                  (b0 :: rest0) = some ((b0 :: rest0).drop k) := by
                unfold skipField; simp [skipScalar, hdec_ok]
              dsimp only [SliceRefOwn]
              refine reaches_pull_pure_after_sb fun ⟨hr0, _⟩ => ?_
              refine reaches_pull_pure_from_2nd
                (P := mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
                (by sep_frame; exact Entails.rfl) fun _ => ?_
              conv => arg 3; arg 2; arg 1; simp only [hr0]
              sym_steps to 0x1c4
              set rest := (b0 :: rest0).drop k with hrest_def
              have hdlen : rest.length = (b0 :: rest0).length - k := by
                rw [hrest_def]; exact List.length_drop
              have hk_diff : (b0 :: rest0).length - rest.length = k := by
                rw [hdlen]; omega
              rw [← hdlen, ← hk_diff]
              apply reaches_to_frame
              refine ⟨_, skip_ok_at_1c4 hsp hsp_bound hbs_lt hbnd_ptr (by rw [hdlen]; omega)
                hok (saved23_post hcs0 ‹_›) hcode ⟨rfl, rfl⟩,
                by dsimp only [SkipSavedStack]; sep_perm⟩
            | none =>
              have hdec_none := decodeVarint_none_of_varintSlow_none hvs
              have hnone : skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat .varint
                  (b0 :: rest0) = none := by
                unfold skipField; simp [skipScalar, hdec_none]
              rw [skipPost_none m.Heap m.Block .varint tag (depth' + 1) bufPtrPtr slicePtr dataPtr
                dq (b0 :: rest0) pa sa m.mallocStackNeed rb hnone]
              dsimp only [SliceRefOwn]
              refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
              refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
              refine reaches_replace_from_2nd
                (prostDecodeErr0Own_of_inner m.Block _ _
                  (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl))
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr _ _)
                (by sep_frame; exact Entails.rfl) ?_
              conv => arg 3; arg 2; arg 1; simp only [hr0]
              sym_steps; sym_stack_free
              sym_bind_regs rEnd
              refine Carbon.Reaches.ret (Q := fun rb' =>
                Carbon.StackBelow rb.sp (96 * ((depth' + 1) + 1) + 192 + m.mallocStackNeed) ∗
                (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                  ptsTo dataPtr dq (b0 :: rest0) ∗
                  CodecsProstSpecs.ProstDecodeErr0Own m.Block rb'.x0 ∗
                  m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))
                rfl (csp_of_saved23_epilogue (rEnd := rEnd) (saved23_post hcs0 ‹_›)) ?_
              refine Entails.trans ?_ (Carbon.bupd_intro _)
              sep_frame
          · have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false := by
              simpa [signExtend32_ze64_bit31] using hlast_br
            refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
              (by sep_frame; exact Entails.rfl) ?_
            apply reaches_to_frame
            refine ⟨_, skip_varint_slice_at_198 m hsp hsp_bound hbs_lt hbnd_ptr hbudget
              ⟨hne, .inr hlast_f⟩ hpl hcodecs hwire hcs0 hcode ⟨rfl, rfl, rfl, rfl, rfl⟩,
              by sep_perm⟩
      · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hb0_br
        have hdec1 := decodeVarint_1byte_ok rest0 hb0
        have hok : skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat .varint
            (b0 :: rest0) = some rest0 := by
          unfold skipField; simp [skipScalar, hdec1]
        obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
        simp only [List.length_cons] at hsub1
        refine reaches_replace_from_2nd
          (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x1c4
        refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
          (by sep_frame; exact Entails.rfl) ?_
        rw [hsub1, ptsToU64_pair_eq slicePtr,
          show dataPtr + 1#64 = dataPtr + BitVec.ofNat 64 ((b0 :: rest0).length - rest0.length) by
            rw [hk1]]
        apply reaches_to_frame
        refine ⟨_, skip_ok_at_1c4 hsp hsp_bound hbs_lt hbnd_ptr (by simp) hok hcs0 hcode
          ⟨rfl, rfl⟩, by sep_perm⟩

private theorem skip_len_slice_at_1e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hcs : Saved23 rb rCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rCur.x1 = dataPtr ∧ rCur.x2 = BitVec.ofNat 64 bs.length ∧
      rCur.x19 = bufPtrPtr ∧ rCur.x20 = slicePtr ∧ rCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x1e8#64)
      (ctx ∗ regsOwn rCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block .lengthDelimited tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx1, hx2, hx19, hx20, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hcs0 : Saved23 rb rCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rCur; dsimp only at hx1 hx2 hx19 hx20 hspCur
  rw [hx1, hx2, hx19, hx20, hspCur]
  have hven1ec := hpl.no_veneers prostSkipFieldAtom.id 0x1ec
  have hven288 := hpl.no_veneers prostSkipFieldAtom.id 0x288
  have hsp48 := sp96_bound_48 hsp_bound
  rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 24) (n := 24) (by decide)]
  dsimp only [SkipSavedStack]
  sym_steps
  have hsp24 : (rb.sp - 96#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hd_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64 := hbnd_ptr.2.2
  have hp72 : mallocPhysCost 72 ≤ pa := hbudget.1
  have hs72 : mallocSlotsCost 72 ≤ sa := hbudget.2
  sym_call (decode_varint_slice_atom_ok m (rb.sp - 96#64) dataPtr dq bs pa sa hpl hcodecs hwire)
  cases hdec : decodeVarint bs with
  | none =>
    dsimp only
    have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .lengthDelimited bs = none := by
      unfold skipField; simp [skipScalar, hdec]
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    rw [ptsToU64_1_split32 (rb.sp - 96#64) (by omega)]
    sym_steps to 0x1fc
    refine reaches_bupd_from_2nd (sret24_err_to_uninit48 (rb.sp - 96#64) boxPtr pad8 hpad8 hsp48)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_to_frame
    refine ⟨_, skip_ret_err_at_1fc hsp hsp_bound hnone (saved23_post hcs0 ‹_›) hcode ⟨rfl, rfl⟩,
      by dsimp only [SkipSavedStack]; sep_perm⟩
  | some p =>
    obtain ⟨len, bs'⟩ := p
    dsimp only
    have hdrop : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .lengthDelimited bs =
        skipBytes len.toNat bs' := by
      unfold skipField; simp [skipScalar, hdec]
    obtain ⟨hle', hnlt, hsub_bv⟩ := decodeVarint_some_adv hdec hbs_lt
    rw [ptsToU64_0_split32 (rb.sp - 96#64) (by omega)]
    refine reaches_replace_from_2nd
      (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 bs.length)).symm)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps to 0x26c
      rw [hsub_bv, ptsToU64_pair_eq slicePtr]
      refine reaches_bupd_from_2nd (sret24_ok_to_uninit48 (rb.sp - 96#64) len _ 0#32 0#32 hsp48)
        (by sep_frame; exact Entails.rfl) ?_
      apply reaches_to_frame
      refine ⟨_, skip_drop_at_26c m (n := len.toNat) hsp hsp_bound hbs_lt hbnd_ptr hbudget
        len.isLt hle' hdrop (saved23_post hcs0 ‹_›) hcode hven288 hwire
        ⟨by simp, rfl, rfl⟩,
        by dsimp only [SkipSavedStack]; sep_perm⟩

theorem skip_len_delim_at_094 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hcs : Saved23 rb rCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (hr : rCur.x19 = bufPtrPtr ∧ rCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x094#64)
      (ctx ∗ regsOwn rCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block .lengthDelimited tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx19, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hcs0 : Saved23 rb rCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rCur; dsimp only at hx19 hspCur
  rw [hx19, hspCur]
  have hven288 := hpl.no_veneers prostSkipFieldAtom.id 0x288
  have hven300 := hpl.no_veneers prostSkipFieldAtom.id 0x300
  sym_steps; sym_branch hcbz
  · have hbs_nil : bs = [] := by
      cases bs with
      | nil => rfl
      | cons b rest =>
        exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht; simp at ht
    subst hbs_nil
    have hnone : skipField (2 * ([] : List (BitVec 8)).length + 2) (depth' + 1) tag.toNat
        .lengthDelimited [] = none := rfl
    sym_steps to 0x280
    apply reaches_to_frame
    refine ⟨_, skip_err_at_280 m (k := 1) hsp hsp_bound hbudget (by omega) rfl hnone
      hcs0 hcode hven288 hwire ⟨rfl, rfl⟩, by sep_cancel⟩
  · cases bs with
    | nil => exfalso; simp at hcbz
    | cons b0 rest0 =>
      have hne : b0 :: rest0 ≠ [] := by simp
      have hp0_raw := ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hbnd_ptr ⊢; omega)
      have hp0 : ptsTo dataPtr dq (b0 :: rest0) =
          (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
        simpa [BitVec.add_zero] using hp0_raw
      rw [hp0]
      sym_steps; sym_branch hb0_br
      · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_branch hhi10
        · have hge11 : 11 ≤ (b0 :: rest0).length := by
            have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
            simp only [BitVec.toNat_ofNat] at h; simp at hbs_lt ⊢; omega
          apply reaches_to_frame
          refine ⟨_, skip_len_slice_at_1e8 m hsp hsp_bound hbs_lt hbnd_ptr hbudget
            ⟨hne, .inl hge11⟩ hpl hcodecs hwire hcs0 hcode ⟨rfl, rfl, rfl, rfl, rfl⟩, by sep_perm⟩
        · obtain ⟨pLast, hpLast, hsplit⟩ :=
            ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hne hbs_lt
          simp only [List.length_cons] at hpLast
          sym_steps to 0x1e0
          conv => arg 3; arg 2; arg 1; simp only [hpLast]
          refine reaches_replace_from_2nd (Entails.of_eq hsplit)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hlast_br
          · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
              (by sep_frame; exact Entails.rfl) ?_
            dsimp only [SkipSavedStack]
            sym_steps
            have hd_bd : dataPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := hbnd_ptr.2.2
            have herr_pre : m.Heap pa sa ⊢
                ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa :=
              Carbon.pure_sepConj_intro_left hbudget Entails.rfl
            refine reaches_replace_from_2nd herr_pre (by sep_frame; exact Entails.rfl) ?_
            have hsref : (ptsToU64 slicePtr .full dataPtr ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                SliceRefOwn slicePtr dataPtr (rest0.length + 1) := rfl
            refine reaches_replace_from_2nd (Entails.of_eq hsref)
              (by sep_frame; exact Entails.rfl) ?_
            sym_call (hslow bufPtrPtr slicePtr dataPtr .full dq (b0 :: rest0) pa sa)
            dsimp only [DecodeVarintSlowPost]
            cases hvs : varintSlow (b0 :: rest0) with
            | some vk =>
              obtain ⟨len, k⟩ := vk
              obtain ⟨_, hk_le, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) len k).mp hvs
              have hdrop : skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat
                  .lengthDelimited (b0 :: rest0) = skipBytes len.toNat ((b0 :: rest0).drop k) := by
                unfold skipField; simp [skipScalar, hdec_ok]
              dsimp only [SliceRefOwn]
              refine reaches_pull_pure_after_sb fun ⟨hr0, hr1⟩ => ?_
              refine reaches_pull_pure_from_2nd
                (P := mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
                (by sep_frame; exact Entails.rfl) fun _ => ?_
              conv => arg 3; arg 2; arg 1; simp only [hr0, hr1]
              sym_steps to 0x26c
              set rest := (b0 :: rest0).drop k with hrest_def
              have hdlen : rest.length = (b0 :: rest0).length - k := by
                rw [hrest_def]; exact List.length_drop
              have hk_diff : (b0 :: rest0).length - rest.length = k := by
                rw [hdlen]; omega
              rw [← hdlen, ← hk_diff]
              apply reaches_to_frame
              refine ⟨_, skip_drop_at_26c m (n := len.toNat) hsp hsp_bound hbs_lt hbnd_ptr hbudget
                len.isLt (by rw [hdlen]; omega) hdrop (saved23_post hcs0 ‹_›) hcode hven288 hwire
                ⟨by simp, rfl, rfl⟩,
                by dsimp only [SkipSavedStack]; sep_perm⟩
            | none =>
              have hdec_none := decodeVarint_none_of_varintSlow_none hvs
              have hnone : skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat
                  .lengthDelimited (b0 :: rest0) = none := by
                unfold skipField; simp [skipScalar, hdec_none]
              dsimp only [SliceRefOwn]
              refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
              refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
              refine reaches_replace_from_2nd
                (prostDecodeErr0Own_of_inner m.Block _ _
                  (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl))
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr _ _)
                (by sep_frame; exact Entails.rfl) ?_
              conv => arg 3; arg 2; arg 1; simp only [hr0]
              sym_steps to 0x1fc
              apply reaches_to_frame
              refine ⟨_, skip_ret_err_at_1fc hsp hsp_bound hnone (saved23_post hcs0 ‹_›) hcode
                ⟨rfl, rfl⟩,
                by dsimp only [SkipSavedStack]; sep_perm⟩
          · have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false := by
              simpa [signExtend32_ze64_bit31] using hlast_br
            refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
              (by sep_frame; exact Entails.rfl) ?_
            apply reaches_to_frame
            refine ⟨_, skip_len_slice_at_1e8 m hsp hsp_bound hbs_lt hbnd_ptr hbudget
              ⟨hne, .inr hlast_f⟩ hpl hcodecs hwire hcs0 hcode ⟨rfl, rfl, rfl, rfl, rfl⟩,
              by sep_perm⟩
      · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb0_br
        have hdec1 := decodeVarint_1byte_ok rest0 hb0
        have hdrop : skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat
            .lengthDelimited (b0 :: rest0) = skipBytes (b0.signExtend 64).toNat rest0 := by
          unfold skipField; simp [skipScalar, hdec1]
        obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
        simp only [List.length_cons] at hsub1
        refine reaches_replace_from_2nd
          (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x26c
        refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
          (by sep_frame; exact Entails.rfl) ?_
        rw [hsub1, ptsToU64_pair_eq slicePtr,
          show dataPtr + 1#64 = dataPtr + BitVec.ofNat 64 ((b0 :: rest0).length - rest0.length) by
            rw [hk1]]
        apply reaches_to_frame
        refine ⟨_, skip_drop_at_26c m (n := (b0.signExtend 64).toNat) hsp hsp_bound hbs_lt hbnd_ptr
          hbudget (b0.signExtend 64).isLt (by simp) hdrop hcs0 hcode hven288 hwire
          ⟨by simp, rfl, rfl⟩, by sep_perm⟩

end LibsignalBinary.Proofs.Protocol.CodecsProst7
