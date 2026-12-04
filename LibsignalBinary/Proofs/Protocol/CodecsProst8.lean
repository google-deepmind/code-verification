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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst5
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7

/-!
# `prost::encoding::skip_field` `.startGroup` Loop & Contract (`Protocol.CodecsProst8`)

Proves the `.startGroup` loop (`+0x0c0`) and the top-level `0-sorry` `AbiCallOk` contract
`prost_skip_field_atom_ok` (`P042`, `prostSkipFieldSpec`) for `prostSkipFieldAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst8

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches sepConj_assoc ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint skipBytes skipField skipGroup
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn DecodeVarintSlowPost
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostSkipFieldAtom ProstBufCursorOwn prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  Saved23 prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq slice16_to_uninit
  reaches_pull_pure_4 reaches_to_frame
  reaches_replace_from_2nd reaches_bupd_from_2nd
  varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31
  ptsTo_peel_at ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (
  drop_chain suffix_of_drop_k skipGroup_of_decodeVarint_none
  cursor_chain_ptr ptsTo_split_at_drop
  SkipSavedStack SkipPost sp96_bound_48
  skip_ret_err_at_1fc skip_err_at_280 skip_drop_at_26c
)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (
  reaches_pull_exists_from_2nd reaches_pull_pure_from_2nd
  reaches_pull_pure_head2 reaches_pull_pure_after_sb
  ptsToU64_0_split32 ptsToU64_1_split32
  sret24_ok_to_uninit48 sret24_err_to_uninit48 saved23_post
  skip_group_after_key_at_128
)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (
  cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv
  skip_varint_at_068 skip_len_delim_at_094
)

/-! ## 1. `.startGroup` Loop (`+0x0c0`) -/

private theorem and_w0_ff_wt {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (x0.truncate 32) &&& 1095216660735#64)) =
      BitVec.ofNat 64 wt.toNat := by
  have hm : ∀ k : Fin 32, (1095216660735#64).getLsbD k.1 = decide (k.1 < 8) := by decide
  have h32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (x0.truncate 32) &&& 1095216660735#64) =
      (x0.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmi := hm ⟨i, hi⟩; have h64 : i < 64 := by omega
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      hi, h64, decide_true, Bool.true_and]
    by_cases h8 : i < 8 <;> simp [h8, hmi]
  rw [h32, hx0]; cases wt <;> rfl

private theorem skip_group_slice_at_0f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs curBs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hdepth'_lt : depth' < 2 ^ 32)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hcond : ∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false)
    (hinv : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
      skipGroup (2 * curBs.length + 1) (depth' + 1) tag.toNat curBs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hcs : Saved23 rb rCur) (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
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
    (hr : rCur.x1 = dataPtr + BitVec.ofNat 64 (bs.length - curBs.length) ∧
      rCur.x2 = BitVec.ofNat 64 curBs.length ∧
      rCur.x19 = bufPtrPtr ∧ rCur.x20.truncate 32 = BitVec.ofNat 32 depth' ∧
      rCur.x21.truncate 32 = tag ∧ rCur.x22 = slicePtr ∧ rCur.sp = rb.sp - 96#64) :
    Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x0f8#64)
      (ctx ∗ regsOwn rCur ∗
        (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (SkipPost m.Heap m.Block .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
        pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx1, hx2, hx19, hx20, hx21, hx22, hspCur⟩ := hr
  rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hcs0 : Saved23 rb rCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rCur; dsimp only at hx1 hx2 hx19 hx20 hx21 hx22 hspCur
  rw [hx1, hx2, hx19, hx22, hspCur]
  have hven0fc := hpl.no_veneers prostSkipFieldAtom.id 0x0fc
  have hven288 := hpl.no_veneers prostSkipFieldAtom.id 0x288
  have hsp48 := sp96_bound_48 hsp_bound
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)
  have hcur_pos : 1 ≤ curBs.length := List.length_pos_iff.mpr hcond.1
  have hsplit_cur := ptsTo_split_at_drop (dq := dq) hbnd_ptr.2.2 hcur_le hcur_drop
  have hcur_bd : curPtr.toNat + curBs.length ≤ 2 ^ 64 := by
    dsimp only [curPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length - curBs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := hbnd_ptr.2.2; omega)]
    have := hbnd_ptr.2.2; omega
  rw [ptsToUninit_add (addr := rb.sp - 96#64) (m := 24) (n := 24) (by decide), hsplit_cur]
  dsimp only [SkipSavedStack]
  sym_steps
  have hcur_lt : curBs.length < 2 ^ 64 := by omega
  have hsp24 : (rb.sp - 96#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hp72 : mallocPhysCost 72 ≤ pa := hbudget.1
  have hs72 : mallocSlotsCost 72 ≤ sa := hbudget.2
  sym_call (decode_varint_slice_atom_ok m (rb.sp - 96#64) curPtr dq curBs pa sa hpl hcodecs hwire)
  cases hdec : decodeVarint curBs with
  | none =>
    dsimp only
    have hnone := hinv.trans (skipGroup_of_decodeVarint_none hdec)
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
      (by sep_frame; exact Entails.rfl) ?_
    rw [ptsToU64_1_split32 (rb.sp - 96#64) (by omega)]
    sym_steps to 0x1fc
    refine reaches_bupd_from_2nd (sret24_err_to_uninit48 (rb.sp - 96#64) boxPtr pad8 hpad8 hsp48)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr curPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_to_frame
    refine ⟨_, skip_ret_err_at_1fc hsp hsp_bound hnone (saved23_post hcs0 ‹_›) hcode ⟨rfl, rfl⟩,
      by dsimp only [SkipSavedStack]; sep_perm⟩
  | some p =>
    obtain ⟨key, rest⟩ := p
    dsimp only
    obtain ⟨k0, hk0_1, hk0_le, hdr0⟩ := CodecsProst2.decodeVarintAux_suffix curBs 0 0 key rest hdec
    have hrest_lt : rest.length < curBs.length := by rw [hdr0, List.length_drop]; omega
    have hs_rest := drop_chain hcur_le hcur_drop (suffix_of_drop_k hk0_le hdr0).1
      (suffix_of_drop_k hk0_le hdr0).2
    obtain ⟨_, hnlt, hsub_bv⟩ := decodeVarint_some_adv hdec (by omega)
    refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
      (by sep_frame; exact Entails.rfl) ?_
    rw [ptsToU64_0_split32 (rb.sp - 96#64) (by omega)]
    refine reaches_replace_from_2nd
      (Entails.of_eq (ptsToU64_pair_eq slicePtr curPtr (BitVec.ofNat 64 curBs.length)).symm)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps to 0x128
      have hptr_eq : curPtr + BitVec.ofNat 64 (curBs.length - rest.length) =
          dataPtr + BitVec.ofNat 64 (bs.length - rest.length) :=
        cursor_chain_ptr dataPtr hbs_lt hcur_le (by omega)
      rw [hsub_bv, hptr_eq, ptsToU64_pair_eq slicePtr]
      refine reaches_bupd_from_2nd (sret24_ok_to_uninit48 (rb.sp - 96#64) key _ 0#32 0#32 hsp48)
        (by sep_frame; exact Entails.rfl) ?_
      apply reaches_to_frame
      refine ⟨_, skip_group_after_key_at_128 m hsp hsp_bound hbs_lt hdepth'_lt hbnd_ptr hbudget
        hcur_le hrest_lt hs_rest.2 hdec hinv (saved23_post hcs0 ‹_›) hcode hven288 hwire
        ih_depth hloop ⟨rfl, rfl, hx20, hx21, rfl⟩,
        by dsimp only [SkipSavedStack]; sep_perm⟩

private theorem skip_group_loop_at_0c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {tag : BitVec 32} {depth' : Nat} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {pa sa : Nat} {rb : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hdepth'_lt : depth' < 2 ^ 32)
    (hbnd_ptr : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl)
    (ih_depth : ∀ (wtI : WireType) (tagI : BitVec 32) (curPtr : BitVec 64) (s : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
        (prostSkipFieldSpec m.Heap m.Block wtI tagI depth' bufPtrPtr slicePtr curPtr dq s
          pa sa m.mallocStackNeed)) :
    ∀ (n : Nat) (curBs : List (BitVec 8)) (rbCur : MachineRegs),
      curBs.length = n → curBs.length ≤ bs.length →
      curBs = bs.drop (bs.length - curBs.length) →
      skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
        skipGroup (2 * curBs.length + 1) (depth' + 1) tag.toNat curBs →
      Saved23 rb rbCur →
      (rbCur.x19 = bufPtrPtr ∧ rbCur.x20.truncate 32 = BitVec.ofNat 32 depth' ∧
        rbCur.x21.truncate 32 = tag ∧ rbCur.sp = rb.sp - 96#64) →
      Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x0c0#64)
        (ctx ∗ regsOwn rbCur ∗
          (ptsToUninit (rb.sp - 96#64) 48 ∗ SkipSavedStack (depth' + 1) m.mallocStackNeed rb ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
            ptsTo dataPtr dq bs ∗ m.Heap pa sa))
        (SkipPost m.Heap m.Block .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs
          pa sa m.mallocStackNeed rb) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rbCur hn hcur_le hcur_drop hinv hcs hr
    obtain ⟨hx19, hx20, hx21, hspCur⟩ := hr
    rcases hcs with ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
    have hcs0 : Saved23 rb rbCur := ⟨e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
    cases rbCur; dsimp only at hx19 hx20 hx21 hspCur
    rw [hx19, hspCur]
    have hven288 := hpl.no_veneers prostSkipFieldAtom.id 0x288
    have hven168 := hpl.no_veneers prostSkipFieldAtom.id 0x168
    have hloop : ∀ (rest' : List (BitVec 8)) (rbNext : MachineRegs),
        rest'.length < curBs.length → rest'.length ≤ bs.length →
        rest' = bs.drop (bs.length - rest'.length) →
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
          skipGroup (2 * rest'.length + 1) (depth' + 1) tag.toNat rest' →
        Saved23 rb rbNext →
        (rbNext.x19 = bufPtrPtr ∧ rbNext.x20.truncate 32 = BitVec.ofNat 32 depth' ∧
          rbNext.x21.truncate 32 = tag ∧ rbNext.sp = rb.sp - 96#64) →
        Reaches onExit (pl.atomAddr prostSkipFieldAtom.id + 0x0c0#64) _ _ :=
      fun rest' rbNext hlt' => ih rest'.length (by rw [← hn]; exact hlt') rest' rbNext rfl
    sym_steps; sym_branch hcbz
    · have hnil : curBs = [] := by
        cases curBs with
        | nil => rfl
        | cons b rest =>
          exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
      subst hnil
      have hnone := hinv.trans (skipGroup_of_decodeVarint_none (fuel := 0) rfl)
      sym_steps to 0x280
      apply reaches_to_frame
      refine ⟨_, skip_err_at_280 m (k := 1) hsp hsp_bound hbudget (by omega) rfl hnone
        hcs0 hcode hven288 hwire ⟨rfl, rfl⟩, by sep_cancel⟩
    · cases curBs with
      | nil => exfalso; simp at hcbz
      | cons b0 rest0 =>
        have hne : b0 :: rest0 ≠ [] := by simp
        let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)
        have hcur_bd : curPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := by
          dsimp only [curPtr]
          simp only [List.length_cons] at hcur_le ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length - (rest0.length + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := hbnd_ptr.2.2; omega)]
          have := hbnd_ptr.2.2; omega
        have hsplit_cur := ptsTo_split_at_drop (dq := dq) hbnd_ptr.2.2 hcur_le hcur_drop
        have hp0_raw := ptsTo_peel_at curPtr dq 0 b0 rest0 (by omega) (by simp at hcur_bd ⊢; omega)
        have hp0 : ptsTo curPtr dq (b0 :: rest0) =
            (ptsTo curPtr dq [b0] ∗ ptsTo (curPtr + 1#64) dq rest0) := by
          simpa [BitVec.add_zero] using hp0_raw
        rw [hsplit_cur, hp0]
        sym_steps; sym_branch hb0_br
        · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hhi10
          · have hge11 : 11 ≤ (b0 :: rest0).length := by
              have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
              simp only [BitVec.toNat_ofNat] at h; simp at hcur_le hbs_lt ⊢; omega
            refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
              (by sep_frame; exact Entails.rfl) ?_
            apply reaches_to_frame
            refine ⟨_, skip_group_slice_at_0f8 m hsp hsp_bound hbs_lt hdepth'_lt hbnd_ptr hbudget
              hcur_le hcur_drop ⟨hne, .inl hge11⟩ hinv hpl hcodecs hwire hcs0 hcode ih_depth hloop
              ⟨rfl, rfl, rfl, hx20, hx21, rfl, rfl⟩, by sep_perm⟩
          · obtain ⟨pLast, hpLast, hsplit_last⟩ :=
              ptsTo_split_last_at_m1 curPtr dq (b0 :: rest0) hne (by omega)
            simp only [List.length_cons] at hpLast
            have hsum_bs : bs.length - (rest0.length + 1) + (rest0.length + 1) = bs.length := by
              simp only [List.length_cons] at hcur_le; omega
            have hpLast' : dataPtr + BitVec.ofNat 64 bs.length = pLast + 1#64 := by
              rw [← hpLast]; dsimp only [curPtr]; simp only [List.length_cons] at hcur_le ⊢
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            sym_steps to 0x0f0
            conv => arg 3; arg 2; arg 1; simp only [hsum_bs, hpLast']
            refine reaches_replace_from_2nd (Entails.of_eq hsplit_last)
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps; sym_branch hlast_br
            · refine reaches_replace_from_2nd (Entails.of_eq hsplit_last.symm)
                (by sep_frame; exact Entails.rfl) ?_
              dsimp only [SkipSavedStack]
              sym_steps
              have hcur_lt : (b0 :: rest0).length < 2 ^ 64 := by omega
              have herr_pre : m.Heap pa sa ⊢
                  ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa :=
                Carbon.pure_sepConj_intro_left hbudget Entails.rfl
              refine reaches_replace_from_2nd herr_pre (by sep_frame; exact Entails.rfl) ?_
              have hsref : (ptsToU64 slicePtr .full curPtr ∗
                  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                  SliceRefOwn slicePtr curPtr (rest0.length + 1) := rfl
              refine reaches_replace_from_2nd (Entails.of_eq hsref)
                (by sep_frame; exact Entails.rfl) ?_
              sym_call (hslow bufPtrPtr slicePtr curPtr .full dq (b0 :: rest0) pa sa)
              dsimp only [DecodeVarintSlowPost]
              cases hvs : varintSlow (b0 :: rest0) with
              | some vk =>
                obtain ⟨key, k⟩ := vk
                obtain ⟨hk1, hk_le, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                dsimp only [SliceRefOwn]
                refine reaches_pull_pure_after_sb fun ⟨hr0, hr1⟩ => ?_
                refine reaches_pull_pure_from_2nd
                  (P := mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
                  (by sep_frame; exact Entails.rfl) fun _ => ?_
                refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
                  (by sep_frame; exact Entails.rfl) ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0, hr1]
                sym_steps to 0x128
                set rest := (b0 :: rest0).drop k with hrest_def
                have hdlen : rest.length = (b0 :: rest0).length - k := by
                  rw [hrest_def]; exact List.length_drop
                have hk_diff : (b0 :: rest0).length - rest.length = k := by rw [hdlen]; omega
                have hptr_eq : curPtr + BitVec.ofNat 64 k =
                    dataPtr + BitVec.ofNat 64 (bs.length - rest.length) := by
                  rw [← hk_diff]
                  exact cursor_chain_ptr dataPtr hbs_lt hcur_le (by rw [hdlen]; omega)
                rw [← hdlen, hptr_eq]
                have hs_rest := drop_chain hcur_le hcur_drop
                  (suffix_of_drop_k hk_le hrest_def).1
                  (suffix_of_drop_k hk_le hrest_def).2
                apply reaches_to_frame
                refine ⟨_, skip_group_after_key_at_128 m hsp hsp_bound hbs_lt hdepth'_lt hbnd_ptr
                  hbudget hcur_le (by rw [hdlen]; omega) hs_rest.2 hdec_ok hinv
                  (saved23_post hcs0 ‹_›) hcode hven288 hwire ih_depth hloop
                  ⟨rfl, rfl, hx20, hx21, rfl⟩,
                  by dsimp only [SkipSavedStack]; sep_perm⟩
              | none =>
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                have hnone := hinv.trans (skipGroup_of_decodeVarint_none hdec_none)
                dsimp only [SliceRefOwn]
                refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
                refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
                refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
                  (by sep_frame; exact Entails.rfl) ?_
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
                  ⟨rfl, rfl⟩, by dsimp only [SkipSavedStack]; sep_perm⟩
            · have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false := by
                simpa [signExtend32_ze64_bit31] using hlast_br
              refine reaches_replace_from_2nd (Entails.of_eq hsplit_last.symm)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
                (by sep_frame; exact Entails.rfl) ?_
              apply reaches_to_frame
              refine ⟨_, skip_group_slice_at_0f8 m hsp hsp_bound hbs_lt hdepth'_lt hbnd_ptr hbudget
                hcur_le hcur_drop ⟨hne, .inr hlast_f⟩ hinv hpl hcodecs hwire hcs0 hcode ih_depth hloop
                ⟨rfl, rfl, rfl, hx20, hx21, rfl, rfl⟩, by sep_perm⟩
        · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb0_br
          have hdec1 := decodeVarint_1byte_ok rest0 hb0
          obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 (by omega)
          simp only [List.length_cons] at hsub1
          refine reaches_replace_from_2nd
            (Entails.of_eq (ptsToU64_pair_eq slicePtr curPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x128
          refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_replace_from_2nd (Entails.of_eq hsplit_cur.symm)
            (by sep_frame; exact Entails.rfl) ?_
          have hoff1 : bs.length - (rest0.length + 1) + 1 = bs.length - rest0.length := by
            simp only [List.length_cons] at hcur_le; omega
          rw [hsub1, hoff1, ptsToU64_pair_eq slicePtr]
          have hs_rest0 := drop_chain hcur_le hcur_drop (by simp)
            (by rw [hk1]; exact rfl : rest0 = (b0 :: rest0).drop ((b0 :: rest0).length - rest0.length))
          apply reaches_to_frame
          refine ⟨_, skip_group_after_key_at_128 m hsp hsp_bound hbs_lt hdepth'_lt hbnd_ptr hbudget
            hcur_le (by simp) hs_rest0.2 hdec1 hinv hcs0 hcode hven288 hwire ih_depth hloop
            ⟨rfl, rfl, hx20, hx21, rfl⟩, by sep_perm⟩

/-! ## 2. Top-Level `prost_skip_field_atom_ok` (`P042`) -/

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::skip_field::<&mut &[u8]>`
(`prostSkipFieldAtom`, `P042`). -/
theorem prost_skip_field_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven288 := hpl.no_veneers prostSkipFieldAtom.id 0x288
  induction depth generalizing wt tag dataPtr bs with
  | zero =>
    apply AbiCallOk.of_exact_stack; intro rb hsp
    conv => arg 3; dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]; simp only [sepConj_assoc]
    refine reaches_pull_pure_4 fun ⟨_, _, hx2, hx3, _, _, hp_le, hs_le⟩ => ?_
    refine reaches_pull_pure_4 fun _ => ?_
    subst hx2
    sym_stack_alloc 96
    have hsp_bound : 96 ≤ rb.sp.toNat := ‹_›
    sym_steps; sym_branch hcbz3
    · have hnone : skipField (2 * bs.length + 2) 0 tag.toNat wt bs = none := by
        unfold skipField; simp
      sym_steps to 0x280
      apply reaches_to_frame
      refine ⟨_, skip_err_at_280 m (k := 2) hsp hsp_bound ⟨hp_le, hs_le⟩ (by omega) rfl hnone
        (Saved23.refl rb) hcode hven288 hwire ⟨rfl, rfl⟩,
        by dsimp only [SkipSavedStack]; sep_cancel⟩
    · exfalso; simp [hx3] at hcbz3
  | succ depth' ih =>
    apply AbiCallOk.of_exact_stack; intro rb hsp
    conv => arg 3; dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]; simp only [sepConj_assoc]
    refine reaches_pull_pure_4 fun ⟨hx0_wt, hx1_tag, hx2, hx3, hdepth_lt, hbs_lt, hp_le, hs_le⟩ => ?_
    refine reaches_pull_pure_4 fun hbnd_ptr => ?_
    subst hx2
    have hdepth'_lt : depth' < 2 ^ 32 := by omega
    sym_stack_alloc 96
    have hsp_bound : 96 ≤ rb.sp.toNat := ‹_›
    sym_steps; sym_branch hcbz3
    · exfalso
      have ht := congrArg BitVec.toNat (hx3.symm.trans (beq_iff_eq.mp hcbz3))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt] at ht; simp at ht
    · sym_steps to 0x020
      conv => arg 3; arg 2; arg 1; simp only [and_w0_ff_wt hx0_wt]
      cases wt with
      | varint =>
        sym_steps to 0x068
        apply reaches_to_frame
        refine ⟨_, skip_varint_at_068 m hsp hsp_bound hbs_lt hbnd_ptr ⟨hp_le, hs_le⟩ hpl hcodecs
          hwire hslow (Saved23.refl rb) hcode ⟨rfl, rfl⟩,
          by dsimp only [SkipSavedStack]; sep_perm⟩
      | sixtyFourBit =>
        have hdrop8 : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .sixtyFourBit bs =
            skipBytes 8 bs := by unfold skipField; rfl
        sym_steps to 0x26c
        apply reaches_to_frame
        refine ⟨_, skip_drop_at_26c m (n := 8) (curBs := bs) hsp hsp_bound hbs_lt hbnd_ptr
          ⟨hp_le, hs_le⟩ (by omega) (Nat.le_refl _) hdrop8 (Saved23.refl rb) hcode hven288 hwire
          ⟨rfl, rfl, rfl⟩,
          by dsimp only [SkipSavedStack]; rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm⟩
      | lengthDelimited =>
        sym_steps to 0x094
        apply reaches_to_frame
        refine ⟨_, skip_len_delim_at_094 m hsp hsp_bound hbs_lt hbnd_ptr ⟨hp_le, hs_le⟩ hpl hcodecs
          hwire hslow (Saved23.refl rb) hcode ⟨rfl, rfl⟩,
          by dsimp only [SkipSavedStack]; sep_perm⟩
      | startGroup =>
        have hinv0 : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
            skipGroup (2 * bs.length + 1) (depth' + 1) tag.toNat bs := by
          unfold skipField; rfl
        have hsub_d : BitVec.ofNat 32 (depth' + 1) - 1#32 = BitVec.ofNat 32 depth' := by
          apply BitVec.eq_of_toNat_eq
          have hle1 : 1#32 ≤ BitVec.ofNat 32 (depth' + 1) := by
            rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt]; omega
          rw [BitVec.toNat_sub_of_le hle1]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt, Nat.mod_eq_of_lt hdepth'_lt]; omega
        sym_steps to 0x0c0
        apply reaches_to_frame
        refine ⟨_, skip_group_loop_at_0c0 m hsp hsp_bound hbs_lt hdepth'_lt hbnd_ptr ⟨hp_le, hs_le⟩
          hpl hcodecs hwire hslow hcode (fun wtI tagI curPtr s => ih wtI tagI curPtr s)
          bs.length bs _ rfl (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) hinv0 (Saved23.refl rb)
          ⟨rfl,
            by dsimp; simp only [BitVec.truncate] at hx3; rw [hx3, hsub_d]
               apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi],
            by dsimp; simp only [BitVec.truncate] at hx1_tag; rw [hx1_tag]
               apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi],
            rfl⟩,
          by dsimp only [SkipSavedStack]; rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm⟩
      | endGroup =>
        have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .endGroup bs = none := by
          unfold skipField; rfl
        sym_steps to 0x280
        apply reaches_to_frame
        refine ⟨_, skip_err_at_280 m (k := 9) hsp hsp_bound ⟨hp_le, hs_le⟩ (by omega) rfl hnone
          (Saved23.refl rb) hcode hven288 hwire ⟨rfl, rfl⟩,
          by dsimp only [SkipSavedStack]; sep_cancel⟩
      | thirtyTwoBit =>
        have hdrop4 : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .thirtyTwoBit bs =
            skipBytes 4 bs := by unfold skipField; rfl
        sym_steps to 0x26c
        apply reaches_to_frame
        refine ⟨_, skip_drop_at_26c m (n := 4) (curBs := bs) hsp hsp_bound hbs_lt hbnd_ptr
          ⟨hp_le, hs_le⟩ (by omega) (Nat.le_refl _) hdrop4 (Saved23.refl rb) hcode hven288 hwire
          ⟨rfl, rfl, rfl⟩,
          by dsimp only [SkipSavedStack]; rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm⟩

end LibsignalBinary.Proofs.Protocol.CodecsProst8
