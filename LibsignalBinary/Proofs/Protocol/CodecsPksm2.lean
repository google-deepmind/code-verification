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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2g -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P028` (`PreKeySignalMessage::try_from`) Protobuf Decode Loop (`Protocol.CodecsPksm2`)

Proves `pksm_varint_slice_at_124` (`+0x124..+0x154`), `pksm_decode_step_at_0f8` (`+0x0f8..+0x120`,
`+0x2f0..+0x300`), and strong-induction `pksm_decode_loop_at_0f8` (`+0x0e8..+0x474`) for `P028`
(`PreKeySignalMessage::try_from`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeKey)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProtoLoop decodeProto)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (prostDecodeErrorBox4_of_err0)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmFieldsBounded pksmSubStackNeed
  PksmCalleeSavedArea PksmProtoFieldsOwn PksmLoopRegs PksmLoopRegs.toPostLoop
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (
  sub_ptr_bound ptsTo_split_at_drop
  reaches_with_regs reaches_sep_pure reaches_sep_exists
  reaches_forget_any reaches_forget_sliceRef reaches_forget_cursor
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (
  PksmLoopJoinAt474 PksmProtoFieldsL pksmProtoFieldsL_to_own pksm_spF_off_bounds
  pksmLoopRegs_preserved pksmLoopRegs_after_sym_call
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2d (PksmTagStep PksmTagPre)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2g (
  fast1_cursor_advance slice_varint_cursor_advance ptsTo_split_last_byte
  cursor_unpack cursor_repack merge_uninit_1a8_72 reaches_forget_24_to_64
  pksm_key_and_dispatch_at_158
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface
  deserSubDecodeVarintSliceSpec_frameX16 deserSubDecodeVarintSliceSpec_frameX30
  deserSubDecodeVarintSlowSpec_frameX16 deserSubDecodeVarintSlowSpec_frameX30
  reaches_deser_exit_ok
)

attribute [local simp]
  deserSubDecodeVarintSliceSpec_frameX16 deserSubDecodeVarintSliceSpec_frameX30
  deserSubDecodeVarintSlowSpec_frameX16 deserSubDecodeVarintSlowSpec_frameX30

attribute [local irreducible] pksmSubStackNeed

/-! ## 1. `decode_varint_slice` Path (`+0x124..+0x154`, err `+0x34c -> +0x474`) -/

theorem pksm_varint_slice_at_124 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (b0 : BitVec 8)
    (curTail : List (BitVec 8)) (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State)
    (hcurLen : st.curLen = (b0 :: curTail).length)
    (hcond : 11 ≤ (b0 :: curTail).length ∨
      ((b0 :: curTail).getLast (List.cons_ne_nil b0 curTail)).getLsbD 7 = false)
    (hcur_le : (b0 :: curTail).length ≤ st.protoBs.length)
    (hcur_drop : b0 :: curTail = st.protoBs.drop (st.protoBs.length - (b0 :: curTail).length))
    (hp_bnd : PksmFieldsBounded st.bsLen pCur)
    (hdec_eq : decodeProtoLoop (b0 :: curTail).length pCur (b0 :: curTail) = decodeProto st.protoBs)
    (hs_inv : st.L.ops.Inv s (b0 :: curTail).length)
    (hs : PksmLoopRegs st.rb0 r st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hx1 : r.x1 = st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length))
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hx26 : r.x26 = st.spF + 0x118#64) (hx25 : r.x25 = st.spF + 0x120#64) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x124#64)
      (PksmTagPre st r pCur s (b0 :: curTail)) st.finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv128 := st.hpl.no_veneers pksmTryFromAtom.id 0x128
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al
  have hpbs32 : st.protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt st.hpbs_bs st.hbs32
  have hpbs64 : st.protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hoff := pksm_spF_off_bounds st.hspF
  have hu64 : ptsToUninit (st.spF + 0x1b0#64) 64 =
      (ptsToUninit (st.spF + 0x1b0#64) 24 ∗ ptsToUninit (st.spF + 0x1c8#64) 40) := by
    rw [ptsToUninit_add (addr := st.spF + 0x1b0#64) (m := 24) (n := 40) (by decide),
      show (st.spF + 0x1b0#64) + 24#64 = st.spF + 0x1c8#64 by bv_omega]
  unfold PksmTagPre; rw [hu64]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r =
      { r with x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hx26 hx25 hsp_r; subst hx29_r hx26 hx25 hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } ∗
      StackBelow st.spF st.subStack ∗
      ptsToUninit (st.spF + 0x1b0#64) 24 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
      ptsToUninit (st.spF + 0x1c8#64) 40 ∗
      PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
      ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
        (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length))
        (b0 :: curTail) ∗ st.Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  rw [hoff.2.1]
  have hpre_v : ∃ (hne : b0 :: curTail ≠ []),
      10 ≤ curTail.length ∨ ((b0 :: curTail).getLast hne).getLsbD 7 = false :=
    ⟨List.cons_ne_nil b0 curTail, hcond.imp (by simp) id⟩
  have hpure_sl : st.spF + 0x1b0#64 = st.spF + 0x1b0#64 ∧
      r.x1 = st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length) ∧
      r.x2 = BitVec.ofNat 64 (b0 :: curTail).length ∧
      (∃ hne : b0 :: curTail ≠ [], 11 ≤ (b0 :: curTail).length ∨
        ((b0 :: curTail).getLast hne).getLsbD 7 = false) ∧
      (b0 :: curTail).length ≤ st.protoBs.length ∧
      b0 :: curTail = st.protoBs.drop (st.protoBs.length - (b0 :: curTail).length) ∧
      st.protoBs.length < 2 ^ 32 ∧ (st.spF + 0x1b0#64).toNat + 24 ≤ 2 ^ 64 ∧
      st.protoPtr.toNat + st.protoBs.length ≤ 2 ^ 64 ∧
      st.L.ops.Inv s (b0 :: curTail).length :=
    ⟨rfl, hx1, hx2, ⟨List.cons_ne_nil b0 curTail, hcond⟩, hcur_le, hcur_drop,
      hpbs32, hoff.2.2.2.2.2.2.2, st.hslice_bd, hs_inv⟩
  sym_call (st.L.decode_varint_slice_ok (st.spF + 0x1b0#64) st.protoPtr st.dqSlice
    st.protoBs (b0 :: curTail) s)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_regs fun rCall hrCall => ?_
  have hx29_c : rCall.x29 = st.spF + 0x200#64 := by rw [hrCall]
  have hx26_c : rCall.x26 = st.spF + 0x118#64 := by rw [hrCall]
  have hx25_c : rCall.x25 = st.spF + 0x120#64 := by rw [hrCall]
  have hsp_c : rCall.sp = st.spF := by rw [hrCall]
  have hrCall_eq : rCall =
      { rCall with x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } := by
    cases rCall; dsimp at hx29_c hx26_c hx25_c hsp_c; subst hx29_c hx26_c hx25_c hsp_c; rfl
  cases hdv : decodeVarint (b0 :: curTail) with
  | some pair =>
    rcases pair with ⟨key, rest⟩; dsimp only
    obtain ⟨_, _, hno_lo, hsub_len, _, hrest_lt, hrest_le, hrest_drop⟩ :=
      slice_varint_cursor_advance (protoPtr := st.protoPtr) hdv hcur_le hcur_drop hpbs32
    refine reaches_sep_pure
      ((st.spF + 0x1a8#64).toNat + 8 ≤ 2 ^ 64 ∧ (st.spF + 0x118#64).toNat + 16 ≤ 2 ^ 64 ∧
        (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length)).toNat +
          (b0 :: curTail).length ≤ 2 ^ 64)
      (by rw [hrCall]
          sep_rw [cursor_unpack (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length)) (b0 :: curTail)]
          sep_frame; exact Entails.rfl)
      fun ⟨hbp_bd, hsl_bd, _⟩ => ?_
    rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { rCall with x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x1b0#64) .full 0#64 ∗
        ptsToU64 (st.spF + 0x1b8#64) .full key ∗
        ptsToU64 (st.spF + 0x1c0#64) .full
          (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)) ∗
        ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
        ptsToU64 (st.spF + 0x118#64) .full
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length)) ∗
        ptsToU64 (st.spF + 0x120#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
        ptsToUninit (st.spF + 0x1c8#64) 40 ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        rw [← hrCall]; sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hlo
    · exfalso
      dsimp only [List.length_cons] at hno_lo
      rw [hno_lo] at hlo; cases hlo
    · sym_steps to 0x158
      refine reaches_with_regs fun rDone hrDone => ?_
      have hptr_eq :
          st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (curTail.length + 1) +
            (curTail.length + 1 - rest.length)) =
          st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length) := by
        dsimp only [List.length_cons] at hcur_le hrest_lt
        congr 2; omega
      dsimp only [List.length_cons] at hsub_len
      rw [hptr_eq, hsub_len]
      refine reaches_forget_24_to_64 st.spF 0#64 key
        (leBytes64 (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)))
        (by simp [leBytes64])
        (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have hrest_bd := sub_ptr_bound hpbs64 st.hslice_bd hrest_le
      have hrep := cursor_repack (st.spF + 0x1a8#64) (st.spF + 0x118#64)
        (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest
        hbp_bd hsl_bd hrest_bd
      rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega] at hrep
      have hs_done : PksmLoopRegs st.rb0 rDone st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrDone, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by unfold PksmTagPre; sep_rw [hrep]; sep_frame)
        (pksm_key_and_dispatch_at_158 st rDone key b0 curTail rest pCur s
          hcurLen hdv hrest_lt hrest_le hrest_drop hp_bnd hdec_eq hs_inv hs_done
          (by rw [hrDone]))
  | none =>
    dsimp only
    refine reaches_sep_exists (fun boxPtr : BitVec 64 => ∃ₛ pad8 : List (BitVec 8),
      ∃ₛ pa sa : Nat,
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa⌝ ∗
      ptsToU64 (st.spF + 0x1b0#64) .full 1#64 ∗
      ptsToU64 (st.spF + 0x1b8#64) .full boxPtr ∗
      ptsTo (st.spF + 0x1c0#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa)
      (by rw [hrCall]; sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_sep_exists (fun pad8 : List (BitVec 8) => ∃ₛ pa sa : Nat,
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa⌝ ∗
      ptsToU64 (st.spF + 0x1b0#64) .full 1#64 ∗
      ptsToU64 (st.spF + 0x1b8#64) .full boxPtr ∗
      ptsTo (st.spF + 0x1c0#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa⌝ ∗
      ptsToU64 (st.spF + 0x1b0#64) .full 1#64 ∗
      ptsToU64 (st.spF + 0x1b8#64) .full boxPtr ∗
      ptsTo (st.spF + 0x1c0#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun pa => ?_
    refine reaches_sep_exists (fun sa : Nat =>
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa⌝ ∗
      ptsToU64 (st.spF + 0x1b0#64) .full 1#64 ∗
      ptsToU64 (st.spF + 0x1b8#64) .full boxPtr ∗
      ptsTo (st.spF + 0x1c0#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun sa => ?_
    refine reaches_sep_pure
      (pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa)
      (by sep_frame; exact Entails.rfl) fun ⟨hpad8, hbox_nz, hpa_e, hsa_e⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { rCall with x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x1b0#64) .full 1#64 ∗
        ptsToU64 (st.spF + 0x1b8#64) .full boxPtr ∗
        ptsTo (st.spF + 0x1c0#64) .full pad8 ∗
        ptsToUninit (st.spF + 0x1c8#64) 40 ∗
        ProstDecodeErr0Own m.Block boxPtr ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        PksmProtoFieldsOwn m.Block st.spF pCur ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame by
        rw [← hrCall]; sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]
        sep_rw [pksmProtoFieldsL_to_own st.L st.spF s pCur]; sep_frame) ?_
    sym_steps to 0x474
    refine reaches_with_regs fun rEnd hrEnd => ?_
    have hx24_end : rEnd.x24 = boxPtr := by rw [hrEnd]
    refine reaches_forget_24_to_64 st.spF 1#64 boxPtr pad8 hpad8
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_cursor (st.spF + 0x1a8#64) (st.spF + 0x118#64) _ (b0 :: curTail)
      (by sep_frame; exact Entails.rfl) ?_
    have hdec_none : decodeProto st.protoBs = none := by
      dsimp only [List.length_cons, decodeProtoLoop] at hdec_eq
      have hdk : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdv]
      rw [hdk] at hdec_eq; exact hdec_eq.symm
    have hp_box := prostDecodeErrorBox4_of_err0 m.Block boxPtr
    have hs_end : PksmLoopRegs st.rb0 rEnd st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrEnd, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have hj := st.hjoin rEnd pa sa (PksmLoopRegs.toPostLoop hs_end) hpa_e hsa_e
    rw [hdec_none, hx24_end] at hj
    exact Reaches.mono_pre
      (by sep_rw [hp_box]; sep_rw [Entails.of_eq (merge_uninit_1a8_72 st.spF)]; sep_frame)
      (hj (hx24_end ▸ hbox_nz) pCur)

/-! ## 2. Per-Iteration Varint Key Decode (`+0x0f8`) & Strong-Induction Loop (`+0x0e8..+0x474`) -/

private theorem step_ldursb_at_11c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (rb : MachineRegs) (curPtr : BitVec 64)
    (dqSlice : Dfrac) (b0 : BitVec 8) (curTail : List (BitVec 8))
    {finalPost : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl)
    (hcur64 : (b0 :: curTail).length < 2 ^ 64)
    (hcur_bd : curPtr.toNat + (b0 :: curTail).length ≤ 2 ^ 64)
    (hx8 : rb.x8 = curPtr + BitVec.ofNat 64 (b0 :: curTail).length)
    (hk : Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x120#64)
      (ctx ∗ regsOwn { rb with x8 := (((b0 :: curTail).getLast (List.cons_ne_nil b0 curTail)).signExtend 32).zeroExtend 64 } ∗
        ptsTo curPtr dqSlice (b0 :: curTail) ∗ R) finalPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x11c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo curPtr dqSlice (b0 :: curTail) ∗ R) finalPost := by
  obtain ⟨hsplit, _⟩ :=
    ptsTo_split_last_byte (dq := dqSlice) (List.cons_ne_nil b0 curTail) hcur64 hcur_bd
  have haddr : (curPtr + BitVec.ofNat 64 (b0 :: curTail).length) - 1#64 =
      curPtr + BitVec.ofNat 64 (curTail.length + 1 + 18446744073709551615) := by
    dsimp only [List.length_cons]; bv_omega
  cases rb with | mk =>
  rename_i simd; cases simd
  dsimp at hx8; subst hx8
  rw [hsplit, haddr]
  sym_step
  refine Reaches.mono_pre ?_ hk
  rw [← haddr, hsplit]; sep_frame

theorem pksm_decode_step_at_0f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (b0 : BitVec 8) (curTail : List (BitVec 8))
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State)
    (hcurLen : st.curLen = (b0 :: curTail).length)
    (hcur_le : (b0 :: curTail).length ≤ st.protoBs.length)
    (hcur_drop : b0 :: curTail = st.protoBs.drop (st.protoBs.length - (b0 :: curTail).length))
    (hp_bnd : PksmFieldsBounded st.bsLen pCur)
    (hdec_eq : decodeProtoLoop (b0 :: curTail).length pCur (b0 :: curTail) = decodeProto st.protoBs)
    (hs_inv : st.L.ops.Inv s (b0 :: curTail).length)
    (hs : PksmLoopRegs st.rb0 r st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hx26 : r.x26 = st.spF + 0x118#64) (hx25 : r.x25 = st.spF + 0x120#64)
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0f8#64)
      (PksmTagPre st r pCur s (b0 :: curTail)) st.finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv2f4 := st.hpl.no_veneers pksmTryFromAtom.id 0x2f4
  have hsn_slow : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al
  have hpbs32 : st.protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt st.hpbs_bs st.hbs32
  have hpbs64 : st.protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hcur64 : (b0 :: curTail).length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hpbs64
  have hoff := pksm_spF_off_bounds st.hspF
  let curPtr := st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (b0 :: curTail).length)
  have hsplit_bs := ptsTo_split_at_drop (dq := st.dqSlice) st.hslice_bd hcur_le hcur_drop
  unfold PksmTagPre
  refine reaches_sep_pure
    ((st.spF + 0x1a8#64).toNat + 8 ≤ 2 ^ 64 ∧ (st.spF + 0x118#64).toNat + 16 ≤ 2 ^ 64 ∧
      curPtr.toNat + (b0 :: curTail).length ≤ 2 ^ 64)
    (by sep_rw [cursor_unpack (st.spF + 0x1a8#64) (st.spF + 0x118#64) curPtr (b0 :: curTail)]
        sep_frame; exact Entails.rfl)
    fun ⟨hbp_bd, hsl_bd, hcur_bd⟩ => ?_
  have hsplit_b0 : ptsTo curPtr st.dqSlice (b0 :: curTail) =
      (ptsToU8 curPtr st.dqSlice b0 ∗ ptsTo (curPtr + 1#64) st.dqSlice curTail) := by
    have hc : (b0 :: curTail) = [b0] ++ curTail := rfl
    conv => lhs; rw [hc]
    rw [ptsTo_append (by simp at hcur_bd ⊢; omega), List.length_singleton]; rfl
  rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega, hsplit_bs, hsplit_b0]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r =
      { r with x2 := BitVec.ofNat 64 (b0 :: curTail).length, x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } := by
    cases r; dsimp at hx2 hx29_r hx26 hx25 hsp_r; subst hx2 hx29_r hx26 hx25 hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with x2 := BitVec.ofNat 64 (b0 :: curTail).length, x29 := st.spF + 0x200#64, x26 := st.spF + 0x118#64, x25 := st.spF + 0x120#64, sp := st.spF } ∗
      StackBelow st.spF st.subStack ∗
      ptsToU64 (st.spF + 0x118#64) .full curPtr ∗
      ptsToU64 (st.spF + 0x120#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
      ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
      ptsToU8 curPtr st.dqSlice b0 ∗ ptsTo (curPtr + 1#64) st.dqSlice curTail ∗
      ptsTo st.protoPtr st.dqSlice (st.protoBs.take (st.protoBs.length - (b0 :: curTail).length)) ∗
      PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
      ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.L.ops.LoopHeap s ∗ st.Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  sym_branch hb0
  · have hmerge_cur : (ptsToU8 curPtr st.dqSlice b0 ∗ ptsTo (curPtr + 1#64) st.dqSlice curTail) =
        ptsTo curPtr st.dqSlice (b0 :: curTail) := hsplit_b0.symm
    sep_rw [Entails.of_eq hmerge_cur]
    sym_steps
    sym_branch hhi
    · have h11 : 11 ≤ (b0 :: curTail).length := by
        dsimp only [List.length_cons] at hcur64 ⊢
        simp only [decide_eq_true_eq, BitVec.lt_def,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
          show (10#64 : BitVec 64).toNat = 10 from rfl] at hhi
        omega
      refine reaches_with_regs fun r124 hr124 => ?_
      have hrep := cursor_repack (st.spF + 0x1a8#64) (st.spF + 0x118#64) curPtr (b0 :: curTail)
        hbp_bd hsl_bd hcur_bd
      rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega] at hrep
      have hs_124 : PksmLoopRegs st.rb0 r124 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_preserved hs
          (by rw [hr124]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      refine Reaches.mono_pre ?_
        (pksm_varint_slice_at_124 st r124 b0 curTail pCur s hcurLen (Or.inl h11)
          hcur_le hcur_drop hp_bnd hdec_eq hs_inv hs_124
          (by rw [hr124]) (by rw [hr124]) (by rw [hr124]) (by rw [hr124]))
      have hm_bs : (ptsTo st.protoPtr st.dqSlice (st.protoBs.take (st.protoBs.length - (b0 :: curTail).length)) ∗
          ptsTo curPtr st.dqSlice (b0 :: curTail)) = ptsTo st.protoPtr st.dqSlice st.protoBs := hsplit_bs.symm
      unfold PksmTagPre; sep_rw [hrep]; rw [← hm_bs]; sep_frame
    · have hne : b0 :: curTail ≠ [] := List.cons_ne_nil b0 curTail
      sym_step
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ ptsTo curPtr st.dqSlice (b0 :: curTail) ∗
          StackBelow st.spF st.subStack ∗
          ptsTo st.protoPtr st.dqSlice (st.protoBs.take (st.protoBs.length - (b0 :: curTail).length)) ∗
          ptsToU64 (st.spF + 0x118#64) .full curPtr ∗
          ptsToU64 (st.spF + 0x120#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
          ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
          ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.L.ops.LoopHeap s ∗ st.Frame by sep_frame) ?_
      refine step_ldursb_at_11c _ curPtr st.dqSlice b0 curTail hcode hcur64 hcur_bd rfl ?_
      sym_branch hlast
      · have hm_bs : (ptsTo st.protoPtr st.dqSlice (st.protoBs.take (st.protoBs.length - (b0 :: curTail).length)) ∗
            ptsTo curPtr st.dqSlice (b0 :: curTail)) = ptsTo st.protoPtr st.dqSlice st.protoBs := hsplit_bs.symm
        have hrep := cursor_repack (st.spF + 0x1a8#64) (st.spF + 0x118#64) curPtr (b0 :: curTail)
          hbp_bd hsl_bd hcur_bd
        rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega] at hrep
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow st.spF st.subStack ∗
            ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64) curPtr (b0 :: curTail) ∗
            ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
            PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
            PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
            ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
            sep_rw [Entails.of_eq hm_bs]; sep_rw [hrep]; sep_frame) ?_
        sym_steps
        rw [hoff.1]
        have hpure_slow : st.spF + 0x1a8#64 = st.spF + 0x1a8#64 ∧
            1 ≤ (b0 :: curTail).length ∧
            (b0 :: curTail).length ≤ st.protoBs.length ∧
            b0 :: curTail = st.protoBs.drop (st.protoBs.length - (b0 :: curTail).length) ∧
            st.protoBs.length < 2 ^ 32 ∧ st.protoPtr.toNat + st.protoBs.length ≤ 2 ^ 64 ∧
            st.L.ops.Inv s (b0 :: curTail).length :=
          ⟨rfl, by simp, hcur_le, hcur_drop, hpbs32, st.hslice_bd, hs_inv⟩
        sym_call (st.L.decode_varint_slow_ok (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          st.protoPtr st.dqSlice st.protoBs (b0 :: curTail) s)
        have hcs_s : CalleeSavedPreserved _ _ := ‹_›
        refine reaches_with_regs fun rSlow hrSlow => ?_
        have hx29_s : rSlow.x29 = st.spF + 0x200#64 := by rw [hrSlow]
        have hsp_s : rSlow.sp = st.spF := by rw [hrSlow]
        cases hdv : decodeVarint (b0 :: curTail) with
        | some pair =>
          rcases pair with ⟨key, rest⟩; dsimp only
          refine reaches_sep_pure
            (rSlow.x0 = 0#64 ∧ rSlow.x1 = key ∧
              rest.length ≤ st.protoBs.length ∧ rest = st.protoBs.drop (st.protoBs.length - rest.length))
            (by rw [hrSlow]; sep_frame; exact Entails.rfl)
            fun ⟨hr0_s, hr1_s, hrest_le, hrest_drop⟩ => ?_
          have hrest_lt := (slice_varint_cursor_advance (protoPtr := st.protoPtr)
            hdv hcur_le hcur_drop hpbs32).2.2.2.2.2.1
          have hrSlow_eq : rSlow =
              { rSlow with x0 := 0#64, x1 := key, x29 := st.spF + 0x200#64, sp := st.spF } := by
            cases rSlow; dsimp at hr0_s hr1_s hx29_s hsp_s
            subst hr0_s hr1_s hx29_s hsp_s; rfl
          refine Reaches.mono_pre
            (show _ ⊢ ctx ∗
              regsOwn { rSlow with x0 := 0#64, x1 := key, x29 := st.spF + 0x200#64, sp := st.spF } ∗
              StackBelow st.spF st.subStack ∗
              PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
              PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
              ptsToUninit (st.spF + 0x1f8#64) 8 ∗
              ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
                (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
              ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
              rw [← hrSlow]; sep_rw [Entails.of_eq (congrArg regsOwn hrSlow_eq)]; sep_frame) ?_
          sym_steps to 0x158
          refine reaches_with_regs fun rDone hrDone => ?_
          have hs_done : PksmLoopRegs st.rb0 rDone st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
            pksmLoopRegs_after_sym_call hs hcs_s ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hrDone, hrSlow]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
            (pksm_key_and_dispatch_at_158 st rDone key b0 curTail rest pCur s
              hcurLen hdv hrest_lt hrest_le hrest_drop hp_bnd hdec_eq hs_inv hs_done
              (by rw [hrDone]))
        | none =>
          dsimp only
          refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
            ⌜rSlow.x0 = 1#64 ∧ rSlow.x1 ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa⌝ ∗
            ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
            SliceRefOwn (st.spF + 0x118#64)
              (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (curTail.length + 1) + min 10 (curTail.length + 1)))
              (curTail.length + 1 - min 10 (curTail.length + 1)) ∗
            ptsTo st.protoPtr st.dqSlice st.protoBs ∗
            ProstDecodeErr0Own m.Block rSlow.x1 ∗ m.Heap pa sa)
            (by rw [hrSlow]; sep_frame; exact Entails.rfl) fun pa => ?_
          refine reaches_sep_exists (fun sa : Nat =>
            ⌜rSlow.x0 = 1#64 ∧ rSlow.x1 ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa⌝ ∗
            ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
            SliceRefOwn (st.spF + 0x118#64)
              (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (curTail.length + 1) + min 10 (curTail.length + 1)))
              (curTail.length + 1 - min 10 (curTail.length + 1)) ∗
            ptsTo st.protoPtr st.dqSlice st.protoBs ∗
            ProstDecodeErr0Own m.Block rSlow.x1 ∗ m.Heap pa sa)
            (by sep_frame; exact Entails.rfl) fun sa => ?_
          refine reaches_sep_pure
            (rSlow.x0 = 1#64 ∧ rSlow.x1 ≠ 0#64 ∧ st.physOut ≤ pa ∧ st.slotsOut ≤ sa)
            (by sep_frame; exact Entails.rfl) fun ⟨hr0_s, hr1_nz, hpa_e, hsa_e⟩ => ?_
          have hrSlow_eq : rSlow = { rSlow with x0 := 1#64, x29 := st.spF + 0x200#64, sp := st.spF } := by
            cases rSlow; dsimp at hr0_s hx29_s hsp_s; subst hr0_s hx29_s hsp_s; rfl
          refine Reaches.mono_pre
            (show _ ⊢ ctx ∗ regsOwn { rSlow with x0 := 1#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
              StackBelow st.spF st.subStack ∗
              ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
              SliceRefOwn (st.spF + 0x118#64)
                (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - (curTail.length + 1) + min 10 (curTail.length + 1)))
                (curTail.length + 1 - min 10 (curTail.length + 1)) ∗
              ProstDecodeErr0Own m.Block rSlow.x1 ∗
              PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
              PksmProtoFieldsOwn m.Block st.spF pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
              ptsToUninit (st.spF + 0x1f8#64) 8 ∗
              ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame by
              rw [← hrSlow]
              sep_rw [Entails.of_eq (congrArg regsOwn hrSlow_eq)]
              sep_rw [pksmProtoFieldsL_to_own st.L st.spF s pCur]
              sep_frame) ?_
          sym_steps to 0x474
          refine reaches_with_regs fun rEnd hrEnd => ?_
          have hx24_end : rEnd.x24 = rSlow.x1 := by rw [hrEnd]
          refine reaches_forget_any (st.spF + 0x1a8#64) (leBytes64 (st.spF + 0x118#64)) 8
            (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_sliceRef (st.spF + 0x118#64) _ _
            (by sep_frame; exact Entails.rfl) ?_
          have hdec_none : decodeProto st.protoBs = none := by
            dsimp only [List.length_cons, decodeProtoLoop] at hdec_eq
            have hdk : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdv]
            rw [hdk] at hdec_eq; exact hdec_eq.symm
          have hp_box := prostDecodeErrorBox4_of_err0 m.Block rSlow.x1
          have hs_end : PksmLoopRegs st.rb0 rEnd st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
            pksmLoopRegs_after_sym_call hs hcs_s ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hrEnd, hrSlow]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          have hj := st.hjoin rEnd pa sa (PksmLoopRegs.toPostLoop hs_end) hpa_e hsa_e
          rw [hdec_none, hx24_end] at hj
          exact Reaches.mono_pre
            (by sep_rw [hp_box]; sep_rw [Entails.of_eq (merge_uninit_1a8_72 st.spF)]; sep_frame)
            (hj (hx24_end ▸ hr1_nz) pCur)
      · have hlast_f : ((b0 :: curTail).getLast hne).getLsbD 7 = false := by
          clear *- hlast
          generalize ((b0 :: curTail).getLast hne) = bl at hlast ⊢
          revert bl hlast; decide
        refine reaches_with_regs fun r124 hr124 => ?_
        have hm_bs : (ptsTo st.protoPtr st.dqSlice (st.protoBs.take (st.protoBs.length - (b0 :: curTail).length)) ∗
            ptsTo curPtr st.dqSlice (b0 :: curTail)) = ptsTo st.protoPtr st.dqSlice st.protoBs := hsplit_bs.symm
        have hrep := cursor_repack (st.spF + 0x1a8#64) (st.spF + 0x118#64) curPtr (b0 :: curTail)
          hbp_bd hsl_bd hcur_bd
        rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega] at hrep
        have hs_124 : PksmLoopRegs st.rb0 r124 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
          pksmLoopRegs_preserved hs
            (by rw [hr124]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        refine Reaches.mono_pre ?_
          (pksm_varint_slice_at_124 st r124 b0 curTail pCur s hcurLen (Or.inr hlast_f)
            hcur_le hcur_drop hp_bnd hdec_eq hs_inv hs_124
            (by rw [hr124]) (by rw [hr124]) (by rw [hr124]) (by rw [hr124]))
        unfold PksmTagPre; sep_rw [Entails.of_eq hm_bs]; sep_rw [hrep]; sep_frame
  · have hb0_f : b0.getLsbD 7 = false := hb0
    obtain ⟨hdv, hptr1, hsub1, hrest_lt, hrest_le, hrest_drop⟩ :=
      fast1_cursor_advance (protoPtr := st.protoPtr) hcur_le hcur_drop hpbs32 hb0_f
    have hm_cur : (ptsToU8 curPtr st.dqSlice b0 ∗ ptsTo (curPtr + 1#64) st.dqSlice curTail) =
        ptsTo curPtr st.dqSlice (b0 :: curTail) := hsplit_b0.symm
    have hm_bs : (ptsTo st.protoPtr st.dqSlice (st.protoBs.take (st.protoBs.length - (b0 :: curTail).length)) ∗
        ptsTo curPtr st.dqSlice (b0 :: curTail)) = ptsTo st.protoPtr st.dqSlice st.protoBs := hsplit_bs.symm
    sep_rw [Entails.of_eq hm_cur]; sep_rw [Entails.of_eq hm_bs]
    sym_steps to 0x158
    refine reaches_with_regs fun rDone hrDone => ?_
    dsimp only [List.length_cons] at hsub1
    rw [hptr1, hsub1]
    have hrest_bd := sub_ptr_bound hpbs64 st.hslice_bd hrest_le
    have hrep := cursor_repack (st.spF + 0x1a8#64) (st.spF + 0x118#64)
      (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - curTail.length)) curTail
      hbp_bd hsl_bd hrest_bd
    rw [show st.spF + 0x118#64 + 8#64 = st.spF + 0x120#64 by bv_omega] at hrep
    have hs_done : PksmLoopRegs st.rb0 rDone st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hrDone]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by unfold PksmTagPre; sep_rw [hrep]; sep_frame)
      (pksm_key_and_dispatch_at_158 st rDone (b0.signExtend 64) b0 curTail curTail pCur s
        hcurLen hdv hrest_lt hrest_le hrest_drop hp_bnd hdec_eq hs_inv hs_done
        (by rw [hrDone]))

/-- Complete `PreKeySignalMessage` protobuf decode loop (`+0x0f8..+0x474`), proved by strong
induction on `(b0 :: curTail).length` uniformly over `ProtoDeser4LoopIface`. -/
theorem pksm_decode_loop_at_0f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (smStack : Nat) (verByte b0 : BitVec 8)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoPreKeySignalMessage) (s0 : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 608 ≤ 2 ^ 64)
    (hsub : pksmSubStackNeed m smStack ≤ subStack)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : PksmFieldsBounded bsLen pCur)
    (hdec_eq : decodeProtoLoop (b0 :: curTail).length pCur (b0 :: curTail) = decodeProto protoBs)
    (hs0_inv : L.ops.Inv s0 (b0 :: curTail).length)
    (hs : PksmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx26 : r.x26 = spF + 0x118#64) (hx25 : r.x25 = spF + 0x120#64)
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hjoin : PksmLoopJoinAt474 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen subStack
      verByte protoBs physOut slotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0f8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF subStack ∗
        PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗
        PksmProtoFieldsL L spF s0 pCur ∗ ptsToUninit (spF + 0x1b0#64) 64 ∗
        ptsToUninit (spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (spF + 0x1a8#64) (spF + 0x118#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s0 ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hpbs64 : protoBs.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hpbs_bs hbs32) (by decide)
  suffices hmain : ∀ (n : Nat) (b : BitVec 8) (tl : List (BitVec 8))
      (rCur : MachineRegs) (p : ProtoPreKeySignalMessage) (sCur : L.ops.State),
      (b :: tl).length = n →
      (b :: tl).length ≤ protoBs.length →
      b :: tl = protoBs.drop (protoBs.length - (b :: tl).length) →
      PksmFieldsBounded bsLen p →
      decodeProtoLoop (b :: tl).length p (b :: tl) = decodeProto protoBs →
      L.ops.Inv sCur (b :: tl).length →
      PksmLoopRegs rb0 rCur spF sretPtr slicePtr bsLen verByte →
      rCur.x26 = spF + 0x118#64 → rCur.x25 = spF + 0x120#64 →
      rCur.x2 = BitVec.ofNat 64 (b :: tl).length →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0f8#64)
        (ctx ∗ regsOwn rCur ∗ StackBelow spF subStack ∗
          PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗
          PksmProtoFieldsL L spF sCur p ∗ ptsToUninit (spF + 0x1b0#64) 64 ∗
          ptsToUninit (spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (spF + 0x1a8#64) (spF + 0x118#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - (b :: tl).length)) (b :: tl) ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sCur ∗ Frame)
        finalPost from
    hmain (b0 :: curTail).length b0 curTail r pCur s0 rfl hcur_le hcur_drop hp_bnd
      hdec_eq hs0_inv hs hx26 hx25 hx2
  intro n
  refine Nat.strongRecOn n fun n ih b tl rCur p sCur
    hn hle hdrop hpb hdec hs_c hs_r hx26_c hx25_c hx2_c => ?_
  let st : PksmTagStep ctx m :=
    { rb0 := rb0, spF := spF, sretPtr := sretPtr, slicePtr := slicePtr, protoPtr := protoPtr,
      dqSlice := dqSlice, bsLen := bsLen, curLen := (b :: tl).length,
      subStack := subStack, smStack := smStack, physOut := physOut, slotsOut := slotsOut,
      verByte := verByte, protoBs := protoBs, Frame := Frame, finalPost := finalPost,
      L := L, hpl := hpl, hcodecs := hcodecs, hwire := hwire,
      hsp_al := hsp_al, hspF := hspF, hsub := hsub, hpbs_bs := hpbs_bs, hbs32 := hbs32,
      hslice_bd := hslice_bd, hjoin := hjoin,
      hcont := ?_ }
  · exact pksm_decode_step_at_0f8 st rCur b tl p sCur
      rfl hle hdrop hpb hdec hs_c hs_r hx26_c hx25_c hx2_c
  · intro rNext pNext sNext nextBs hnb_lt hnb_le hnb_drop hpb_next hdec_next
      hs_next_inv hs_next
    have hnb_n : nextBs.length < n := hn ▸ hnb_lt
    refine reaches_sep_pure
      ((spF + 0x1a8#64).toNat + 8 ≤ 2 ^ 64 ∧ (spF + 0x118#64).toNat + 16 ≤ 2 ^ 64 ∧
        (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)).toNat +
          nextBs.length ≤ 2 ^ 64)
      (by sep_rw [cursor_unpack (spF + 0x1a8#64) (spF + 0x118#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs]
          sep_frame; exact Entails.rfl)
      fun ⟨hbp_bd, hsl_bd, hnb_bd⟩ => ?_
    rw [show spF + 0x118#64 + 8#64 = spF + 0x120#64 by bv_omega]
    have hsp_n := hs_next.1; have hx29_n := hs_next.2.1
    have hrNext_eq : rNext = { rNext with x29 := spF + 0x200#64, sp := spF } := by
      cases rNext; dsimp at hx29_n hsp_n; subst hx29_n hsp_n; rfl
    cases nextBs with
    | nil =>
      dsimp only [List.length_nil] at hdec_next hs_next_inv hnb_bd ⊢
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn { rNext with x29 := spF + 0x200#64, sp := spF } ∗
          StackBelow spF subStack ∗
          ptsToU64 (spF + 0x1a8#64) .full (spF + 0x118#64) ∗
          ptsToU64 (spF + 0x118#64) .full (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)) ∗
          ptsToU64 (spF + 0x120#64) .full 0#64 ∗
          PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗
          PksmProtoFieldsL L spF sNext pNext ∗ ptsToUninit (spF + 0x1b0#64) 64 ∗
          ptsToUninit (spF + 0x1f8#64) 8 ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sNext ∗ Frame by
          sep_rw [Entails.of_eq (congrArg regsOwn hrNext_eq)]; sep_frame) ?_
      sym_steps to 0x474
      refine reaches_with_regs fun rEnd hrEnd => ?_
      have hrep := cursor_repack (spF + 0x1a8#64) (spF + 0x118#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)) [] hbp_bd hsl_bd hnb_bd
      rw [show spF + 0x118#64 + 8#64 = spF + 0x120#64 by bv_omega] at hrep
      refine reaches_forget_cursor (spF + 0x1a8#64) (spF + 0x118#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)) []
        (by sep_rw [hrep]; sep_frame; exact Entails.rfl) ?_
      refine reaches_deser_exit_ok L hs_next_inv (by sep_frame; exact Entails.rfl)
        fun paNext saNext hpa_next hsa_next => ?_
      have hs_end : PksmLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte :=
        pksmLoopRegs_preserved hs_next
          (by rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_next.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hdec_some : decodeProto protoBs = some pNext := hdec_next.symm
      have hj := hjoin rEnd paNext saNext (PksmLoopRegs.toPostLoop hs_end) hpa_next hsa_next
      rw [hdec_some] at hj
      exact Reaches.mono_pre
        (by sep_rw [pksmProtoFieldsL_to_own L spF sNext pNext]
            sep_rw [Entails.of_eq (merge_uninit_1a8_72 spF)]; sep_frame)
        (hj (by rw [hrEnd]) hpb_next)
    | cons bNext tlNext =>
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn { rNext with x29 := spF + 0x200#64, sp := spF } ∗
          StackBelow spF subStack ∗
          ptsToU64 (spF + 0x1a8#64) .full (spF + 0x118#64) ∗
          ptsToU64 (spF + 0x118#64) .full
            (protoPtr + BitVec.ofNat 64 (protoBs.length - (bNext :: tlNext).length)) ∗
          ptsToU64 (spF + 0x120#64) .full (BitVec.ofNat 64 (bNext :: tlNext).length) ∗
          PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗
          PksmProtoFieldsL L spF sNext pNext ∗ ptsToUninit (spF + 0x1b0#64) 64 ∗
          ptsToUninit (spF + 0x1f8#64) 8 ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sNext ∗ Frame by
          sep_rw [Entails.of_eq (congrArg regsOwn hrNext_eq)]; sep_frame) ?_
      sym_steps
      sym_branch hcbz
      · exfalso
        rw [beq_iff_eq] at hcbz
        have ht := congrArg BitVec.toNat hcbz
        have hlen64 : tlNext.length + 1 < 2 ^ 64 := by
          dsimp only [List.length_cons] at hnb_le; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at ht
        simp at ht
      · refine reaches_with_regs fun rStep hrStep => ?_
        have hrep := cursor_repack (spF + 0x1a8#64) (spF + 0x118#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (bNext :: tlNext).length))
          (bNext :: tlNext) hbp_bd hsl_bd hnb_bd
        rw [show spF + 0x118#64 + 8#64 = spF + 0x120#64 by bv_omega] at hrep
        have hs_step : PksmLoopRegs rb0 rStep spF sretPtr slicePtr bsLen verByte :=
          pksmLoopRegs_preserved hs_next
            (by rw [hrStep]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_next.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_rw [hrep]; sep_frame)
          (ih (bNext :: tlNext).length hnb_n bNext tlNext rStep pNext sNext
            rfl hnb_le hnb_drop hpb_next hdec_next hs_next_inv hs_step
            (by rw [hrStep]) (by rw [hrStep]) (by rw [hrStep]; rfl))

end LibsignalBinary.Proofs.Protocol.CodecsPksm2
