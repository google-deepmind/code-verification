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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6j -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Protobuf Decode Loop (`Protocol.CodecsWireMsg6`)

Proves the per-iteration varint key decode (`+0x0f0..+0x118`, `+0x284..+0x294`) and
strong-induction loop theorem `sm_decode_loop_at_0f0` (`+0x0e0..+0x3b8`) uniformly over
`ProtoDeser4LoopIface` for `P035` (`SignalMessage::try_from`) in
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  decodeVarint decodeKey decodeLoop protoSignalCodec
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smSubStackNeed
  prostDecodeErrorBox4_of_err0
  SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  sub_ptr_bound ptsTo_split_at_drop reaches_forget_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmLoopRegs.toPostLoop SmLoopJoinAt3b8 SmErrJoinAt3b8
  SmProtoFieldsL smProtoFieldsL_to_own SmLoopContAt0e0
  smLoopRegs_preserved smLoopRegs_after_sym_call
  spF_off_bounds reaches_with_regs reaches_sep_pure reaches_sep_exists
  reaches_forget_sliceRef reaches_forget_cursor
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h (
  fast1_cursor_advance slice_varint_cursor_advance ptsTo_split_last_byte
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6i (sm_key_and_dispatch_at_150)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6j (
  cursor_unpack cursor_repack sm_varint_slice_at_11c
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deserSubDecodeVarintSlowSpec_frameX16 deserSubDecodeVarintSlowSpec_frameX30
  reaches_deser_exit_ok
)

attribute [local simp]
  deserSubDecodeVarintSlowSpec_frameX16 deserSubDecodeVarintSlowSpec_frameX30

attribute [local irreducible] smSubStackNeed

private theorem step_ldursb_at_114 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (rb : MachineRegs) (curPtr : BitVec 64)
    (dqSlice : Dfrac) (b0 : BitVec 8) (curTail : List (BitVec 8))
    {finalPost : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl)
    (hcur64 : (b0 :: curTail).length < 2 ^ 64)
    (hcur_bd : curPtr.toNat + (b0 :: curTail).length ≤ 2 ^ 64)
    (hx8 : rb.x8 = curPtr + BitVec.ofNat 64 (b0 :: curTail).length)
    (hk : Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x118#64)
      (ctx ∗ regsOwn { rb with x8 := (((b0 :: curTail).getLast (List.cons_ne_nil b0 curTail)).signExtend 32).zeroExtend 64 } ∗
        ptsTo curPtr dqSlice (b0 :: curTail) ∗ R) finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x114#64)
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
  rw [← haddr, hsplit]
  sep_frame

theorem sm_decode_step_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) =
      protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s (b0 :: curTail).length)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx27 : r.x27 = spF + 0x88#64) (hx25 : r.x25 = spF + 0x90#64)
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice
      (b0 :: curTail).length verByte protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv288 := hpl.no_veneers smTryFromAtom.id 0x288
  have hsn_slow : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  have hpbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hcur64 : (b0 :: curTail).length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hpbs64
  have hoff := spF_off_bounds hspF
  let curPtr := protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hcur_le hcur_drop
  refine reaches_sep_pure
    ((spF + 0x148#64).toNat + 8 ≤ 2 ^ 64 ∧ (spF + 0x88#64).toNat + 16 ≤ 2 ^ 64 ∧
      curPtr.toNat + (b0 :: curTail).length ≤ 2 ^ 64)
    (by sep_rw [cursor_unpack (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail)]
        sep_frame; exact Entails.rfl)
    fun ⟨hbp_bd, hsl_bd, hcur_bd⟩ => ?_
  have hsplit_b0 : ptsTo curPtr dqSlice (b0 :: curTail) =
      (ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail) := by
    have hc : (b0 :: curTail) = [b0] ++ curTail := rfl
    conv => lhs; rw [hc]
    rw [ptsTo_append (by simp at hcur_bd ⊢; omega), List.length_singleton]; rfl
  rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega, hsplit_bs, hsplit_b0]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r =
      { r with x2 := BitVec.ofNat 64 (b0 :: curTail).length, x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } := by
    cases r; dsimp at hx2 hx29_r hx27 hx25 hsp_r; subst hx2 hx29_r hx27 hx25 hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with x2 := BitVec.ofNat 64 (b0 :: curTail).length, x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } ∗
      StackBelow spF (smSubStackNeed m) ∗
      ptsToU64 (spF + 0x88#64) .full curPtr ∗
      ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
      ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
      ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail ∗
      ptsTo protoPtr dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
      SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
      L.ops.LoopHeap s ∗ Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  sym_branch hb0
  · -- `tbnz x24, #0x3f, +0x108`: multi-byte varint
    have hmerge_cur : (ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail) =
        ptsTo curPtr dqSlice (b0 :: curTail) := hsplit_b0.symm
    sep_rw [Entails.of_eq hmerge_cur]
    sym_steps
    sym_branch hhi
    · -- `b.hi +0x11c`: `11 ≤ (b0 :: curTail).length`
      have h11 : 11 ≤ (b0 :: curTail).length := by
        dsimp only [List.length_cons] at hcur64 ⊢
        simp only [decide_eq_true_eq, BitVec.lt_def,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64,
          show (10#64 : BitVec 64).toNat = 10 from rfl] at hhi
        omega
      refine reaches_with_regs fun r11c hr11c => ?_
      have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail)
        hbp_bd hsl_bd hcur_bd
      rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
      have hs_11c : SmLoopRegs rb0 r11c spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_preserved hs
          (by rw [hr11c]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      refine Reaches.mono_pre ?_
        (sm_varint_slice_at_11c L rb0 r11c spF sretPtr slicePtr protoPtr dqSlice
          verByte b0 protoBs curTail pCur s Frame finalPost
          hpl hcodecs hwire hsp_al hspF (Or.inl h11) hcur_le hcur_drop
          hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hs_11c
          (by rw [hr11c]) (by rw [hr11c]) (by rw [hr11c]) (by rw [hr11c]) hcont herr)
      have hm_bs : (ptsTo protoPtr dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
          ptsTo curPtr dqSlice (b0 :: curTail)) = ptsTo protoPtr dqSlice protoBs := hsplit_bs.symm
      sep_rw [hrep]; rw [← hm_bs]; sep_frame
    · -- `(b0 :: curTail).length ≤ 10` -> `+0x110..+0x118` last-byte check
      have hne : b0 :: curTail ≠ [] := List.cons_ne_nil b0 curTail
      sym_step
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ ptsTo curPtr dqSlice (b0 :: curTail) ∗
          StackBelow spF (smSubStackNeed m) ∗
          ptsTo protoPtr dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
          ptsToU64 (spF + 0x88#64) .full curPtr ∗
          ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
          L.ops.LoopHeap s ∗ Frame by sep_frame) ?_
      refine step_ldursb_at_114 _ curPtr dqSlice b0 curTail hcode hcur64 hcur_bd rfl ?_
      sym_branch hlast
      · -- `tbnz w8, #0x1f, +0x284`: `decode_varint_slow`
        have hm_bs : (ptsTo protoPtr dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
            ptsTo curPtr dqSlice (b0 :: curTail)) = ptsTo protoPtr dqSlice protoBs := hsplit_bs.symm
        have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail)
          hbp_bd hsl_bd hcur_bd
        rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
            ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail) ∗
            ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
            SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
            SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗ Frame by
            sep_rw [Entails.of_eq hm_bs]; sep_rw [hrep]; sep_frame) ?_
        sym_steps
        rw [hoff.2.2.2.1]
        have hpure_slow : spF + 0x148#64 = spF + 0x148#64 ∧
            1 ≤ (b0 :: curTail).length ∧
            (b0 :: curTail).length ≤ protoBs.length ∧
            b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length) ∧
            protoBs.length < 2 ^ 32 ∧ protoPtr.toNat + protoBs.length ≤ 2 ^ 64 ∧
            L.ops.Inv s (b0 :: curTail).length :=
          ⟨rfl, by simp, hcur_le, hcur_drop, hpbs32, hslice_bd, hs_inv⟩
        sym_call (L.decode_varint_slow_ok (spF + 0x148#64) (spF + 0x88#64)
          protoPtr dqSlice protoBs (b0 :: curTail) s)
        have hcs_s : CalleeSavedPreserved _ _ := ‹_›
        refine reaches_with_regs fun rSlow hrSlow => ?_
        have hx29_s : rSlow.x29 = spF + 0x150#64 := by rw [hrSlow]
        have hsp_s : rSlow.sp = spF := by rw [hrSlow]
        cases hdv : decodeVarint (b0 :: curTail) with
        | some pair =>
          rcases pair with ⟨key, rest⟩; dsimp only
          refine reaches_sep_pure
            (rSlow.x0 = 0#64 ∧ rSlow.x1 = key ∧
              rest.length ≤ protoBs.length ∧ rest = protoBs.drop (protoBs.length - rest.length))
            (by rw [hrSlow]; sep_frame; exact Entails.rfl)
            fun ⟨hr0_s, hr1_s, hrest_le, hrest_drop⟩ => ?_
          have hrest_lt := (slice_varint_cursor_advance (protoPtr := protoPtr)
            hdv hcur_le hcur_drop hpbs32).2.2.2.2.2.1
          have hrSlow_eq : rSlow =
              { rSlow with x0 := 0#64, x1 := key, x29 := spF + 0x150#64, sp := spF } := by
            cases rSlow; dsimp at hr0_s hr1_s hx29_s hsp_s
            subst hr0_s hr1_s hx29_s hsp_s; rfl
          refine Reaches.mono_pre
            (show _ ⊢ ctx ∗
              regsOwn { rSlow with x0 := 0#64, x1 := key, x29 := spF + 0x150#64, sp := spF } ∗
              StackBelow spF (smSubStackNeed m) ∗
              SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
              SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
              ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
                (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
              ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
              rw [← hrSlow]; sep_rw [Entails.of_eq (congrArg regsOwn hrSlow_eq)]; sep_frame) ?_
          sym_steps to 0x150
          refine reaches_with_regs fun rDone hrDone => ?_
          have hs_done : SmLoopRegs rb0 rDone spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_after_sym_call hs hcs_s ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hrDone, hrSlow]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_key_and_dispatch_at_150 L rb0 rDone spF sretPtr slicePtr protoPtr key dqSlice
              verByte b0 protoBs curTail rest pCur s Frame finalPost
              hpl hcodecs hwire hsp_al hspF hdv hrest_lt hrest_le hrest_drop
              hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hs_done
              (by rw [hrDone]) hcont herr)
        | none =>
          dsimp only
          refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
            ⌜rSlow.x0 = 1#64 ∧ rSlow.x1 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
            ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
            SliceRefOwn (spF + 0x88#64)
              (protoPtr + BitVec.ofNat 64 (protoBs.length - (curTail.length + 1) + min 10 (curTail.length + 1)))
              (curTail.length + 1 - min 10 (curTail.length + 1)) ∗
            ptsTo protoPtr dqSlice protoBs ∗
            ProstDecodeErr0Own m.Block rSlow.x1 ∗ m.Heap pa sa)
            (by rw [hrSlow]; sep_frame; exact Entails.rfl) fun pa => ?_
          refine reaches_sep_exists (fun sa : Nat =>
            ⌜rSlow.x0 = 1#64 ∧ rSlow.x1 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
            ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
            SliceRefOwn (spF + 0x88#64)
              (protoPtr + BitVec.ofNat 64 (protoBs.length - (curTail.length + 1) + min 10 (curTail.length + 1)))
              (curTail.length + 1 - min 10 (curTail.length + 1)) ∗
            ptsTo protoPtr dqSlice protoBs ∗
            ProstDecodeErr0Own m.Block rSlow.x1 ∗ m.Heap pa sa)
            (by sep_frame; exact Entails.rfl) fun sa => ?_
          refine reaches_sep_pure
            (rSlow.x0 = 1#64 ∧ rSlow.x1 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa)
            (by sep_frame; exact Entails.rfl) fun ⟨hr0_s, hr1_nz, hpa_e, hsa_e⟩ => ?_
          have hrSlow_eq : rSlow = { rSlow with x0 := 1#64, x29 := spF + 0x150#64, sp := spF } := by
            cases rSlow; dsimp at hr0_s hx29_s hsp_s; subst hr0_s hx29_s hsp_s; rfl
          refine Reaches.mono_pre
            (show _ ⊢ ctx ∗ regsOwn { rSlow with x0 := 1#64, x29 := spF + 0x150#64, sp := spF } ∗
              StackBelow spF (smSubStackNeed m) ∗
              ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
              SliceRefOwn (spF + 0x88#64)
                (protoPtr + BitVec.ofNat 64 (protoBs.length - (curTail.length + 1) + min 10 (curTail.length + 1)))
                (curTail.length + 1 - min 10 (curTail.length + 1)) ∗
              ProstDecodeErr0Own m.Block rSlow.x1 ∗
              SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
              SmProtoFieldsOwn m.Block spF pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
              ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame by
              rw [← hrSlow]
              sep_rw [Entails.of_eq (congrArg regsOwn hrSlow_eq)]
              sep_rw [smProtoFieldsL_to_own L spF s pCur]
              sep_frame) ?_
          sym_steps to 0x3b8
          refine reaches_with_regs fun rEnd hrEnd => ?_
          have hx24_end : rEnd.x24 = rSlow.x1 := by rw [hrEnd]
          refine reaches_forget_any (spF + 0x148#64) (leBytes64 (spF + 0x88#64)) 8
            (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_sliceRef (spF + 0x88#64) _ _
            (by sep_frame; exact Entails.rfl) ?_
          have hdec_none : protoSignalCodec.decode protoBs = none := by
            dsimp only [List.length_cons, decodeLoop] at hdec_eq
            have hdk : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdv]
            rw [hdk] at hdec_eq; exact hdec_eq.symm
          have hp_box := prostDecodeErrorBox4_of_err0 m.Block rSlow.x1
          have hs_end : SmLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_after_sym_call hs hcs_s ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hrEnd, hrSlow]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          have hj := herr hdec_none rEnd pa sa (SmLoopRegs.toPostLoop hs_end) hpa_e hsa_e
          rw [hx24_end] at hj
          exact Reaches.mono_pre (by sep_rw [hp_box]; sep_frame) (hj (hx24_end ▸ hr1_nz) pCur)
      · -- `((b0 :: curTail).getLast hne).getLsbD 7 = false` -> `+0x11c`
        have hlast_f : ((b0 :: curTail).getLast hne).getLsbD 7 = false := by
          clear *- hlast
          generalize ((b0 :: curTail).getLast hne) = bl at hlast ⊢
          revert bl hlast; decide
        refine reaches_with_regs fun r11c hr11c => ?_
        have hm_bs : (ptsTo protoPtr dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
            ptsTo curPtr dqSlice (b0 :: curTail)) = ptsTo protoPtr dqSlice protoBs := hsplit_bs.symm
        have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail)
          hbp_bd hsl_bd hcur_bd
        rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
        have hs_11c : SmLoopRegs rb0 r11c spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_preserved hs
            (by rw [hr11c]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        refine Reaches.mono_pre ?_
          (sm_varint_slice_at_11c L rb0 r11c spF sretPtr slicePtr protoPtr dqSlice
            verByte b0 protoBs curTail pCur s Frame finalPost
            hpl hcodecs hwire hsp_al hspF (Or.inr hlast_f) hcur_le hcur_drop
            hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hs_11c
            (by rw [hr11c]) (by rw [hr11c]) (by rw [hr11c]) (by rw [hr11c]) hcont herr)
        sep_rw [Entails.of_eq hm_bs]; sep_rw [hrep]; sep_frame
  · -- `b0.getLsbD 7 = false`: 1-byte fast path `+0x0fc..+0x104 -> +0x148..+0x14c -> +0x150`
    have hb0_f : b0.getLsbD 7 = false := hb0
    obtain ⟨hdv, hptr1, hsub1, hrest_lt, hrest_le, hrest_drop⟩ :=
      fast1_cursor_advance (protoPtr := protoPtr) hcur_le hcur_drop hpbs32 hb0_f
    have hm_cur : (ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail) =
        ptsTo curPtr dqSlice (b0 :: curTail) := hsplit_b0.symm
    have hm_bs : (ptsTo protoPtr dqSlice (protoBs.take (protoBs.length - (b0 :: curTail).length)) ∗
        ptsTo curPtr dqSlice (b0 :: curTail)) = ptsTo protoPtr dqSlice protoBs := hsplit_bs.symm
    sep_rw [Entails.of_eq hm_cur]; sep_rw [Entails.of_eq hm_bs]
    sym_steps to 0x150
    refine reaches_with_regs fun rDone hrDone => ?_
    dsimp only [List.length_cons] at hsub1
    rw [hptr1, hsub1]
    have hrest_bd := sub_ptr_bound hpbs64 hslice_bd hrest_le
    have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
      (protoPtr + BitVec.ofNat 64 (protoBs.length - curTail.length)) curTail
      hbp_bd hsl_bd hrest_bd
    rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
    have hs_done : SmLoopRegs rb0 rDone spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrDone]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    refine Reaches.mono_pre ?_
      (sm_key_and_dispatch_at_150 L rb0 rDone spF sretPtr slicePtr protoPtr (b0.signExtend 64)
        dqSlice verByte b0 protoBs curTail curTail pCur s
        Frame finalPost hpl hcodecs hwire hsp_al hspF hdv hrest_lt hrest_le hrest_drop
        hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hs_done
        (by rw [hrDone]) hcont herr)
    sep_rw [hrep]; sep_frame

/-- Complete `SignalMessage` protobuf decode loop (`+0x0f0..+0x3b8`), proved by strong induction
on the remaining byte count `(b0 :: curTail).length` uniformly over `ProtoDeser4LoopIface`. -/
theorem sm_decode_loop_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoSignalMessage) (sCur : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) =
      protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv sCur (b0 :: curTail).length)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx27 : r.x27 = spF + 0x88#64) (hx25 : r.x25 = spF + 0x90#64)
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hjoin : SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs okPhysOut okSlotsOut Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF sCur pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sCur ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hpbs64 : protoBs.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hpbs_bs hbs32) (by decide)
  suffices hmain : ∀ (n : Nat) (b : BitVec 8) (tl : List (BitVec 8))
      (rCur : MachineRegs) (p : ProtoSignalMessage) (stCur : L.ops.State),
      (b :: tl).length = n →
      (b :: tl).length ≤ protoBs.length →
      b :: tl = protoBs.drop (protoBs.length - (b :: tl).length) →
      SmFieldsBounded bsLen p →
      decodeLoop (b :: tl).length p (b :: tl) = protoSignalCodec.decode protoBs →
      L.ops.Inv stCur (b :: tl).length →
      SmLoopRegs rb0 rCur spF sretPtr slicePtr bsLen verByte →
      rCur.x27 = spF + 0x88#64 → rCur.x25 = spF + 0x90#64 →
      rCur.x2 = BitVec.ofNat 64 (b :: tl).length →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0f0#64)
        (ctx ∗ regsOwn rCur ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF stCur p ∗ ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - (b :: tl).length)) (b :: tl) ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap stCur ∗ Frame)
        finalPost from
    hmain (b0 :: curTail).length b0 curTail r pCur sCur rfl hcur_le hcur_drop hp_bnd
      hdec_eq hs_inv hs hx27 hx25 hx2
  intro n
  refine Nat.strongRecOn n fun n ih b tl rCur p stCur
    hn hle hdrop hpb hdec hst_inv hs_r hx27_c hx25_c hx2_c => ?_
  refine sm_decode_step_at_0f0 L rb0 rCur spF sretPtr slicePtr protoPtr dqSlice
    verByte b protoBs tl p stCur Frame finalPost
    hpl hcodecs hwire hsp_al hspF hle hdrop hpbs_bs hbs32 hslice_bd
    hpb hdec hst_inv hs_r hx27_c hx25_c hx2_c ?_ herr
  intro rNext pNext sNext nextBs hnb_lt hnb_le hnb_drop hpb_next hdec_next
    hs_next_inv hs_next
  have hnb_n : nextBs.length < n := hn ▸ hnb_lt
  refine reaches_sep_pure
    ((spF + 0x148#64).toNat + 8 ≤ 2 ^ 64 ∧ (spF + 0x88#64).toNat + 16 ≤ 2 ^ 64 ∧
      (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)).toNat +
        nextBs.length ≤ 2 ^ 64)
    (by sep_rw [cursor_unpack (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs]
        sep_frame; exact Entails.rfl)
    fun ⟨hbp_bd, hsl_bd, hnb_bd⟩ => ?_
  rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega]
  have hsp_n := hs_next.1; have hx29_n := hs_next.2.1
  have hrNext_eq : rNext = { rNext with x29 := spF + 0x150#64, sp := spF } := by
    cases rNext; dsimp at hx29_n hsp_n; subst hx29_n hsp_n; rfl
  cases nextBs with
  | nil =>
    dsimp only [List.length_nil] at hdec_next hs_next_inv hnb_bd ⊢
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { rNext with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToU64 (spF + 0x88#64) .full (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)) ∗
        ptsToU64 (spF + 0x90#64) .full 0#64 ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF sNext pNext ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sNext ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hrNext_eq)]; sep_frame) ?_
    sym_steps to 0x3b8
    refine reaches_with_regs fun rEnd hrEnd => ?_
    have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
      (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)) [] hbp_bd hsl_bd hnb_bd
    rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
    refine reaches_forget_cursor (spF + 0x148#64) (spF + 0x88#64)
      (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)) []
      (by sep_rw [hrep]; sep_frame; exact Entails.rfl) ?_
    refine reaches_deser_exit_ok L hs_next_inv (by sep_frame; exact Entails.rfl)
      fun paOut saOut hpa_ok hsa_ok => ?_
    have hs_end : SmLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs_next
        (by rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_next.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have hdec_some : protoSignalCodec.decode protoBs = some pNext := hdec_next.symm
    have hj := hjoin rEnd paOut saOut (SmLoopRegs.toPostLoop hs_end) hpa_ok hsa_ok
    rw [hdec_some] at hj
    exact Reaches.mono_pre
      (by sep_rw [smProtoFieldsL_to_own L spF sNext pNext]; sep_frame)
      (hj (by rw [hrEnd]) hpb_next)
  | cons bNext tlNext =>
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { rNext with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToU64 (spF + 0x88#64) .full
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (bNext :: tlNext).length)) ∗
        ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 (bNext :: tlNext).length) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF sNext pNext ∗ ptsToUninit (spF + 0x108#64) 56 ∗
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
      have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - (bNext :: tlNext).length))
        (bNext :: tlNext) hbp_bd hsl_bd hnb_bd
      rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
      have hs_step : SmLoopRegs rb0 rStep spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_preserved hs_next
          (by rw [hrStep]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_next.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_rw [hrep]; sep_frame)
        (ih (bNext :: tlNext).length hnb_n bNext tlNext rStep pNext sNext
          rfl hnb_le hnb_drop hpb_next hdec_next hs_next_inv hs_step
          (by rw [hrStep]) (by rw [hrStep]) (by rw [hrStep]; rfl))

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
