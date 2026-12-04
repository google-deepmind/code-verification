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
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) `decode_varint_slice` Path (`Protocol.CodecsWireMsg6j`)

Proves cursor unpack/repack helpers and `sm_varint_slice_at_11c` (`+0x11c..+0x14c` and error
branch `+0x2e0..+0x2e4` -> `+0x3b8`) uniformly over `ProtoDeser4LoopIface` for `P035`
(`SignalMessage::try_from`) in [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6j

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU64 ptsToUninit
  ptsToUninit_add pure_sepConj_intro_left Reaches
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
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smSubStackNeed
  prostDecodeErrorBox4_of_err0
  SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  sub_ptr_bound reaches_forget_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmLoopRegs.toPostLoop SmErrJoinAt3b8
  SmProtoFieldsL smProtoFieldsL_to_own SmLoopContAt0e0
  smLoopRegs_after_sym_call
  spF_off_bounds reaches_with_regs
  reaches_sep_pure reaches_sep_exists reaches_forget_cursor
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h (slice_varint_cursor_advance)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6i (sm_key_and_dispatch_at_150)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deserSubDecodeVarintSliceSpec_frameX16 deserSubDecodeVarintSliceSpec_frameX30
)

attribute [local simp]
  deserSubDecodeVarintSliceSpec_frameX16 deserSubDecodeVarintSliceSpec_frameX30

attribute [local irreducible] smSubStackNeed

theorem cursor_unpack (bufPtrPtr slicePtr curPtr : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        curPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full curPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) := by
  unfold ProstBufCursorOwn; sep_frame

theorem cursor_repack (bufPtrPtr slicePtr curPtr : BitVec 64) (cur : List (BitVec 8))
    (hbp : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur : curPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full curPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur := by
  unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbp, hsl, hcur⟩ (by sep_frame)

theorem reaches_forget_24_to_56 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (spF w0 w1 : BitVec 64) (pad8 : List (BitVec 8))
    (hpad8 : pad8.length = 8) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ (ptsToU64 (spF + 0x108#64) .full w0 ∗
      ptsToU64 (spF + 0x110#64) .full w1 ∗
      ptsTo (spF + 0x118#64) .full pad8 ∗
      ptsToUninit (spF + 0x120#64) 32) ∗ F)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x108#64) 56 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  refine reaches_forget_any (spF + 0x108#64) (leBytes64 w0) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x110#64) (leBytes64 w1) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x118#64) pad8 8 hpad8
    (by sep_frame; exact Entails.rfl) ?_
  have h1 : (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 8) =
      ptsToUninit (spF + 0x108#64) 16 := by
    have h := ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 8) (by decide)
    rw [show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToUninit (spF + 0x108#64) 16 ∗ ptsToUninit (spF + 0x118#64) 8) =
      ptsToUninit (spF + 0x108#64) 24 := by
    have h := ptsToUninit_add (addr := spF + 0x108#64) (m := 16) (n := 8) (by decide)
    rw [show (spF + 0x108#64) + 16#64 = spF + 0x118#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsToUninit (spF + 0x108#64) 24 ∗ ptsToUninit (spF + 0x120#64) 32) =
      ptsToUninit (spF + 0x108#64) 56 := by
    have h := ptsToUninit_add (addr := spF + 0x108#64) (m := 24) (n := 32) (by decide)
    rw [show (spF + 0x108#64) + 24#64 = spF + 0x120#64 by bv_omega] at h; exact h.symm
  refine Reaches.mono_pre ?_ hk
  rw [← h3, ← h2, ← h1]; sep_frame

theorem sm_varint_slice_at_11c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hcond : 11 ≤ (b0 :: curTail).length ∨
      ((b0 :: curTail).getLast (List.cons_ne_nil b0 curTail)).getLsbD 7 = false)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) =
      protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s (b0 :: curTail).length)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx1 : r.x1 = protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hx27 : r.x27 = spF + 0x88#64) (hx25 : r.x25 = spF + 0x90#64)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice
      (b0 :: curTail).length verByte protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x11c#64)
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
  have hv120 := hpl.no_veneers smTryFromAtom.id 0x120
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  have hpbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hoff := spF_off_bounds hspF
  have hu56 : ptsToUninit (spF + 0x108#64) 56 =
      (ptsToUninit (spF + 0x108#64) 24 ∗ ptsToUninit (spF + 0x120#64) 32) := by
    rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 24) (n := 32) (by decide),
      show (spF + 0x108#64) + 24#64 = spF + 0x120#64 by bv_omega]
  rw [hu56]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r =
      { r with x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } := by
    cases r; dsimp at hx29_r hx27 hx25 hsp_r; subst hx29_r hx27 hx25 hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } ∗
      StackBelow spF (smSubStackNeed m) ∗
      ptsToUninit (spF + 0x108#64) 24 ∗ ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
      ptsToUninit (spF + 0x120#64) 32 ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
      SmProtoFieldsL L spF s pCur ∗
      ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
        (b0 :: curTail) ∗ Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  rw [hoff.1]
  have hcond' : ∃ (hne : b0 :: curTail ≠ []),
      10 ≤ curTail.length ∨ ((b0 :: curTail).getLast hne).getLsbD 7 = false :=
    ⟨List.cons_ne_nil b0 curTail, hcond.imp (by simp) id⟩
  have hpure_sl : spF + 0x108#64 = spF + 0x108#64 ∧
      r.x1 = protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length) ∧
      r.x2 = BitVec.ofNat 64 (b0 :: curTail).length ∧
      (∃ hne : b0 :: curTail ≠ [], 11 ≤ (b0 :: curTail).length ∨
        ((b0 :: curTail).getLast hne).getLsbD 7 = false) ∧
      (b0 :: curTail).length ≤ protoBs.length ∧
      b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length) ∧
      protoBs.length < 2 ^ 32 ∧ (spF + 0x108#64).toNat + 24 ≤ 2 ^ 64 ∧
      protoPtr.toNat + protoBs.length ≤ 2 ^ 64 ∧
      L.ops.Inv s (b0 :: curTail).length :=
    ⟨rfl, hx1, hx2, ⟨List.cons_ne_nil b0 curTail, hcond⟩, hcur_le, hcur_drop,
      hpbs32, hoff.2.2.2.2.2.2.1, hslice_bd, hs_inv⟩
  sym_call (L.decode_varint_slice_ok (spF + 0x108#64) protoPtr dqSlice
    protoBs (b0 :: curTail) s)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_regs fun rCall hrCall => ?_
  have hx29_c : rCall.x29 = spF + 0x150#64 := by rw [hrCall]
  have hx27_c : rCall.x27 = spF + 0x88#64 := by rw [hrCall]
  have hx25_c : rCall.x25 = spF + 0x90#64 := by rw [hrCall]
  have hsp_c : rCall.sp = spF := by rw [hrCall]
  have hrCall_eq : rCall =
      { rCall with x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } := by
    cases rCall; dsimp at hx29_c hx27_c hx25_c hsp_c; subst hx29_c hx27_c hx25_c hsp_c; rfl
  cases hdv : decodeVarint (b0 :: curTail) with
  | some pair =>
    rcases pair with ⟨key, rest⟩; dsimp only
    obtain ⟨_, _, hno_lo, hsub_len, hadd_ptr, hrest_lt, hrest_le, hrest_drop⟩ :=
      slice_varint_cursor_advance (protoPtr := protoPtr) hdv hcur_le hcur_drop hpbs32
    refine reaches_sep_pure
      ((spF + 0x148#64).toNat + 8 ≤ 2 ^ 64 ∧ (spF + 0x88#64).toNat + 16 ≤ 2 ^ 64 ∧
        (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)).toNat +
          (b0 :: curTail).length ≤ 2 ^ 64)
      (by rw [hrCall]
          sep_rw [cursor_unpack (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)) (b0 :: curTail)]
          sep_frame; exact Entails.rfl)
      fun ⟨hbp_bd, hsl_bd, _⟩ => ?_
    rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { rCall with x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0x108#64) .full 0#64 ∗
        ptsToU64 (spF + 0x110#64) .full key ∗
        ptsToU64 (spF + 0x118#64) .full
          (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)) ∗
        ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToU64 (spF + 0x88#64) .full
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)) ∗
        ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
        ptsToUninit (spF + 0x120#64) 32 ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        rw [← hrCall]; sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hlo
    · exfalso
      dsimp only [List.length_cons] at hno_lo
      rw [hno_lo] at hlo
      cases hlo
    · sym_steps to 0x150
      refine reaches_with_regs fun rDone hrDone => ?_
      have hptr_eq :
          protoPtr + BitVec.ofNat 64 (protoBs.length - (curTail.length + 1) +
            (curTail.length + 1 - rest.length)) =
          protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) := by
        dsimp only [List.length_cons] at hcur_le hrest_lt
        congr 2; omega
      dsimp only [List.length_cons] at hsub_len
      rw [hptr_eq, hsub_len]
      refine reaches_forget_24_to_56 spF 0#64 key
        (leBytes64 (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length)))
        (by simp [leBytes64])
        (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have hrest_bd := sub_ptr_bound hpbs64 hslice_bd hrest_le
      have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest
        hbp_bd hsl_bd hrest_bd
      rw [show spF + 0x88#64 + 8#64 = spF + 0x90#64 by bv_omega] at hrep
      have hs_done : SmLoopRegs rb0 rDone spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrDone, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_rw [hrep]; sep_frame)
        (sm_key_and_dispatch_at_150 L rb0 rDone spF sretPtr slicePtr protoPtr key dqSlice
          verByte b0 protoBs curTail rest pCur s Frame finalPost
          hpl hcodecs hwire hsp_al hspF hdv hrest_lt hrest_le hrest_drop
          hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hs_done
          (by rw [hrDone]) hcont herr)
  | none =>
    dsimp only
    refine reaches_sep_exists (fun boxPtr : BitVec 64 => ∃ₛ pad8 : List (BitVec 8),
      ∃ₛ pa sa : Nat,
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
      ptsToU64 (spF + 0x108#64) .full 1#64 ∗
      ptsToU64 (spF + 0x110#64) .full boxPtr ∗
      ptsTo (spF + 0x118#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa)
      (by rw [hrCall]; sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_sep_exists (fun pad8 : List (BitVec 8) => ∃ₛ pa sa : Nat,
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
      ptsToU64 (spF + 0x108#64) .full 1#64 ∗
      ptsToU64 (spF + 0x110#64) .full boxPtr ∗
      ptsTo (spF + 0x118#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
      ptsToU64 (spF + 0x108#64) .full 1#64 ∗
      ptsToU64 (spF + 0x110#64) .full boxPtr ∗
      ptsTo (spF + 0x118#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun pa => ?_
    refine reaches_sep_exists (fun sa : Nat =>
      ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
      ptsToU64 (spF + 0x108#64) .full 1#64 ∗
      ptsToU64 (spF + 0x110#64) .full boxPtr ∗
      ptsTo (spF + 0x118#64) .full pad8 ∗
      ProstDecodeErr0Own m.Block boxPtr ∗
      ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun sa => ?_
    refine reaches_sep_pure (pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa)
      (by sep_frame; exact Entails.rfl) fun ⟨hpad8, hbox_nz, hpa_e, hsa_e⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { rCall with x29 := spF + 0x150#64, x27 := spF + 0x88#64, x25 := spF + 0x90#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0x108#64) .full 1#64 ∗
        ptsToU64 (spF + 0x110#64) .full boxPtr ∗
        ptsTo (spF + 0x118#64) .full pad8 ∗
        ptsToUninit (spF + 0x120#64) 32 ∗
        ProstDecodeErr0Own m.Block boxPtr ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsOwn m.Block spF pCur ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame by
        rw [← hrCall]; sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]
        sep_rw [smProtoFieldsL_to_own L spF s pCur]; sep_frame) ?_
    sym_steps to 0x3b8
    refine reaches_with_regs fun rEnd hrEnd => ?_
    have hx24_end : rEnd.x24 = boxPtr := by rw [hrEnd]
    refine reaches_forget_24_to_56 spF 1#64 boxPtr pad8 hpad8
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_cursor (spF + 0x148#64) (spF + 0x88#64) _ (b0 :: curTail)
      (by sep_frame; exact Entails.rfl) ?_
    have hdec_none : protoSignalCodec.decode protoBs = none := by
      dsimp only [List.length_cons, decodeLoop] at hdec_eq
      have hdk : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdv]
      rw [hdk] at hdec_eq; exact hdec_eq.symm
    have hp_box := prostDecodeErrorBox4_of_err0 m.Block boxPtr
    have hs_end : SmLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrEnd, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have hj := herr hdec_none rEnd pa sa (SmLoopRegs.toPostLoop hs_end) hpa_e hsa_e
    rw [hx24_end] at hj
    exact Reaches.mono_pre (by sep_rw [hp_box]; sep_frame) (hj (hx24_end ▸ hbox_nz) pCur)

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6j
