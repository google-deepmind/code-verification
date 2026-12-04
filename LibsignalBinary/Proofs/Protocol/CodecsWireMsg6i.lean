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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6g -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Key Validation & Tag Dispatch (`Protocol.CodecsWireMsg6i`)

Proves `sm_key_and_dispatch_at_150` (`+0x150..+0x1c0` and error stubs `+0x2a0..+0x2c8` -> `+0x2cc`),
connecting decoded varint keys to `sm_tag1..6` and `sm_skip_field_at_0d0` uniformly over
`ProtoDeser4LoopIface` for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6i

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow regsOwn ptsTo ptsToUninit ptsToUninit_add Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  decodeVarint decodeLoop protoSignalCodec
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smSubStackNeed
  SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmErrJoinAt3b8 SmErrJoinAt3b8.toLoopJoin
  SmProtoFieldsL smProtoFieldsL_to_own SmLoopContAt0e0
  smLoopRegs_preserved reaches_with_regs reaches_forget_cursor
  sm_from_err_at_2cc sm_skip_field_at_0d0
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6e (
  sm_tag3_at_18c sm_tag2_at_23c
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6f (sm_tag1_at_1ec)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6g (
  sm_tag6_at_1c4 sm_tag4_at_214
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h (
  sm_tag5_at_25c lsr32_eq_zero_iff and7_toNat wireType_of_lt6
  lsr3_w32_eq_div8 decodeKey_of_valid decodeKey_none_of_ge32
  decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 sgt32_three_of_ge7
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface reaches_deser_exit_err_from
)

attribute [local irreducible] smSubStackNeed

private theorem split_uninit_108_56 (spF : BitVec 64) :
    ptsToUninit (spF + 0x108#64) 56 =
      (ptsToUninit (spF + 0x110#64) 8 ∗
        ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x118#64) 40) := by
  have h1 : ptsToUninit (spF + 0x108#64) 56 =
      (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) := by
    rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide),
      show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega]
  have h2 : ptsToUninit (spF + 0x110#64) 48 =
      (ptsToUninit (spF + 0x110#64) 8 ∗ ptsToUninit (spF + 0x118#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 0x110#64) (m := 8) (n := 40) (by decide),
      show (spF + 0x110#64) + 8#64 = spF + 0x118#64 by bv_omega]
  rw [h1, h2]; sep_perm

private theorem reaches_with_slot_110 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (spF : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit (spF + 0x108#64) 56 ∗ F)
    (hk : ∀ bs8 : List (BitVec 8), bs8.length = 8 →
      Reaches onExit pc (ptsTo (spF + 0x110#64) .full bs8 ∗
        ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x118#64) 40 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  rw [split_uninit_108_56 spF]
  exact reaches_materialize_any (spF + 0x110#64) 8 (by sep_frame; exact Entails.rfl)
    fun bs8 hbs8 => Reaches.mono_pre (by sep_frame) (hk bs8 hbs8)

private theorem reaches_forget_slot_110 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (spF val : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsTo (spF + 0x110#64) .full (leBytes64 val) ∗
      ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x118#64) 40 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x108#64) 56 ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_any (spF + 0x110#64) (leBytes64 val) 8 (by simp [leBytes64]) hextract ?_
  refine Reaches.mono_pre ?_ hk
  rw [split_uninit_108_56 spF]; sep_frame

/-- Key validation (`+0x150..+0x168`, err `+0x2a0..+0x2c8` -> `+0x2cc`) and 6-tag dispatch
(`+0x16c..+0x1c0`) to `sm_tag1..6` and `sm_skip_field_at_0d0`. -/
theorem sm_key_and_dispatch_at_150 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr key : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8)
    (protoBs curTail rest : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hdv : decodeVarint (b0 :: curTail) = some (key, rest))
    (hrest_lt : rest.length < (b0 :: curTail).length)
    (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) =
      protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s (b0 :: curTail).length)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx24 : r.x24 = key)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice
      (b0 :: curTail).length verByte protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x150#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hr_eq : r = { r with x24 := key, x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } := by
    cases r; dsimp at hx24 hx29_r hx22_r hsp_r; subst hx24 hx29_r hx22_r hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x24 := key, x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } ∗
      StackBelow spF (smSubStackNeed m) ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
      SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
      ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
      ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  sym_branch hbr1
  · -- `cbnz x8, +0x2a0`: `2 ^ 32 ≤ key.toNat` (`InvalidKey`)
    change (key >>> 32 != 0#64) = true at hbr1
    have hge32 : 2 ^ 32 ≤ key.toNat := by
      by_contra hlt
      have heq0 := (lsr32_eq_zero_iff key).mpr (Nat.lt_of_not_le hlt)
      rw [beq_iff_eq] at heq0; simp [heq0] at hbr1
    have hdk_none := decodeKey_none_of_ge32 hdv hge32
    have hdec_none : protoSignalCodec.decode protoBs = none := by
      dsimp only [List.length_cons, decodeLoop] at hdec_eq
      rw [hdk_none] at hdec_eq; exact hdec_eq.symm
    refine reaches_forget_cursor (spF + 0x148#64) (spF + 0x88#64) _ rest
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_slot_110 spF (by sep_frame; exact Entails.rfl) fun bs8 hbs8 => ?_
    refine reaches_deser_exit_err_from L (by simp) hs_inv (by sep_frame; exact Entails.rfl)
      fun pa sa hpa72 hsa72 hpa_e hsa_e => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
        ptsTo (spF + 0x110#64) .full bs8 ∗
        ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x118#64) 40 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsOwn m.Block spF pCur ∗ ptsTo protoPtr dqSlice protoBs ∗
        m.Heap pa sa ∗ Frame by
        sep_rw [smProtoFieldsL_to_own L spF s pCur]; sep_frame) ?_
    sym_steps to 0x2cc
    refine reaches_with_regs fun rErr hrErr => ?_
    refine reaches_forget_slot_110 spF key (by sep_frame; exact Entails.rfl) ?_
    have hs_err : SmLoopRegs rb0 rErr spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (sm_from_err_at_2cc m rb0 rErr spF sretPtr slicePtr protoPtr
        (speTagBaseWord + 4#64) 4 dqSlice bsLen pa sa errPhysOut errSlotsOut verByte protoBs pCur
        Frame finalPost hpl hcodecs hwire hsp_al hspF (by decide) rfl hdec_none
        hpa72 hsa72 hpa_e hsa_e hs_err
        (by rw [hrErr]; rfl) (herr.toLoopJoin hdec_none))
  · -- `key.toNat < 2 ^ 32` -> `+0x158: and x0, x24, #0x7; cmp x0, #0x6; b.hs +0x2b4`
    change (key >>> 32 != 0#64) = false at hbr1
    rw [bne_eq_false_iff_eq] at hbr1
    have hk32 : key.toNat < 2 ^ 32 := (lsr32_eq_zero_iff key).mp (beq_iff_eq.mpr hbr1)
    sym_steps
    sym_branch hbr2
    · -- `b.hs +0x2b4`: `6 ≤ (key &&& 7#64).toNat = key.toNat % 8` (`InvalidWireType`)
      have hge6 : 6 ≤ key.toNat % 8 := by
        simp only [decide_eq_true_eq, BitVec.le_def,
          and7_toNat, show (6#64 : BitVec 64).toNat = 6 from rfl] at hbr2
        exact hbr2
      have hdk_none := decodeKey_none_of_wt_ge6 hdv hk32 hge6
      have hdec_none : protoSignalCodec.decode protoBs = none := by
        dsimp only [List.length_cons, decodeLoop] at hdec_eq
        rw [hdk_none] at hdec_eq; exact hdec_eq.symm
      refine reaches_forget_cursor (spF + 0x148#64) (spF + 0x88#64) _ rest
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_with_slot_110 spF (by sep_frame; exact Entails.rfl) fun bs8 hbs8 => ?_
      refine reaches_deser_exit_err_from L (by simp) hs_inv (by sep_frame; exact Entails.rfl)
        fun pa sa hpa72 hsa72 hpa_e hsa_e => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
          ptsTo (spF + 0x110#64) .full bs8 ∗
          ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x118#64) 40 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsOwn m.Block spF pCur ∗ ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗ Frame by
          sep_rw [smProtoFieldsL_to_own L spF s pCur]; sep_frame) ?_
      sym_steps to 0x2cc
      refine reaches_with_regs fun rErr hrErr => ?_
      refine reaches_forget_slot_110 spF (key &&& 7#64) (by sep_frame; exact Entails.rfl) ?_
      have hs_err : SmLoopRegs rb0 rErr spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_preserved hs
          (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_frame)
        (sm_from_err_at_2cc m rb0 rErr spF sretPtr slicePtr protoPtr
          (speTagBaseWord + 3#64) 3 dqSlice bsLen pa sa errPhysOut errSlotsOut verByte protoBs pCur
          Frame finalPost hpl hcodecs hwire hsp_al hspF (by decide) rfl hdec_none
          hpa72 hsa72 hpa_e hsa_e hs_err
          (by rw [hrErr]; rfl) (herr.toLoopJoin hdec_none))
    · -- `key.toNat % 8 < 6` -> `+0x164: lsr w1, w24, #3; cbz w1, +0x2c0`
      have hlt6 : key.toNat % 8 < 6 := by
        simp only [decide_eq_false_iff_not, BitVec.le_def,
          and7_toNat, show (6#64 : BitVec 64).toNat = 6 from rfl] at hbr2
        omega
      obtain ⟨wt, hwt_of, hwt_nat⟩ := wireType_of_lt6 hlt6
      have hx0_wt : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, and7_toNat, ← hwt_nat, BitVec.toNat_ofNat]
      obtain ⟨htag_x1, htag_w1, htag29⟩ := lsr3_w32_eq_div8 hk32
      have hw1_ubfm : BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))) =
          BitVec.truncate 32 key >>> 3 := by bv_omega
      have hx1_ubfm : BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3)))) =
          BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3) := by bv_omega
      sym_steps
      sym_branch hbr3
      · -- `cbz w1, +0x2c0`: `key.toNat / 8 = 0` (`InvalidTag`)
        change (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))) == 0#32) =
          true at hbr3
        have htag0 : key.toNat / 8 = 0 := by
          rw [hw1_ubfm, htag_w1, beq_iff_eq] at hbr3
          have ht := congrArg BitVec.toNat hbr3
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32)] at ht
          exact ht
        have hdk_none := decodeKey_none_of_tag0 hdv hk32 hwt_of htag0
        have hdec_none : protoSignalCodec.decode protoBs = none := by
          dsimp only [List.length_cons, decodeLoop] at hdec_eq
          rw [hdk_none] at hdec_eq; exact hdec_eq.symm
        refine reaches_forget_cursor (spF + 0x148#64) (spF + 0x88#64) _ rest
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_deser_exit_err_from L (by simp) hs_inv (by sep_frame; exact Entails.rfl)
          fun pa sa hpa72 hsa72 hpa_e hsa_e => ?_
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
            SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
            SmProtoFieldsOwn m.Block spF pCur ∗
            ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
            ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame by
            sep_rw [smProtoFieldsL_to_own L spF s pCur]; sep_frame) ?_
        sym_steps to 0x2cc
        refine reaches_with_regs fun rErr hrErr => ?_
        have hs_err : SmLoopRegs rb0 rErr spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_preserved hs
            (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (sm_from_err_at_2cc m rb0 rErr spF sretPtr slicePtr protoPtr
            (speTagBaseWord + 5#64) 5 dqSlice bsLen pa sa errPhysOut errSlotsOut verByte protoBs pCur
            Frame finalPost hpl hcodecs hwire hsp_al hspF (by decide) rfl hdec_none
            hpa72 hsa72 hpa_e hsa_e hs_err
            (by rw [hrErr]; rfl) (herr.toLoopJoin hdec_none))
      · -- `1 ≤ tag < 2 ^ 29` -> dispatch `+0x16c..+0x1c0`
        change (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))) == 0#32) =
          false at hbr3
        have htag_pos : 1 ≤ key.toNat / 8 := by
          rw [hw1_ubfm, htag_w1, beq_eq_false_iff_ne] at hbr3
          by_contra h0
          have hz : key.toNat / 8 = 0 := by omega
          exact hbr3 (by rw [hz])
        have hdk_ok := decodeKey_of_valid hdv hk32 hwt_of htag_pos
        let tag := key.toNat / 8
        have hmf_eq : (match CryptoVerification.LibsignalProtoCodec.mergeField pCur tag wt rest with
                       | none => none
                       | some (p', nb) => decodeLoop ((b0 :: curTail).length - 1) p' nb) =
            protoSignalCodec.decode protoBs := by
          dsimp only [List.length_cons, decodeLoop] at hdec_eq
          rw [hdk_ok] at hdec_eq; exact hdec_eq
        refine reaches_with_regs fun rDisp hrDisp => ?_
        have hx1_disp : rDisp.x1 = BitVec.ofNat 64 tag := by
          rw [hrDisp]; dsimp only
          change BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3)))) = BitVec.ofNat 64 tag
          rw [hx1_ubfm]; exact htag_x1
        have hx0_disp : rDisp.x0.truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [hrDisp]; exact hx0_wt
        have hs_disp : SmLoopRegs rb0 rDisp spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_preserved hs
            (by rw [hrDisp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        have hd_eq : rDisp =
            { rDisp with x1 := BitVec.ofNat 64 tag, x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } := by
          have p1 := hs_disp.1; have p2 := hs_disp.2.1; have p3 := hs_disp.2.2.2.2.2.1
          cases rDisp; dsimp at hx1_disp p1 p2 p3; subst hx1_disp p1 p2 p3; rfl
        sep_rw [Entails.of_eq (congrArg regsOwn hd_eq)]
        obtain ht1 | ht2 | ht3 | ht4 | ht5 | ht6 | htag7 :
            tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 ∨ 7 ≤ tag := by omega
        · -- tag = 1 -> `+0x1ec`
          rw [ht1] at hmf_eq ⊢
          sym_steps to 0x1ec
          refine reaches_with_regs fun rT hrT => ?_
          have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_preserved hs_disp
              (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_tag1_at_1ec L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
              (b0 :: curTail).length wt verByte protoBs rest pCur s
              Frame finalPost hpl hcodecs hwire hsp_al hspF hrest_lt hrest_le hrest_drop
              hpbs_bs hbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
              (by rw [hrT]; exact hx0_disp) hcont herr)
        · -- tag = 2 -> `+0x23c`
          rw [ht2] at hmf_eq ⊢
          sym_steps to 0x23c
          refine reaches_with_regs fun rT hrT => ?_
          have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_preserved hs_disp
              (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_tag2_at_23c L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
              (b0 :: curTail).length wt verByte protoBs rest pCur s
              Frame finalPost hpl hcodecs hwire hsp_al hspF hrest_lt hrest_le hrest_drop
              hpbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
              (by rw [hrT]; exact hx0_disp) hcont herr)
        · -- tag = 3 -> `+0x18c`
          rw [ht3] at hmf_eq ⊢
          sym_steps to 0x18c
          refine reaches_with_regs fun rT hrT => ?_
          have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_preserved hs_disp
              (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_tag3_at_18c L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
              (b0 :: curTail).length wt verByte protoBs rest pCur s
              Frame finalPost hpl hcodecs hwire hsp_al hspF hrest_lt hrest_le hrest_drop
              hpbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
              (by rw [hrT]; exact hx0_disp) hcont herr)
        · -- tag = 4 -> `+0x214`
          rw [ht4] at hmf_eq ⊢
          sym_steps to 0x214
          refine reaches_with_regs fun rT hrT => ?_
          have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_preserved hs_disp
              (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_tag4_at_214 L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
              (b0 :: curTail).length wt verByte protoBs rest pCur s
              Frame finalPost hpl hcodecs hwire hsp_al hspF hrest_lt hrest_le hrest_drop
              hpbs_bs hbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
              (by rw [hrT]; exact hx0_disp) hcont herr)
        · -- tag = 5 -> `+0x25c`
          rw [ht5] at hmf_eq ⊢
          sym_steps to 0x25c
          refine reaches_with_regs fun rT hrT => ?_
          have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_preserved hs_disp
              (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_tag5_at_25c L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
              (b0 :: curTail).length wt verByte protoBs rest pCur s
              Frame finalPost hpl hcodecs hwire hsp_al hspF hrest_lt hrest_le hrest_drop
              hpbs_bs hbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
              (by rw [hrT]; exact hx0_disp) hcont herr)
        · -- tag = 6 -> `+0x1c4`
          rw [ht6] at hmf_eq ⊢
          sym_steps to 0x1c4
          refine reaches_with_regs fun rT hrT => ?_
          have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
            smLoopRegs_preserved hs_disp
              (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          exact Reaches.mono_pre (by sep_frame)
            (sm_tag6_at_1c4 L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
              (b0 :: curTail).length wt verByte protoBs rest pCur s
              Frame finalPost hpl hcodecs hwire hsp_al hspF hrest_lt hrest_le hrest_drop
              hpbs_bs hbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
              (by rw [hrT]; exact hx0_disp) hcont herr)
        · -- `7 ≤ tag < 2 ^ 29` -> `+0x1ac` -> `+0x1b4` -> `+0x1bc` -> `+0x0d0`
          have htr32 : (BitVec.ofNat 64 tag).truncate 32 = BitVec.ofNat 32 tag := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : tag < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32)]
          have hne_tag : ∀ k : Nat, k < 7 → (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = false := by
            intro k hk
            rw [beq_eq_false_iff_ne]; intro heq
            have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at ht
            omega
          sym_steps
          sym_branch hgt3
          · -- `b.gt +0x1ac`
            sym_steps
            sym_branch heq4
            · exfalso
              rw [htr32, show BitVec.truncate 32 4#64 = 4#32 from rfl,
                hne_tag 4 (by decide)] at heq4
              cases heq4
            · sym_steps
              sym_branch heq5
              · exfalso
                rw [htr32, show BitVec.truncate 32 5#64 = 5#32 from rfl,
                  hne_tag 5 (by decide)] at heq5
                cases heq5
              · sym_steps
                sym_branch hne6
                · refine reaches_with_regs fun rT hrT => ?_
                  have hs_t : SmLoopRegs rb0 rT spF sretPtr slicePtr bsLen verByte :=
                    smLoopRegs_preserved hs_disp
                      (by rw [hrT]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                  exact Reaches.mono_pre (by sep_frame)
                    (sm_skip_field_at_0d0 L rb0 rT spF sretPtr slicePtr protoPtr dqSlice
                      (b0 :: curTail).length tag wt verByte protoBs rest pCur s
                      Frame finalPost hpl hcodecs hsp_al hspF htag29 htag7
                      hrest_lt hrest_le hrest_drop hpbs32 hslice_bd hp_bnd hmf_eq hs_inv hs_t
                      (by rw [hrT]; exact hx0_disp) (by rw [hrT]; exact htr32) hcont herr)
                · exfalso
                  rw [htr32, show BitVec.truncate 32 6#64 = 6#32 from rfl,
                    bne_eq_false_iff_eq] at hne6
                  have hf := hne_tag 6 (by decide)
                  rw [beq_iff_eq.mpr hne6] at hf; cases hf
          · exfalso
            rw [htr32, show BitVec.truncate 32 3#64 = 3#32 from rfl,
              sgt32_three_of_ge7 htag7 htag29] at hgt3
            cases hgt3

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6i
