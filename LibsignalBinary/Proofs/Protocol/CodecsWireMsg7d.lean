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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Post-Loop Validation Error Paths (`Protocol.CodecsWireMsg7d`)

Proves the missing-`counter` (`+0x620`), missing-`ciphertext` (`+0x6c8`), and
`PublicKey::deserialize` error (`+0x4dc..+0x65c`) continuations for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7d

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches
  sepConj_assoc sepExists_sepConj_left sepExists_sepConj_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (PublicKey SignalProtocolError djbType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (reaches_forget_any)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom add_off_bd reaches_with_regs reaches_sep_pure
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  ro16SpeTag ro_cst16_4f0_pts ro16_4f0_ok
  SmNonDupErr reaches_pack_sm_err reaches_pack_sm_err16
  CleanupVecOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  sm_post_stack_bounds simd9To15_after_sym_call simd9To15_of_eq smNonDup_invalidProtobuf
  reaches_merge_uninit reaches_forget_u64 reaches_cleanup_elim
  rk_capW_zero_of_none_or_zero bv64_ne_zero_of_pos
  sm_cleanup_from_68c sm_cleanup_from_660
)
open LibsignalBinary.Generated.Protocol (cst16_off4f0Atom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

/-- Missing `counter` (`+0x620..+0x630 -> +0x660`): writes `Err(InvalidProtobufEncoding)` and
cleans up `rk`, `ct`, `pq`, `addr`. -/
theorem sm_counter_none_at_620 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (rkCap pa sa : Nat) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr) (hx23 : r.x23 = rkPtrW)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
      m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x620#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 56 ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hsret_split : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104) :=
    ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide)
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x23 := rkPtrW,
               x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } := by
    cases r; dsimp at hr_sp hx19 hx23 hx27 hx28 hx25 hx22
    subst hr_sp hx19 hx23 hx27 hx28 hx25 hx22; rfl
  rw [hsret_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x23 := rkPtrW,
                       x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } ∗
      ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104 ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 56 ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
      ptsToU64 (spF + 0x48#64) .full pqPtrW ∗ ptsToUninit (spF + 0x50#64) 240 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      CleanupVecOwn m.Block ctCapW ctPtrW ∗ CleanupVecOwn m.Block pqCapW pqPtrW ∗
      CleanupVecOwn m.Block addrCapW addrPtrW ∗ m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x628
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_4f0_pts hpl hcodecs)
  sym_step
  apply Reaches.drop_discarded_after_regs
  sym_steps to 0x660
  refine reaches_with_regs fun r660 hr660 => ?_
  refine reaches_pack_sm_err16 m.Block sretPtr (ro16SpeTag cst16_off4f0Atom)
    .invalidProtobufEncoding hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) (BitVec.ofNat 64 rkCap)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame)
    (sm_cleanup_from_660 m rb0 r660 spF rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW
      rkCap pa sa (SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗ Rest)
      Post hpl hcodecs hrt hm hsp0 h432_le hspF_def hrk63
      (by rw [hr660]) (by rw [hr660]) (by rw [hr660]) (by rw [hr660]) (by rw [hr660])
      (by rw [hr660]) (by rw [hr660])
      (simd9To15_of_eq hsimd (by rw [hr660]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      (by sep_rw [hpost]; sep_frame))

/-- Missing `ciphertext` (`+0x6c8..+0x6e0 -> +0x684/+0x68c`): writes `Err(InvalidProtobufEncoding)`
and cleans up `rk`, `pq`, `addr`. -/
theorem sm_ct_none_at_6c8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr rkPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (rkCap pa sa : Nat) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr) (hx23 : r.x23 = rkPtrW)
    (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
      m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x6c8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 56 ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven688 := hpl.no_veneers smTryFromAtom.id 0x688
  have hsb := (sm_post_stack_bounds m).1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hsret_split : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104) :=
    ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide)
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x23 := rkPtrW, x25 := pqCapW, x22 := addrCapW } := by
    cases r; dsimp at hr_sp hx19 hx23 hx25 hx22; subst hr_sp hx19 hx23 hx25 hx22; rfl
  rw [hsret_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x23 := rkPtrW, x25 := pqCapW, x22 := addrCapW } ∗
      ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104 ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 56 ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
      ptsToU64 (spF + 0x48#64) .full pqPtrW ∗ ptsToUninit (spF + 0x50#64) 240 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      CleanupVecOwn m.Block pqCapW pqPtrW ∗ CleanupVecOwn m.Block addrCapW addrPtrW ∗
      m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x6d0
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_4f0_pts hpl hcodecs)
  sym_step
  apply Reaches.drop_discarded_after_regs
  sym_step
  refine reaches_pack_sm_err16 m.Block sretPtr (ro16SpeTag cst16_off4f0Atom)
    .invalidProtobufEncoding hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) (BitVec.ofNat 64 rkCap)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_cleanup_elim m.Block (BitVec.ofNat 64 rkCap) rkPtrW
    (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun allocCap h1 h63 hcw hnz _hbnd => ?_)
  · have hz := rk_capW_zero_of_none_or_zero hrk63 h0
    sym_branch hcbz
    · refine reaches_with_regs fun r68c hr68c => ?_
      exact Reaches.mono_pre (by sep_frame)
        (sm_cleanup_from_68c m rb0 r68c spF pqCapW pqPtrW addrCapW addrPtrW pa sa
          (SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗ Rest)
          Post hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hr68c]) (by rw [hr68c]) (by rw [hr68c])
          (simd9To15_of_eq hsimd (by rw [hr68c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          (by sep_rw [hpost]; sep_frame))
    · rw [hz] at hcbz; simp at hcbz
  · sym_branch hcbz
    · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hcbz; cases hcbz
    · sym_steps to 0x688
      rw [hcw]
      have hpure_free : rkPtrW = rkPtrW ∧ rkPtrW ≠ 0#64 := ⟨rfl, hnz⟩
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
          ptsToUninit rkPtrW allocCap ∗ m.Block rkPtrW allocCap ∗ m.Heap pa sa ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
          ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          CleanupVecOwn m.Block pqCapW pqPtrW ∗ CleanupVecOwn m.Block addrCapW addrPtrW ∗
          SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗ Rest by
          sep_frame) ?_
      sym_call (dealloc_no_refund_in_runtime_ctx m rkPtrW allocCap pa sa hpl hrt hm)
      have hcs_d : CalleeSavedPreserved _ _ := ‹_›
      refine reaches_with_regs fun r68c hr68c => ?_
      have hsimd68c : Simd9To15Eq rb0 r68c :=
        simd9To15_after_sym_call hsimd hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hr68c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_frame)
        (sm_cleanup_from_68c m rb0 r68c spF pqCapW pqPtrW addrCapW addrPtrW pa sa
          (SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗ Rest)
          Post hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hr68c]) (by rw [hr68c]) (by rw [hr68c]) hsimd68c
          (by sep_rw [hpost]; sep_frame))

theorem deserialize_err_cases {rkBs : List (BitVec 8)} {err : SignalProtocolError}
    (h : PublicKey.deserialize rkBs = .error err) :
    err = .noKeyTypeIdentifier ∨
    (∃ t, err = .badKeyType t) ∨
    (∃ n, err = .badKeyLength n) := by
  unfold PublicKey.deserialize at h
  cases rkBs with
  | nil => injection h with he; exact Or.inl he.symm
  | cons t rest =>
    dsimp only at h
    split at h
    · injection h with he; exact Or.inr (Or.inl ⟨t, he.symm⟩)
    · split at h
      · nomatch h
      · injection h with he; exact Or.inr (Or.inr ⟨_, he.symm⟩)

private theorem u64_zero_head_byte (p : BitVec 64) (_hp : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 0#64 =
      (ptsToU8 p .full 0#8 ∗ ptsTo (p + 1#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  have heq : leBytes64 0#64 = [0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  dsimp only [ptsToU64, ptsToU8]
  rw [heq, ptsTo_append (by dsimp; omega)]
  rfl

private theorem u64_two_head_byte (p : BitVec 64) (_hp : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 2#64 =
      (ptsToU8 p .full 2#8 ∗ ptsTo (p + 1#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  have heq : leBytes64 2#64 = [2#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  dsimp only [ptsToU64, ptsToU8]
  rw [heq, ptsTo_append (by dsimp; omega)]
  rfl

private theorem sm_curve_err_tail_at_64c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (tag rkCap pa sa : Nat) (err : SignalProtocolError) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr)
    (hx9 : r.x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hx1 : r.x1 = BitVec.ofNat 64 rkCap) (hx23 : r.x23 = rkPtrW)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error err) ∗ m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x64c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsret_split : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 96) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 96) (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x9 := speTagBaseWord + BitVec.ofNat 64 tag,
               x1 := BitVec.ofNat 64 rkCap, x23 := rkPtrW,
               x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } := by
    cases r; dsimp at hr_sp hx19 hx9 hx1 hx23 hx27 hx28 hx25 hx22
    subst hr_sp hx19 hx9 hx1 hx23 hx27 hx28 hx25 hx22; rfl
  rw [hsret_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x9 := speTagBaseWord + BitVec.ofNat 64 tag,
                       x1 := BitVec.ofNat 64 rkCap, x23 := rkPtrW,
                       x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } ∗
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 96 ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 64 ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
      ptsToU64 (spF + 0x48#64) .full pqPtrW ∗ ptsToUninit (spF + 0x50#64) 240 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      CleanupVecOwn m.Block ctCapW ctPtrW ∗ CleanupVecOwn m.Block pqCapW pqPtrW ∗
      CleanupVecOwn m.Block addrCapW addrPtrW ∗ m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x660
  refine reaches_with_regs fun r660 hr660 => ?_
  let wPayload := r.x8 ||| (r.x10 &&& 0xff#64)
  have hstp_split :
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 wPayload) =
      (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes64 wPayload)) := by
    rw [ptsTo_append (by dsimp [leBytes64]; omega),
      show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 8 from rfl,
      show (sretPtr + 8#64) + 8#64 = sretPtr + 0x10#64 by bv_omega]; rfl
  sep_rw [Entails.of_eq hstp_split]
  refine reaches_pack_sm_err m.Block sretPtr tag (leBytes64 wPayload) err
    hsret hcopy hne23 hnd (by simp [leBytes64])
    (by
      rw [show (leBytes64 wPayload).length = 8 from rfl]
      dsimp only [ptsToU64]
      sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame)
    (sm_cleanup_from_660 m rb0 r660 spF rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW
      rkCap pa sa (SignalMessageResultOwn m.Block sretPtr .full (.error err) ∗ Rest) Post
      hpl hcodecs hrt hm hsp0 h432_le hspF_def hrk63
      (by rw [hr660]) (by rw [hr660]) (by rw [hr660]) (by rw [hr660]) (by rw [hr660])
      (by rw [hr660]) (by rw [hr660])
      (simd9To15_of_eq hsimd (by rw [hr660]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      (by sep_rw [hpost]; sep_frame))

/-- `PublicKey::deserialize` error continuation (`+0x4dc..+0x4fc`, `+0x604..+0x61c`,
`+0x634..+0x65c -> +0x660`). -/
theorem sm_curve_err_at_4dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (rkCap pa sa : Nat) (rkBs : List (BitVec 8)) (curveErr : SignalProtocolError)
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hrk63 : rkCap < 2 ^ 63)
    (herr : PublicKey.deserialize rkBs = .error curveErr)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr) (hx23 : r.x23 = rkPtrW)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error curveErr) ∗ m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x4dc#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 56 ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 72 ∗
        CurvePubKeyResultOwn (spF + 0x98#64) .full (.error curveErr) ∗
        ptsToUninit (spF + 0xc0#64) 128 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have ha0_bd : (spF + 0xa0#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0xa0) (by omega)
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x23 := rkPtrW,
               x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } := by
    cases r; dsimp at hr_sp hx19 hx23 hx27 hx28 hx25 hx22
    subst hr_sp hx19 hx23 hx27 hx28 hx25 hx22; rfl
  rcases deserialize_err_cases herr with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
  · dsimp only [CurvePubKeyResultOwn]
    rw [sepExists_sepConj_left]; iterate 9 rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun pad7 => ?_
    rw [sepExists_sepConj_left]; iterate 9 rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun tail24 => ?_
    refine reaches_sep_pure ((spF + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hpad7, htail24⟩ => ?_
    rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
        show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega,
        u64_zero_head_byte (spF + 0xa0#64) ha0_bd]
    rw [hr_eq]; sym_steps to 0x64c
    refine reaches_with_regs fun r64c hr64c => ?_
    refine reaches_forget_u64 (spF + 0x38#64) (BitVec.ofNat 64 rkCap) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0x98#64) [1#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any ((spF + 0x98#64) + 1#64) pad7 7 hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xa0#64) [0#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any ((spF + 0xa0#64) + 1#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 7 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xa8#64) tail24 24 htail24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 8 8 (by decide)
      (by rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 16 24 (by decide)
      (by rw [show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 72 40 (by decide)
      (by rw [show (spF + 0x50#64) + 72#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 112 128 (by decide)
      (by rw [show (spF + 0x50#64) + 112#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (sm_curve_err_tail_at_64c m rb0 r64c spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW
        addrCapW addrPtrW 7 rkCap pa sa .noKeyTypeIdentifier Rest Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hsret hrk63
        (by decide) (by decide)
        ⟨fun _ _ h => SignalProtocolError.noConfusion h,
         fun _ _ h => SignalProtocolError.noConfusion h,
         fun h => SignalProtocolError.noConfusion h⟩
        (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c]; rfl) (by rw [hr64c]) (by rw [hr64c])
        (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c])
        (simd9To15_of_eq hsimd (by rw [hr64c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        hpost)
    sep_frame
  · dsimp only [CurvePubKeyResultOwn]
    rw [sepExists_sepConj_left]; iterate 9 rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun pad7 => ?_
    rw [sepExists_sepConj_left]; iterate 9 rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun tail30 => ?_
    refine reaches_sep_pure ((spF + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hpad7, htail30⟩ => ?_
    have hsplit2 : ptsTo (spF + 0xa0#64) .full [1#8, t] =
        (ptsToU8 (spF + 0xa0#64) .full 1#8 ∗ ptsToU8 (spF + 0xa1#64) .full t) := by
      change ptsTo (spF + 0xa0#64) .full ([1#8] ++ [t]) = _
      rw [ptsTo_append (by dsimp; omega), show ([1#8] : List (BitVec 8)).length = 1 from rfl,
        show (spF + 0xa0#64) + 1#64 = spF + 0xa1#64 by bv_omega]; rfl
    rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
        show (spF + 0x98#64) + 10#64 = spF + 0xa2#64 by bv_omega, hsplit2]
    rw [hr_eq]; sym_steps to 0x64c
    refine reaches_with_regs fun r64c hr64c => ?_
    refine reaches_forget_u64 (spF + 0x38#64) (BitVec.ofNat 64 rkCap) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0x98#64) [1#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any ((spF + 0x98#64) + 1#64) pad7 7 hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xa0#64) [1#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xa1#64) [t] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xa2#64) tail30 30 htail30 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 1 1 (by decide)
      (by rw [show (spF + 0xa0#64) + 1#64 = spF + 0xa1#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 2 30 (by decide)
      (by rw [show (spF + 0xa0#64) + 2#64 = spF + 0xa2#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 8 32 (by decide)
      (by rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 72 40 (by decide)
      (by rw [show (spF + 0x50#64) + 72#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 112 128 (by decide)
      (by rw [show (spF + 0x50#64) + 112#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (sm_curve_err_tail_at_64c m rb0 r64c spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW
        addrCapW addrPtrW 8 rkCap pa sa (.badKeyType t) Rest Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hsret hrk63
        (by decide) (by decide)
        ⟨fun _ _ h => SignalProtocolError.noConfusion h,
         fun _ _ h => SignalProtocolError.noConfusion h,
         fun h => SignalProtocolError.noConfusion h⟩
        (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c]; rfl) (by rw [hr64c]) (by rw [hr64c])
        (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c])
        (simd9To15_of_eq hsimd (by rw [hr64c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        hpost)
    sep_frame
  · dsimp only [CurvePubKeyResultOwn]
    rw [sepExists_sepConj_left]; iterate 9 rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun pad7 => ?_
    rw [sepExists_sepConj_left]; iterate 9 rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun tail16 => ?_
    refine reaches_sep_pure ((spF + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hpad7, htail16⟩ => ?_
    rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
        show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega,
        show (spF + 0x98#64) + 24#64 = spF + 0xb0#64 by bv_omega,
        u64_two_head_byte (spF + 0xa0#64) ha0_bd]
    rw [hr_eq]; sym_steps to 0x64c
    refine reaches_with_regs fun r64c hr64c => ?_
    refine reaches_forget_u64 (spF + 0x38#64) (BitVec.ofNat 64 rkCap) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0x98#64) [1#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any ((spF + 0x98#64) + 1#64) pad7 7 hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xa0#64) [2#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any ((spF + 0xa0#64) + 1#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 7 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) (BitVec.ofNat 64 n) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xb0#64) tail16 16 htail16 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 8 8 (by decide)
      (by rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 16 8 (by decide)
      (by rw [show (spF + 0x98#64) + 16#64 = spF + 0xa8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x98#64) 24 16 (by decide)
      (by rw [show (spF + 0x98#64) + 24#64 = spF + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 72 40 (by decide)
      (by rw [show (spF + 0x50#64) + 72#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 112 128 (by decide)
      (by rw [show (spF + 0x50#64) + 112#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (sm_curve_err_tail_at_64c m rb0 r64c spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW
        addrCapW addrPtrW 9 rkCap pa sa (.badKeyLength n) Rest Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hsret hrk63
        (by decide) (by decide)
        ⟨fun _ _ h => SignalProtocolError.noConfusion h,
         fun _ _ h => SignalProtocolError.noConfusion h,
         fun h => SignalProtocolError.noConfusion h⟩
        (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c]; rfl) (by rw [hr64c]) (by rw [hr64c])
        (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c]) (by rw [hr64c])
        (simd9To15_of_eq hsimd (by rw [hr64c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        hpost)
    sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7d
