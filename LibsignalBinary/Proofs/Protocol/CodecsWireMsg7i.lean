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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7h -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7f
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Post-Loop Join (`+0x3b8..+0x50c`, `CodecsWireMsg7i`)

Proves `sm_post_ok_at_3b8` (`r.x24 = 0` at `+0x3b8`) and packages `sm_join_at_3b8`
(`SmLoopJoinAt3b8`, combining `sm_post_ok_at_3b8` and `sm_proto_err_at_3b8`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches
  sepConj_assoc sepExists_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  ProtoSignalMessage SignalMessage SignalProtocolError preKyberVersion currentVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCodecsCtx ProtocolAllocDropCtx
  ProtocolRatchetPqxdhCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smPostPhys smPostSlots
  SmCalleeSavedArea SmProtoFieldsOwn smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmPostLoopRegs SmLoopJoinAt3b8 reaches_with_regs reaches_sep_pure
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  OptVecHeapOwn SmNonDupErr ro16SpeTag ro_cst16_4f0_pts ro16_4f0_ok
  reaches_pack_sm_err16 reaches_optVecHeap_to_cleanup
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  simd9To15_of_eq smNonDup_invalidProtobuf
  reaches_merge_uninit reaches_forget_u64 reaches_forget_u32
  reaches_optU32_to_flat reaches_optVecU8_unpack sm_cleanup_from_670
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c (sm_proto_err_at_3b8)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7f (add1_cond_of_cap)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7h (
  optVecHeap_none_or_cap reaches_optVecHeap_rk_split
  SmTryFromResOwn sm_tryFrom_of_valid_ver sm_post_rk_some_at_4a4
)
open LibsignalBinary.Generated.Protocol (cst16_off4f0Atom)

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

private theorem cmn2_ne_of_rkCapW {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap) :
    capW + 2#64 ≠ 0#64 ∧
      (capW + 2#64 == 0#64) = false ∧
      ConditionHolds .NE (Carbon.addPState capW 2#64) = true := by
  rcases h with rfl | ⟨cap, hc63, rfl⟩
  · decide
  · have hne : BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (2#64 : BitVec 64).toNat = 2 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (a := cap) (by omega),
        Nat.mod_eq_of_lt (a := cap + 2) (by omega)] at ht
      omega
    exact ⟨hne, beq_eq_false_iff_ne.mpr hne, by simp [ConditionHolds, hne]⟩

private theorem split_u64_pair (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 a).length = 8 from rfl]
  rfl

private theorem join_u32_pair (addr : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 addr .full a ∗ ptsToU32 (addr + 4#64) .full b) =
      ptsTo addr .full (leBytes32 a ++ leBytes32 b) := by
  have h := (ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by dsimp [leBytes32]; omega)).symm
  rwa [show (leBytes32 a).length = 4 from rfl] at h

set_option maxHeartbeats 400000 in
/-- Post-loop protobuf `Ok(pOut)` join (`+0x3b8..+0x50c`, `r.x24 = 0`): unpacks the decoded
`SmProtoFieldsOwn`, skips the unreachable `-2` sentinel branch at `+0x430..+0x434`, handles
`pOut.ratchetKey = none` (`+0x500..+0x50c -> sm_cleanup_from_670`), and dispatches `some rkBs`
to `sm_post_rk_some_at_4a4`. -/
theorem sm_post_ok_at_3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (pa sa physOut slotsOut : Nat) (verByte : BitVec 8)
    (pOut : ProtoSignalMessage) (bs : List (BitVec 8)) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hdec : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pOut)
    (hp_bnd : SmFieldsBounded bs.length pOut)
    (hpa : smPostPhys bs.length + physOut ≤ pa)
    (hsa : smPostSlots + slotsOut ≤ sa)
    (hs : SmPostLoopRegs rb0 r spF sretPtr slicePtr bs.length verByte)
    (hx24 : r.x24 = 0#64)
    (hpost : ∀ paOut saOut : Nat, physOut ≤ paOut → slotsOut ≤ saOut →
      SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap paOut saOut ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pOut ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro4f0 := ro_cst16_4f0_pts hpl hcodecs
  rcases hs with ⟨hr_sp, _, hx19, hx20, hx21, hx26, hsimd⟩
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
               x21 := slicePtr, x24 := 0#64, x26 := verByte.zeroExtend 64 } := by
    cases r; dsimp at hr_sp hx19 hx20 hx21 hx24 hx26
    subst hr_sp hx19 hx20 hx21 hx24 hx26; rfl
  -- Split `ptsToUninit spF 136` = `64 + 16 + 56` and merge `56 + 16 = 72` at `spF + 0x50`:
  have hsp136 : ptsToUninit spF 136 =
      (ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x50#64) 56) := by
    rw [ptsToUninit_add (addr := spF) (m := 64) (n := 72) (by decide),
        ptsToUninit_add (addr := spF + 0x40#64) (m := 16) (n := 56) (by decide),
        show (spF + 0x40#64) + 16#64 = spF + 0x50#64 by bv_omega, ← sepConj_assoc]
  rw [hsp136]
  refine reaches_merge_uninit (spF + 0x50#64) 56 16 (by decide)
    (by rw [show (spF + 0x50#64) + 56#64 = spF + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  -- Unpack `SmProtoFieldsOwn`:
  unfold SmProtoFieldsOwn
  refine reaches_optVecU8_unpack m.Block (spF + 0x98#64) pOut.ratchetKey
    (by sep_frame; exact Entails.rfl) fun rkCapW rkPtrW rkLenW _ hrk_len => ?_
  refine reaches_optVecU8_unpack m.Block (spF + 0xb0#64) pOut.ciphertext
    (by sep_frame; exact Entails.rfl) fun ctCapW ctPtrW ctLenW _ hct_len => ?_
  refine reaches_optVecU8_unpack m.Block (spF + 0xc8#64) pOut.pqRatchet
    (by sep_frame; exact Entails.rfl) fun pqCapW pqPtrW pqLenW _ hpq_len => ?_
  refine reaches_optVecU8_unpack m.Block (spF + 0xe0#64) pOut.addresses
    (by sep_frame; exact Entails.rfl) fun addrCapW addrPtrW addrLenW _ haddr_len => ?_
  refine reaches_optU32_to_flat (spF + 0xf8#64) pOut.counter
    (by sep_frame; exact Entails.rfl) fun cntValW _ hcnt_inv => ?_
  refine reaches_optU32_to_flat (spF + 0x100#64) pOut.previousCounter
    (by sep_frame; exact Entails.rfl) fun prevValW _ hprev_inv => ?_
  refine reaches_sep_pure
    (rkCapW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ rkCapW = BitVec.ofNat 64 cap)
    (by sep_rw [optVecHeap_none_or_cap m.Block rkCapW rkPtrW pOut.ratchetKey]; sep_frame; exact Entails.rfl)
    fun hrk_or => ?_
  have hcmn2 := cmn2_ne_of_rkCapW hrk_or
  rw [show spF + 0x98#64 + 16#64 = spF + 0xa8#64 by bv_omega,
      show spF + 0xb0#64 + 16#64 = spF + 0xc0#64 by bv_omega,
      show spF + 0xc8#64 + 16#64 = spF + 0xd8#64 by bv_omega,
      show spF + 0xe0#64 + 16#64 = spF + 0xf0#64 by bv_omega,
      show spF + 0x100#64 + 4#64 = spF + 0x104#64 by bv_omega]
  -- Step `+0x3b8..+0x430`:
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
                       x21 := slicePtr, x24 := 0#64, x26 := verByte.zeroExtend 64 } ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 rkCapW ++ leBytes64 rkPtrW) ∗
      ptsTo (spF + 0xb0#64) .full (leBytes64 ctCapW ++ leBytes64 ctPtrW) ∗
      ptsTo (spF + 0xc8#64) .full (leBytes64 pqCapW ++ leBytes64 pqPtrW) ∗
      ptsTo (spF + 0xe0#64) .full (leBytes64 addrCapW ++ leBytes64 addrPtrW) ∗
      ptsToUninit (spF + 0x40#64) 16 ∗
      ptsToU64 (spF + 0xa8#64) .full rkLenW ∗
      ptsToU64 (spF + 0xc0#64) .full ctLenW ∗
      ptsToU64 (spF + 0xd8#64) .full pqLenW ∗
      ptsToU64 (spF + 0xf0#64) .full addrLenW ∗
      ptsTo (spF + 0xf8#64) .full (leBytes32 (optU32Tag pOut.counter) ++ leBytes32 cntValW) ∗
      ptsToU32 (spF + 0x100#64) .full (optU32Tag pOut.previousCounter) ∗
      ptsToU32 (spF + 0x104#64) .full prevValW ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x50#64) 72 ∗
      ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      OptVecHeapOwn m.Block rkCapW rkPtrW pOut.ratchetKey ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (join_u32_pair (spF + 0xf8#64) (optU32Tag pOut.counter) cntValW)]
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x430
  rw [split_u64_pair (spF + 0x40#64) addrPtrW pqPtrW,
      show spF + 0x40#64 + 8#64 = spF + 0x48#64 by bv_omega]
  -- `+0x430: cmn x1, #2; +0x434: b.ne +0x474`:
  sym_step
  sym_branch hne2
  · -- Taken -> `+0x474..+0x4a0`:
    rw [split_u64_pair (spF + 0x98#64) rkCapW rkPtrW,
        show spF + 0x98#64 + 8#64 = spF + 0xa0#64 by bv_omega,
        split_u64_pair (spF + 0xb0#64) ctCapW ctPtrW,
        show spF + 0xb0#64 + 8#64 = spF + 0xb8#64 by bv_omega,
        split_u64_pair (spF + 0xc8#64) pqCapW pqPtrW,
        show spF + 0xc8#64 + 8#64 = spF + 0xd0#64 by bv_omega,
        split_u64_pair (spF + 0xe0#64) addrCapW addrPtrW,
        show spF + 0xe0#64 + 8#64 = spF + 0xe8#64 by bv_omega]
    dsimp [ptsToU64, ptsToU32]
    sym_steps to 0x4a0
    -- Forget consumed stack slots `0xa0..0xc8` (`40` B) and `0xc8..0x140` (`120` B):
    refine reaches_forget_u64 (spF + 0xa0#64) rkPtrW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) rkLenW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb0#64) ctCapW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) ctPtrW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xc0#64) ctLenW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xc8#64) pqCapW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xd0#64) pqPtrW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xd8#64) pqLenW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xe0#64) addrCapW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xe8#64) addrPtrW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xf0#64) addrLenW (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    rw [← join_u32_pair (spF + 0xf8#64) (optU32Tag pOut.counter) cntValW,
        show spF + 0xf8#64 + 4#64 = spF + 0xfc#64 by bv_omega]
    refine reaches_forget_u32 (spF + 0xf8#64) (optU32Tag pOut.counter)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0xfc#64) cntValW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x100#64) (optU32Tag pOut.previousCounter)
      (by dsimp [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x104#64) prevValW
      (by dsimp [ptsToU32]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 8 8 (by decide)
      (by rw [show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 16 8 (by decide)
      (by rw [show (spF + 0xa0#64) + 16#64 = spF + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 24 8 (by decide)
      (by rw [show (spF + 0xa0#64) + 24#64 = spF + 0xb8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xa0#64) 32 8 (by decide)
      (by rw [show (spF + 0xa0#64) + 32#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 8 8 (by decide)
      (by rw [show (spF + 0xc8#64) + 8#64 = spF + 0xd0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 16 8 (by decide)
      (by rw [show (spF + 0xc8#64) + 16#64 = spF + 0xd8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 24 8 (by decide)
      (by rw [show (spF + 0xc8#64) + 24#64 = spF + 0xe0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 32 8 (by decide)
      (by rw [show (spF + 0xc8#64) + 32#64 = spF + 0xe8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 40 8 (by decide)
      (by rw [show (spF + 0xc8#64) + 40#64 = spF + 0xf0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 48 4 (by decide)
      (by rw [show (spF + 0xc8#64) + 48#64 = spF + 0xf8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 52 4 (by decide)
      (by rw [show (spF + 0xc8#64) + 52#64 = spF + 0xfc#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 56 4 (by decide)
      (by rw [show (spF + 0xc8#64) + 56#64 = spF + 0x100#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 60 4 (by decide)
      (by rw [show (spF + 0xc8#64) + 60#64 = spF + 0x104#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xc8#64) 64 56 (by decide)
      (by rw [show (spF + 0xc8#64) + 64#64 = spF + 0x108#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    -- `+0x4a0: b.eq +0x500` (`pOut.ratchetKey` check):
    cases hrk : pOut.ratchetKey with
    | none =>
      have hnone_rk : OptVecHeapOwn m.Block rkCapW rkPtrW none =
          (⌜rkCapW = vecNoneNicheWord⌝ ∗ emp) := rfl
      rw [hnone_rk]
      refine reaches_sep_pure (rkCapW = vecNoneNicheWord)
        (by sep_frame; exact Entails.rfl) fun hrk_cw => ?_
      subst hrk_cw
      sym_step
      -- `+0x500..+0x50c -> sm_cleanup_from_670`:
      have hsret_split : ptsToUninit sretPtr 120 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104) :=
        ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide)
      rw [hsret_split]
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104 ∗
          StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 64 ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
          ptsToUninit (spF + 0x50#64) 72 ∗
          ptsToU64 (spF + 0x98#64) .full 0x8000000000000002#64 ∗
          ptsToUninit (spF + 0xa0#64) 40 ∗ ptsToUninit (spF + 0xc8#64) 120 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗
          OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
          OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
          OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest by
          dsimp [ptsToU64]; sep_frame) ?_
      sym_steps to 0x504
      apply Reaches.with_ctx_ptsTo_discarded hro4f0
      sym_step
      apply Reaches.drop_discarded_after_regs
      sym_steps to 0x670
      refine reaches_with_regs fun r670 hr670 => ?_
      refine reaches_pack_sm_err16 m.Block sretPtr (ro16SpeTag cst16_off4f0Atom)
        .invalidProtobufEncoding hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x98#64) 0x8000000000000002#64
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x50#64) 72 8 (by decide)
        (by rw [show (spF + 0x50#64) + 72#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x50#64) 80 40 (by decide)
        (by rw [show (spF + 0x50#64) + 80#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x50#64) 120 120 (by decide)
        (by rw [show (spF + 0x50#64) + 120#64 = spF + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_optVecHeap_to_cleanup m.Block ctCapW ctPtrW pOut.ciphertext
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_optVecHeap_to_cleanup m.Block pqCapW pqPtrW pOut.pqRatchet
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_optVecHeap_to_cleanup m.Block addrCapW addrPtrW pOut.addresses
        (by sep_frame; exact Entails.rfl) ?_
      have htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding := by
        rw [sm_tryFrom_of_valid_ver hbs9 hver hv3 hv4, hdec]; dsimp only; rw [hrk]
      refine Reaches.mono_pre ?_
        (sm_cleanup_from_670 m rb0 r670 spF ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW
          pa sa
          (DefsLayout.SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
            ptsTo slicePtr dqSlice bs ∗ Rest) Post
          hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hr670]) (by rw [hr670]) (by rw [hr670]) (by rw [hr670]) (by rw [hr670])
          (simd9To15_of_eq hsimd (by rw [hr670]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          (by
            refine Entails.trans ?_ (hpost pa sa (by omega) (by omega))
            rw [htry]; dsimp only [SmTryFromResOwn]; sep_frame))
      sep_frame
    | some rkBs =>
      have hrkl := hrk_len rkBs hrk; subst hrkl
      refine reaches_optVecHeap_rk_split m.Block rkCapW rkPtrW rkBs
        (by sep_frame; exact Entails.rfl)
        fun rkCap hrk_cw hle hrk63 hnz hbnd hrk_slice_bd => ?_
      sym_branch heq1
      · rw [hrk_cw, beq_iff_eq] at heq1
        have ht := congrArg BitVec.toNat heq1
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (a := rkCap) (by omega),
          Nat.mod_eq_of_lt (a := rkCap + 1) (by omega)] at ht
        omega
      · refine reaches_with_regs fun r4a4 hr4a4 => ?_
        refine Reaches.mono_pre ?_
          (sm_post_rk_some_at_4a4 m rb0 r4a4 spF sretPtr slicePtr rkPtrW ctCapW ctPtrW ctLenW
            pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW dqSlice rkCap pa sa physOut slotsOut
            verByte cntValW prevValW rkBs pOut bs Rest Post
            hpl hcore hcodecs hadrop hratchet hlog hrt hm hshrink hlog_align hlog_bnd
            hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd hver hv3 hv4 hdec hrk
            hle hrk63 hnz hbnd hrk_slice_bd hp_bnd hcnt_inv hprev_inv hct_len hpq_len haddr_len
            hpa hsa
            (by rw [hr4a4]) (by rw [hr4a4, hrk_cw]) (by rw [hr4a4]) (by rw [hr4a4])
            (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4])
            (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4])
            (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4]) (by rw [hr4a4])
            (simd9To15_of_eq hsimd (by rw [hr4a4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            hpost)
        dsimp [ptsToU64]; sep_frame
  · simp [hcmn2.1] at hne2

/-- Complete `SmLoopJoinAt3b8` instance combining `sm_post_ok_at_3b8` and `sm_proto_err_at_3b8`. -/
theorem sm_join_at_3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (physOut slotsOut : Nat) (verByte : BitVec 8)
    (bs protoBs : List (BitVec 8)) (SliceFrame Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hproto_eq : protoBs = (bs.take (bs.length - 8)).drop 1)
    (hrecomb : (ptsTo protoPtr dqSlice protoBs ∗ SliceFrame) = ptsTo slicePtr dqSlice bs)
    (hpost : ∀ paOut saOut : Nat, physOut ≤ paOut → slotsOut ≤ saOut →
      SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap paOut saOut ∗ Rest ⊢ Post) :
    SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bs.length verByte protoBs
      (smPostPhys bs.length + physOut) (smPostSlots + slotsOut)
      (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  intro r pa sa hs hpa hsa
  cases hdec : protoSignalCodec.decode protoBs with
  | some pOut =>
    dsimp only
    intro hx24 hp_bnd
    have hdec' : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pOut :=
      hproto_eq ▸ hdec
    refine Reaches.mono_pre ?_
      (sm_post_ok_at_3b8 m rb0 r spF sretPtr slicePtr dqSlice pa sa physOut slotsOut verByte
        pOut bs Rest Post hpl hcore hcodecs hadrop hratchet hlog hrt hm hshrink
        hlog_align hlog_bnd hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd
        hver hv3 hv4 hdec' hp_bnd hpa hsa hs hx24 hpost)
    sep_rw [Entails.of_eq hrecomb]; sep_frame
  | none =>
    dsimp only
    intro hx24 pErr
    have hdec' : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = none :=
      hproto_eq ▸ hdec
    have htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding := by
      rw [sm_tryFrom_of_valid_ver hbs9 hver hv3 hv4, hdec']
    refine Reaches.mono_pre ?_
      (sm_proto_err_at_3b8 m rb0 r spF sretPtr slicePtr bs.length pa sa verByte pErr
        (ptsTo slicePtr dqSlice bs ∗ Rest) Post
        hpl hcodecs hadrop hrt hm hsp0 h432_le hspF_def hsret hs hx24
        (by
          refine Entails.trans ?_ (hpost pa sa (by omega) (by omega))
          rw [htry]; dsimp only [SmTryFromResOwn]; sep_frame))
    sep_rw [Entails.of_eq hrecomb]; sep_frame

/-! ## 2. Prologue Arithmetic, Version Checks, & Stack-Splitting Helpers for `CodecsWireMsg7` -/

theorem smNonDup_tooShort (n : Nat) : SmNonDupErr (.ciphertextMessageTooShort n) :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem smNonDup_legacyVer (v : BitVec 8) : SmNonDupErr (.legacyCiphertextVersion v) :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem smNonDup_unrecVer (v : BitVec 8) : SmNonDupErr (.unrecognizedCiphertextVersion v) :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem hi8_of_le8 {n : Nat} (hle : n ≤ 8) :
    ConditionHolds .HI (Carbon.subPState (BitVec.ofNat 64 n) 8#64) = false := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem hi8_of_ge9 {n : Nat} (h9 : 9 ≤ n) (h32 : n < 2 ^ 32) :
    ConditionHolds .HI (Carbon.subPState (BitVec.ofNat 64 n) 8#64) = true := by
  simp [ConditionHolds]
  refine ⟨by omega, fun heq => ?_⟩
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (8#64 : BitVec 64).toNat = 8 from rfl] at ht
  omega

theorem ver_lt_0x30_iff (b : BitVec 8) :
    ConditionHolds .CS (Carbon.subPState (b.zeroExtend 32) 0x30#32) = false ↔
      b >>> 4 < preKyberVersion := by
  revert b; decide

theorem ver_gt_0x4f_iff (b : BitVec 8) :
    ConditionHolds .LS (Carbon.subPState (b.zeroExtend 32) 0x4f#32) = false ↔
      currentVersion < b >>> 4 := by
  revert b; decide

theorem lsr4_zext_trunc8 (verByte : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte >>> 4))
          else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
            BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 verByte).sshiftRight 4)
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 verByte >>> 4 &&&
                  BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)))))) = verByte >>> 4 := by
  revert verByte; decide

theorem subs9_eq_iff {n : Nat} (_h9 : 9 ≤ n) (h32 : n < 2 ^ 32) :
    ConditionHolds .EQ (Carbon.subPState (BitVec.ofNat 64 n) 9#64) = decide (n = 9) := by
  rw [Carbon.conditionHolds_EQ_subPState]
  have htn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : n = 9
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [htn, show (9#64 : BitVec 64).toNat = 9 from rfl] at ht
    exact h ht

theorem pack_optU32_none {slot : BitVec 64} {tail4 : List (BitVec 8)}
    (hbnd : slot.toNat + 8 ≤ 2 ^ 64) (ht4 : tail4.length = 4) :
    (ptsTo slot .full (leBytes32 0#32) ∗ ptsTo (slot + 4#64) .full tail4) ⊢
      OptU32WordAt slot .full none := by
  unfold OptU32WordAt
  dsimp only
  refine Entails.trans ?_ (sepExists_intro _ tail4)
  have hp : slot.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4 := ⟨hbnd, ht4⟩
  dsimp [ptsToU32]; sep_frame

theorem pack_optVecU8_none (block : BitVec 64 → Nat → SepProp)
    {slot : BitVec 64} {tail16 : List (BitVec 8)}
    (hbnd : slot.toNat + 24 ≤ 2 ^ 64) (ht16 : tail16.length = 16) :
    (ptsTo slot .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (slot + 8#64) .full tail16) ⊢
      OptVecU8Own block slot .full none := by
  unfold OptVecU8Own
  dsimp only
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  have hp : slot.toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16 := ⟨hbnd, ht16⟩
  dsimp [ptsToU64]; sep_frame

theorem slice_split_proto {slicePtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs9 : 9 ≤ bs.length) (hbd : slicePtr.toNat + bs.length ≤ 2 ^ 64) :
    let verByte := bs.headD 0
    let protoBs := (bs.take (bs.length - 8)).drop 1
    let macBs := bs.drop (bs.length - 8)
    bs = verByte :: (protoBs ++ macBs) ∧
    protoBs.length = bs.length - 9 ∧
    (ptsTo (slicePtr + 1#64) dq protoBs ∗
      (ptsToU8 slicePtr dq verByte ∗
        ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 protoBs.length) dq macBs)) =
      ptsTo slicePtr dq bs := by
  cases bs with
  | nil => simp at hbs9
  | cons v tl =>
    dsimp only [List.headD_cons]
    have htl8 : 8 ≤ tl.length := by simp at hbs9; omega
    have hsub : (v :: tl).length - 8 = (tl.length - 8) + 1 := by simp; omega
    have htake : (v :: tl).take ((v :: tl).length - 8) = v :: tl.take (tl.length - 8) := by
      rw [hsub, List.take_succ_cons]
    have hdrop_mac : (v :: tl).drop ((v :: tl).length - 8) = tl.drop (tl.length - 8) := by
      rw [hsub, List.drop_succ_cons]
    rw [htake, hdrop_mac, List.drop_succ_cons, List.drop_zero]
    have hplen : (tl.take (tl.length - 8)).length = (v :: tl).length - 9 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]; simp
    have hcat : v :: tl = [v] ++ (tl.take (tl.length - 8) ++ tl.drop (tl.length - 8)) := by
      rw [List.take_append_drop]; rfl
    refine ⟨by rw [List.take_append_drop], hplen, ?_⟩
    conv => rhs; rw [hcat]
    rw [ptsTo_append (by simp at hbd ⊢; omega),
        show ([v] : List (BitVec 8)).length = 1 from rfl,
        ptsTo_append (by rw [List.length_take, List.length_drop]; simp at hbd; omega),
        hplen]
    dsimp [ptsToU8]
    sep_perm

theorem split_spF_432 (spF : BitVec 64) :
    ptsToUninit spF 432 =
      (ptsToUninit spF 320 ∗
        ptsToUninit (spF + 0x140#64) 8 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit (spF + 0x150#64) 16 ∗
        ptsToUninit (spF + 0x160#64) 16 ∗
        ptsToUninit (spF + 0x170#64) 16 ∗
        ptsToUninit (spF + 0x180#64) 16 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToUninit (spF + 0x1a0#64) 16) := by
  rw [ptsToUninit_add (addr := spF) (m := 320) (n := 112) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64) (m := 8) (n := 104) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64 + 8#64) (m := 8) (n := 96) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64 + 8#64 + 8#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64 + 8#64 + 8#64 + 16#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64 + 8#64 + 8#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64 + 8#64 + 8#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := spF + 0x140#64 + 8#64 + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc]
  rfl

theorem split_spF_320_init (spF : BitVec 64) :
    ptsToUninit spF 320 =
      (ptsToUninit spF 136 ∗
        ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 16 ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToUninit (spF + 0xb8#64) 16 ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToUninit (spF + 0xd0#64) 16 ∗
        ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 16 ∗
        ptsToUninit (spF + 0xf8#64) 4 ∗ ptsToUninit (spF + 0xfc#64) 4 ∗
        ptsToUninit (spF + 0x100#64) 4 ∗ ptsToUninit (spF + 0x104#64) 4 ∗
        ptsToUninit (spF + 0x108#64) 56) := by
  rw [ptsToUninit_add (addr := spF) (m := 136) (n := 184) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64) (m := 16) (n := 168) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64) (m := 8) (n := 160) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64) (m := 16) (n := 144) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 136) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 120) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 88) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 4) (n := 68) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64) (m := 4) (n := 64) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64 + 4#64) (m := 4) (n := 60) (by decide),
      ptsToUninit_add (addr := spF + 0x88#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 56) (by decide)]
  simp only [BitVec.add_assoc]
  rfl

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i
