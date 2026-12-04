/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgExit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScan -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgEvalStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgLoop -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `<PolyDecoder as Decoder>::decoded_message` (`LibsignalBinary.Proofs.Spqr.PolyDecodedMsg`)

Top-level ARM64 verification (`AbiCallOk`) of `<PolyDecoder as Decoder>::decoded_message`
(`spqrPolyDecoderDecodedMsgSym` / `polyDecoderDecodedMsgAtom`), matching
`CryptoVerification.LibsignalSpqrV1.PolyDecoder.decodedMessage` on both `SpqrCpuStorageHwReady` and
`SpqrOnceStorageInv` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsg

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp bupd_intro bupd_mono
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro sepExists_elim ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly SortedSetPt PolyDecoder USIZE_MAX)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyDecoderDecodedMsgSym vecNoneNicheWord
  PolyDecoderOwn SortedSetSliceOwn SpqrOptByteVecOwn gf16ListLeBytes ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrCpuStorageHwReady SpqrOnceStorageInv
  spqrOnceStorageInv_of_ready reaches_pure_4th exec_abi_call_norm)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyLagrangePrepAtom
  polyLagrangeCompAtom polyComputeAtAtom SpqrPolyExtDeps PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest)
open LibsignalBinary.Proofs.Spqr.PolyEval (SpqrPolyEvalCodeCtx polyComputeAtVal
  polyComputeAtPhysNeedGen polyComputeAtPhysCostGen polyComputeAtSlotsCostGen
  polyComputeAtPhysNeedGen_malloc polyComputeAtPhysCostGen_malloc polyComputeAtSlotsCostGen_malloc
  polyComputeAtPhysCost_le polyComputeAtSlotsCost_le polyComputeAtOncePost_to_inv
  polyComputeAtOnceInvUnifiedSpec poly_compute_at_ready_unified_atom_ok
  poly_compute_at_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (SpqrPolyInterpCodeCtx polyLagrangePrepVal
  polyLagrangePrepVal_length finish_abi_call_post
  poly_lagrange_prep_raw_ready_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal
  poly_lagrange_prep_raw_unified_atom_ok poly_lagrange_comp_ready_atom_ok poly_lagrange_comp_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (collectPointsVecsPure collectPointsVecs_eq_ok
  collectPointsVecsPure_false_spec expectedPointsVecs expectedPointsVecs_length
  expectedPointsVecs_getD decodedMessage_exists_ok decodedMsgPhysNeed decodedMsgSlotsNeed
  mallocPhysCost_le_add mallocSlotsCost_le_32 polyComputeAtPhysNeed_le_add
  SpqrPolyDecodedMsgPlacement SpqrPolyDecodedMsgCodeCtx SpqrDecodedMsgDeps
  SortedSetSliceWithPtrs sortedSetSliceOwn_to_withPtrs sortedSetSliceWithPtrs_to_own
  PtRefSliceOwn OptPolySliceOwn d8To15 d8To15_of_cs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (u64_pair_eq sp_sub96_sub624_eq
  bv_add_ofNat_add ptRefSliceOwn_to_uninit SavedRegs720 AbiPostGoal epilogue_from_140
  reaches_frame_regs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgExit (exit_some_from_608 ScanConstRegs ScanFrame
  reclaim_sp58_from_40 init_polys16_and_out_from_160)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScan (scan_outer_from_80)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum (compStepAbiSpec)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean (prepRawAbiSpec ands_15_ofNat)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgEvalStep (evalStepAbiSpec)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgLoop (decoded_msg_main_loop)

export LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (SpqrPolyDecodedMsgPlacement
  SpqrPolyDecodedMsgCodeCtx decodedMsgPhysNeed decodedMsgSlotsNeed decodedMessage_exists_ok)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 1. Pure Value Wrapper & Top-Level `AbiSpec` Contracts -/

/-- Total pure result of `PolyDecoder.decodedMessage` (proven `.ok` by `polyDecodedMessage_eq_ok`
under `PolyDecoderWf dec` and `2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ`). -/
@[expose] def polyDecodedMsgVal (dec : PolyDecoder) : Option (List (BitVec 8)) :=
  match dec.decodedMessage with
  | .ok v => v
  | .error _ => none

theorem polyDecodedMessage_eq_ok {dec : PolyDecoder}
    (h16 : dec.pts.length = 16) (hwf : PolyDecoderWf dec)
    (hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ) :
    dec.decodedMessage = .ok (polyDecodedMsgVal dec) := by
  obtain ⟨optMsg, hok⟩ := decodedMessage_exists_ok h16 hwf hreq
  unfold polyDecodedMsgVal; rw [hok]

/-- Fast-path AAPCS64/Rust contract for `<PolyDecoder as Decoder>::decoded_message` when
`use_accelerated::STORAGE` is already in `SpqrCpuStorageHwReady pl`. -/
@[expose] def polyDecoderDecodedMsgReadySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat) : AbiSpec where
  stackNeed := 1056 + allocSN + reallocSN + deallocSN
  pre := fun rb =>
    let costP := decodedMsgPhysNeed dec.ptsNeeded
    let costS := decodedMsgSlotsNeed dec.ptsNeeded
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ PolyDecoderWf dec ∧
      2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ ∧
      selfPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ PolyDecoderOwn m.Block selfPtr dqDec dec ∗
    m.Heap physAvail slotsAvail ∗ SpqrCpuStorageHwReady pl
  post := fun _ _ =>
    SpqrOptByteVecOwn m.Block sretPtr .full optMsg ∗
    PolyDecoderOwn m.Block selfPtr dqDec dec ∗
    m.Heap (physAvail - decodedMsgPhysNeed dec.ptsNeeded)
      (slotsAvail - decodedMsgSlotsNeed dec.ptsNeeded) ∗
    SpqrCpuStorageHwReady pl

theorem polyDecoderDecodedMsgReadySpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (pA sA aS dS rS : Nat) :
    (polyDecoderDecodedMsgReadySpec m selfPtr sretPtr dqDec dec optMsg pA sA aS dS rS).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyDecoderDecodedMsgReadySpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (pA sA aS dS rS : Nat) :
    (polyDecoderDecodedMsgReadySpec m selfPtr sretPtr dqDec dec optMsg pA sA aS dS rS).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Unified AAPCS64/Rust contract for `<PolyDecoder as Decoder>::decoded_message` on
`SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
@[expose] def polyDecoderDecodedMsgOnceInvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 1184 + hwcapStackNeed + allocSN + reallocSN + deallocSN
  pre := fun rb =>
    let costP := decodedMsgPhysNeed dec.ptsNeeded
    let costS := decodedMsgSlotsNeed dec.ptsNeeded
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ PolyDecoderWf dec ∧
      2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ ∧
      selfPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ PolyDecoderOwn m.Block selfPtr dqDec dec ∗
    m.Heap physAvail slotsAvail ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
  post := fun _ _ =>
    SpqrOptByteVecOwn m.Block sretPtr .full optMsg ∗
    PolyDecoderOwn m.Block selfPtr dqDec dec ∗
    m.Heap (physAvail - decodedMsgPhysNeed dec.ptsNeeded)
      (slotsAvail - decodedMsgSlotsNeed dec.ptsNeeded) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv

theorem polyDecoderDecodedMsgOnceInvSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (pA sA aS dS rS : Nat) (lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8)
    (hS : Nat) (hI : SepProp) :
    (polyDecoderDecodedMsgOnceInvSpec m selfPtr sretPtr dqDec dec optMsg
      pA sA aS dS rS lA dL lF hS hI).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyDecoderDecodedMsgOnceInvSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (pA sA aS dS rS : Nat) (lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8)
    (hS : Nat) (hI : SepProp) :
    (polyDecoderDecodedMsgOnceInvSpec m selfPtr sretPtr dqDec dec optMsg
      pA sA aS dS rS lA dL lF hS hI).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Allocator-parametric AAPCS64/Rust contract for `<PolyDecoder as Decoder>::decoded_message` on
`SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
@[expose] def polyDecoderDecodedMsgOnceInvUnifiedSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 1184 + hwcapStackNeed + A.allocStackNeed + A.reallocStackNeed + A.freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ PolyDecoderWf dec ∧
      2 * dec.ptsNeeded ≤ A.maxReq ∧
      selfPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      totalPhys ≤ physAvail ∧ totalSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ PolyDecoderOwn A.Block selfPtr dqDec dec ∗
    A.Heap physAvail slotsAvail ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
  post := fun _ _ =>
    SpqrOptByteVecOwn A.Block sretPtr .full optMsg ∗
    PolyDecoderOwn A.Block selfPtr dqDec dec ∗
    A.Heap (physAvail - totalPhys) (slotsAvail - totalSlots) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv

/-! ## 2. Sub-Call Adapters & Prologue / Core Proof (`0x00 .. 0x804`) -/

private theorem abiPostGoal_mono {rb0 : MachineRegs} {st : Nat} {P Q : SepProp}
    (hPQ : P ⊢ Q) (pc : BitVec 64) :
    AbiPostGoal rb0 st P pc ⊢ AbiPostGoal rb0 st Q pc := by
  dsimp only [AbiPostGoal]
  exact sepConj_mono_right _ (sepExists_elim fun rb' =>
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hPQ)))
      (sepExists_intro (fun y => ⌜CalleeSavedPreserved rb0 y⌝ ∗ regsOwn y ∗ StackBelow rb0.sp st ∗ Q) rb'))

private theorem unpack_decoded_msg_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl) :
    (ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl) ∧
    (ctx ⊢ SpqrPolyInterpCodeCtx pl) ∧
    (ctx ⊢ SpqrPolyEvalCodeCtx pl) :=
  ⟨Entails.trans hctx (by unfold SpqrPolyDecodedMsgCodeCtx; sep_cancel),
   Entails.trans hctx (by unfold SpqrPolyDecodedMsgCodeCtx; sep_cancel),
   Entails.trans hctx (by unfold SpqrPolyDecodedMsgCodeCtx; sep_cancel)⟩

private theorem lsr4_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem saved_regs_96_eq (rb : MachineRegs) :
    (ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo ((rb.sp - 96#64) + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo ((rb.sp - 96#64) + 32#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo ((rb.sp - 96#64) + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo ((rb.sp - 96#64) + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo ((rb.sp - 96#64) + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) =
    SavedRegs720 rb := by
  have ha (k : Nat) : (rb.sp - 96#64) + BitVec.ofNat 64 k =
      (rb.sp - 720#64) + BitVec.ofNat 64 (624 + k) := by
    rw [BitVec.sub_eq_add_neg rb.sp 96#64, BitVec.sub_eq_add_neg rb.sp 720#64,
      BitVec.add_assoc, BitVec.add_assoc]; congr 1
    rw [show (-96#64 : BitVec 64) = -720#64 + 624#64 by decide,
      BitVec.add_assoc, show (624#64 : BitVec 64) = BitVec.ofNat 64 624 from rfl, BitVec.ofNat_add]
  dsimp only [SavedRegs720]
  rw [ha 16, ha 32, ha 48, ha 64, ha 80]

private theorem with_polyDecoderOwn {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder)
    {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp} {post : BitVec 64 → SepProp}
    (hpre : R ⊢ PolyDecoderOwn block selfPtr dqDec dec ∗ frame)
    (hk : ∀ pad : List (BitVec 8),
      (selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧
        dec.ptsNeeded < 2 ^ 64 ∧ pad.length = 7) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (SortedSetSliceOwn block selfPtr dqDec dec.pts ∗
          ptsToU64 (selfPtr + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToU8 (selfPtr + 0x188#64) dqDec (if dec.isComplete then 1#8 else 0#8) ∗
          ptsTo (selfPtr + 0x189#64) dqDec pad ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.mono_pre (P' := PolyDecoderOwn block selfPtr dqDec dec ∗ (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre]; sep_perm) ?_
  unfold PolyDecoderOwn
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _))
    fun hpure => ?_
  have hdrop : (⌜selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ dec.pts.length = 16 ∧
      dec.ptsNeeded < 2 ^ 64 ∧ pad.length = 7⌝ ∗
      SortedSetSliceOwn block selfPtr dqDec dec.pts) ⊢
      SortedSetSliceOwn block selfPtr dqDec dec.pts := Carbon.sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk pad hpure)

private theorem with_sortedSetWithPtrs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dqDec : Dfrac) (ss : List SortedSetPt)
    {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp} {post : BitVec 64 → SepProp}
    (hpre : R ⊢ SortedSetSliceOwn block selfPtr dqDec ss ∗ frame)
    (hk : ∀ bps : List (BitVec 64), bps.length = ss.length →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (SortedSetSliceWithPtrs block selfPtr dqDec ss bps ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hconv := sortedSetSliceOwn_to_withPtrs block dqDec ss selfPtr
  refine Reaches.mono_pre
    (P' := (∃ₛ bps : List (BitVec 64),
      ⌜bps.length = ss.length⌝ ∗ SortedSetSliceWithPtrs block selfPtr dqDec ss bps) ∗
      (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre, hconv]; sep_perm) ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun bps => ?_
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _))
    fun hlen => ?_
  have hdrop : (⌜bps.length = ss.length⌝ ∗ SortedSetSliceWithPtrs block selfPtr dqDec ss bps) ⊢
      SortedSetSliceWithPtrs block selfPtr dqDec ss bps := Carbon.sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk bps hlen)

private theorem except_bind_ok {ε α β : Type} {ma : Except ε α} {f : α → Except ε β} {b : β}
    (h : (ma >>= f) = .ok b) : ∃ a : α, ma = .ok a ∧ f a = .ok b := by
  cases ma with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem collectPointsVecsPure_acc_indep (dec : PolyDecoder) :
    ∀ (rem idx : Nat) (rn : Bool) (a1 a2 : List (List Pt)),
      (collectPointsVecsPure dec idx rem rn a1).1 = (collectPointsVecsPure dec idx rem rn a2).1
  | 0, _, _, _, _ => rfl
  | r + 1, idx, _, _, _ => by
    simp only [collectPointsVecsPure]; split <;>
      exact collectPointsVecsPure_acc_indep dec r (idx + 1) _ _ _

set_option maxHeartbeats 400000 in
/-- Parametric core proof of `polyDecoderDecodedMsgAtom` (`0x00 .. 0x804`). -/
private theorem poly_decoder_decoded_msg_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (rb0 : MachineRegs) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      stackRem prepSN compSN evalSN : Nat)
    (storageInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep_ok : ∀ ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A ((rb0.sp - 720#64) + 0x240#64) ptsPtr dqDec pts pa sa prepSN storageInv))
    (hcomp_ok : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN storageInv))
    (heval_ok : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0)
    (hst_alloc : D.A.allocStackNeed ≤ stackRem) (hst_dealloc : D.A.freeStackNeed ≤ stackRem)
    (hst_prep : prepSN ≤ stackRem) (hst_comp : compSN ≤ stackRem) (hst_eval : evalSN ≤ stackRem)
    (hx0 : rb0.x0 = selfPtr) (hx8 : rb0.x8 = sretPtr)
    (hmsg : dec.decodedMessage = .ok optMsg) (hwf : PolyDecoderWf dec)
    (hmax256 : 256 ≤ D.A.maxReq)
    (hreq : 2 * dec.ptsNeeded ≤ D.A.maxReq)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ D.A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocPhys (2 * dec.necessaryPoints k) + D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocSlots (2 * dec.necessaryPoints k) + D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen D.A.allocPhys D.A.reallocPhys (dec.necessaryPoints k) ≤
        evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund (dec.necessaryPoints k) ≤
        evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots (dec.necessaryPoints k) ≤
        evalSlotsStep)
    (hphys_pv : D.A.allocPhys 256 ≤ totalPhys)
    (hslots_pv : D.A.allocSlots 256 ≤ totalSlots)
    (hphys_out : D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) ≤ totalPhys)
    (hslots_out : D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) ≤ totalSlots)
    (hphys_full : 1 ≤ dec.ptsNeeded →
      D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) +
        16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded ≤ totalPhys)
    (hslots_full : 1 ≤ dec.ptsNeeded →
      D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) +
        interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded ≤ totalSlots)
    (hself_align : selfPtr.toNat % 8 = 0) (hsret_align : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hphys : totalPhys ≤ physAvail)
    (hslots : totalSlots ≤ slotsAvail) :
    let physFloor := physAvail - totalPhys
    let slotsFloor := slotsAvail - totalSlots
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (720 + stackRem) ∗
        (ptsToUninit sretPtr 24 ∗ PolyDecoderOwn D.A.Block selfPtr dqDec dec ∗
          D.A.Heap physAvail slotsAvail ∗ storageInv))
      (AbiPostGoal rb0 (720 + stackRem)
        (SpqrOptByteVecOwn D.A.Block sretPtr .full optMsg ∗
          PolyDecoderOwn D.A.Block selfPtr dqDec dec ∗
          D.A.Heap physFloor slotsFloor ∗ storageInv)) := by
  intro physFloor slotsFloor
  subst hx0 hx8
  have hreq_max : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ := Nat.le_trans hreq D.A.maxReq_le
  sym_stack_alloc 720
  rw [Nat.add_sub_cancel_left 720 stackRem]
  let spF := rb0.sp - 720#64
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have h720_split : ptsToUninit spF 720 =
      (ptsToUninit (rb0.sp - 720#64) 0x270 ∗ ptsToUninit (rb0.sp - 96#64) 96) := by
    dsimp only [spF]
    rw [ptsToUninit_add (by decide : 0x270 + 96 ≤ 2 ^ 64)]
    have ha : (rb0.sp - 720#64) + BitVec.ofNat 64 0x270 = rb0.sp - 96#64 := by
      rw [BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc,
        show (-720#64 : BitVec 64) + BitVec.ofNat 64 0x270 = -96#64 by decide,
        ← BitVec.sub_eq_add_neg]
    rw [ha]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗
      (StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x270 ∗
        ptsToUninit (rb0.sp - 96#64) 96 ∗ ptsToUninit rb0.x8 24 ∗
        PolyDecoderOwn D.A.Block rb0.x0 dqDec dec ∗ D.A.Heap physAvail slotsAvail ∗ storageInv))
    (by dsimp only [spF] at h720_split ⊢; rw [h720_split]; sep_perm) ?_
  refine with_polyDecoderOwn D.A.Block rb0.x0 dqDec dec (by sep_cancel; exact Entails.rfl)
    fun pad ⟨hself_bnd, h16, hpts64, hpad7⟩ => ?_
  have hrepack_dec :
      (SortedSetSliceOwn D.A.Block rb0.x0 dqDec dec.pts ∗
        ptsToU64 (rb0.x0 + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (rb0.x0 + 0x188#64) dqDec (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (rb0.x0 + 0x189#64) dqDec pad) ⊢
      PolyDecoderOwn D.A.Block rb0.x0 dqDec dec := by
    unfold PolyDecoderOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left ⟨hself_bnd, h16, hpts64, hpad7⟩ Entails.rfl
  sym_steps to 0x20
  rw [sp_sub96_sub624_eq]
  cases hcomp : dec.isComplete
  · -- `dec.isComplete = false`: allocate `points_vecs` (`256` B) and scan `0x34 .. 0x80`
    have _hven3c := hpl.ven_decoded_msg 0x3c (by decide)
    have _hven48 := hpl.ven_decoded_msg 0x48 (by decide)
    sym_steps to 0x3c
    simp only [bv_add_ofNat_add]
    sym_call D.shim_ok
    have hcs_sh := ‹CalleeSavedPreserved _ _›
    have hd_sh := d8To15_of_cs hcs_sh
    sym_steps to 0x48
    have hpure_pv : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64)).toNat ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64)).toNat ≤ D.A.maxReq ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
          (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64)).toNat ∧
        D.A.allocPhys (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64)).toNat ≤ physAvail ∧
        D.A.allocSlots (BitVec.zeroExtend 64 (BitVec.truncate 32 256#64)).toNat ≤ slotsAvail := by
      change 1 ≤ 256 ∧ 256 ≤ D.A.maxReq ∧ 8 ≤ 16 ∧ 8 ≤ 256 ∧
        D.A.allocPhys 256 ≤ physAvail ∧ D.A.allocSlots 256 ≤ slotsAvail
      exact ⟨by omega, hmax256, by omega, by omega, by omega, by omega⟩
    sym_call (D.A.alloc_ok physAvail slotsAvail)
    have hcs_al := ‹CalleeSavedPreserved _ _›
    have hd_al := (d8To15_of_cs hcs_al).trans hd_sh
    sym_branch hbr_cbz4c
    · refine reaches_pure_4th fun ⟨hpv_ne, _, _, _⟩ =>
        False.elim (hpv_ne (by simpa using hbr_cbz4c))
    · refine reaches_pure_4th fun ⟨hpv_ne, hpv_align, _, hpv_bnd⟩ => ?_
      let pvBufPtr : BitVec 64 := (fun {a b : BitVec 64} (_ : a ≠ b) => a) hpv_ne
      sym_steps to 0x80
      rw [lsr4_ofNat64 hpts64, ands_15_ofNat hpts64]
      let physAfterPv := physAvail - D.A.allocPhys 256
      let slotsAfterPv := slotsAvail - D.A.allocSlots 256
      let restDec : SepProp :=
        ptsToU64 (rb0.x0 + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (rb0.x0 + 0x188#64) dqDec 0#8 ∗
        ptsTo (rb0.x0 + 0x189#64) dqDec pad ∗ storageInv
      refine with_sortedSetWithPtrs D.A.Block rb0.x0 dqDec dec.pts
        (by sep_cancel; exact Entails.rfl)
        fun bps hbp_len => ?_
      have hbp16 : bps.length = 16 := hbp_len.trans h16
      have hnone_iff : (collectPointsVecsPure dec 0 16 false []).1 = true → optMsg = none := by
        intro hfst
        have hcol := collectPointsVecs_eq_ok dec 16 0 false [] (by omega)
        unfold PolyDecoder.decodedMessage at hmsg
        rw [h16] at hmsg
        simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hmsg
        rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
        rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
        rw [hp] at hfst hmsg; dsimp only at hfst hmsg
        subst hfst; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
        exact hmsg.symm
      simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hrepack_dec
      refine Reaches.mono_post
        (abiPostGoal_mono
          (P := D.A.Heap physFloor slotsFloor ∗
            SpqrOptByteVecOwn D.A.Block rb0.x8 .full optMsg ∗
            SortedSetSliceOwn D.A.Block rb0.x0 dqDec dec.pts ∗ restDec)
          (by dsimp only [restDec]; sep_rw [hrepack_dec]; sep_perm)) ?_
      have hp_pair60 (pvP : BitVec 64) :
          ptsTo ((rb0.sp - 720#64) + 0x60#64) .full
            (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)) ++ leBytes64 pvP) =
          (ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvP) := by
        change ptsTo ((rb0.sp - 720#64) + 0x60#64) .full (leBytes64 16#64 ++ leBytes64 pvP) = _
        rw [u64_pair_eq, bv_add_ofNat_add]
      refine reaches_frame_regs
        (by
          sep_rw [saved_regs_96_eq rb0, hp_pair60]
          dsimp only [ScanFrame, PtRefSliceOwn, restDec, physAfterPv, slotsAfterPv, spF]
          simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero,
            BitVec.add_zero, ptsToU64, ptsToU8, bv_add_ofNat_add]
          sep_perm)
        (scan_outer_from_80 D.A rb0 rb0.x0 rb0.x8 pvBufPtr dqDec dec bps
          physAfterPv slotsAfterPv physFloor slotsFloor stackRem
          restDec optMsg hpl hcode hsp0_align hsp_bound hself_align hself_bnd
          hsret_align hsret_bnd hst_dealloc hpv_ne (by dsimp only [pvBufPtr]; omega) hpv_bnd h16 hpts64 hbp16
          (by dsimp [physFloor, physAfterPv]; omega)
          (by dsimp [slotsFloor, slotsAfterPv]; omega)
          hnone_iff
          (fun hfst_f pvRefs rb_160 hpvr16 hpvr_eq hc_160 => ?_)
          16 0 false [] _ (by decide) (by decide) (Nat.zero_le _)
          (fun h => Bool.noConfusion h)
          (fun _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _),
            fun acc => collectPointsVecsPure_acc_indep dec 16 0 false [] acc⟩)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd_al⟩ rfl rfl rfl)
      have hcol := collectPointsVecs_eq_ok dec 16 0 false [] (by omega)
      obtain ⟨hge_all, hpv_list⟩ := collectPointsVecsPure_false_spec h16 16 0 [] rfl hfst_f
      have hempty_eq : dec.ptsNeeded = 0 → optMsg = some [] := by
        intro hpn0
        unfold PolyDecoder.decodedMessage at hmsg
        rw [h16] at hmsg
        simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hmsg
        rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
        rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
        rw [hp] at hfst_f hmsg; dsimp only at hfst_f hmsg; subst hfst_f
        simp only [Bool.false_eq_true, ↓reduceIte, hpn0, Nat.zero_mul,
          show ¬ (0 > USIZE_MAX) by dsimp [USIZE_MAX]; omega,
          PolyDecoder.decodedMessageLoop, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
        exact hmsg.symm
      exact init_polys16_and_out_from_160 D rb0 rb_160 rb0.x0 rb0.x8 pvBufPtr dqDec dec bps pvRefs
        physAfterPv slotsAfterPv physFloor slotsFloor stackRem
        restDec optMsg hpl hcode hsp0_align hsp_bound hsret_align hsret_bnd
        hst_alloc hst_dealloc hpv_ne hpv_bnd h16 hbp16 hpvr16 hreq
        (by dsimp [physAfterPv]; omega)
        (by dsimp [slotsAfterPv]; omega)
        (by dsimp [physFloor, physAfterPv]; omega)
        (by dsimp [slotsFloor, slotsAfterPv]; omega)
        hempty_eq hc_160
        (fun hpts_pos outBufPtr rb_224 hout_ne hout_bnd h20 h22 h23 h24 h25 h26 h29 hsp_l hd8_l => by
          unfold PolyDecoder.decodedMessage at hmsg
          rw [h16] at hmsg
          simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hmsg
          rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
          rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pointsVecs⟩
          rw [hp] at hfst_f hmsg; dsimp only at hfst_f hmsg; subst hfst_f
          have hpv_eq_exp : pointsVecs = expectedPointsVecs dec 0 16 := by
            have h2 := congrArg Prod.snd hp; dsimp only at h2
            rw [← h2, hpv_list, List.nil_append]
          have husz : ¬ (dec.ptsNeeded * 2 > USIZE_MAX) := by
            dsimp [MAX_MALLOC_REQ, USIZE_MAX] at hreq_max ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte, husz] at hmsg
          obtain ⟨⟨polysFin, outFin⟩, hloop_eq, hret_eq⟩ := except_bind_ok hmsg
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret_eq
          subst hret_eq
          let loopRest : SepProp :=
            ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full rb0.x8 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
            SavedRegs720 rb0 ∗ ptsToUninit rb0.x8 24 ∗
            D.A.Block outBufPtr (2 * dec.ptsNeeded) ∗ D.A.Block pvBufPtr 256 ∗
            (ptsToU64 (rb0.x0 + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToU8 (rb0.x0 + 0x188#64) dqDec 0#8 ∗
              ptsTo (rb0.x0 + 0x189#64) dqDec pad)
          refine reaches_frame_regs
            (by
              dsimp only [loopRest, restDec]
              rw [← emp_sepConj (ptsToUninit outBufPtr (2 * dec.ptsNeeded)),
                ← Carbon.ptsTo_nil (addr := outBufPtr) (dq := .full),
                show ptsToUninit outBufPtr (2 * dec.ptsNeeded) =
                  ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * 0)) (2 * (dec.ptsNeeded - 0)) by simp]
              sep_perm)
            (decoded_msg_main_loop D rb0 rb0.x0 pvBufPtr outBufPtr dqDec dec bps pvRefs pointsVecs
              polysFin outFin physFloor slotsFloor
              interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
              stackRem prepSN compSN evalSN storageInv loopRest _
              hpl hcode hprep_ok hcomp_ok heval_ok
              hsp0_align hsp_bound hself_bnd hpv_bnd hout_bnd
              hst_alloc hst_dealloc hst_prep hst_comp hst_eval
              h16 hwf (by omega) hreq hmax_nec hinterp_p hinterp_s heval_need_p heval_cost_p heval_cost_s
              hbp16 hpvr16
              (by rw [hpv_eq_exp, expectedPointsVecs_length])
              hpvr_eq
              (fun k hk => by
                rw [hpv_eq_exp, expectedPointsVecs_getD dec 16 0 k hk, Nat.zero_add]
                exact ⟨rfl, hge_all k (Nat.zero_le k) hk⟩)
              (fun physEnd slotsEnd rb_608 hpf hsf hpl_fin hout_fin h29_e hsp_e hd8_e => by
                have hsp58_rec := reclaim_sp58_from_40 (rb0.sp - 720#64)
                  (BitVec.ofNat 64 dec.ptsNeeded)
                have hpv_rec : PtRefSliceOwn pvBufPtr pvRefs ⊢ |==> ptsToUninit pvBufPtr 256 := by
                  simpa [hpvr16, Carbon.ptsToUninit_zero, sepConj_emp] using
                    ptRefSliceOwn_to_uninit pvRefs pvBufPtr 0 (by simpa [hpvr16] using hpv_bnd)
                have hss_own := sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps rb0.x0
                  (by omega)
                refine bupd_rest
                  (let spB := rb0.sp - 720#64
                   ptsToUninit spB 0x58 ∗ ptsToU64 (spB + 0x58#64) .full rb0.x8 ∗
                   ptsToU64 (spB + 0x60#64) .full 16#64 ∗ ptsToU64 (spB + 0x68#64) .full pvBufPtr ∗
                   ptsToU64 (spB + 0x70#64) .full 16#64 ∗
                   OptPolySliceOwn D.A.Block (spB + 0x78#64) polysFin ∗
                   ptsToU64 (spB + 0x1f8#64) .full (BitVec.ofNat 64 outFin.length) ∗
                   ptsToU64 (spB + 0x200#64) .full outBufPtr ∗
                   ptsToU64 (spB + 0x208#64) .full (BitVec.ofNat 64 outFin.length) ∗
                   ptsToUninit (spB + 0x210#64) 0x60 ∗ SavedRegs720 rb0 ∗
                   StackBelow spB stackRem ∗ ptsToUninit rb0.x8 24 ∗
                   ptsTo outBufPtr .full outFin ∗ D.A.Block outBufPtr outFin.length ∗
                   ptsToUninit pvBufPtr 256 ∗ D.A.Block pvBufPtr 256 ∗ D.A.Heap physEnd slotsEnd ∗
                   (SortedSetSliceOwn D.A.Block rb0.x0 dqDec dec.pts ∗ restDec))
                  (by
                    dsimp only [loopRest, restDec]
                    rw [← hout_fin]
                    sep_rw [hss_own, hsp58_rec, hpv_rec]
                    exact Entails.trans (by sep_perm) (bupd_intro _))
                  (exit_some_from_608 D.A rb0 rb_608 rb0.x8 pvBufPtr outBufPtr polysFin outFin
                    physEnd slotsEnd physFloor slotsFloor stackRem
                    (SortedSetSliceOwn D.A.Block rb0.x0 dqDec dec.pts ∗ restDec)
                    hpl hcode hsp0_align hsp_bound hsret_align hsret_bnd
                    hst_dealloc hpv_ne hpl_fin (by omega)
                    (by dsimp [MAX_MALLOC_REQ] at hreq_max; omega)
                    hout_ne (by rw [hout_fin]; exact hout_bnd) hpf hsf h29_e hsp_e hd8_e))
              (dec.ptsNeeded - 1) 0 (List.replicate 16 none) []
              (physAfterPv - D.A.allocPhys (2 * dec.ptsNeeded))
              (slotsAfterPv - D.A.allocSlots (2 * dec.ptsNeeded))
              rb_224 (by omega) rfl (by simp)
              (fun k _ p hp => by
                rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hp
                split at hp <;> simp at hp)
              (by rwa [show dec.ptsNeeded - 1 + 1 = dec.ptsNeeded by omega])
              (by
                have hfl : ((List.replicate 16 (none : Option Poly)).filter Option.isNone).length = 16 := by
                  decide
                have hf := hphys_full hpts_pos
                rw [hfl, show dec.ptsNeeded - 1 + 1 = dec.ptsNeeded by omega]
                dsimp [physFloor, physAfterPv]; omega)
              (by
                have hfl : ((List.replicate 16 (none : Option Poly)).filter Option.isNone).length = 16 := by
                  decide
                have hf := hslots_full hpts_pos
                rw [hfl, show dec.ptsNeeded - 1 + 1 = dec.ptsNeeded by omega]
                dsimp [slotsFloor, slotsAfterPv]; omega)
              h20 h22 h23 h24 h25 h26 h29 hsp_l hd8_l))
  · -- `dec.isComplete = true`: immediate `None` return (`0x00 .. 0x30 -> 0x140 .. 0x15c`)
    have hopt_none : optMsg = none := by
      unfold PolyDecoder.decodedMessage at hmsg
      simp only [hcomp, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
      exact hmsg.symm
    subst hopt_none
    rw [show (24 : Nat) = 8 + 16 from rfl,
      ptsToUninit_add (addr := rb0.x8) (m := 8) (n := 16) (by decide)]
    sym_steps to 0x140
    simp only [hcomp, ↓reduceIte] at hrepack_dec
    have hhm := D.A.Heap_mono (pa := physAvail) (pa' := physFloor)
      (sa := slotsAvail) (sa' := slotsFloor)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h140 : ∀ (rb_140 : MachineRegs),
        rb_140.sp = rb0.sp - 720#64 → d8To15 rb_140 = d8To15 rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x140)
          (ctx ∗ regsOwn rb_140 ∗
            (ptsTo rb0.x8 .full (leBytes64 (-1#64)) ∗
              ptsToUninit (rb0.x8 + 8#64) 16 ∗
              SortedSetSliceOwn D.A.Block rb0.x0 dqDec dec.pts ∗
              ptsToU64 (rb0.x0 + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToU8 (rb0.x0 + 0x188#64) dqDec 1#8 ∗
              ptsTo (rb0.x0 + 0x189#64) dqDec pad ∗
              StackBelow (rb0.sp - 720#64) stackRem ∗
              ptsToUninit (rb0.sp - 720#64) 0x270 ∗
              SavedRegs720 rb0 ∗
              D.A.Heap physAvail slotsAvail ∗ storageInv))
          (AbiPostGoal rb0 (720 + stackRem)
            (SpqrOptByteVecOwn D.A.Block rb0.x8 .full none ∗
              PolyDecoderOwn D.A.Block rb0.x0 dqDec dec ∗
              D.A.Heap physFloor slotsFloor ∗ storageInv)) := by
      intro rb_140 hsp140 hd8_140
      refine Reaches.mono_pre
        (P' := ptsToUninit (rb0.x8 + 8#64) 16 ∗
          (ctx ∗ regsOwn rb_140 ∗
            (ptsTo rb0.x8 .full (leBytes64 (-1#64)) ∗
              SortedSetSliceOwn D.A.Block rb0.x0 dqDec dec.pts ∗
              ptsToU64 (rb0.x0 + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToU8 (rb0.x0 + 0x188#64) dqDec 1#8 ∗
              ptsTo (rb0.x0 + 0x189#64) dqDec pad ∗
              StackBelow (rb0.sp - 720#64) stackRem ∗
              ptsToUninit (rb0.sp - 720#64) 0x270 ∗
              SavedRegs720 rb0 ∗
              D.A.Heap physAvail slotsAvail ∗ storageInv)))
        (by sep_perm) ?_
      refine Reaches.materialize_uninit (rb0.x8 + 8#64) 16 fun tailBs htail16 => ?_
      have hpack_none :
          (ptsTo rb0.x8 .full (leBytes64 (-1#64)) ∗ ptsTo (rb0.x8 + 8#64) .full tailBs) ⊢
          SpqrOptByteVecOwn D.A.Block rb0.x8 .full none := by
        unfold SpqrOptByteVecOwn vecNoneNicheWord ptsToU64
        refine Entails.trans ?_ (sepExists_intro _ tailBs)
        exact pure_sepConj_intro_left ⟨hsret_bnd, htail16⟩ Entails.rfl
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rb_140 ∗
          (ptsToUninit (rb0.sp - 720#64) 0x270 ∗ SavedRegs720 rb0 ∗
            StackBelow (rb0.sp - 720#64) stackRem ∗
            (SpqrOptByteVecOwn D.A.Block rb0.x8 .full none ∗
              PolyDecoderOwn D.A.Block rb0.x0 dqDec dec ∗
              D.A.Heap physFloor slotsFloor ∗ storageInv)))
        (by sep_rw [hpack_none, hhm, hrepack_dec]; sep_perm)
        (epilogue_from_140 rb0 rb_140 stackRem _ _ hcode hsp0_align hsp_bound hsp140 hd8_140 (bupd_intro _))
    refine reaches_frame_regs
      (by sep_rw [saved_regs_96_eq rb0]; sep_perm)
      (h140 _ rfl rfl)

/-! ## 3. Exported `Ready`, Unified, & `OnceInv` `AbiCallOk` Contracts -/

private theorem comp_once_adapter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : SpqrPolyDecodedMsgPlacement pl)
    (hctx : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (workPtr ptsPtr : BitVec 64) (dqDec : Dfrac) (pts : List Pt) (k : Nat) (hk : k < pts.length)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64
      hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
      (compStepAbiSpec workPtr ptsPtr dqDec pts k (304 + hwcapStackNeed)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)) := by
  have hraw := poly_lagrange_comp_atom_ok hpl.interp hctx
    workPtr ptsPtr dqDec (polyLagrangePrepVal pts) pts k
    lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [compStepAbiSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4⟩ => ?_
  apply exec_abi_call_norm (R := emp) (304 + hwcapStackNeed) hraw hsp (Nat.le_refl _)
  · dsimp only [PolyInterp.polyLagrangeCompOnceInvSpec]
    rw [polyLagrangePrepVal_length]
    have hp6 : rb.x0 = workPtr ∧ rb.x1 = BitVec.ofNat 64 (pts.length + 1) ∧ rb.x2 = ptsPtr ∧
        rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 k ∧ k < pts.length :=
      ⟨hx0, hx1, hx2, hx3, hx4, hk⟩
    exact Entails.trans
      (sepConj_mono_left _ (pure_sepConj_intro_left hp6 Entails.rfl))
      (by sep_perm)
  · intro rb' hcs
    refine finish_abi_call_post rb rb' hcs ?_
    dsimp only [PolyInterp.polyLagrangeCompOnceInvSpec]
    sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm

private theorem eval_ready_adapter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl)
    (coeffsPtr : BitVec 64) (p : Poly) (x : GF16) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
      (evalStepAbiSpec D.A coeffsPtr p x pa sa
        (256 + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed)
        (SpqrCpuStorageHwReady pl)) :=
  poly_compute_at_ready_unified_atom_ok D.A D.shim_ok coeffsPtr .full p x pa sa hpl.eval hctx

private theorem eval_once_adapter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl)
    (coeffsPtr : BitVec 64) (p : Poly) (x : GF16) (pa sa : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64
      hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
      (evalStepAbiSpec D.A coeffsPtr p x pa sa
        (272 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)) := by
  have hraw := poly_compute_at_unified_atom_ok D.A D.shim_ok coeffsPtr .full p x pa sa
    lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl.eval hctx hcpu
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [evalStepAbiSpec]
  refine reaches_pure_4th fun hpure => ?_
  apply exec_abi_call_norm (R := emp)
    (272 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed) hraw hsp (Nat.le_refl _)
  · dsimp only [polyComputeAtOnceInvUnifiedSpec]
    exact Entails.trans
      (sepConj_mono_left _ (pure_sepConj_intro_left hpure Entails.rfl))
      (by sep_perm)
  · intro rb' hcs
    let rb1 : MachineRegs := { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23,
      x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
      x29 := rb.x29, sp := rb.sp }
    refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    refine pure_sepConj_intro_left hcs ?_
    dsimp only [polyComputeAtOnceInvUnifiedSpec, rb1]
    sep_rw [polyComputeAtOncePost_to_inv pl p.coefficients.length]; sep_perm

/-- Allocator-parametric atom-level `AbiCallOk` contract for `<PolyDecoder as Decoder>::decoded_message`
on `SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
theorem poly_decoder_decoded_msg_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrDecodedMsgDeps onExit pl ctx) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64
      hwcapStackNeed hwcapInv hwcapInv)
    (hmax256 : 256 ≤ D.A.maxReq)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ D.A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocPhys (2 * dec.necessaryPoints k) + D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocSlots (2 * dec.necessaryPoints k) + D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen D.A.allocPhys D.A.reallocPhys (dec.necessaryPoints k) ≤
        evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund (dec.necessaryPoints k) ≤
        evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots (dec.necessaryPoints k) ≤
        evalSlotsStep)
    (hphys_pv : D.A.allocPhys 256 ≤ totalPhys)
    (hslots_pv : D.A.allocSlots 256 ≤ totalSlots)
    (hphys_out : D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) ≤ totalPhys)
    (hslots_out : D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) ≤ totalSlots)
    (hphys_full : 1 ≤ dec.ptsNeeded →
      D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) +
        16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded ≤ totalPhys)
    (hslots_full : 1 ≤ dec.ptsNeeded →
      D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) +
        interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded ≤ totalSlots) :
    AbiCallOk onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx
      (polyDecoderDecodedMsgOnceInvUnifiedSpec D.A selfPtr sretPtr dqDec dec optMsg
        physAvail slotsAvail totalPhys totalSlots lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  rcases unpack_decoded_msg_ctx hctx with ⟨hcode, hctx_interp, hctx_eval⟩
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [polyDecoderDecodedMsgOnceInvUnifiedSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hx8, hmsg, hwf, hreq, hself_al, hsret_al, hsret_bnd, hphys, hslots⟩ => ?_
  let stackRem := 464 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed
  rw [show 1184 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed =
    720 + stackRem by omega]
  exact poly_decoder_decoded_msg_core D rb0 selfPtr sretPtr dqDec dec optMsg
    physAvail slotsAvail totalPhys totalSlots
    interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
    stackRem (464 + D.A.allocStackNeed + hwcapStackNeed) (304 + hwcapStackNeed)
    (272 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed)
    (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)
    hpl hcode
    (fun ptsPtr pts pa sa =>
      poly_lagrange_prep_raw_unified_atom_ok D.A D.shim_ok D.memset_ok hpl.interp hctx_interp
        ((rb0.sp - 720#64) + 0x240#64) ptsPtr dqDec pts pa sa
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
    (fun workPtr ptsPtr pts k hk =>
      comp_once_adapter hpl hctx_interp workPtr ptsPtr dqDec pts k hk
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
    (fun coeffsPtr p x pa sa =>
      eval_once_adapter D hpl hctx_eval coeffsPtr p x pa sa
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
    hsp0 (by omega) (by omega) (by omega) (by omega) (by omega)
    hx0 hx8 hmsg hwf hmax256 hreq hmax_nec hinterp_p hinterp_s
    heval_need_p heval_cost_p heval_cost_s
    hphys_pv hslots_pv hphys_out hslots_out hphys_full hslots_full
    hself_al hsret_al hsret_bnd hphys hslots

private theorem nec_le_ptsNeeded_core {dec : PolyDecoder} {k : Nat} (h1 : 1 ≤ dec.ptsNeeded) :
    dec.necessaryPoints k ≤ dec.ptsNeeded := by
  dsimp [PolyDecoder.necessaryPoints]; split <;> omega

/-- Fast-path atom-level `AbiCallOk` contract for `<PolyDecoder as Decoder>::decoded_message`
when `use_accelerated::STORAGE` is in `SpqrCpuStorageHwReady pl`. -/
theorem poly_decoder_decoded_msg_ready_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx
      (polyDecoderDecodedMsgReadySpec m selfPtr sretPtr dqDec dec optMsg
        physAvail slotsAvail allocSN deallocSN reallocSN) := by
  let D := SpqrDecodedMsgDeps.ofPolyExtDeps hdeps
  rcases unpack_decoded_msg_ctx hctx with ⟨hcode, hctx_interp, hctx_eval⟩
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [polyDecoderDecodedMsgReadySpec]
  refine reaches_pure_4th
    fun ⟨hx0, hx8, hmsg, hwf, hreq, hself_al, hsret_al, hsret_bnd, hphys, hslots⟩ => ?_
  let stackRem := 336 + allocSN + reallocSN + deallocSN
  rw [show 1056 + allocSN + reallocSN + deallocSN = 720 + stackRem by omega]
  have hmc256 := mallocPhysCost_le_add 256
  have hms256 := mallocSlotsCost_le_32 256
  have hmc_pn := mallocPhysCost_le_add (2 * dec.ptsNeeded)
  have hms_pn := mallocSlotsCost_le_32 (2 * dec.ptsNeeded)
  exact poly_decoder_decoded_msg_core D rb0 selfPtr sretPtr dqDec dec optMsg
    physAvail slotsAvail (decodedMsgPhysNeed dec.ptsNeeded) (decodedMsgSlotsNeed dec.ptsNeeded)
    (3244036 + 6 * dec.ptsNeeded) 96 (3244032 + 2 * dec.ptsNeeded) 1081344 68
    stackRem (336 + allocSN) 240 (256 + allocSN + reallocSN + deallocSN)
    (SpqrCpuStorageHwReady pl) hpl hcode
    (fun ptsPtr pts pa sa =>
      poly_lagrange_prep_raw_ready_unified_atom_ok D.A D.shim_ok D.memset_ok hpl.interp hctx_interp
        ((rb0.sp - 720#64) + 0x240#64) ptsPtr dqDec pts pa sa)
    (fun workPtr ptsPtr pts k hk => by
      have hraw := poly_lagrange_comp_ready_atom_ok (onExit := onExit) hpl.interp hctx_interp
        workPtr ptsPtr dqDec (polyLagrangePrepVal pts) pts k
      apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [compStepAbiSpec]
      refine reaches_pure_4th fun ⟨hx0', hx1', hx2', hx3', hx4'⟩ => ?_
      apply exec_abi_call_norm (R := emp) 240 hraw hsp (Nat.le_refl _)
      · dsimp only [PolyInterp.polyLagrangeCompReadySpec]
        rw [polyLagrangePrepVal_length]
        have hp6 : rb.x0 = workPtr ∧ rb.x1 = BitVec.ofNat 64 (pts.length + 1) ∧ rb.x2 = ptsPtr ∧
            rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 k ∧ k < pts.length :=
          ⟨hx0', hx1', hx2', hx3', hx4', hk⟩
        exact Entails.trans
          (sepConj_mono_left _ (pure_sepConj_intro_left hp6 Entails.rfl))
          (by sep_perm)
      · intro rb' hcs
        refine finish_abi_call_post rb rb' hcs ?_
        dsimp only [PolyInterp.polyLagrangeCompReadySpec]; sep_perm)
    (fun coeffsPtr p x pa sa =>
      eval_ready_adapter D hpl hctx_eval coeffsPtr p x pa sa)
    hsp0
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]; omega)
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]; omega)
    (by omega) (by omega) (by omega)
    hx0 hx8 hmsg hwf
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng, MAX_MALLOC_REQ]; decide)
    hreq
    (fun k _ => by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, PolyDecoder.necessaryPoints, MAX_MALLOC_REQ] at hreq ⊢; split <;> omega)
    (fun k _ hnec1 => by
      have hpn1 : 1 ≤ dec.ptsNeeded := by
        dsimp [PolyDecoder.necessaryPoints] at hnec1; split at hnec1 <;> omega
      have hle := nec_le_ptsNeeded_core (k := k) hpn1
      have h1 := mallocPhysCost_le_add (2 * dec.necessaryPoints k)
      have h2 := mallocPhysCost_le_add (2 * (dec.necessaryPoints k + 1))
      dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
      omega)
    (fun k _ _ => by
      have h1 := mallocSlotsCost_le_32 (2 * dec.necessaryPoints k)
      have h2 := mallocSlotsCost_le_32 (2 * (dec.necessaryPoints k + 1))
      dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
      omega)
    (fun k _ => by
      dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
      rw [polyComputeAtPhysNeedGen_malloc]
      have h1 := polyComputeAtPhysNeed_le_add (dec.necessaryPoints k)
      have hle : dec.necessaryPoints k ≤ dec.ptsNeeded := by
        by_cases h0 : dec.ptsNeeded = 0
        · dsimp [PolyDecoder.necessaryPoints]; rw [h0]; simp
        · exact nec_le_ptsNeeded_core (by omega)
      omega)
    (fun k _ => by
      dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
      rw [polyComputeAtPhysCostGen_malloc]; exact polyComputeAtPhysCost_le _)
    (fun k _ => by
      dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
      rw [polyComputeAtSlotsCostGen_malloc]; exact polyComputeAtSlotsCost_le _)
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, decodedMsgPhysNeed]; omega)
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, decodedMsgSlotsNeed]; omega)
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, decodedMsgPhysNeed]; omega)
    (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, decodedMsgSlotsNeed]; omega)
    (fun _ => by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, decodedMsgPhysNeed]; omega)
    (fun _ => by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
      AllocIface.ofMallocng, decodedMsgSlotsNeed]; omega)
    hself_al hsret_al hsret_bnd hphys hslots

/-- Fast-path symbol-level `AbiCallOk` contract for `spqrPolyDecoderDecodedMsgSym`. -/
theorem spqr_poly_decoder_decoded_msg_ready_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgReadySpec m selfPtr sretPtr dqDec dec optMsg
        physAvail slotsAvail allocSN deallocSN reallocSN) := by
  rw [hpl.sym_decoded_msg]
  exact poly_decoder_decoded_msg_ready_atom_ok m selfPtr sretPtr dqDec dec optMsg
    physAvail slotsAvail allocSN deallocSN reallocSN hpl hctx hdeps

/-- Unified atom-level `AbiCallOk` contract for `<PolyDecoder as Decoder>::decoded_message` on
`SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
theorem poly_decoder_decoded_msg_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64
      hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx
      (polyDecoderDecodedMsgOnceInvSpec m selfPtr sretPtr dqDec dec optMsg
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  let D := SpqrDecodedMsgDeps.ofPolyExtDeps hdeps
  have hmc256 := mallocPhysCost_le_add 256
  have hms256 := mallocSlotsCost_le_32 256
  have hmc_pn := mallocPhysCost_le_add (2 * dec.ptsNeeded)
  have hms_pn := mallocSlotsCost_le_32 (2 * dec.ptsNeeded)
  by_cases hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ
  · exact poly_decoder_decoded_msg_unified_atom_ok D selfPtr sretPtr dqDec dec optMsg
      physAvail slotsAvail (decodedMsgPhysNeed dec.ptsNeeded) (decodedMsgSlotsNeed dec.ptsNeeded)
      (3244036 + 6 * dec.ptsNeeded) 96 (3244032 + 2 * dec.ptsNeeded) 1081344 68
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl hctx hcpu
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng, MAX_MALLOC_REQ]; decide)
      (fun k _ => by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, PolyDecoder.necessaryPoints, MAX_MALLOC_REQ] at hreq ⊢; split <;> omega)
      (fun k _ hnec1 => by
        have hpn1 : 1 ≤ dec.ptsNeeded := by
          dsimp [PolyDecoder.necessaryPoints] at hnec1; split at hnec1 <;> omega
        have hle := nec_le_ptsNeeded_core (k := k) hpn1
        have h1 := mallocPhysCost_le_add (2 * dec.necessaryPoints k)
        have h2 := mallocPhysCost_le_add (2 * (dec.necessaryPoints k + 1))
        dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
        omega)
      (fun k _ _ => by
        have h1 := mallocSlotsCost_le_32 (2 * dec.necessaryPoints k)
        have h2 := mallocSlotsCost_le_32 (2 * (dec.necessaryPoints k + 1))
        dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
        omega)
      (fun k _ => by
        dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
        rw [polyComputeAtPhysNeedGen_malloc]
        have h1 := polyComputeAtPhysNeed_le_add (dec.necessaryPoints k)
        have hle : dec.necessaryPoints k ≤ dec.ptsNeeded := by
          by_cases h0 : dec.ptsNeeded = 0
          · dsimp [PolyDecoder.necessaryPoints]; rw [h0]; simp
          · exact nec_le_ptsNeeded_core (by omega)
        omega)
      (fun k _ => by
        dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
        rw [polyComputeAtPhysCostGen_malloc]; exact polyComputeAtPhysCost_le _)
      (fun k _ => by
        dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
        rw [polyComputeAtSlotsCostGen_malloc]; exact polyComputeAtSlotsCost_le _)
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, decodedMsgPhysNeed]; omega)
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, decodedMsgSlotsNeed]; omega)
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, decodedMsgPhysNeed]; omega)
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, decodedMsgSlotsNeed]; omega)
      (fun _ => by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, decodedMsgPhysNeed]; omega)
      (fun _ => by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface,
        AllocIface.ofMallocng, decodedMsgSlotsNeed]; omega)
  · apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [polyDecoderDecodedMsgOnceInvSpec]
    exact reaches_pure_4th fun h => False.elim (hreq h.2.2.2.2.1)

/-- Unified symbol-level `AbiCallOk` contract for `spqrPolyDecoderDecodedMsgSym` on
`SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
theorem spqr_poly_decoder_decoded_msg_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64
      hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgOnceInvSpec m selfPtr sretPtr dqDec dec optMsg
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  rw [hpl.sym_decoded_msg]
  exact poly_decoder_decoded_msg_atom_ok m selfPtr sretPtr dqDec dec optMsg
    physAvail slotsAvail allocSN deallocSN reallocSN
    lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl hctx hdeps hcpu

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsg
