/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgVDec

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
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsToU8 ptsToUninit Reaches emp sepConj_mono_left pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyDecoderDecodedMsgSym PolyDecoderOwn SpqrOptByteVecOwn)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrCpuStorageHwReady SpqrOnceStorageInv
  spqrOnceStorageInv_of_ready reaches_pure_4th exec_abi_call_norm)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyLagrangePrepAtom
  polyLagrangeCompAtom polyComputeAtAtom SpqrPolyExtDeps PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.PolyEval (SpqrPolyEvalCodeCtx
  polyComputeAtPhysNeedGen polyComputeAtPhysCostGen polyComputeAtSlotsCostGen
  polyComputeAtPhysNeedGen_malloc polyComputeAtPhysCostGen_malloc polyComputeAtSlotsCostGen_malloc
  polyComputeAtPhysCost_le polyComputeAtSlotsCost_le
  polyComputeAtOnceInvUnifiedSpec polyComputeAtOncePost_to_inv
  poly_compute_at_ready_unified_atom_ok poly_compute_at_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (SpqrPolyInterpCodeCtx polyLagrangePrepVal
  polyLagrangePrepVal_length finish_abi_call_post poly_lagrange_prep_raw_ready_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyInterp (poly_lagrange_prep_raw_unified_atom_ok
  poly_lagrange_comp_ready_atom_ok poly_lagrange_comp_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (
  SpqrPolyDecodedMsgPlacement SpqrPolyDecodedMsgCodeCtx SpqrDecodedMsgDeps
  decodedMsgPhysNeed decodedMsgSlotsNeed decodedMessage_exists_ok
  mallocPhysCost_le_add mallocSlotsCost_le_32 polyComputeAtPhysNeed_le_add)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgVDec (
  prepRawAbiSpec compStepAbiSpec evalStepAbiSpec dmCoreSpec
  poly_decoder_decoded_msg_vdec_core)

export LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (SpqrPolyDecodedMsgPlacement
  SpqrPolyDecodedMsgCodeCtx decodedMsgPhysNeed decodedMsgSlotsNeed decodedMessage_exists_ok)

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

/-! ## 2. Sub-Call Adapters & Exported `AbiCallOk` Contracts -/

private theorem unpack_decoded_msg_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl) :
    (ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl) ∧
    (ctx ⊢ SpqrPolyInterpCodeCtx pl) ∧
    (ctx ⊢ SpqrPolyEvalCodeCtx pl) :=
  ⟨Entails.trans hctx (by unfold SpqrPolyDecodedMsgCodeCtx; sep_cancel),
   Entails.trans hctx (by unfold SpqrPolyDecodedMsgCodeCtx; sep_cancel),
   Entails.trans hctx (by unfold SpqrPolyDecodedMsgCodeCtx; sep_cancel)⟩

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
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, _⟩ => ?_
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

private theorem nec_le_ptsNeeded_core {dec : PolyDecoder} {k : Nat} (h1 : 1 ≤ dec.ptsNeeded) :
    dec.necessaryPoints k ≤ dec.ptsNeeded := by
  dsimp [PolyDecoder.necessaryPoints]; split <;> omega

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
  let mcs := 464 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed
  have hcore := poly_decoder_decoded_msg_vdec_core D selfPtr sretPtr dqDec dec optMsg
    physAvail slotsAvail totalPhys totalSlots
    interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
    mcs (464 + D.A.allocStackNeed + hwcapStackNeed) (304 + hwcapStackNeed)
    (272 + hwcapStackNeed + D.A.allocStackNeed + D.A.reallocStackNeed + D.A.freeStackNeed)
    (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)
    hpl hcode
    (fun outPtr ptsPtr pts pa sa =>
      poly_lagrange_prep_raw_unified_atom_ok D.A D.shim_ok D.memset_ok hpl.interp hctx_interp
        outPtr ptsPtr dqDec pts pa sa lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
    (fun workPtr ptsPtr pts k hk =>
      comp_once_adapter hpl hctx_interp workPtr ptsPtr dqDec pts k hk
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
    (fun coeffsPtr p x pa sa =>
      eval_once_adapter D hpl hctx_eval coeffsPtr p x pa sa
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hmax256 hmax_nec hinterp_p hinterp_s heval_need_p heval_cost_p heval_cost_s
    hphys_pv hslots_pv hphys_out hslots_out hphys_full hslots_full
  have hspec : polyDecoderDecodedMsgOnceInvUnifiedSpec D.A selfPtr sretPtr dqDec dec optMsg
      physAvail slotsAvail totalPhys totalSlots lseAddr dqLse lseFlag hwcapStackNeed hwcapInv =
      dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv) := by
    dsimp only [polyDecoderDecodedMsgOnceInvUnifiedSpec, dmCoreSpec, mcs]
    congr 1; omega
  rw [hspec]; exact hcore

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
  have hmc256 := mallocPhysCost_le_add 256
  have hms256 := mallocSlotsCost_le_32 256
  have hmc_pn := mallocPhysCost_le_add (2 * dec.ptsNeeded)
  have hms_pn := mallocSlotsCost_le_32 (2 * dec.ptsNeeded)
  by_cases hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ
  · let mcs := 336 + allocSN + reallocSN + deallocSN
    have hcore := poly_decoder_decoded_msg_vdec_core D selfPtr sretPtr dqDec dec optMsg
      physAvail slotsAvail (decodedMsgPhysNeed dec.ptsNeeded) (decodedMsgSlotsNeed dec.ptsNeeded)
      (3244036 + 6 * dec.ptsNeeded) 96 (3244032 + 2 * dec.ptsNeeded) 1081344 68
      mcs (336 + allocSN) 240 (256 + allocSN + reallocSN + deallocSN)
      (SpqrCpuStorageHwReady pl) hpl hcode
      (fun outPtr ptsPtr pts pa sa =>
        poly_lagrange_prep_raw_ready_unified_atom_ok D.A D.shim_ok D.memset_ok hpl.interp hctx_interp
          outPtr ptsPtr dqDec pts pa sa)
      (fun workPtr ptsPtr pts k hk => by
        have hraw := poly_lagrange_comp_ready_atom_ok (onExit := onExit) hpl.interp hctx_interp
          workPtr ptsPtr dqDec (polyLagrangePrepVal pts) pts k
        apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [compStepAbiSpec]
        refine reaches_pure_4th fun ⟨hx0', hx1', hx2', hx3', hx4', _⟩ => ?_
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
      (fun coeffsPtr p x pa sa => eval_ready_adapter D hpl hctx_eval coeffsPtr p x pa sa)
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng, mcs]; omega)
      (by dsimp [D, SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng, mcs]; omega)
      (by omega) (by omega) (by omega)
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
    have hspec : polyDecoderDecodedMsgReadySpec m selfPtr sretPtr dqDec dec optMsg
        physAvail slotsAvail allocSN deallocSN reallocSN =
        dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail
          (decodedMsgPhysNeed dec.ptsNeeded) (decodedMsgSlotsNeed dec.ptsNeeded) mcs
          (SpqrCpuStorageHwReady pl) := by
      dsimp only [polyDecoderDecodedMsgReadySpec, dmCoreSpec, D,
        SpqrDecodedMsgDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng, mcs]
      congr 1; omega
    rw [hspec]; exact hcore
  · apply AbiCallOk.of_exact_stack; intro rb0 _; dsimp only [polyDecoderDecodedMsgReadySpec]
    exact reaches_pure_4th fun h => False.elim (hreq h.2.2.2.2.1)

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
