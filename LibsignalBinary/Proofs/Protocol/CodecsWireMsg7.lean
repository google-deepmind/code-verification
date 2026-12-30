/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c

/-!
# `P035` (`SignalMessage::try_from`) Top-Level Contracts (`Protocol.CodecsWireMsg7`)

Defines `signalMessageTryFromSym`, `signalMessageTryFromFullSpec`, and `signalMessageTryFromSpec`
and proves the `0-sorry` atom and symbol contracts by instantiating the whole-function ProofLib V5
seam `CodecsWireMsg7c.signal_message_try_from_v5_core_ok` over `ProtoDeser4LoopIface.ofStandard`
in [LibsignalBinary](../../../README.md) — Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails Reaches SepPersistent SepProp StackBelow
  ptsTo ptsToUninit regsOwn sepExists sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (emptyProtoSignalMessage protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (SignalMessageOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  RdlReallocShrinkOk
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmProtoFieldsOwn smPostPhys smPostSlots smStepPhys smStepSlots
  smSubStackNeed smTryFromPhysNeed smTryFromSlotsNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (SmProtoFieldsL smTryFromAtom)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface standardDeser4Ops
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c (signal_message_try_from_v5_core_ok)

/-! ## 1. Re-Exports & `rfl`-Identical `SignalMessage::try_from` Specifications -/

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  rdlReallocShrinkBudgetSpec rdlReallocShrinkBudgetSpec_frameX16
  rdlReallocShrinkBudgetSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  RdlReallocShrinkOk rdlReallocShrinkOk_of_allocGrow
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smTryFromPhysNeed smTryFromSlotsNeed smTryFromStackNeed
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (DecodeVarintSlowOk)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (smTryFromAtom)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedSliceBudgetSpec vecIntoBoxedSliceBudgetSpec_frameX16
  vecIntoBoxedSliceBudgetSpec_frameX30
  vec_into_boxed_slice_budget_atom_ok vec_into_boxed_slice_budget_sym_ok
)

@[expose] def signalMessageTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

/-- Full `SignalMessage::try_from(slice @ x0/x1, sret @ x8 : 120 B)` specification preserving
`sm.addresses` (`rfl`-identical to `CodecsPksm1.signalMessageTryFromSpec`). -/
@[expose] def signalMessageTryFromFullSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames signalMessageTryFromFullSpec

/-- Address-free `SignalMessage::try_from` specification (`rfl`-identical to
`Cli.ExtDepsProtocol1.signalMessageTryFromSpec`). -/
@[expose] def signalMessageTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm none
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames signalMessageTryFromSpec

/-! ## 2. Standard-Budget `P035` Machine Verification (`0-sorry`) -/

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

theorem signal_message_try_from_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx
      (signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  by_cases hpre : bs.length < 2 ^ 32 ∧ smTryFromPhysNeed bs.length ≤ physAvail ∧ smTryFromSlotsNeed bs.length ≤ slotsAvail
  · rcases hpre with ⟨hbs32, hphys, hslots⟩
    let physOut := physAvail - smTryFromPhysNeed bs.length
    let slotsOut := slotsAvail - smTryFromSlotsNeed bs.length
    let okP := smPostPhys bs.length + physOut
    let okS := smPostSlots + slotsOut
    let L := ProtoDeser4LoopIface.ofStandard m bs.length (smSubStackNeed m)
      okP okS (Nat.le_refl _) prost hslow
    have hpa_post : smPostPhys bs.length + physOut ≤ physAvail := by
      dsimp only [physOut]; unfold smTryFromPhysNeed at hphys ⊢; omega
    have hsa_post : smPostSlots + slotsOut ≤ slotsAvail := by
      dsimp only [slotsOut]; unfold smTryFromSlotsNeed at hslots ⊢; omega
    have hv5 := signal_message_try_from_v5_core_ok m L sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physOut slotsOut True (Nat.le_refl _) hbs32
      hpa_post hsa_post (Nat.le_refl _) (Nat.le_refl _)
      (by dsimp only [okP]; omega) (by dsimp only [okS]; omega)
      (fun h10 ab0 => by
        have hpa_loop : (bs.length - 9) * smStepPhys bs.length + okP ≤ physAvail := by
          have hm1 : (bs.length - 9) * smStepPhys bs.length ≤ bs.length * smStepPhys bs.length :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [okP, physOut] at *; unfold smTryFromPhysNeed at hphys ⊢; omega
        have hsa_loop : (bs.length - 9) * smStepSlots + okS ≤ slotsAvail := by
          have hm1 : (bs.length - 9) * smStepSlots ≤ bs.length * smStepSlots :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [okS, slotsOut] at *; unfold smTryFromSlotsNeed at hslots ⊢; omega
        refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
        refine pure_sepConj_intro_left ⟨hpa_loop, hsa_loop⟩ ?_
        dsimp only [SmProtoFieldsL, SmProtoFieldsOwn, L, ProtoDeser4LoopIface.ofStandard,
          AutoArm64W1S6DeserDefs.ProtoDeser4LoopLaws.toIface, standardDeser4Ops]
        sep_frame)
      hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm wire hshrink hlog_align hlog_bnd
    refine AbiCallOk.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => by exact Entails.rfl) hv5
    dsimp only [signalMessageTryFromFullSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, trivial, h4, h5, h6, h7⟩ Entails.rfl
  · rw [AbiCallOk.def_iff]; intro rb cap _ _
    dsimp only [signalMessageTryFromFullSpec]
    have hp : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          smTryFromPhysNeed bs.length ≤ physAvail ∧ smTryFromSlotsNeed bs.length ≤ slotsAvail⌝ ∗
         ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)) =
        (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          smTryFromPhysNeed bs.length ≤ physAvail ∧ smTryFromSlotsNeed bs.length ≤ slotsAvail⌝ ∗
         (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)) := by sep_perm
    rw [hp]
    exact Reaches.pure_left fun h => False.elim (hpre ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)

theorem signal_message_try_from_full_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  rw [show pl.symAddr signalMessageTryFromSym = pl.atomAddr smTryFromAtom.id from hpl.sym_53]
  exact signal_message_try_from_full_atom_ok m wire prost sretPtr slicePtr dqSlice bs
    physAvail slotsAvail hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm
    hslow hshrink hlog_align hlog_bnd

theorem signal_message_try_from_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hno_addr : ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
      (smTryFromStackNeed m))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (signal_message_try_from_full_atom_ok m wire prost sretPtr slicePtr dqSlice bs
      physAvail slotsAvail hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm
      hslow hshrink hlog_align hlog_bnd)
  dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromSpec]
  refine sepExists_mono fun pa => sepExists_mono fun sa => ?_
  cases htry : SignalMessage.tryFrom protoSignalCodec bs with
  | error _ => exact Entails.rfl
  | ok sm => dsimp only; rw [hno_addr sm htry]; exact Entails.rfl

theorem signal_message_try_from_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hno_addr : ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  rw [show pl.symAddr signalMessageTryFromSym = pl.atomAddr smTryFromAtom.id from hpl.sym_53]
  exact signal_message_try_from_atom_ok m wire prost sretPtr slicePtr dqSlice bs
    physAvail slotsAvail hno_addr hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm
    hslow hshrink hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7
