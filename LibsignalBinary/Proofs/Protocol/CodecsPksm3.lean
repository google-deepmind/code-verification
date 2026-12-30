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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2c
import LibsignalBinary.Proofs.Protocol.CodecsPksm3b
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs

/-!
# `P028` (`PreKeySignalMessage::try_from`) Top-Level Contracts (`Protocol.CodecsPksm3`)

Defines the standard-budget heap/stack need helpers and proves the `0-sorry` parameterized
(`pksm_try_from_atom_ok`, `pksm_try_from_sym_ok`) and wired (`pksm_try_from_wired_atom_ok`,
`pksm_try_from_wired_sym_ok`) contracts by instantiating the whole-function ProofLib V5 seam
`CodecsPksm3b.pksm_try_from_v5_core_ok` over `ProtoDeser4LoopIface.ofStandard` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk Reaches StackBelow
  regsOwn ptsTo ptsToUninit sepExists sepExists_intro sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (emptyProto)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolAllocDropCtx ProtocolMergedRoCtx maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx ProtocolCodecsCoreNoTryFromCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smStepPhys smStepSlots smPostPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (DecodeVarintSlowOk RdlReallocShrinkOk
  smTryFromPhysNeed smTryFromSlotsNeed smTryFromStackNeed signalMessageTryFromFullSpec
  signal_message_try_from_full_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom signalMessageTryFromSym
  pksmTryFromSym PreKeySignalMessageOptOwn signalMessageTryFromSpec pksmTryFromSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (pksmPostPhys pksmPostSlots pksmLocalPhysNeed
  pksmLocalSlotsNeed pksmSubStackNeed pksmTryFromStackNeed bytesMergeStepPhys_mono
  pksmStepPhys_mono PksmProtoFieldsOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (PksmProtoFieldsL)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3b (pksm_try_from_v5_core_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (ProtoDeser4LoopIface standardDeser4Ops)

attribute [local irreducible] PreKeySignalMessageOptOwn pksmSubStackNeed pksmTryFromStackNeed

/-! ## 1. `P028` Heap/Stack Budgets & Monotonicity -/

@[expose] def pksmTryFromPhysNeed (bsLen smPhys : Nat) : Nat := pksmLocalPhysNeed bsLen + smPhys
@[expose] def pksmTryFromSlotsNeed (bsLen smSlots : Nat) : Nat := pksmLocalSlotsNeed bsLen + smSlots
@[expose] def pksmTryFromWiredPhysNeed (bsLen : Nat) : Nat := pksmTryFromPhysNeed bsLen (smTryFromPhysNeed bsLen)
@[expose] def pksmTryFromWiredSlotsNeed (bsLen : Nat) : Nat := pksmTryFromSlotsNeed bsLen (smTryFromSlotsNeed bsLen)
@[expose] def pksmTryFromWiredStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat := pksmTryFromStackNeed m (smTryFromStackNeed m)

theorem smTryFromPhysNeed_mono {a b : Nat} (hle : a ≤ b) : smTryFromPhysNeed a ≤ smTryFromPhysNeed b := by
  unfold smTryFromPhysNeed smPostPhys
  have h1 := Nat.mul_le_mul hle (pksmStepPhys_mono hle); have h2 := bytesMergeStepPhys_mono hle; omega

theorem smTryFromSlotsNeed_mono {a b : Nat} (hle : a ≤ b) : smTryFromSlotsNeed a ≤ smTryFromSlotsNeed b := by
  unfold smTryFromSlotsNeed; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _

/-! ## 2. Standard-Budget `P028` Machine Verification (`0-sorry`) -/

private theorem pksm_try_from_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail smPhys smSlots smStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail (pksmTryFromPhysNeed bs.length smPhys)
        (pksmTryFromSlotsNeed bs.length smSlots) (pksmTryFromStackNeed m smStack)) := by
  by_cases hpre : bs.length < 2 ^ 32 ∧ pksmTryFromPhysNeed bs.length smPhys ≤ physAvail ∧ pksmTryFromSlotsNeed bs.length smSlots ≤ slotsAvail
  · rcases hpre with ⟨hbs32, hphys, hslots⟩
    let physOut := physAvail - pksmTryFromPhysNeed bs.length smPhys
    let slotsOut := slotsAvail - pksmTryFromSlotsNeed bs.length smSlots
    let okP := physOut + smPhys + pksmPostPhys bs.length
    let okS := slotsOut + smSlots + pksmPostSlots
    let L := ProtoDeser4LoopIface.ofStandard m bs.length (pksmSubStackNeed m smStack)
      okP okS (by unfold pksmSubStackNeed; exact Nat.le_max_left _ _) prost hslow
    have hpa_post : physOut + smPhys + pksmPostPhys bs.length ≤ physAvail := by
      dsimp only [physOut]; unfold pksmTryFromPhysNeed pksmLocalPhysNeed at hphys ⊢; omega
    have hsa_post : slotsOut + smSlots + pksmPostSlots ≤ slotsAvail := by
      dsimp only [slotsOut]; unfold pksmTryFromSlotsNeed pksmLocalSlotsNeed at hslots ⊢; omega
    have hv5 := pksm_try_from_v5_core_ok m L sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physOut slotsOut True (Nat.le_refl _) hbs32
      hpa_post hsa_post (Nat.le_refl _) (Nat.le_refl _)
      (by dsimp only [okP]; omega) (by dsimp only [okS]; omega)
      (fun h2 ab0 => by
        have hpa_loop : (bs.length - 1) * smStepPhys bs.length + okP ≤ physAvail := by
          have hm1 : (bs.length - 1) * smStepPhys bs.length ≤ bs.length * smStepPhys bs.length :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [okP, physOut] at *; unfold pksmTryFromPhysNeed pksmLocalPhysNeed at hphys ⊢; omega
        have hsa_loop : (bs.length - 1) * smStepSlots + okS ≤ slotsAvail := by
          have hm1 : (bs.length - 1) * smStepSlots ≤ bs.length * smStepSlots :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [okS, slotsOut] at *; unfold pksmTryFromSlotsNeed pksmLocalSlotsNeed at hslots ⊢; omega
        refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
        refine pure_sepConj_intro_left ⟨hpa_loop, hsa_loop⟩ ?_
        dsimp only [PksmProtoFieldsL, PksmProtoFieldsOwn, L, ProtoDeser4LoopIface.ofStandard,
          AutoArm64W1S6DeserDefs.ProtoDeser4LoopLaws.toIface, standardDeser4Ops]
        sep_frame)
      hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm wire hshrink hsm_ok hlog_align hlog_bnd
    refine AbiCallOk.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => by exact Entails.rfl) hv5
    dsimp only [pksmTryFromSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, trivial, h4, h5, h6, h7⟩ Entails.rfl
  · rw [AbiCallOk.def_iff]; intro rb cap _ _
    dsimp only [pksmTryFromSpec]
    have hp : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          pksmTryFromPhysNeed bs.length smPhys ≤ physAvail ∧ pksmTryFromSlotsNeed bs.length smSlots ≤ slotsAvail⌝ ∗
         ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)) =
        (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          pksmTryFromPhysNeed bs.length smPhys ≤ physAvail ∧ pksmTryFromSlotsNeed bs.length smSlots ≤ slotsAvail⌝ ∗
         (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)) := by sep_perm
    rw [hp]
    exact Reaches.pure_left fun h => False.elim (hpre ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)

theorem pksm_try_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail smPhys smSlots smStack physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hphys : pksmTryFromPhysNeed bs.length smPhys ≤ physNeed := by omega) (hslots : pksmTryFromSlotsNeed bs.length smSlots ≤ slotsNeed := by omega)
    (hstk : pksmTryFromStackNeed m smStack ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq hstk (fun _ => ?_) (fun _ _ => ?_)
    (pksm_try_from_exact_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail smPhys smSlots smStack
      hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hsm_ok hlog_align hlog_bnd)
  · dsimp only [pksmTryFromSpec]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩ Entails.rfl
  · dsimp only [pksmTryFromSpec]; exact sepExists_mono fun pa => sepExists_mono fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem pksm_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail smPhys smSlots smStack physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hphys : pksmTryFromPhysNeed bs.length smPhys ≤ physNeed := by omega) (hslots : pksmTryFromSlotsNeed bs.length smSlots ≤ slotsNeed := by omega)
    (hstk : pksmTryFromStackNeed m smStack ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmTryFromSym = pl.atomAddr pksmTryFromAtom.id from hpl.sym_56]
  exact pksm_try_from_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail smPhys smSlots smStack physNeed slotsNeed stackNeed
    hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hsm_ok hphys hslots hstk hlog_align hlog_bnd

theorem pksm_try_from_wired_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hphys : pksmTryFromWiredPhysNeed bs.length ≤ physNeed := by omega) (hslots : pksmTryFromWiredSlotsNeed bs.length ≤ slotsNeed := by omega)
    (hstk : pksmTryFromWiredStackNeed m ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine pksm_try_from_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail
    (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length) (smTryFromStackNeed m) physNeed slotsNeed stackNeed
    hpl hcore (Entails.trans hcodecs protocolCodecsCoreCtx_to_noTryFrom) halloc hratchet hmerged hlog hrt hm hslow hshrink (fun sretSm sliceSm dqSm bsSm paSm saSm hle => ?_) hphys hslots hstk hlog_align hlog_bnd
  have hp_le := smTryFromPhysNeed_mono hle; have hs_le := smTryFromSlotsNeed_mono hle
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm
      (smTryFromPhysNeed bsSm.length) (smTryFromSlotsNeed bsSm.length) (smTryFromStackNeed m))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (signal_message_try_from_full_sym_ok m wire prost sretSm sliceSm dqSm bsSm paSm saSm
      hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hlog_align hlog_bnd)
  · dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromSpec]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩ Entails.rfl
  · dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromSpec]; exact sepExists_mono fun pa => sepExists_mono fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem pksm_try_from_wired_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hphys : pksmTryFromWiredPhysNeed bs.length ≤ physNeed := by omega) (hslots : pksmTryFromWiredSlotsNeed bs.length ≤ slotsNeed := by omega)
    (hstk : pksmTryFromWiredStackNeed m ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmTryFromSym = pl.atomAddr pksmTryFromAtom.id from hpl.sym_56]
  exact pksm_try_from_wired_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hphys hslots hstk hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsPksm3
