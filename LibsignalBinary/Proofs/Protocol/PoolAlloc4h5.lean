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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f

/-!
# Pooled `P035` (`SignalMessage::try_from`) Top-Level Contracts (`Protocol.PoolAlloc4h5`)

Defines `signalMessageTryFromFullCapSpec` and `signalMessageTryFromCapSpec` (`bs.length ≤ FILE_CAP`)
and proves the `0-sorry` pooled atom contract `signal_message_try_from_full_cap_pool_atom_ok` at
`SM_POOL_PHYS = 33,554,432` (`32 MiB`) and `SM_POOL_SLOTS = 2,500` by instantiating
`CodecsWireMsg7.signal_message_try_from_core_atom_ok` and
`CodecsWireMsg6.sm_decode_loop_at_0f0` over `ProtoDeser4LoopIface.ofDeser4` in
[LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4h5

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec Dfrac Entails GName Reaches
  SepPersistent SepProp
  ptsTo ptsToUninit sepExists sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
)
open CryptoGames.LibsignalSession (SignalMessage macLength)
open CryptoVerification.LibsignalProtoCodec (emptyProtoSignalMessage protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolPlacementCore ProtocolRatchetPqxdhCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptVecU8Own SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmProtoFieldsOwn smFieldsBounded_empty smPostPhys smPostSlots smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  SmErrJoinAt3b8 SmProtoFieldsL reaches_sep_exists smTryFromAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 (sm_decode_loop_at_0f0)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (
  signal_message_try_from_core_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c (sm_proto_err_at_3b8)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (OptVecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f (Deser4State enter_deser4)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 (
  SM_POOL_PHYS SM_POOL_SLOTS smPostPhys_le_of_file_cap mGib2_smSubStack_eq
  m72_phys_le m128_phys_le
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deser4Ops deser4CapAt
)

/-! ## 1. `FILE_CAP`-Bounded `SignalMessage::try_from` Specifications -/

export LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 (SM_POOL_PHYS SM_POOL_SLOTS)

/-- Full `SignalMessage::try_from` specification under `bs.length ≤ FILE_CAP` preserving
`sm.addresses`. -/
@[expose] def signalMessageTryFromFullCapSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ FILE_CAP ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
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

@[simp] theorem signalMessageTryFromFullCapSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromFullCapSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageTryFromFullCapSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromFullCapSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Address-free `SignalMessage::try_from` specification under `bs.length ≤ FILE_CAP`. -/
@[expose] def signalMessageTryFromCapSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ FILE_CAP ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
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

@[simp] theorem signalMessageTryFromCapSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromCapSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageTryFromCapSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromCapSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pooled `P035` `SignalMessage::try_from` Machine Verification (`0-sorry`) -/

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

theorem signal_message_try_from_full_cap_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : SM_POOL_PHYS ≤ physNeed) (hsn : SM_POOL_SLOTS ≤ slotsNeed)
    (hst : smTryFromStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hshrink : RdlReallocShrinkOk ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx
      (signalMessageTryFromFullCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail SM_POOL_PHYS SM_POOL_SLOTS (smTryFromStackNeed m))
    hst (fun _ => ?_) (fun _ _ => ?_) ?_
  · dsimp only [signalMessageTryFromFullCapSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, Nat.le_trans hpn hp, Nat.le_trans hsn hs⟩
        Entails.rfl
  · dsimp only [signalMessageTryFromFullCapSpec]
    exact sepExists_mono fun pa => sepExists_mono fun sa =>
      pure_sepConj_elim_left fun ⟨hpa, hsa⟩ =>
        pure_sepConj_intro_left
          ⟨Nat.le_trans (Nat.sub_le_sub_left hpn physAvail) hpa,
           Nat.le_trans (Nat.sub_le_sub_left hsn slotsAvail) hsa⟩
          Entails.rfl
  have hfc : FILE_CAP = 2097152 := rfl
  have hp_pool : SM_POOL_PHYS = 33554432 := rfl
  have hs_pool : SM_POOL_SLOTS = 2500 := rfl
  have hsps : smPostSlots = 104 := rfl
  refine signal_message_try_from_core_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail SM_POOL_PHYS SM_POOL_SLOTS (bs.length ≤ FILE_CAP)
    (fun h => by omega)
    (fun h hphys => by
      have hpost_le := smPostPhys_le_of_file_cap h
      generalize smPostPhys bs.length = sp at hpost_le ⊢; omega)
    (fun _ hslots => by rw [hsps]; omega)
    hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm hshrink hlog_align hlog_bnd ?_
  intro rb0 r0f0 spF b0 protoTail hsp0 h432_le hspF_def hsp_al hspF hsret _
    hbs_cap hbs9 hbs32 hphys hslots hv3 hv4 hpbs hpbs_bs hproto_bd hrecomb
    hs_loop hx27 hx25 hx2 Post SliceFrame finalPost hjoin
  let physOut := physAvail - SM_POOL_PHYS
  let slotsOut := slotsAvail - SM_POOL_SLOTS
  have hpost_le := smPostPhys_le_of_file_cap hbs_cap
  have hm72 := m72_phys_le
  have hm128 := m128_phys_le
  have hsub_ge : 21760 ≤ smSubStackNeed m := by
    dsimp only [m]; rw [mGib2_smSubStack_eq]
  let L := ProtoDeser4LoopIface.ofDeser4 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    bs.length (smSubStackNeed m) (physOut + 6057680) (slotsOut + 392)
    (smPostPhys bs.length + physOut) (smPostSlots + slotsOut) physOut slotsOut
    hbs_cap hsub_ge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hpl hcodecs hadrop hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  have henter := enter_deser4 γ pl (physAvail := physAvail) (slotsAvail := slotsAvail)
    (paFloor := physOut + 6057680) (saFloor := slotsOut + 392)
    (by dsimp only [physOut]; omega) (by dsimp only [slotsOut]; omega)
  have hhp_m : m.Heap physAvail slotsAvail =
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail := rfl
  refine reaches_sep_exists (fun gid0 : Nat =>
    (Deser4State.init gid0).Heap γ pl (physOut + 6057680) (slotsOut + 392))
    (by rw [hhp_m]; sep_rw [henter]; sep_frame; exact Entails.rfl) fun gid0 => ?_
  have hp_init : SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage ⊢
      SmProtoFieldsL L spF (Deser4State.init gid0) emptyProtoSignalMessage := by
    unfold SmProtoFieldsOwn SmProtoFieldsL
    dsimp only [L, ProtoDeser4LoopIface.ofDeser4,
      AutoArm64W1S6DeserDefs.ProtoDeser4LoopLaws.toIface, deser4Ops, deser4CapAt,
      emptyProtoSignalMessage, Deser4State.init, OptVecU8CapOwn, m, mkMallocngIfaceGib2]
    have h0 : ∀ P : SepProp, P ⊢ ⌜(0 : Nat) = 0⌝ ∗ P := fun _ => pure_sepConj_intro_left rfl Entails.rfl
    sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (spF + 0x98#64) .full none)]
    sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (spF + 0xb0#64) .full none)]
    sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (spF + 0xc8#64) .full none)]
    sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (spF + 0xe0#64) .full none)]
    sep_frame
  have herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice
      bs.length (bs.headD 0) (b0 :: protoTail) physOut slotsOut
      (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Carbon.emp) finalPost := by
    intro hdec_none rErr paErr saErr hsErr hpaErr hsaErr hx24Err pErr
    have htry_err : SignalMessage.tryFrom protoSignalCodec bs =
        .error .invalidProtobufEncoding := by
      have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
      unfold SignalMessage.tryFrom
      dsimp only [macLength] at hnlt ⊢
      rw [hpbs]
      simp only [hnlt, hv3, hv4, ↓reduceIte, hdec_none]; rfl
    refine Reaches.mono_pre ?_
      (sm_proto_err_at_3b8 m rb0 rErr spF sretPtr slicePtr bs.length paErr saErr
        (bs.headD 0) pErr (ptsTo slicePtr dqSlice bs ∗ Carbon.emp) Post
        hpl hcodecs hadrop hrt hm hsp0 h432_le hspF_def hsret hsErr hx24Err ?_)
    · conv => rhs; rw [← hrecomb]
      dsimp only [SliceFrame, Carbon.ptsToU8]; sep_frame
    · dsimp only [Post]
      let G : Nat → Nat → SepProp := fun pa sa =>
        ⌜physAvail - SM_POOL_PHYS ≤ pa ∧ slotsAvail - SM_POOL_SLOTS ≤ sa⌝ ∗
        (match SignalMessage.tryFrom protoSignalCodec bs with
         | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
         | .error e => SignalMessageResultOwn m.Block sretPtr .full (.error e)) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
      refine Entails.trans ?_
        (Entails.trans (sepExists_intro (G paErr) saErr)
          (sepExists_intro (fun pa => sepExists (G pa)) paErr))
      dsimp only [G]; rw [htry_err]; dsimp only
      exact pure_sepConj_intro_left ⟨hpaErr, hsaErr⟩ (by sep_frame)
  have hhp_L : (Deser4State.init gid0).Heap γ pl (physOut + 6057680) (slotsOut + 392) =
      L.ops.LoopHeap (Deser4State.init gid0) := rfl
  exact Reaches.mono_pre (by rw [hhp_L]; sep_rw [hp_init]; sep_frame)
    (sm_decode_loop_at_0f0 L rb0 r0f0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice
      (bs.headD 0) b0 (b0 :: protoTail) protoTail emptyProtoSignalMessage
      (Deser4State.init gid0) (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Carbon.emp) finalPost
      hpl hcodecs hwire hsp_al hspF
      (Nat.le_refl _) (by rw [Nat.sub_self, List.drop_zero])
      hpbs_bs hbs32 hproto_bd (smFieldsBounded_empty bs.length) rfl
      (Deser4State.init_inv gid0 (by omega)) hs_loop hx27 hx25 hx2 hjoin herr)

end LibsignalBinary.Proofs.Protocol.PoolAlloc4h5
