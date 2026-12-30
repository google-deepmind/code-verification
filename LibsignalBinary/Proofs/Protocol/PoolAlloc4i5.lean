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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.CodecsPksm2c
import LibsignalBinary.Proofs.Protocol.CodecsPksm3b
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f
import LibsignalBinary.Proofs.Protocol.PoolAlloc4h1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4h
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs

/-!
# Pooled `P028` (`PreKeySignalMessage::try_from`) `FILE_CAP` Spec & Atom Contract (`PoolAlloc4i5`)

Defines `pksmTryFromCapSpec` (`bs.length ≤ FILE_CAP`) and proves the `0-sorry` pooled atom
contract `pksm_try_from_cap_pool_atom_ok` (`TRY_FROM_POOL_PHYS = 67,108,864`,
`TRY_FROM_POOL_SLOTS = 8,192`) by instantiating the whole-function ProofLib V5 seam
`CodecsPksm3b.pksm_try_from_v5_core_ok` over `ProtoDeser4LoopIface.ofDeser4` in
[LibsignalBinary](../../../README.md) — Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4i5

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails GName Reaches StackBelow
  SepPersistent SepProp regsOwn ptsTo ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists sepExists_elim
  sepExists_intro sepExists_mono sepExists_sepConj_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (emptyProto pksmParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (smTryFromStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (PreKeySignalMessageOptOwn pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmProtoFieldsOwn pksmPostPhys pksmPostSlots pksmSubStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (PksmProtoFieldsL)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3 (pksmTryFromWiredStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3b (pksm_try_from_v5_core_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (OptVecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f (Deser4State enter_deser4)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 (
  SM_POOL_PHYS SM_POOL_SLOTS m72_phys_le m128_phys_le mGib2_smSubStack_eq
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h (signal_message_try_from_full_pool_sym_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deser4Ops deser4CapAt
)

/-! ## 1. `FILE_CAP`-Bounded `PreKeySignalMessage::try_from` Specification -/

/-- `PreKeySignalMessage::try_from(slice @ x0/x1, sret @ x8 : 248 B)` under `bs.length ≤ FILE_CAP`. -/
@[expose] def pksmTryFromCapSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ FILE_CAP ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageOptOwn block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames pksmTryFromCapSpec

/-! ## 2. Pooled `P028` `PreKeySignalMessage::try_from` Machine Verification (`0-sorry`) -/

private theorem pksmPostPhys_le_of_file_cap {n : Nat} (hn : n ≤ FILE_CAP) :
    pksmPostPhys n ≤ 4235264 := by
  have hfc : FILE_CAP = 2097152 := rfl
  let m := Nat.max 72 n
  have hm_le : m ≤ 2097152 := Nat.max_le.mpr ⟨by decide, hfc ▸ hn⟩
  have hpg : Arm64.Process.pageAlignUp (m + 20) = (m + 20 + 4095) / 4096 * 4096 := rfl
  unfold pksmPostPhys bytesMergeStepPhys
  change 2 * Nat.max 1081344 (Arm64.Process.pageAlignUp (m + 20) + 16384) ≤ 4235264
  rw [hpg]
  have hlt : (m + 20 + 4095) / 4096 < 514 :=
    Nat.div_lt_of_lt_mul (by omega : m + 20 + 4095 < 4096 * 514)
  have hdiv : (m + 20 + 4095) / 4096 ≤ 513 := Nat.le_of_lt_succ hlt
  have hmul : (m + 20 + 4095) / 4096 * 4096 ≤ 2101248 :=
    Nat.le_trans (Nat.mul_le_mul_right 4096 hdiv) (by decide)
  exact Nat.le_trans
    (Nat.mul_le_mul_left 2 (Nat.max_le.mpr ⟨by decide, Nat.add_le_add_right hmul 16384⟩))
    (by decide)

theorem pksm_try_from_cap_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : TRY_FROM_POOL_PHYS ≤ physNeed) (hsn : TRY_FROM_POOL_SLOTS ≤ slotsNeed)
    (hst : pksmTryFromWiredStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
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
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  refine AbiCallOk.conseq
    (spec := pksmTryFromCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS (pksmTryFromWiredStackNeed m))
    hst (fun _ => ?_) (fun _ _ => ?_) ?_
  · dsimp only [pksmTryFromCapSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, Nat.le_trans hpn hp, Nat.le_trans hsn hs⟩ Entails.rfl
  · dsimp only [pksmTryFromCapSpec]
    exact sepExists_mono fun pa => sepExists_mono fun sa =>
      pure_sepConj_elim_left fun ⟨hpa, hsa⟩ =>
        pure_sepConj_intro_left
          ⟨Nat.le_trans (Nat.sub_le_sub_left hpn physAvail) hpa,
           Nat.le_trans (Nat.sub_le_sub_left hsn slotsAvail) hsa⟩ Entails.rfl
  by_cases hpre : bs.length ≤ FILE_CAP ∧ TRY_FROM_POOL_PHYS ≤ physAvail ∧ TRY_FROM_POOL_SLOTS ≤ slotsAvail
  · rcases hpre with ⟨hbs_cap, hphys, hslots⟩
    have hfc : FILE_CAP = 2097152 := rfl
    have htf_p : TRY_FROM_POOL_PHYS = 67108864 := rfl
    have htf_s : TRY_FROM_POOL_SLOTS = 8192 := rfl
    have hsm_p : SM_POOL_PHYS = 33554432 := rfl
    have hsm_s : SM_POOL_SLOTS = 2500 := rfl
    have hpks : pksmPostSlots = 72 := rfl
    let physOut := physAvail - TRY_FROM_POOL_PHYS
    let slotsOut := slotsAvail - TRY_FROM_POOL_SLOTS
    have hpost_le := pksmPostPhys_le_of_file_cap hbs_cap
    have hm72 := m72_phys_le
    have hm128 := m128_phys_le
    have hsub_ge : 21760 ≤ pksmSubStackNeed m (smTryFromStackNeed m) := by
      unfold pksmSubStackNeed
      have hsm := mGib2_smSubStack_eq hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      rw [← hsm]; exact Nat.le_max_left _ _
    let L := ProtoDeser4LoopIface.ofDeser4 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      bs.length (pksmSubStackNeed m (smTryFromStackNeed m))
      (physOut + 39612112) (slotsOut + 6084)
      (physOut + SM_POOL_PHYS + pksmPostPhys bs.length)
      (slotsOut + SM_POOL_SLOTS + pksmPostSlots)
      physOut slotsOut
      hbs_cap hsub_ge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hpl (Entails.trans hcodecs protocolCodecsCoreCtx_to_noTryFrom) halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
    have hpa_post : physOut + SM_POOL_PHYS + pksmPostPhys bs.length ≤ physAvail := by
      dsimp only [physOut]; omega
    have hsa_post : slotsOut + SM_POOL_SLOTS + pksmPostSlots ≤ slotsAvail := by
      dsimp only [slotsOut]; omega
    have hv5 := pksm_try_from_v5_core_ok m L sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physOut slotsOut (bs.length ≤ FILE_CAP)
      (Nat.le_refl _) (by omega) hpa_post hsa_post (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _)
      (fun h2 ab0 => by
        have henter := enter_deser4 γ pl (physAvail := physAvail) (slotsAvail := slotsAvail)
          (paFloor := physOut + 39612112) (saFloor := slotsOut + 6084)
          (by dsimp only [physOut]; omega) (by dsimp only [slotsOut]; omega)
        have hhp_m : m.Heap physAvail slotsAvail =
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail := rfl
        rw [hhp_m]
        refine Entails.trans (AtomSep.sepConj_mono_left _ henter) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun gid0 => ?_
        have hp_init : PksmProtoFieldsOwn m.Block ab0 emptyProto ⊢
            PksmProtoFieldsL L ab0 (Deser4State.init gid0) emptyProto := by
          unfold PksmProtoFieldsOwn PksmProtoFieldsL
          dsimp only [L, ProtoDeser4LoopIface.ofDeser4,
            AutoArm64W1S6DeserDefs.ProtoDeser4LoopLaws.toIface, deser4Ops, deser4CapAt,
            emptyProto, Deser4State.init, OptVecU8CapOwn, m, mkMallocngIfaceGib2]
          have h0 : ∀ P : SepProp, P ⊢ ⌜(0 : Nat) = 0⌝ ∗ P := fun _ => pure_sepConj_intro_left rfl Entails.rfl
          sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (ab0 + 0x128#64) .full none)]
          sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (ab0 + 0x140#64) .full none)]
          sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (ab0 + 0x158#64) .full none)]
          sep_rw [h0 (OptVecU8Own (MallocngBlock γ) (ab0 + 0x170#64) .full none)]
          sep_frame
        refine Entails.trans ?_ (sepExists_intro _ (Deser4State.init gid0))
        refine pure_sepConj_intro_left (Deser4State.init_inv gid0 (by omega)) ?_
        have hhp_L : (Deser4State.init gid0).Heap γ pl (physOut + 39612112) (slotsOut + 6084) =
            L.ops.LoopHeap (Deser4State.init gid0) := rfl
        rw [hhp_L]; sep_rw [hp_init]; sep_frame)
      hpl hcore (Entails.trans hcodecs protocolCodecsCoreCtx_to_noTryFrom) halloc hratchet hmerged hlog hrt hm hwire hshrink
      (fun sretSm sliceSm dqSm bsSm paSm saSm hle =>
        signal_message_try_from_full_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          sretSm sliceSm dqSm bsSm paSm saSm SM_POOL_PHYS SM_POOL_SLOTS (smTryFromStackNeed m)
          (Nat.le_trans hle hbs_cap) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
          hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hwire hwireMod hwireCtx
          hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd)
      hlog_align hlog_bnd
    refine AbiCallOk.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => by exact Entails.rfl) hv5
    dsimp only [pksmTryFromCapSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, by omega, h5, h6, h7⟩ Entails.rfl
  · rw [AbiCallOk.def_iff]; intro rb cap _ _
    dsimp only [pksmTryFromCapSpec]
    have hp : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length ≤ FILE_CAP ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          TRY_FROM_POOL_PHYS ≤ physAvail ∧ TRY_FROM_POOL_SLOTS ≤ slotsAvail⌝ ∗
         ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)) =
        (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length ≤ FILE_CAP ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
          slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          TRY_FROM_POOL_PHYS ≤ physAvail ∧ TRY_FROM_POOL_SLOTS ≤ slotsAvail⌝ ∗
         (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)) := by sep_perm
    rw [hp]
    exact Reaches.pure_left fun h => False.elim (hpre ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)

end LibsignalBinary.Proofs.Protocol.PoolAlloc4i5
