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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4e -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d2
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e3
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsProst4
import LibsignalBinary.Proofs.Protocol.CodecsProst9
import LibsignalBinary.Proofs.Protocol.CodecsPreKey2

/-!
# Shared Deserialization Primitives & `2`/`4`-Field Pool States (`Protocol.PoolAlloc4f`)

Reusable `DeserPoolHeap` wrappers for non-`bytes` `prost` primitives (`decode_varint_slice`,
`decode_varint_slow`, `int32::merge`, `uint64::merge`, `skip_field`) and structured `2`-field /
`4`-field loop-state bundles (`Deser2State`, `Deser4State`) for `P002`, `P043`, `P035`, and `P028`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4f

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac GName Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_elim sepExists_intro
  pure_sepConj_intro_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MMAP_THRESHOLD freePhysRefund)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes skipField)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own OptVecU8Own ProstDecodeErrorInnerOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire DecodeVarintSlowPost decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostInt32MergeAtom prostSkipFieldAtom
  decodeVarintSliceSpec prostInt32MergeSpec prostSkipFieldSpec
  mergeVarintField ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (decodeVarintAux_suffix)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (
  vecGrowTierPot vecGrowCntPot vecGrowPot_zero nonMedRootBaseSum_eq
  maxNewSlottedPhys maxNewSlottedRoots maxNewSlottedGroups
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (
  DeserPoolHeap enter_deserPoolHeap exit_deserPoolHeap
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (
  protocolExtWire_reheap decodeVarintSlowOk_of_atom
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d2 (fieldSlackPot fieldSlackPot_zero)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (
  RustVecU8CapOwn rustVecU8CapOwn_to_own OptVecU8CapOwn optVecU8CapOwn_to_own
  optVecU8Own_none_to_cap
  bmNewCap bmRemW bmRemCnt bmRemSlack bmLiveMp bmRemMp bmLiveMc bmRemMc
  BytesMergeDeserBudgetOk freePhysRefund_le_linear bmStep_inv_ok m72_phys_eq
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e3 (
  PlainGuardPred mkPlainGuardIface
  mkPlainGuardIface_ctx mkPlainGuardIface_heap mkPlainGuardIface_block
  mkPlainGuardIface_mallocStackNeed mkPlainGuardIface_reallocStackNeed
  mkPlainGuardIface_freeStackNeed
  deserPoolHeap_to_plainGuard plainGuard_to_deserPoolHeap plainGuard_exit
)

/-! ## 1. Pure `mergeBytes` Length Bound & `DeserGuardHeap` Non-`bytes` Wrappers -/

theorem mergeBytes_some_len_add {wt : WireType} {bs val nextBs : List (BitVec 8)}
    (hok : mergeBytes wt bs = some (val, nextBs)) :
    val.length + nextBs.length + 1 ≤ bs.length := by
  unfold mergeBytes at hok
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      rcases p with ⟨len, mid⟩
      simp only [hd] at hok
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len mid hd
      by_cases hlt : mid.length < len.toNat
      · simp [hlt] at hok
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        have hmid_len : mid.length = bs.length - k := by rw [hdrop, List.length_drop]
        rw [List.length_take_of_le (by omega), List.length_drop]
        omega
  · simp [hwt] at hok

@[expose] def DeserGuardHeap (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat)
    (pa sa : Nat) : SepProp :=
  if pa = mallocPhysCost 72 ∧ sa = 64 then
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  else
    ∃ₛ paOut saOut : Nat,
      ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut

@[simp] theorem deserGuardHeap_ok (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc (mallocPhysCost 72) 64 =
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0 := by
  unfold DeserGuardHeap; simp

private theorem m72_pos : 0 < mallocPhysCost 72 := by unfold mallocPhysCost; decide

@[simp] theorem deserGuardHeap_err (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc
      (mallocPhysCost 72 - mallocPhysCost 72) (64 - mallocSlotsCost 72) =
    (∃ₛ paOut saOut : Nat,
      ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut) := by
  unfold DeserGuardHeap
  have hpos := m72_pos
  split
  · next h => exfalso; omega
  · rfl

private theorem guard_to_plain (γ : GName) (pl : LinkPlacement)
    {gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat}
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc (mallocPhysCost 72) 64 ⊢
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra
      (paFloor - mallocPhysCost 72) (saFloor - 64)
      remW remCnt remSlack liveMp remMp liveMc remMc) γ pl (mallocPhysCost 72) 64 := by
  have hm := m72_phys_eq
  rw [deserGuardHeap_ok]
  exact deserPoolHeap_to_plainGuard γ pl
    (paExit := paFloor - mallocPhysCost 72) (saExit := saFloor - 64) (by omega) (by omega)

private theorem plain_ok_to_guard (γ : GName) (pl : LinkPlacement)
    {gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat}
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra
      (paFloor - mallocPhysCost 72) (saFloor - 64)
      remW remCnt remSlack liveMp remMp liveMc remMc) γ pl (mallocPhysCost 72) 64 ⊢
    DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc (mallocPhysCost 72) 64 := by
  have hm := m72_phys_eq
  rw [deserGuardHeap_ok]
  have hb := plainGuard_to_deserPoolHeap γ pl gid0 uCap wCap maxExtra
    (paFloor - mallocPhysCost 72) (saFloor - 64)
    remW remCnt remSlack liveMp remMp liveMc remMc
  rwa [show (paFloor - mallocPhysCost 72) + mallocPhysCost 72 = paFloor by omega,
       show (saFloor - 64) + 64 = saFloor by omega] at hb

private theorem plain_err_to_guard (γ : GName) (pl : LinkPlacement)
    {gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat}
    (hsa : 64 ≤ saFloor) :
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra
      (paFloor - mallocPhysCost 72) (saFloor - 64)
      remW remCnt remSlack liveMp remMp liveMc remMc) γ pl
      (mallocPhysCost 72 - mallocPhysCost 72) (64 - mallocSlotsCost 72) ⊢
    DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc
      (mallocPhysCost 72 - mallocPhysCost 72) (64 - mallocSlotsCost 72) := by
  have hm_s := mallocSlotsCost_le_32 72; rw [deserGuardHeap_err]
  refine Entails.trans (plainGuard_exit γ pl gid0 uCap wCap maxExtra
    (paFloor - mallocPhysCost 72) (saFloor - 64) remW remCnt remSlack liveMp remMp liveMc remMc _ _) ?_
  refine Entails.trans ?_ (sepExists_intro _ ((paFloor - mallocPhysCost 72) + (mallocPhysCost 72 - mallocPhysCost 72)))
  refine Entails.trans ?_ (sepExists_intro _ ((saFloor - 64) + (64 - mallocSlotsCost 72)))
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

section NonBytesPrimitives

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
  (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
  (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
  (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc : Nat)

private theorem prostG_of_deps
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    let mG := mkPlainGuardIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra (paFloor - mallocPhysCost 72) (saFloor - 64)
      remW remCnt remSlack liveMp remMp liveMc remMc
    CodecsProstSpecs.ProtocolProstPrimitives onExit pl ctx mG ∧ DecodeVarintSlowOk onExit pl ctx mG := by
  intro mG
  have hwireG : ProtocolExtWire onExit pl ctx mG :=
    protocolExtWire_reheap hwire hwireMod hwireCtx hpl.runtime hrt (by simpa [mG] using hm) (by simp [mG])
  have hslowG : DecodeVarintSlowOk onExit pl ctx mG :=
    decodeVarintSlowOk_of_atom hwireG hslowCode hslowSym hslowVen
  exact ⟨protocolProstPrimitives_ok mG hpl hcodecs halloc hrt (by simpa [mG] using hm) hwireG hslowG, hslowG⟩

theorem decode_varint_slice_deser_ok
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (decodeVarintSliceSpec (DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc)
        (MallocngBlock γ) sretPtr dataPtr dq bs (mallocPhysCost 72) 64 4880) := by
  have ⟨hp, _⟩ := prostG_of_deps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
    hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  refine AbiCallOk.conseq (by dsimp only [decodeVarintSliceSpec]; simp)
    (fun _ => by dsimp only [decodeVarintSliceSpec]; simp only [mkPlainGuardIface_heap]
                 sep_rw [guard_to_plain γ pl hpa hsa]; sep_perm)
    (fun _ _ => by
      dsimp only [decodeVarintSliceSpec]; simp only [mkPlainGuardIface_heap, mkPlainGuardIface_block]
      cases decodeVarint bs with
      | some p => obtain ⟨_, _⟩ := p; dsimp only; sep_rw [plain_ok_to_guard γ pl hpa hsa]; sep_perm
      | none => exact AtomSep.sepExists_mono fun _ => AtomSep.sepExists_mono fun _ => by
                  sep_rw [plain_err_to_guard γ pl hsa]; sep_perm)
    (hp.decode_varint_slice_ok sretPtr dataPtr dq bs (mallocPhysCost 72) 64)

theorem prost_int32_merge_deser_ok
    (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs : List (BitVec 8))
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (prostInt32MergeSpec (DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc)
        (MallocngBlock γ) wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        (mallocPhysCost 72) 64 4880) := by
  have ⟨hp, _⟩ := prostG_of_deps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
    hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  refine AbiCallOk.conseq (by dsimp only [prostInt32MergeSpec]; simp)
    (fun _ => by dsimp only [prostInt32MergeSpec]; simp only [mkPlainGuardIface_heap]
                 sep_rw [guard_to_plain γ pl hpa hsa]; sep_perm)
    (fun _ _ => by
      dsimp only [prostInt32MergeSpec]; simp only [mkPlainGuardIface_heap, mkPlainGuardIface_block]
      cases mergeVarintField wt bs with
      | some p => obtain ⟨_, _⟩ := p; dsimp only; sep_rw [plain_ok_to_guard γ pl hpa hsa]; sep_perm
      | none => dsimp only; sep_rw [plain_err_to_guard γ pl hsa]; sep_perm)
    (hp.int32_merge_ok wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs (mallocPhysCost 72) 64)

theorem prost_skip_field_deser_ok
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (prostSkipFieldSpec (DeserGuardHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc)
        (MallocngBlock γ) wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        (mallocPhysCost 72) 64 4880) := by
  have ⟨hp, _⟩ := prostG_of_deps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
    hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  refine AbiCallOk.conseq (by dsimp only [prostSkipFieldSpec]; simp)
    (fun _ => by dsimp only [prostSkipFieldSpec]; simp only [mkPlainGuardIface_heap]
                 sep_rw [guard_to_plain γ pl hpa hsa]; sep_perm)
    (fun _ _ => by
      dsimp only [prostSkipFieldSpec]; simp only [mkPlainGuardIface_heap, mkPlainGuardIface_block]
      cases skipField (2 * bs.length + 2) depth tag.toNat wt bs with
      | some _ => dsimp only; sep_rw [plain_ok_to_guard γ pl hpa hsa]; sep_perm
      | none => dsimp only; sep_rw [plain_err_to_guard γ pl hsa]; sep_perm)
    (hp.skip_field_ok wt tag depth bufPtrPtr slicePtr dataPtr dq bs (mallocPhysCost 72) 64)

theorem decode_varint_slow_deser_ok
    (outerPtr sliceCellPtr dataPtr : BitVec 64) (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + 4880) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn (MallocngBlock γ) boxPtr kindBs 0 [] ∗
          ∃ₛ paOut saOut : Nat,
            ⌜paFloor - mallocPhysCost 72 ≤ paOut ∧ saFloor - 32 ≤ saOut⌝ ∗
            MallocngHeapPAt .gib2 Gib2IfacePred γ pl paOut saOut)) := by
  have ⟨_, hsl⟩ := prostG_of_deps hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc
    hpl hcodecs halloc hrt hm hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  have hm_s := mallocSlotsCost_le_32 72
  refine AbiCallOk.conseq (by dsimp only [decodeVarintSlowCallSpec]; simp)
    (fun _ => by
      dsimp only [decodeVarintSlowCallSpec]; simp only [mkPlainGuardIface_heap]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact Entails.trans (by rw [← deserGuardHeap_ok]; exact guard_to_plain γ pl hpa hsa)
        (pure_sepConj_intro_left ⟨Nat.le_refl _, by omega⟩ Entails.rfl))
    (fun _ _ => by
      dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost]
      simp only [mkPlainGuardIface_heap, mkPlainGuardIface_block]
      cases varintSlow bs with
      | some p =>
        obtain ⟨_, _⟩ := p; dsimp only
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
        exact AtomSep.pure_sepConj_elim_left fun _ => by
          rw [← deserGuardHeap_ok]; exact plain_ok_to_guard γ pl hpa hsa
      | none =>
        dsimp only
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (AtomSep.sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ ?_))))
        rw [← deserGuardHeap_err]; exact plain_err_to_guard γ pl hsa)
    (hsl outerPtr sliceCellPtr dataPtr dqOuter dqData bs (mallocPhysCost 72) 64)

end NonBytesPrimitives

/-! ## 2. Structured `2`-Field (`Deser2State`) & `4`-Field (`Deser4State`) Pool States -/

private theorem freePhysRefund_le_2b {c b : Nat} (hub : MMAP_THRESHOLD ≤ c → c ≤ 2 * b) :
    freePhysRefund c ≤ 2 * b + 4115 := by
  have h := freePhysRefund_le_linear c
  by_cases hm : MMAP_THRESHOLD ≤ c
  · have := hub hm; simp only [hm, ↓reduceIte] at h; omega
  · simp only [hm, ↓reduceIte] at h; omega

structure Deser2State where
  gid0 : Nat
  c1 : Nat
  c2 : Nat
  b1 : Nat
  b2 : Nat
  remW : Nat
  remCnt : Nat
  remSlack : Nat
  liveMp : Nat
  remMp : Nat
  liveMc : Nat
  remMc : Nat

@[expose] def Deser2State.Inv (s : Deser2State) (remBytes : Nat) : Prop :=
  s.b1 + s.b2 + remBytes ≤ 2097152 ∧
  s.c1 ≤ 4194304 ∧ s.c2 ≤ 4194304 ∧
  (MMAP_THRESHOLD ≤ s.c1 → s.c1 ≤ 2 * s.b1) ∧
  (MMAP_THRESHOLD ≤ s.c2 → s.c2 ≤ 2 * s.b2) ∧
  vecGrowTierPot s.c1 + vecGrowTierPot s.c2 ≤ s.remW ∧
  vecGrowCntPot s.c1 + vecGrowCntPot s.c2 ≤ s.remCnt ∧
  fieldSlackPot s.c1 + fieldSlackPot s.c2 ≤ s.remSlack ∧
  s.liveMp = freePhysRefund s.c1 + freePhysRefund s.c2 ∧
  s.liveMc = (if MMAP_THRESHOLD ≤ s.c1 then 1 else 0) +
    (if MMAP_THRESHOLD ≤ s.c2 then 1 else 0) ∧
  s.liveMp + s.remMp = 6350000 ∧
  s.liveMc + s.remMc = 4

@[expose] def Deser2State.Heap (s : Deser2State) (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor : Nat) : SepProp :=
  DeserPoolHeap γ pl s.gid0 60 1900096 1108 paFloor saFloor
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0

@[expose] def Deser2State.GuardHeap (s : Deser2State) (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor pa sa : Nat) : SepProp :=
  DeserGuardHeap γ pl s.gid0 60 1900096 1108 paFloor saFloor
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc pa sa

@[expose] def Deser2State.init (gid0 : Nat) : Deser2State :=
  ⟨gid0, 0, 0, 0, 0, 1900096, 60, 98304, 0, 6350000, 0, 4⟩

theorem Deser2State.init_inv (gid0 : Nat) {bsLen : Nat} (hbs : bsLen ≤ 2097152) :
    (Deser2State.init gid0).Inv bsLen := by
  have ⟨hw0, hc0, _⟩ := vecGrowPot_zero
  have hs0 := fieldSlackPot_zero
  have hr0 : freePhysRefund 0 = 0 := by decide
  have hm0 : ¬ MMAP_THRESHOLD ≤ 0 := by decide
  dsimp only [Deser2State.Inv, Deser2State.init]
  refine ⟨by omega, by decide, by decide, fun h => absurd h hm0, fun h => absurd h hm0,
    by omega, by omega, by omega, by omega, ?_, by decide, by decide⟩
  simp [hm0]

theorem enter_deser2 (γ : GName) (pl : LinkPlacement) {physAvail slotsAvail paFloor saFloor : Nat}
    (hp : paFloor + 23778032 ≤ physAvail) (hs : saFloor + 1144 ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 : Nat, (Deser2State.init gid0).Heap γ pl paFloor saFloor := by
  have hex : maxNewSlottedGroups 60 + 4 + 6 ≤ 1108 := by decide
  have hp_ov : 4096 * (1 + 1108 / 101) + maxNewSlottedPhys 60 1900096 + 6350000 + 98304 =
      23778032 := by unfold maxNewSlottedPhys; rw [nonMedRootBaseSum_eq]; decide
  have hs_ov : 2 * (1 + 1108 / 101) + 2 * maxNewSlottedRoots 60 + 2 * 4 = 1144 := by decide
  exact enter_deserPoolHeap γ pl (uCap := 60) (wCap := 1900096) (maxExtra := 1108)
    (paFloor := paFloor) (saFloor := saFloor) (remSlack := 98304)
    (remMmapPhys := 6350000) (remMmapCnt := 4)
    hex (by rw [hp_ov]; exact hp) (by rw [hs_ov]; exact hs)

theorem Deser2State.inv_shrink {s : Deser2State} {rem1 rem2 : Nat}
    (hs : s.Inv rem1) (hle : rem2 ≤ rem1) : s.Inv rem2 := by
  rcases hs with ⟨hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨by omega, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

@[expose] def Deser2State.step1 (s : Deser2State) (len : Nat) : Deser2State :=
  ⟨s.gid0, bmNewCap s.c1 len, s.c2, s.b1 + len, s.b2,
    bmRemW s.remW s.c1 len, bmRemCnt s.remCnt s.c1 len, bmRemSlack s.remSlack s.c1 len,
    bmLiveMp s.liveMp s.c1 len, bmRemMp s.remMp s.c1 len,
    bmLiveMc s.liveMc s.c1 len, bmRemMc s.remMc s.c1 len⟩

@[expose] def Deser2State.step2 (s : Deser2State) (len : Nat) : Deser2State :=
  ⟨s.gid0, s.c1, bmNewCap s.c2 len, s.b1, s.b2 + len,
    bmRemW s.remW s.c2 len, bmRemCnt s.remCnt s.c2 len, bmRemSlack s.remSlack s.c2 len,
    bmLiveMp s.liveMp s.c2 len, bmRemMp s.remMp s.c2 len,
    bmLiveMc s.liveMc s.c2 len, bmRemMc s.remMc s.c2 len⟩

theorem Deser2State.step1_ok {s : Deser2State} {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    BytesMergeDeserBudgetOk s.c1 len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (s.step1 len).Inv nextLen := by
  rcases hs with ⟨hb, hc1, hc2, hub1, hub2, hw, hcnt, hsl, hmp, hmc, hmp_s, hmc_s⟩
  have hr1 := freePhysRefund_le_2b hub1
  have hr2 := freePhysRefund_le_2b hub2
  have hc1_mc : (if MMAP_THRESHOLD ≤ s.c1 then 1 else 0) ≤ 1 := by split <;> omega
  have hc2_mc : (if MMAP_THRESHOLD ≤ s.c2 then 1 else 0) ≤ 1 := by split <;> omega
  have hbm := bmStep_inv_ok (oldCap := s.c1) (oldB := s.b1) (len := len)
    (totalW := s.remW) (totalCnt := s.remCnt) (totalSlack := s.remSlack)
    (liveMp := s.liveMp) (remMp := s.remMp) (liveMc := s.liveMc) (remMc := s.remMc)
    (otherW := vecGrowTierPot s.c2) (otherCnt := vecGrowCntPot s.c2)
    (otherSlack := fieldSlackPot s.c2) (otherMp := freePhysRefund s.c2)
    (otherMc := if MMAP_THRESHOLD ≤ s.c2 then 1 else 0)
    (by omega) hpa hsa hc1 hub1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rcases hbm with ⟨hbud, hnc_m, hnc_u, hw', hc', hs', hmp', hmc', hmp_s', hmc_s'⟩
  refine ⟨hbud, ?_⟩
  dsimp only [Deser2State.Inv, Deser2State.step1]
  exact ⟨by omega, hnc_m, hc2, hnc_u, hub2,
    Nat.add_comm _ _ ▸ hw', Nat.add_comm _ _ ▸ hc', Nat.add_comm _ _ ▸ hs',
    hmp'.trans (Nat.add_comm _ _), hmc'.trans (Nat.add_comm _ _),
    hmp_s'.trans hmp_s, hmc_s'.trans hmc_s⟩

private def Deser2State.swap12 (s : Deser2State) : Deser2State :=
  ⟨s.gid0, s.c2, s.c1, s.b2, s.b1, s.remW, s.remCnt, s.remSlack, s.liveMp, s.remMp, s.liveMc, s.remMc⟩

private theorem Deser2State.swap12_inv {s : Deser2State} {r : Nat} (hs : s.Inv r) : s.swap12.Inv r := by
  rcases hs with ⟨hb, c1, c2, u1, u2, hw, hc, hsl, hmp, hmc, hps, hcs⟩
  dsimp only [Deser2State.Inv, Deser2State.swap12]
  exact ⟨by omega, c2, c1, u2, u1, by omega, by omega, by omega, by omega, by omega, hps, hcs⟩

theorem Deser2State.step2_ok {s : Deser2State} {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    BytesMergeDeserBudgetOk s.c2 len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (s.step2 len).Inv nextLen := by
  have ⟨hb, hi⟩ := Deser2State.step1_ok (Deser2State.swap12_inv hs) hadd hpa hsa
  exact ⟨hb, Deser2State.swap12_inv hi⟩

theorem Deser2State.exit_heap (s : Deser2State) (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor : Nat) :
    s.Heap γ pl paFloor saFloor ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + s.remMp + s.remSlack) (saFloor + 2 * s.remMc) :=
  exit_deserPoolHeap γ pl s.gid0 60 1900096 1108 paFloor saFloor
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0

structure Deser4State where
  gid0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  remW : Nat
  remCnt : Nat
  remSlack : Nat
  liveMp : Nat
  remMp : Nat
  liveMc : Nat
  remMc : Nat

@[expose] def Deser4State.Inv (s : Deser4State) (remBytes : Nat) : Prop :=
  s.b1 + s.b2 + s.b3 + s.b4 + remBytes ≤ 2097152 ∧
  s.c1 ≤ 4194304 ∧ s.c2 ≤ 4194304 ∧ s.c3 ≤ 4194304 ∧ s.c4 ≤ 4194304 ∧
  (MMAP_THRESHOLD ≤ s.c1 → s.c1 ≤ 2 * s.b1) ∧
  (MMAP_THRESHOLD ≤ s.c2 → s.c2 ≤ 2 * s.b2) ∧
  (MMAP_THRESHOLD ≤ s.c3 → s.c3 ≤ 2 * s.b3) ∧
  (MMAP_THRESHOLD ≤ s.c4 → s.c4 ≤ 2 * s.b4) ∧
  vecGrowTierPot s.c1 + vecGrowTierPot s.c2 + vecGrowTierPot s.c3 + vecGrowTierPot s.c4 ≤ s.remW ∧
  vecGrowCntPot s.c1 + vecGrowCntPot s.c2 + vecGrowCntPot s.c3 + vecGrowCntPot s.c4 ≤ s.remCnt ∧
  fieldSlackPot s.c1 + fieldSlackPot s.c2 + fieldSlackPot s.c3 + fieldSlackPot s.c4 ≤ s.remSlack ∧
  s.liveMp = freePhysRefund s.c1 + freePhysRefund s.c2 + freePhysRefund s.c3 + freePhysRefund s.c4 ∧
  s.liveMc = (if MMAP_THRESHOLD ≤ s.c1 then 1 else 0) +
    (if MMAP_THRESHOLD ≤ s.c2 then 1 else 0) +
    (if MMAP_THRESHOLD ≤ s.c3 then 1 else 0) +
    (if MMAP_THRESHOLD ≤ s.c4 then 1 else 0) ∧
  s.liveMp + s.remMp = 6350000 ∧
  s.liveMc + s.remMc = 6

@[expose] def Deser4State.Heap (s : Deser4State) (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor : Nat) : SepProp :=
  DeserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0

@[expose] def Deser4State.GuardHeap (s : Deser4State) (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor pa sa : Nat) : SepProp :=
  DeserGuardHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc pa sa

@[expose] def Deser4State.init (gid0 : Nat) : Deser4State :=
  ⟨gid0, 0, 0, 0, 0, 0, 0, 0, 0, 3800192, 120, 196608, 0, 6350000, 0, 6⟩

theorem Deser4State.init_inv (gid0 : Nat) {bsLen : Nat} (hbs : bsLen ≤ 2097152) :
    (Deser4State.init gid0).Inv bsLen := by
  have ⟨hw0, hc0, _⟩ := vecGrowPot_zero
  have hs0 := fieldSlackPot_zero
  have hr0 : freePhysRefund 0 = 0 := by decide
  have hm0 : ¬ MMAP_THRESHOLD ≤ 0 := by decide
  dsimp only [Deser4State.Inv, Deser4State.init]
  refine ⟨by omega, by decide, by decide, by decide, by decide,
    fun h => absurd h hm0, fun h => absurd h hm0, fun h => absurd h hm0, fun h => absurd h hm0,
    by omega, by omega, by omega, by omega, ?_, by decide, by decide⟩
  simp [hm0]

theorem enter_deser4 (γ : GName) (pl : LinkPlacement) {physAvail slotsAvail paFloor saFloor : Nat}
    (hp : paFloor + 27496752 ≤ physAvail) (hs : saFloor + 2108 ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 : Nat, (Deser4State.init gid0).Heap γ pl paFloor saFloor := by
  have hex : maxNewSlottedGroups 120 + 6 + 6 ≤ 2090 := by decide
  have hp_ov : 4096 * (1 + 2090 / 101) + maxNewSlottedPhys 120 3800192 + 6350000 + 196608 =
      27496752 := by unfold maxNewSlottedPhys; rw [nonMedRootBaseSum_eq]; decide
  have hs_ov : 2 * (1 + 2090 / 101) + 2 * maxNewSlottedRoots 120 + 2 * 6 = 2108 := by decide
  exact enter_deserPoolHeap γ pl (uCap := 120) (wCap := 3800192) (maxExtra := 2090)
    (paFloor := paFloor) (saFloor := saFloor) (remSlack := 196608)
    (remMmapPhys := 6350000) (remMmapCnt := 6)
    hex (by rw [hp_ov]; exact hp) (by rw [hs_ov]; exact hs)

theorem Deser4State.inv_shrink {s : Deser4State} {rem1 rem2 : Nat}
    (hs : s.Inv rem1) (hle : rem2 ≤ rem1) : s.Inv rem2 := by
  rcases hs with ⟨hb, hc1, hc2, hc3, hc4, hu1, hu2, hu3, hu4, hw, hc, hsl, hmp, hmc, hmp_s, hmc_s⟩
  exact ⟨by omega, hc1, hc2, hc3, hc4, hu1, hu2, hu3, hu4, hw, hc, hsl, hmp, hmc, hmp_s, hmc_s⟩

@[expose] def Deser4State.swap12 (s : Deser4State) : Deser4State :=
  ⟨s.gid0, s.c2, s.c1, s.c3, s.c4, s.b2, s.b1, s.b3, s.b4,
    s.remW, s.remCnt, s.remSlack, s.liveMp, s.remMp, s.liveMc, s.remMc⟩

@[expose] def Deser4State.swap13 (s : Deser4State) : Deser4State :=
  ⟨s.gid0, s.c3, s.c2, s.c1, s.c4, s.b3, s.b2, s.b1, s.b4,
    s.remW, s.remCnt, s.remSlack, s.liveMp, s.remMp, s.liveMc, s.remMc⟩

@[expose] def Deser4State.swap14 (s : Deser4State) : Deser4State :=
  ⟨s.gid0, s.c4, s.c2, s.c3, s.c1, s.b4, s.b2, s.b3, s.b1,
    s.remW, s.remCnt, s.remSlack, s.liveMp, s.remMp, s.liveMc, s.remMc⟩

theorem Deser4State.swap12_inv {s : Deser4State} {r : Nat} (hs : s.Inv r) : (s.swap12).Inv r := by
  rcases hs with ⟨hb, c1, c2, c3, c4, u1, u2, u3, u4, hw, hc, hsl, hmp, hmc, hps, hcs⟩
  dsimp only [Deser4State.Inv, Deser4State.swap12]
  exact ⟨by omega, c2, c1, c3, c4, u2, u1, u3, u4,
    by omega, by omega, by omega, by omega, by omega, hps, hcs⟩

theorem Deser4State.swap13_inv {s : Deser4State} {r : Nat} (hs : s.Inv r) : (s.swap13).Inv r := by
  rcases hs with ⟨hb, c1, c2, c3, c4, u1, u2, u3, u4, hw, hc, hsl, hmp, hmc, hps, hcs⟩
  dsimp only [Deser4State.Inv, Deser4State.swap13]
  exact ⟨by omega, c3, c2, c1, c4, u3, u2, u1, u4,
    by omega, by omega, by omega, by omega, by omega, hps, hcs⟩

theorem Deser4State.swap14_inv {s : Deser4State} {r : Nat} (hs : s.Inv r) : (s.swap14).Inv r := by
  rcases hs with ⟨hb, c1, c2, c3, c4, u1, u2, u3, u4, hw, hc, hsl, hmp, hmc, hps, hcs⟩
  dsimp only [Deser4State.Inv, Deser4State.swap14]
  exact ⟨by omega, c4, c2, c3, c1, u4, u2, u3, u1,
    by omega, by omega, by omega, by omega, by omega, hps, hcs⟩

@[expose] def Deser4State.step1 (s : Deser4State) (len : Nat) : Deser4State :=
  ⟨s.gid0, bmNewCap s.c1 len, s.c2, s.c3, s.c4, s.b1 + len, s.b2, s.b3, s.b4,
    bmRemW s.remW s.c1 len, bmRemCnt s.remCnt s.c1 len, bmRemSlack s.remSlack s.c1 len,
    bmLiveMp s.liveMp s.c1 len, bmRemMp s.remMp s.c1 len,
    bmLiveMc s.liveMc s.c1 len, bmRemMc s.remMc s.c1 len⟩

@[expose] def Deser4State.step2 (s : Deser4State) (len : Nat) : Deser4State :=
  ((s.swap12).step1 len).swap12

@[expose] def Deser4State.step3 (s : Deser4State) (len : Nat) : Deser4State :=
  ((s.swap13).step1 len).swap13

@[expose] def Deser4State.step4 (s : Deser4State) (len : Nat) : Deser4State :=
  ((s.swap14).step1 len).swap14

theorem Deser4State.step1_ok {s : Deser4State} {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    BytesMergeDeserBudgetOk s.c1 len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (s.step1 len).Inv nextLen := by
  rcases hs with ⟨hb, hc1, hc2, hc3, hc4, hu1, hu2, hu3, hu4, hw, hc, hsl, hmp, hmc, hps, hcs⟩
  have hr1 := freePhysRefund_le_2b hu1
  have hr2 := freePhysRefund_le_2b hu2
  have hr3 := freePhysRefund_le_2b hu3
  have hr4 := freePhysRefund_le_2b hu4
  have hm1 : (if MMAP_THRESHOLD ≤ s.c1 then 1 else 0) ≤ 1 := by split <;> omega
  have hm2 : (if MMAP_THRESHOLD ≤ s.c2 then 1 else 0) ≤ 1 := by split <;> omega
  have hm3 : (if MMAP_THRESHOLD ≤ s.c3 then 1 else 0) ≤ 1 := by split <;> omega
  have hm4 : (if MMAP_THRESHOLD ≤ s.c4 then 1 else 0) ≤ 1 := by split <;> omega
  have hbm := bmStep_inv_ok (oldCap := s.c1) (oldB := s.b1) (len := len)
    (totalW := s.remW) (totalCnt := s.remCnt) (totalSlack := s.remSlack)
    (liveMp := s.liveMp) (remMp := s.remMp) (liveMc := s.liveMc) (remMc := s.remMc)
    (otherW := vecGrowTierPot s.c2 + vecGrowTierPot s.c3 + vecGrowTierPot s.c4)
    (otherCnt := vecGrowCntPot s.c2 + vecGrowCntPot s.c3 + vecGrowCntPot s.c4)
    (otherSlack := fieldSlackPot s.c2 + fieldSlackPot s.c3 + fieldSlackPot s.c4)
    (otherMp := freePhysRefund s.c2 + freePhysRefund s.c3 + freePhysRefund s.c4)
    (otherMc := (if MMAP_THRESHOLD ≤ s.c2 then 1 else 0) +
      (if MMAP_THRESHOLD ≤ s.c3 then 1 else 0) + (if MMAP_THRESHOLD ≤ s.c4 then 1 else 0))
    (by omega) hpa hsa hc1 hu1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rcases hbm with ⟨hbud, hnc_m, hnc_u, hw', hc', hs', hmp', hmc', hps', hcs'⟩
  refine ⟨hbud, ?_⟩
  dsimp only [Deser4State.Inv, Deser4State.step1] at hmp' hmc' ⊢
  exact ⟨by omega, hnc_m, hc2, hc3, hc4, hnc_u, hu2, hu3, hu4,
    by omega, by omega, by omega,
    hmp'.trans (by clear *- ; omega),
    hmc'.trans (by clear *- ; rw [Nat.add_comm]; simp only [Nat.add_assoc]; congr 3),
    hps'.trans hps, hcs'.trans hcs⟩

theorem Deser4State.step2_ok {s : Deser4State} {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    BytesMergeDeserBudgetOk s.c2 len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (s.step2 len).Inv nextLen := by
  have ⟨hb, hi⟩ := Deser4State.step1_ok (Deser4State.swap12_inv hs) hadd hpa hsa
  exact ⟨hb, Deser4State.swap12_inv hi⟩

theorem Deser4State.step3_ok {s : Deser4State} {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    BytesMergeDeserBudgetOk s.c3 len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (s.step3 len).Inv nextLen := by
  have ⟨hb, hi⟩ := Deser4State.step1_ok (Deser4State.swap13_inv hs) hadd hpa hsa
  exact ⟨hb, Deser4State.swap13_inv hi⟩

theorem Deser4State.step4_ok {s : Deser4State} {remBytes len nextLen paFloor saFloor : Nat}
    (hs : s.Inv remBytes) (hadd : len + nextLen + 1 ≤ remBytes)
    (hpa : 1085440 ≤ paFloor) (hsa : 64 ≤ saFloor) :
    BytesMergeDeserBudgetOk s.c4 len paFloor saFloor
      s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc ∧
    (s.step4 len).Inv nextLen := by
  have ⟨hb, hi⟩ := Deser4State.step1_ok (Deser4State.swap14_inv hs) hadd hpa hsa
  exact ⟨hb, Deser4State.swap14_inv hi⟩

theorem Deser4State.exit_bounds {s : Deser4State} {remBytes : Nat} (hs : s.Inv remBytes) :
    2139236 ≤ s.remMp ∧ 2 ≤ s.remMc := by
  rcases hs with ⟨hb, _, _, _, _, hu1, hu2, hu3, hu4, _, _, _, hmp, hmc, hps, hcs⟩
  have hr1 := freePhysRefund_le_2b hu1
  have hr2 := freePhysRefund_le_2b hu2
  have hr3 := freePhysRefund_le_2b hu3
  have hr4 := freePhysRefund_le_2b hu4
  have hm1 : (if MMAP_THRESHOLD ≤ s.c1 then 1 else 0) ≤ 1 := by split <;> omega
  have hm2 : (if MMAP_THRESHOLD ≤ s.c2 then 1 else 0) ≤ 1 := by split <;> omega
  have hm3 : (if MMAP_THRESHOLD ≤ s.c3 then 1 else 0) ≤ 1 := by split <;> omega
  have hm4 : (if MMAP_THRESHOLD ≤ s.c4 then 1 else 0) ≤ 1 := by split <;> omega
  omega

theorem Deser4State.exit_heap (s : Deser4State) (γ : GName) (pl : LinkPlacement)
    (paFloor saFloor : Nat) :
    s.Heap γ pl paFloor saFloor ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + s.remMp + s.remSlack) (saFloor + 2 * s.remMc) :=
  exit_deserPoolHeap γ pl s.gid0 120 3800192 2090 paFloor saFloor
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc 0 0

end LibsignalBinary.Proofs.Protocol.PoolAlloc4f
