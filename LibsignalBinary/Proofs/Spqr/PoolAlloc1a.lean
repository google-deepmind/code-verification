/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeState -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec

/-!
# Shared `.gib2` Pool Environment & Zero-Cost Cushion Wrappers (`Spqr.PoolAlloc1a`)

Part of [LibsignalBinary](../../../README.md).

Defines target pool budget constants (`32 MiB / 4,096` slots for `spqr::decode_state`,
`64 MiB / 16,384` slots for `spqr::recv`), `SpqrPoolEnv`, single-pool `mShared` ↔ `DeserHeap0`
switching without warmup loss, and `0`-cost `rust_dealloc` / `dropGlue` / known-`.ok`
`decode_varint` wrappers on `DeserHeap0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc1a

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails GName AbiSpec AbiCallOk
  ptsTo sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngIface Gib2IfacePred MallocngBlock MallocngHeapPAt
  mkMallocngIfaceGib2 freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1.Proto (decodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Wire.Prost (ProstCodeCtx prost_decode_error_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply mallocngHeapP_rebudget)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (
  DeserPoolPredCore DeserPoolBPred deserPoolPredCore_init deserPoolPredCore_pe_se_floor
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap DeserHeap0 mkDeserPoolIface mkDeserPoolIface_heap mkDeserPoolIface_freeStackNeed
  deserHeap0_lend deserPoolHeap_absorb exit_deserPoolHeap
)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostDecodeVarintSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeState (ProstErrorPlacement)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (ProtoEncodePlacement ProtoVarintCodeCtx)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDec (prost_decode_varint_atom_ok)

/-! ## 1. Pooled `spqr` Budget Constants -/

/-- Pooled physical-memory budget (`32 MiB`) for `spqr::decode_state` (`dmp`). -/
@[expose] def SPQR_DECODE_POOL_PHYS : Nat := 33554432

/-- Pooled VMA-slot budget (`4,096` slots) for `spqr::decode_state` (`dms`). -/
@[expose] def SPQR_DECODE_POOL_SLOTS : Nat := 4096

/-- Pooled physical-memory budget (`64 MiB`) for `spqr::recv` (`spqrRecvPhys`). -/
@[expose] def SPQR_RECV_POOL_PHYS : Nat := 67108864

/-- Pooled VMA-slot budget (`16,384` slots) for `spqr::recv` (`spqrRecvSlots`). -/
@[expose] def SPQR_RECV_POOL_SLOTS : Nat := 16384

/-- Marginal physical-byte budget (`8 MiB`) inside `SPQR_DECODE_POOL_PHYS` after `24 MiB` warmup. -/
@[expose] def SPQR_DECODE_MARGINAL_PHYS : Nat := 8388608

/-- Marginal VMA-slot budget (`3,584` slots) inside `SPQR_DECODE_POOL_SLOTS` after `512` warmup. -/
@[expose] def SPQR_DECODE_MARGINAL_SLOTS : Nat := 3584

/-- Marginal physical-byte budget (`40 MiB`) inside `SPQR_RECV_POOL_PHYS` after `24 MiB` warmup. -/
@[expose] def SPQR_SHARED_MARGINAL_PHYS : Nat := 41943040

/-- Marginal VMA-slot budget (`15,872` slots) inside `SPQR_RECV_POOL_SLOTS` after `512` warmup. -/
@[expose] def SPQR_SHARED_MARGINAL_SLOTS : Nat := 15872

/-! ## 2. `SpqrPoolEnv`, Shared Pool Interface (`mShared`), & `DeserHeap0` Switching -/

/-- Shared `.gib2` `mallocng` + `Runtime` context bundle for pooled `Spqr` contracts. -/
structure SpqrPoolEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (γ : GName) where
  hplM : MallocngPlacement pl
  muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl
  auxvPtr : BitVec 64
  pairs : List (BitVec 64 × BitVec 64)
  randPtr : BitVec 64
  rand16 : List (BitVec 8)
  secureByte : BitVec 8
  hplR : RuntimePlacement pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx

/-- Underlying unpooled `.gib2` `MallocngIface` associated with `env`. -/
@[expose] def SpqrPoolEnv.mGib2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) : MallocngIface onExit pl :=
  mkMallocngIfaceGib2 env.hplM env.muslDeps env.auxvPtr env.pairs
    env.randPtr env.rand16 env.secureByte γ

/-- Cushion-lending `MallocngIface` over `DeserPoolHeap`. -/
@[expose] def SpqrPoolEnv.mLend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    MallocngIface onExit pl :=
  mkDeserPoolIface env.hplM env.muslDeps env.auxvPtr env.pairs
    env.randPtr env.rand16 env.secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400

/-- Shared single-pool `MallocngIface` (`bPhys = 0, bSlots = 0, remPhys = 0, remSlots6400 = 0`)
on which `TopApi.spqr_recv_sym_ok` and unpooled `Spqr` callees execute directly while pooled
callees switch to and from `DeserHeap0` with zero warmup overhead. -/
@[expose] def SpqrPoolEnv.mShared {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) : MallocngIface onExit pl :=
  env.mLend gid0 ma0 m0 paFloor saFloor 0 0 0 0

@[simp] theorem SpqrPoolEnv.mGib2_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ) :
    env.mGib2.Block = MallocngBlock γ := rfl

@[simp] theorem SpqrPoolEnv.mGib2_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ) :
    env.mGib2.Heap = MallocngHeapPAt .gib2 Gib2IfacePred γ pl := rfl

@[simp] theorem SpqrPoolEnv.mLend_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).Block =
      MallocngBlock γ := rfl

@[simp] theorem SpqrPoolEnv.mLend_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).Heap =
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 := rfl

@[simp] theorem SpqrPoolEnv.mShared_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).Block = MallocngBlock γ := rfl

@[simp] theorem SpqrPoolEnv.mShared_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).Heap =
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 0 0 := rfl

@[simp] theorem SpqrPoolEnv.mShared_mallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).mallocStackNeed = 4880 := rfl

@[simp] theorem SpqrPoolEnv.mShared_reallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).reallocStackNeed = 4960 := rfl

@[simp] theorem SpqrPoolEnv.mShared_freeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).freeStackNeed = 1680 := rfl

theorem SpqrPoolEnv.hmLend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    ctx ⊢ (env.mLend gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).Ctx :=
  env.hm

theorem SpqrPoolEnv.hmShared {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    ctx ⊢ (env.mShared gid0 ma0 m0 paFloor saFloor).Ctx :=
  env.hm

private theorem deserPoolPredCore_mono_rem
    {gid0 ma0 m0 rp1 rp2 rs1 rs2 pa1 pa2 pe1 pe2 sa1 sa2 se1 se2 : Nat}
    {st : VerifiedLibraries.Mallocng.Pure.MallocngState}
    (hP : DeserPoolPredCore gid0 ma0 m0 rp1 rs1 st pa1 pe1 sa1 se1)
    (hp : rp2 + pe1 ≤ rp1 + pe2)
    (hs : rs2 + 6400 * se1 ≤ rs1 + 6400 * se2) :
    DeserPoolPredCore gid0 ma0 m0 rp2 rs2 st pa2 pe2 sa2 se2 := by
  obtain ⟨hgid, hma, hm0, hmb, hop, hwf, tagOf, ru, cuL, cu15, cu19, m63, htwf, hcaps, hmc, hp0, hs0⟩ := hP
  exact ⟨hgid, hma, hm0, hmb, hop, hwf, tagOf, ru, cuL, cu15, cu19, m63, htwf, hcaps, hmc,
    by omega, by omega⟩

/-- Enters `DeserHeap0` directly from `MallocngHeapPAt .gib2 Gib2IfacePred` with floor
`(paFloor, saFloor)` and marginal budget `(remPhys, remSlots6400)`. -/
theorem enter_deserHeap0_any (γ : GName) (pl : LinkPlacement)
    {physAvail slotsAvail paFloor saFloor remPhys remSlots6400 : Nat}
    (hp : DESER_WARMUP_PHYS + paFloor + remPhys ≤ physAvail)
    (hs : 512 + saFloor + (remSlots6400 + 6399) / 6400 ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 ma0 m0 : Nat,
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 := by
  unfold DeserHeap0 DeserPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  let totP := paFloor + remPhys
  let totS := 6400 * saFloor + remSlots6400
  have hdiv : (totS + 6399) / 6400 = saFloor + (remSlots6400 + 6399) / 6400 := by
    dsimp only [totS]; omega
  let peRem := (physAvail + pe) - (DESER_WARMUP_PHYS + totP)
  let seRem := (slotsAvail + se) - (512 + (totS + 6399) / 6400)
  have hinit := deserPoolPredCore_init (pa := 0) (sa := 0) (pe1 := peRem) (se1 := seRem)
    (budgetPhys := totP) (budgetSlots6400 := totS) hinv
  have hpe_eq : peRem + DESER_WARMUP_PHYS + totP = physAvail + pe := by dsimp [peRem, totP]; omega
  have hse_eq : seRem + 512 + (totS + 6399) / 6400 = slotsAvail + se := by
    dsimp [seRem]; rw [hdiv]; omega
  rw [hpe_eq, hse_eq] at hinit
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st.metaAreas.length)
  refine Entails.trans ?_ (sepExists_intro _ (st.groups.length + freeMetaSupply st))
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (physAvail + pe))
  refine Entails.trans ?_ (sepExists_intro _ (slotsAvail + se))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv, by omega, ?_⟩ ?_
  · unfold DeserPoolBPred
    exact ⟨by simpa using hinit, by unfold Gib2IfacePred at hgib ⊢; omega⟩
  · rw [Nat.zero_add, Nat.zero_add]; exact Entails.rfl

/-- Enters `(env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa` from
`MallocngHeapPAt .gib2 Gib2IfacePred`. -/
theorem enter_spqrSharedPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    {physAvail slotsAvail paFloor saFloor pa sa : Nat}
    (hp : DESER_WARMUP_PHYS + paFloor + pa ≤ physAvail)
    (hs : 512 + saFloor + sa ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa := by
  dsimp only [SpqrPoolEnv.mShared, SpqrPoolEnv.mLend]
  simp only [mkDeserPoolIface_heap]
  unfold DeserPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  have hdiv : (6400 * saFloor + 0 + 6399) / 6400 = saFloor := by omega
  let peRem := (physAvail - pa + pe) - (DESER_WARMUP_PHYS + (paFloor + 0))
  let seRem := (slotsAvail - sa + se) - (512 + (6400 * saFloor + 0 + 6399) / 6400)
  have hinit := deserPoolPredCore_init (pa := pa) (sa := sa) (pe1 := peRem) (se1 := seRem)
    (budgetPhys := paFloor + 0) (budgetSlots6400 := 6400 * saFloor + 0) hinv
  have hpe_eq : peRem + DESER_WARMUP_PHYS + (paFloor + 0) = physAvail - pa + pe := by
    dsimp [peRem]; omega
  have hse_eq : seRem + 512 + (6400 * saFloor + 0 + 6399) / 6400 = slotsAvail - sa + se := by
    dsimp [seRem]; rw [hdiv]; omega
  rw [hpe_eq, hse_eq] at hinit
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st.metaAreas.length)
  refine Entails.trans ?_ (sepExists_intro _ (st.groups.length + freeMetaSupply st))
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (physAvail - pa + pe))
  refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - sa + se))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv, by omega, ?_⟩ ?_
  · unfold DeserPoolBPred
    exact ⟨by simpa using hinit, by unfold Gib2IfacePred at hgib ⊢; omega⟩
  · rw [show pa + (physAvail - pa + pe) = physAvail + pe by omega,
        show sa + (slotsAvail - sa + se) = slotsAvail + se by omega]
    exact Entails.rfl

/-- Exits `(env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa` back to
`MallocngHeapPAt .gib2 Gib2IfacePred`. -/
theorem exit_spqrSharedPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + pa) (saFloor + sa) :=
  exit_deserPoolHeap γ pl (by decide) (by decide)

/-- Carves a `(dP, 6400 * dS)` `DeserHeap0` slice out of `mShared.Heap pa sa`. -/
theorem sharedPool_to_deserHeap0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    {gid0 ma0 m0 paFloor saFloor pa sa dP dS : Nat}
    (hp : dP ≤ pa) (hs : dS ≤ sa) :
    (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ⊢
      DeserHeap0 γ pl gid0 ma0 m0 (paFloor + (pa - dP)) (saFloor + (sa - dS)) dP (6400 * dS) := by
  dsimp only [SpqrPoolEnv.mShared, SpqrPoolEnv.mLend]
  rw [mkDeserPoolIface_heap]
  unfold DeserHeap0 DeserPoolHeap
  refine mallocngHeapP_rebudget fun st pe1 se1 _ hP => ?_
  refine ⟨pa + pe1, sa + se1, by omega, by omega, ?_⟩
  dsimp only [DeserPoolBPred] at hP ⊢
  exact ⟨deserPoolPredCore_mono_rem hP.1 (by omega) (by omega),
    by have := hP.2; unfold Gib2IfacePred at *; omega⟩

/-- Returns a `DeserHeap0` slice back into `mShared.Heap paRem saRem` with zero loss. -/
theorem deserHeap0_to_sharedPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor paRem saRem remP remS : Nat) :
    DeserHeap0 γ pl gid0 ma0 m0 (paFloor + paRem) (saFloor + saRem) remP remS ⊢
      (env.mShared gid0 ma0 m0 paFloor saFloor).Heap paRem saRem := by
  dsimp only [SpqrPoolEnv.mShared, SpqrPoolEnv.mLend]
  rw [mkDeserPoolIface_heap]
  unfold DeserHeap0 DeserPoolHeap
  refine mallocngHeapP_rebudget fun st pe1 se1 _ hP => ?_
  dsimp only [DeserPoolBPred] at hP ⊢
  rw [Nat.add_zero, Nat.add_zero] at hP ⊢
  obtain ⟨hpe_fl, hse_fl⟩ := deserPoolPredCore_pe_se_floor hP.1
  refine ⟨pe1 - paRem, se1 - saRem, by omega, by omega, ?_⟩
  exact ⟨deserPoolPredCore_mono_rem hP.1 (by omega) (by omega),
    by have := hP.2; unfold Gib2IfacePred at *; omega⟩

/-! ## 3. Zero-Cost Dealloc, `dropGlue`, & `decode_varint` Wrappers on `DeserHeap0` -/

private theorem freeBlockBudgetSpec_stackNeed (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockBudgetSpec heap block ptr req pa sa sn).stackNeed = sn := rfl

private theorem freeBlockNoRefundSpec_stackNeed (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).stackNeed = sn := rfl

private theorem dropGlueSpec_stackNeed (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (sz : Nat) (ownPred : SepProp) (pa sa sn : Nat) :
    (dropGlueSpec heap ptr sz ownPred pa sa sn).stackNeed = sn := rfl

private theorem prostDecodeVarintSpec_stackNeed (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs pa sa pn sn stk).stackNeed =
      stk := rfl

/-- `rust_dealloc` (`extRustDeallocSym`) executes at `0` marginal cost on `DeserHeap0`. -/
theorem rust_dealloc_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockNoRefundSpec
        (fun _ _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS)
        (MallocngBlock γ) ptr req 0 0 1680) := by
  let m0Iface := env.mLend gid0 ma0 m0 paFloor saFloor 0 0 remP remS
  have hsym : extRustDeallocSym = rustDeallocSym := rfl
  rw [hsym]
  have hcall := rust_dealloc_block_in_runtime_ctx m0Iface ptr req 0 0
    env.hplR env.hrt (env.hmLend gid0 ma0 m0 paFloor saFloor 0 0 remP remS)
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m0Iface.Heap m0Iface.Block ptr req 0 0 m0Iface.freeStackNeed)
    (by rw [freeBlockBudgetSpec_stackNeed, freeBlockNoRefundSpec_stackNeed]
        dsimp only [m0Iface, SpqrPoolEnv.mLend]; rw [mkDeserPoolIface_freeStackNeed])
    (fun _ => Entails.rfl) (fun _ _ => ?_) hcall
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec, m0Iface, SpqrPoolEnv.mLend]
  rw [mkDeserPoolIface_heap]
  exact (env.mLend gid0 ma0 m0 paFloor saFloor 0 0 remP remS).Heap_mono
    (Nat.zero_le _) (Nat.zero_le _)

/-- Any `dropGlueSpec` proved over `m.Heap` at `(pa := 0, sa := 0)` lifts directly onto
`DeserHeap0` at `0` marginal cost. -/
theorem dropGlue_deserHeap0_of_iface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    {target : BitVec 64} {ptr : BitVec 64} {sz stk : Nat} {Own : SepProp}
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat)
    (hdrop : AbiCallOk onExit target ctx
      (dropGlueSpec (env.mLend gid0 ma0 m0 paFloor saFloor 0 0 remP remS).Heap
        ptr sz Own 0 0 stk)) :
    AbiCallOk onExit target ctx
      (dropGlueSpec (fun _ _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS)
        ptr sz Own 0 0 stk) := by
  refine AbiCallOk.conseq
    (spec := dropGlueSpec (env.mLend gid0 ma0 m0 paFloor saFloor 0 0 remP remS).Heap
      ptr sz Own 0 0 stk)
    (by rw [dropGlueSpec_stackNeed, dropGlueSpec_stackNeed])
    (fun _ => Entails.rfl) (fun _ _ => ?_) hdrop
  dsimp only [dropGlueSpec, SpqrPoolEnv.mLend]
  simp only [mkDeserPoolIface_heap]
  refine sepExists_elim fun pa' => ?_
  refine Entails.trans ?_ (sepExists_intro _ pa')
  exact sepConj_mono_right _ (sepConj_mono_right _
    (deserPoolHeap_absorb γ pl (Nat.zero_le pa') (Nat.le_refl 0)))

/-- `AbiSpec` for `prost::encoding::varint::decode_varint` on a known-valid varint prefix
(`decodeVarint bs = .ok (val, bs')`), spending `0` marginal bytes and `0` marginal slots on
`DeserHeap0`. -/
@[expose] def prostDecodeVarintOkPoolSpec (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs bs' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) : AbiSpec where
  stackNeed := 160 + 4880
  pre := fun rb =>
    ⌜rb.x0 = bufPtrPtr⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
    ptsTo dataPtr dq bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS

private theorem prostDecodeVarintOkPoolSpec_stackNeed (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs bs' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (prostDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr dataPtr dq bs bs' val
      gid0 ma0 m0 paFloor saFloor remP remS).stackNeed = 160 + 4880 := rfl

@[simp] theorem prostDecodeVarintOkPoolSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs bs' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (prostDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr dataPtr dq bs bs' val
      gid0 ma0 m0 paFloor saFloor remP remS).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostDecodeVarintOkPoolSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs bs' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (prostDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr dataPtr dq bs bs' val
      gid0 ma0 m0 paFloor saFloor remP remS).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Known-`.ok` `decode_varint` runs on `DeserHeap0` at `0` marginal cost by lending and absorbing
`DeserPoolPred`'s `9.5 MiB / 200`-slot cushion. -/
theorem prost_decode_varint_ok_deserHeap0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs bs' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat)
    (hbs_lt : bs.length < 2 ^ 64)
    (hdv : decodeVarint bs = .ok (val, bs'))
    (hplV : ProtoEncodePlacement pl) (hplE : ProstErrorPlacement pl)
    (hctxV : ctx ⊢ ProtoVarintCodeCtx pl) (hctxP : ctx ⊢ ProstCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr dataPtr dq bs bs' val
        gid0 ma0 m0 paFloor saFloor remP remS) := by
  let bP := mallocPhysCost 72
  let bS := mallocSlotsCost 72
  have hbP : bP ≤ 9000000 := by
    dsimp [bP, mallocPhysCost, VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD]; decide
  have hbS : bS ≤ 180 := by
    dsimp [bS, mallocSlotsCost, VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD]; decide
  let mL := env.mLend gid0 ma0 m0 paFloor saFloor bP bS remP remS
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) env.hplR env.hrt
  have herr : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr Spqr.Defs.extProstDecodeErrorFromSym) ctx
        (Wire.Prost.prostDecodeErrorFromSpec mL.Heap mL.Block kindPtr .full kindBytes pa sa 4880) :=
    fun kindPtr kindBytes pa sa =>
      prost_decode_error_from_sym_ok mL.Heap mL.Block kindPtr .full kindBytes pa sa 4880
        hplE.sym_err_from
        (Entails.trans hctxP (by unfold ProstCodeCtx; sep_cancel))
        hplE.ven_from_shim hplE.ven_from_alloc hshim
        (rust_alloc_in_runtime_ctx mL pa sa env.hplR env.hrt
          (env.hmLend gid0 ma0 m0 paFloor saFloor bP bS remP remS))
  have hraw := prost_decode_varint_atom_ok mL.Heap mL.Block bufPtrPtr slicePtr dataPtr dq bs
    bP bS 4880 hbs_lt hplV hctxV herr
  refine AbiCallOk.conseq
    (spec := prostDecodeVarintSpec mL.Heap mL.Block bufPtrPtr slicePtr dataPtr dq bs
      bP bS bP bS (160 + 4880))
    (by rw [prostDecodeVarintSpec_stackNeed, prostDecodeVarintOkPoolSpec_stackNeed])
    (fun rb => ?_) (fun _ _ => ?_) hraw
  · dsimp only [prostDecodeVarintOkPoolSpec, prostDecodeVarintSpec, mL, SpqrPoolEnv.mLend]
    rw [mkDeserPoolIface_heap]
    refine pure_sepConj_elim_left fun hx0 =>
      pure_sepConj_intro_left ⟨hx0, Nat.le_refl _, Nat.le_refl _⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (deserHeap0_lend γ pl hbP hbS))
  · dsimp only [prostDecodeVarintOkPoolSpec, prostDecodeVarintSpec, mL, SpqrPoolEnv.mLend]
    rw [hdv, mkDeserPoolIface_heap]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (deserPoolHeap_absorb γ pl (Nat.le_refl bP) (Nat.le_refl bS))))

end LibsignalBinary.Proofs.Spqr.PoolAlloc1a
