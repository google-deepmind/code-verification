/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Canon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2

/-!
# Top-Level Pooled `spqr::decode_state` Barrel (`Spqr.PoolAlloc4`)

Part of [LibsignalBinary](../../../README.md).

Provides the top-level pooled `spqr::decode_state` interface for both:
1. `SpqrRemainingPoolLeaves` in `Spqr/PoolAlloc.lean`:
   - `spqrDecodeStatePoolSN` (`7,824` B), `spqrDecodeStatePoolPhys` (`3,500,000` B under
     `TopStateTight`), `spqrDecodeStatePoolSlots` (`512` slots);
   - `spqrDecodeStatePoolPhys_le` (`≤ 4,000,000`) and `spqrDecodeStatePoolSlots_le` (`≤ 600`);
   - unconditional `spqr_decode_state_shared_sym_ok` (and `spqr_decode_state_mShared_sym_ok`) on
     `(env.mShared gid0 ma0 m0 paFloor saFloor).Heap`.
2. `.gib2` pooled entrypoints matching `CliSpqrSendExtDeps.decode_state_ok` and `LinkSpqrPanics`:
   - `spqr_decode_state_pool_sym_ok` (`32 MiB = SPQR_DECODE_POOL_PHYS`,
     `4,096 = SPQR_DECODE_POOL_SLOTS`);
   - `spqr_decode_state_cli_pool_sym_ok` (budget-monotonicity wrapper taking
     `bs.length ≤ 300000` and `TopStateTight F K bs`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc4

export LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS
  SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc4a1 (SpqrDecodePoolDeps)
export LibsignalBinary.Proofs.Spqr.PoolAlloc4b (
  PqStateCanonicalOk pqStatePoolPhys pqStatePoolSlots6400 topStateTight_canonical_and_budget
)
export LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Canon (
  spqr_decode_state_canonical_shared_atom_ok spqr_decode_state_canonical_shared_sym_ok
)

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp StackBelow VaGranularity
  pers_and_eq_sepConj ptsToUninit pure_intro pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepAnd_intro sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (
  Gib2IfacePred MallocngBlock MallocngHeapPAt
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WirePlacement)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn spqrDecodeStateSym)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (mShared_heap_le_max)

/-! ## 1. Pooled `spqr::decode_state` Cost Model & `SpqrRemainingPoolLeaves` Bounds -/

/-- Pooled stack budget (`7,824` B) for `spqr::decode_state`. -/
@[expose] def spqrDecodeStatePoolSN : Nat := 7824

/-- Pooled marginal physical-byte cost (`3,500,000` B under `TopStateTight F K bs`). -/
@[expose] noncomputable def spqrDecodeStatePoolPhys (F : ShaCompress) (K : MlKem)
    (bs : List (BitVec 8)) : Nat :=
  @ite _ (TopStateTight F K bs) (Classical.propDecidable _) 3500000 (MAX_MALLOC_REQ + 1)

/-- Pooled marginal VMA-slot cost (`512` slots). -/
@[expose] def spqrDecodeStatePoolSlots (_F : ShaCompress) (_K : MlKem)
    (_bs : List (BitVec 8)) : Nat := 512

theorem spqrDecodeStatePoolPhys_eq_of_tight (F : ShaCompress) (K : MlKem) {bs : List (BitVec 8)}
    (htight : TopStateTight F K bs) :
    spqrDecodeStatePoolPhys F K bs = 3500000 := by
  simp only [spqrDecodeStatePoolPhys, htight, ↓reduceIte]

theorem spqrDecodeStatePoolPhys_le (F : ShaCompress) (K : MlKem) (bs : List (BitVec 8))
    (htight : TopStateTight F K bs) :
    spqrDecodeStatePoolPhys F K bs ≤ 4000000 := by
  rw [spqrDecodeStatePoolPhys_eq_of_tight F K htight]; decide

theorem spqrDecodeStatePoolSlots_le (F : ShaCompress) (K : MlKem) (bs : List (BitVec 8))
    (_htight : TopStateTight F K bs) :
    spqrDecodeStatePoolSlots F K bs ≤ 600 := by
  unfold spqrDecodeStatePoolSlots; decide

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]; exact sepAnd_intro h Entails.rfl

/-! ## 2. Unconditional Shared-Pool Contract (`SpqrRemainingPoolLeaves.decode_state_shared_ok`) -/

/-- Unconditional symbol-addressed `spqr::decode_state` contract on
`(D.env.mShared gid0 ma0 m0 paFloor saFloor).Heap`, matching
`SpqrRemainingPoolLeaves.decode_state_shared_ok`. -/
theorem spqr_decode_state_shared_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec (D.env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        vecPtr sretPtr dq bs pa sa
        (spqrDecodeStatePoolPhys F K bs) (spqrDecodeStatePoolSlots F K bs)
        spqrDecodeStatePoolSN) := by
  by_cases htight : TopStateTight F K bs
  · obtain ⟨s, hbs_eq, _hne, hbs_len, hdec, hcan, hphys, hslots⟩ :=
      topStateTight_canonical_and_budget F K htight
    rw [spqrDecodeStatePoolPhys_eq_of_tight F K htight]
    exact spqr_decode_state_canonical_shared_sym_ok D gid0 ma0 m0 paFloor saFloor
      vecPtr sretPtr dq bs s pa sa 3500000 512 7824
      hbs_eq (Nat.le_trans hbs_len (by decide)) hdec hcan hphys (by omega) (Nat.le_refl 7824)
  · intro rb cap _hsp _hcap
    have hnot : spqrDecodeStatePoolPhys F K bs = MAX_MALLOC_REQ + 1 := by
      simp only [spqrDecodeStatePoolPhys, htight, ↓reduceIte]
    have hmax := mShared_heap_le_max D.env gid0 ma0 m0 paFloor saFloor pa sa
    refine Reaches.mono_pre
      (P' := ⌜pa ≤ MAX_MALLOC_REQ⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (spqrDecodeStateSpec (D.env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
            vecPtr sretPtr dq bs pa sa
            (spqrDecodeStatePoolPhys F K bs) (spqrDecodeStatePoolSlots F K bs)
            spqrDecodeStatePoolSN).pre rb))
      (keep_pure (Entails.trans (by dsimp only [spqrDecodeStateSpec]; sep_cancel) hmax)) ?_
    refine Reaches.pure_left fun hle_max => ?_
    dsimp only [spqrDecodeStateSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧
          vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecPtr.toNat % 8 = 0 ∧
          sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
          bs.length < 2 ^ 62 ∧
          spqrDecodeStatePoolPhys F K bs ≤ pa ∧ spqrDecodeStatePoolSlots F K bs ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 0x160 ∗
          SpqrByteVecOwn (MallocngBlock γ) vecPtr dq bs ∗
          (D.env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa))
      (by sep_perm) ?_
    exact Reaches.pure_left fun ⟨_, _, _, _, _, _, _, hge_need, _⟩ =>
      False.elim (by rw [hnot] at hge_need; omega)

/-- Flat-parameter wrapper around `spqr_decode_state_shared_sym_ok` for direct wiring into
`SpqrRemainingPoolLeaves.decode_state_shared_ok`. -/
theorem spqr_decode_state_mShared_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hplW : WirePlacement pl) (hwctx : ctx ⊢ WireLoadedCtx pl)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        vecPtr sretPtr dq bs pa sa
        (spqrDecodeStatePoolPhys F K bs) (spqrDecodeStatePoolSlots F K bs)
        spqrDecodeStatePoolSN) :=
  spqr_decode_state_shared_sym_ok F K ⟨env, hpl, hctx, hro, hplW, hwctx⟩
    gid0 ma0 m0 paFloor saFloor vecPtr sretPtr dq bs pa sa

/-! ## 3. Top-Level `.gib2` Pooled Entrypoints (`32 MiB` / `4,096` Slots & CLI Wrapper) -/

/-- Pooled `.gib2` `spqr::decode_state` contract (`32 MiB = SPQR_DECODE_POOL_PHYS`,
`4,096 = SPQR_DECODE_POOL_SLOTS`, `stackNeed ≥ 7,824`) under `TopStateTight F K bs`. -/
theorem spqr_decode_state_pool_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (htight : TopStateTight F K bs)
    (hstack : spqrDecodeStatePoolSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec D.env.mGib2.Heap D.env.mGib2.Block vecHdrPtr sretPtr dq bs
        pa sa SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [spqrDecodeStateSpec, SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]
  let rest0 := ptsToUninit sretPtr 0x160 ∗
    SpqrByteVecOwn (MallocngBlock γ) vecHdrPtr dq bs ∗ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧
        vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecHdrPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        bs.length < 2 ^ 62 ∧
        SPQR_DECODE_POOL_PHYS ≤ pa ∧ SPQR_DECODE_POOL_SLOTS ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by dsimp only [rest0]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx8, hv24, hv_al, hsr160, hsr_al, hlen62, hpa, hsa⟩ => ?_
  have henter := enter_spqrSharedPool D.env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - SPQR_DECODE_POOL_PHYS) (saFloor := sa - SPQR_DECODE_POOL_SLOTS)
    (pa := SPQR_DECODE_MARGINAL_PHYS) (sa := SPQR_DECODE_MARGINAL_SLOTS)
    (by unfold DESER_WARMUP_PHYS SPQR_DECODE_POOL_PHYS SPQR_DECODE_MARGINAL_PHYS at *; omega)
    (by unfold SPQR_DECODE_POOL_SLOTS SPQR_DECODE_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (D.env.mShared gid0 ma0 m0 (pa - SPQR_DECODE_POOL_PHYS) (sa - SPQR_DECODE_POOL_SLOTS)).Heap
          SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn (MallocngBlock γ) vecHdrPtr dq bs))
    (by dsimp only [rest0]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_DECODE_POOL_PHYS
  let saFloor := sa - SPQR_DECODE_POOL_SLOTS
  have hp_need : spqrDecodeStatePoolPhys F K bs ≤ SPQR_DECODE_MARGINAL_PHYS :=
    Nat.le_trans (spqrDecodeStatePoolPhys_le F K bs htight) (by decide)
  have hs_need : spqrDecodeStatePoolSlots F K bs ≤ SPQR_DECODE_MARGINAL_SLOTS :=
    Nat.le_trans (spqrDecodeStatePoolSlots_le F K bs htight) (by decide)
  have hcall := spqr_decode_state_shared_sym_ok F K D gid0 ma0 m0 paFloor saFloor vecHdrPtr
    sretPtr dq bs SPQR_DECODE_MARGINAL_PHYS SPQR_DECODE_MARGINAL_SLOTS rb cap hsp
    (Nat.le_trans hstack hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrDecodeStateSpec, SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool D.env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    sep_rw [hexit]; sep_perm
  · dsimp only [spqrDecodeStateSpec]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left
          ⟨hx0, hx8, hv24, hv_al, hsr160, hsr_al, hlen62, hp_need, hs_need⟩ Entails.rfl))))
    sep_perm

/-- Drop-in match for `CliSpqrSendExtDeps.decode_state_ok` at any
`physNeed ≥ SPQR_DECODE_POOL_PHYS`, `slotsNeed ≥ SPQR_DECODE_POOL_SLOTS`, and
`stackNeed ≥ spqrDecodeStatePoolSN`. -/
theorem spqr_decode_state_cli_pool_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (hphys : SPQR_DECODE_POOL_PHYS ≤ physNeed)
    (hslots : SPQR_DECODE_POOL_SLOTS ≤ slotsNeed)
    (hstack : spqrDecodeStatePoolSN ≤ stackNeed)
    (_hbs_len : bs.length ≤ 300000)
    (htight : TopStateTight F K bs) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec D.env.mGib2.Heap D.env.mGib2.Block vecHdrPtr sretPtr dq bs
        pa sa physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := spqrDecodeStateSpec D.env.mGib2.Heap D.env.mGib2.Block vecHdrPtr sretPtr dq bs
      pa sa SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (spqr_decode_state_pool_sym_ok F K D vecHdrPtr sretPtr dq bs pa sa stackNeed htight hstack)
  · dsimp only [spqrDecodeStateSpec]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨h0, h1, h2, h3, h4, h5, h6, Nat.le_trans hphys hp, Nat.le_trans hslots hs⟩ Entails.rfl
  · dsimp only [spqrDecodeStateSpec]
    refine sepExists_elim fun pa' => sepExists_elim fun sa' => pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Pooled `.gib2` physical-byte cost (`32 MiB` under `TopStateTight`, vacuous fallback otherwise). -/
@[expose] noncomputable def spqrDecodeStateGib2Phys (F : ShaCompress) (K : MlKem)
    (bs : List (BitVec 8)) : Nat :=
  @ite _ (TopStateTight F K bs) (Classical.propDecidable _) SPQR_DECODE_POOL_PHYS (MAX_MALLOC_REQ + 1)

/-- Unconditional `.gib2` `spqr::decode_state` contract (`32 MiB / 4,096` slots under
`TopStateTight F K bs`), matching `LinkSpqrPanics`'s unguarded `decode_state_ok` signature. -/
theorem spqr_decode_state_gib2_uncond_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : spqrDecodeStatePoolSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec D.env.mGib2.Heap D.env.mGib2.Block vecHdrPtr sretPtr dq bs
        pa sa (spqrDecodeStateGib2Phys F K bs) SPQR_DECODE_POOL_SLOTS stackNeed) := by
  by_cases htight : TopStateTight F K bs
  · have heq : spqrDecodeStateGib2Phys F K bs = SPQR_DECODE_POOL_PHYS := by
      simp only [spqrDecodeStateGib2Phys, htight, ↓reduceIte]
    rw [heq]
    exact spqr_decode_state_pool_sym_ok F K D vecHdrPtr sretPtr dq bs pa sa stackNeed htight hstack
  · intro rb cap _hsp _hcap
    have hnot : spqrDecodeStateGib2Phys F K bs = MAX_MALLOC_REQ + 1 := by
      simp only [spqrDecodeStateGib2Phys, htight, ↓reduceIte]
    have hmax : D.env.mGib2.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ := by
      dsimp only [SpqrPoolEnv.mGib2_heap]
      unfold MallocngHeapPAt
      refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
        sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨_, _, hgib⟩ => ?_
      unfold Gib2IfacePred VaGranularity.slotBytes at hgib; dsimp only at hgib; unfold MAX_MALLOC_REQ
      exact pure_intro (by omega)
    refine Reaches.mono_pre
      (P' := ⌜pa ≤ MAX_MALLOC_REQ⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (spqrDecodeStateSpec D.env.mGib2.Heap D.env.mGib2.Block vecHdrPtr sretPtr dq bs pa sa
            (spqrDecodeStateGib2Phys F K bs) SPQR_DECODE_POOL_SLOTS stackNeed).pre rb))
      (keep_pure (Entails.trans (by dsimp only [spqrDecodeStateSpec]; sep_cancel) hmax)) ?_
    refine Reaches.pure_left fun _ => ?_
    dsimp only [spqrDecodeStateSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧
          vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecHdrPtr.toNat % 8 = 0 ∧
          sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
          bs.length < 2 ^ 62 ∧
          spqrDecodeStateGib2Phys F K bs ≤ pa ∧ SPQR_DECODE_POOL_SLOTS ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 0x160 ∗
          SpqrByteVecOwn D.env.mGib2.Block vecHdrPtr dq bs ∗
          D.env.mGib2.Heap pa sa))
      (by sep_perm) ?_
    exact Reaches.pure_left fun ⟨_, _, _, _, _, _, _, hge_need, _⟩ =>
      False.elim (by rw [hnot] at hge_need; omega)

end LibsignalBinary.Proofs.Spqr.PoolAlloc4
