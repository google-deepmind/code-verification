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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Common.CarbonHoareBase
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyDecodedMsg
import LibsignalBinary.Proofs.Spqr.Poly
import LibsignalBinary.Proofs.Spqr.PoolAlloc3a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3a

/-!
# Pooled `<PolyDecoder as Decoder>::decoded_message` Contract (`Spqr.PoolAlloc3g`)

Part of [LibsignalBinary](../../../README.md).

Proves `poly_decoded_msg_shared_once_ok` and `poly_decoded_msg_mSharedOnce_ok` over
`SpqrPoolEnv.mShared` with `SpqrOnceStorageInv` (`≤ 768,384` B and `≤ 122` slots for `pn ≤ 960`)
by instantiating `PolyDecodedMsg.poly_decoder_decoded_msg_unified_atom_ok` with
`deserHeap0TightAllocIface`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3g

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails GName
  emp ptsToU8 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono_right sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD)
open VerifiedLibraries.MuslRust (memsetUninitSpec memmoveInBufSpec)
open CryptoVerification.LibsignalSpqrV1 (PolyDecoder)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrPolyDecoderDecodedMsgSym SpqrOptByteVecOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Common.CarbonHoareBase (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtPhysNeedGen polyComputeAtPhysCostGen polyComputeAtSlotsCostGen
)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (
  decodedMsgPhysNeed decodedMsgSlotsNeed SpqrPolyDecodedMsgCodeCtx SpqrDecodedMsgDeps
)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsg (
  polyDecoderDecodedMsgOnceInvSpec polyDecoderDecodedMsgOnceInvUnifiedSpec
  poly_decoder_decoded_msg_unified_atom_ok poly_decoder_decoded_msg_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (polyDecoderDecodedMsgCallSpec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (
  tightPoolPhys tightPoolSlots6400 tightPoolSlots6400_le_12928
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  spqrFull_to_poly env_shim_ok env_memcpy_ok mk_poly_ext_deps_shared deserHeap0TightAllocIface
)

/-! ## 1. Pooled Budget Functions, Bound Lemmas, & `Once` Call Specification -/

@[expose] def polyDecodedMsgSmallB (pn : Nat) : Bool := decide (pn ≤ 960)
@[expose] def polyDecodedMsgTightPhys (pn : Nat) : Nat := 31104 + 768 * pn
@[expose] def polyDecodedMsgTightSlots6400 (pn : Nat) : Nat := 55856 + 750 * pn

@[expose] def polyDecodedMsgPoolPhys (pn : Nat) : Nat :=
  if polyDecodedMsgSmallB pn then polyDecodedMsgTightPhys pn else decodedMsgPhysNeed pn

@[expose] def polyDecodedMsgPoolSlots (pn : Nat) : Nat :=
  if polyDecodedMsgSmallB pn then (polyDecodedMsgTightSlots6400 pn + 6399) / 6400
  else decodedMsgSlotsNeed pn

@[expose] def polyDecodedMsgPoolSN (hwcapStackNeed : Nat) : Nat :=
  1184 + hwcapStackNeed + 4880 + 4960 + 1680

theorem polyDecodedMsgPoolPhys_le {pn : Nat} (h : polyDecodedMsgSmallB pn = true) :
    polyDecodedMsgPoolPhys pn ≤ 768384 ∧ polyDecodedMsgPoolPhys pn ≤ 3000000 := by
  have hpn : pn ≤ 960 := of_decide_eq_true h
  unfold polyDecodedMsgPoolPhys polyDecodedMsgTightPhys; rw [h]; simp only [↓reduceIte]; omega

theorem polyDecodedMsgPoolSlots_le {pn : Nat} (h : polyDecodedMsgSmallB pn = true) :
    polyDecodedMsgPoolSlots pn ≤ 122 ∧ polyDecodedMsgPoolSlots pn ≤ 256 := by
  have hpn : pn ≤ 960 := of_decide_eq_true h
  unfold polyDecodedMsgPoolSlots polyDecodedMsgTightSlots6400; rw [h]; simp only [↓reduceIte]; omega

@[expose] def polyDecoderDecodedMsgOnceCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec :=
  polyDecoderDecodedMsgCallSpec
    (fun pa sa => (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)
    (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail
    (polyDecodedMsgPoolPhys dec.ptsNeeded) (polyDecodedMsgPoolSlots dec.ptsNeeded)
    (polyDecodedMsgPoolSN hwcapStackNeed)

@[simp] theorem polyDecoderDecodedMsgOnceCallSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paF saF : Nat)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa : Nat)
    (lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8) (hS : Nat) (hI : SepProp) :
    (polyDecoderDecodedMsgOnceCallSpec env gid0 ma0 m0 paF saF selfPtr sretPtr dqDec dec optMsg
      pa sa lA dL lF hS hI).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyDecoderDecodedMsgOnceCallSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paF saF : Nat)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa : Nat)
    (lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8) (hS : Nat) (hI : SepProp) :
    (polyDecoderDecodedMsgOnceCallSpec env gid0 ma0 m0 paF saF selfPtr sretPtr dqDec dec optMsg
      pa sa lA dL lF hS hI).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Tight `DeserHeap0` Budget Arithmetic Helpers -/

private theorem tightPoolPhys_le_384 {r : Nat} (hr : r ≤ 126) : tightPoolPhys r ≤ 384 := by
  unfold tightPoolPhys; repeat (first | split | omega)

private theorem tightPoolSlots6400_le_625 {r : Nat} (hr : r ≤ 126) :
    tightPoolSlots6400 r ≤ 625 := by
  unfold tightPoolSlots6400 poolAllocSlots6400; repeat (first | split | omega)

private theorem tightPoolPhys_2pn_le {pn : Nat} (h960 : pn ≤ 960) :
    tightPoolPhys (2 * pn) ≤ 8000 := by
  unfold tightPoolPhys MMAP_THRESHOLD; repeat (first | split | omega)

private theorem eval_tight_phys_le {n : Nat} (hn : n ≤ 60) :
    polyComputeAtPhysNeedGen tightPoolPhys tightPoolPhys n ≤ 768 ∧
    polyComputeAtPhysCostGen tightPoolPhys tightPoolPhys (fun _ => 0) n ≤ 768 := by
  rcases n with _ | _ | k
  · simp only [polyComputeAtPhysNeedGen, polyComputeAtPhysCostGen, Nat.sub_zero]
    have := tightPoolPhys_le_384 (r := 8) (by decide); omega
  · simp only [polyComputeAtPhysNeedGen, polyComputeAtPhysCostGen, Nat.sub_zero]
    have h2 := tightPoolPhys_le_384 (r := 2) (by decide)
    have h8 := tightPoolPhys_le_384 (r := 8) (by decide); omega
  · simp only [polyComputeAtPhysNeedGen, polyComputeAtPhysCostGen, Nat.sub_zero]
    have := tightPoolPhys_le_384 (r := 2 * (k + 1 + 1)) (by omega); omega

private theorem eval_tight_slots_le {n : Nat} (hn : n ≤ 60) :
    polyComputeAtSlotsCostGen tightPoolSlots6400 tightPoolSlots6400 n ≤ 750 := by
  rcases n with _ | _ | k
  · simp only [polyComputeAtSlotsCostGen]; unfold tightPoolSlots6400 poolAllocSlots6400; decide
  · simp only [polyComputeAtSlotsCostGen]; unfold tightPoolSlots6400 poolAllocSlots6400; decide
  · simp only [polyComputeAtSlotsCostGen]
    have := tightPoolSlots6400_le_625 (r := 2 * (k + 1 + 1)) (by omega); omega

/-! ## 3. Pooled `spqrPolyDecoderDecodedMsgSym` Contracts -/

/-- Pooled symbol-level contract for `<PolyDecoder as Decoder>::decoded_message` over
`(env.mShared gid0 ma0 m0 paFloor saFloor)` with `SpqrOnceStorageInv`. -/
theorem poly_decoded_msg_shared_once_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgOnceCallSpec env gid0 ma0 m0 paFloor saFloor
        selfPtr sretPtr dqDec dec optMsg pa sa lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  have hpoly := spqrFull_to_poly hctx
  have hdec_pl := hpl.poly.decoded_msg
  have hdec_ctx : ctx ⊢ SpqrPolyDecodedMsgCodeCtx pl := Entails.trans hpoly PolyLoadedCtx.toDecodedMsg
  rw [hdec_pl.sym_decoded_msg]
  by_cases hsm : polyDecodedMsgSmallB dec.ptsNeeded = true
  · -- Pooled path: `dec.ptsNeeded ≤ 960` via unified `AllocIface` proof on `deserHeap0TightAllocIface`
    have hpn960 : dec.ptsNeeded ≤ 960 := of_decide_eq_true hsm
    let pNeed := polyDecodedMsgPoolPhys dec.ptsNeeded
    let sNeed := polyDecodedMsgPoolSlots dec.ptsNeeded
    let paF := paFloor + (pa - pNeed)
    let saF := saFloor + (sa - sNeed)
    have hp_eq : pNeed = 31104 + 768 * dec.ptsNeeded := by
      dsimp only [pNeed, polyDecodedMsgPoolPhys, polyDecodedMsgTightPhys]; rw [hsm]; rfl
    have hs6400_ge : 55856 + 750 * dec.ptsNeeded ≤ 6400 * sNeed := by
      dsimp only [sNeed, polyDecodedMsgPoolSlots, polyDecodedMsgTightSlots6400]; rw [hsm]
      simp only [↓reduceIte]; omega
    have hnec60 : ∀ k, dec.necessaryPoints k ≤ 60 := fun k => by
      dsimp [PolyDecoder.necessaryPoints]; split <;> omega
    have htp256 : tightPoolPhys 256 = 4672 := by unfold tightPoolPhys MMAP_THRESHOLD; simp
    have hts256 : tightPoolSlots6400 256 = 12928 := by unfold tightPoolSlots6400; simp
    have htp_pn := tightPoolPhys_2pn_le hpn960
    have hts_pn := tightPoolSlots6400_le_12928 (2 * dec.ptsNeeded)
    let A := deserHeap0TightAllocIface env gid0 ma0 m0 paF saF
    let D : SpqrDecodedMsgDeps onExit pl ctx := {
      A := A
      shim_ok := env_shim_ok env
      memset_ok := hmemset
      memcpy_ok := fun dq bs => env_memcpy_ok env dq bs
    }
    have hraw := poly_decoder_decoded_msg_unified_atom_ok D selfPtr sretPtr dqDec dec optMsg
      pNeed (6400 * sNeed) pNeed (6400 * sNeed) 1152 1875 0 768 750
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hdec_pl hdec_ctx hcpu
      (by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (fun k _ => by have := hnec60 k; dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (fun k _ _ => by
        have hk := hnec60 k
        have h1 := tightPoolPhys_le_384 (r := 2 * dec.necessaryPoints k) (by omega)
        have h2 := tightPoolPhys_le_384 (r := 2 * (dec.necessaryPoints k + 1)) (by omega)
        dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (fun k _ _ => by
        have hk := hnec60 k
        have h1 := tightPoolSlots6400_le_625 (r := 2 * dec.necessaryPoints k) (by omega)
        have h2 := tightPoolSlots6400_le_625 (r := 2 * (dec.necessaryPoints k + 1)) (by omega)
        dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (fun k _ => by
        dsimp only [D, A, deserHeap0TightAllocIface]
        have := (eval_tight_phys_le (hnec60 k)).1; omega)
      (fun k _ => by
        dsimp only [D, A, deserHeap0TightAllocIface]
        exact (eval_tight_phys_le (hnec60 k)).2)
      (fun k _ => by
        dsimp only [D, A, deserHeap0TightAllocIface]
        exact eval_tight_slots_le (hnec60 k))
      (by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (fun _ => by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
      (fun _ => by dsimp only [D, A, deserHeap0TightAllocIface]; omega)
    refine AbiCallOk.conseq
      (spec := polyDecoderDecodedMsgOnceInvUnifiedSpec A selfPtr sretPtr dqDec dec optMsg
        pNeed (6400 * sNeed) pNeed (6400 * sNeed) lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      (by rfl) (fun _ => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyDecoderDecodedMsgOnceCallSpec, polyDecoderDecodedMsgCallSpec,
        polyDecoderDecodedMsgOnceInvUnifiedSpec, A, deserHeap0TightAllocIface]
      refine pure_sepConj_elim_left
        fun ⟨hx0, hx8, hmsg, ⟨hwf, _⟩, hself_al, _, hsret_al, hsret_bnd, hp_bud, hs_bud⟩ => ?_
      refine Entails.trans ?_
        (pure_sepConj_intro_left
          ⟨hx0, hx8, hmsg, hwf, by omega, hself_al, hsret_al, hsret_bnd, Nat.le_refl _, Nat.le_refl _⟩
          Entails.rfl)
      sep_rw [sharedPool_to_deserHeap0 env hp_bud hs_bud]
      dsimp only [paF, saF]; sep_perm
    · dsimp only [polyDecoderDecodedMsgOnceCallSpec, polyDecoderDecodedMsgCallSpec,
        polyDecoderDecodedMsgOnceInvUnifiedSpec, A, deserHeap0TightAllocIface]
      refine Entails.trans ?_ (sepExists_intro _ (pa - pNeed))
      refine Entails.trans ?_ (sepExists_intro _ (sa - sNeed))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      sep_rw [deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor (pa - pNeed) (sa - sNeed)
        (pNeed - pNeed) (6400 * sNeed - 6400 * sNeed)]
      sep_perm
  · -- Fallback (`dec.ptsNeeded > 960`): delegate to `PolyDecodedMsg.poly_decoder_decoded_msg_atom_ok`
    have hsm_f : polyDecodedMsgSmallB dec.ptsNeeded = false := by
      cases h : polyDecodedMsgSmallB dec.ptsNeeded <;> simp_all
    let mS := env.mShared gid0 ma0 m0 paFloor saFloor
    have hdepsS := mk_poly_ext_deps_shared env gid0 ma0 m0 paFloor saFloor hmemset hmemmove
    have hraw := poly_decoder_decoded_msg_atom_ok mS selfPtr sretPtr dqDec dec optMsg
      pa sa 4880 1680 4960 lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      hdec_pl hdec_ctx hdepsS hcpu
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    dsimp only [polyDecoderDecodedMsgOnceCallSpec, polyDecoderDecodedMsgCallSpec]
    refine reaches_pure_4th
      fun ⟨hx0, hx8, hmsg, ⟨hwf, hreq⟩, hself_al, _, hsret_al, hsret_bnd, hp_bud, hs_bud⟩ => ?_
    have hp_f : polyDecodedMsgPoolPhys dec.ptsNeeded = decodedMsgPhysNeed dec.ptsNeeded := by
      unfold polyDecodedMsgPoolPhys; rw [hsm_f]; rfl
    have hs_f : polyDecodedMsgPoolSlots dec.ptsNeeded = decodedMsgSlotsNeed dec.ptsNeeded := by
      unfold polyDecodedMsgPoolSlots; rw [hsm_f]; rfl
    have hpre : (ptsToUninit sretPtr 24 ∗ PolyDecoderOwn (MallocngBlock γ) selfPtr dqDec dec ∗
        (mS.Heap pa sa ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv)) ⊢
        (polyDecoderDecodedMsgOnceInvSpec mS selfPtr sretPtr dqDec dec optMsg
          pa sa 4880 1680 4960 lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).pre rb0 := by
      dsimp only [polyDecoderDecodedMsgOnceInvSpec, mS, SpqrPoolEnv.mShared_block]
      exact pure_sepConj_intro_left
        ⟨hx0, hx8, hmsg, hwf, hreq, hself_al, hsret_al, hsret_bnd, hp_f ▸ hp_bud, hs_f ▸ hs_bud⟩
        (by sep_perm)
    have hpost : ∀ rb1,
        (polyDecoderDecodedMsgOnceInvSpec mS selfPtr sretPtr dqDec dec optMsg
          pa sa 4880 1680 4960 lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).post rb0 rb1 ⊢
        (∃ₛ physAfter slotsAfter : Nat,
          ⌜pa - polyDecodedMsgPoolPhys dec.ptsNeeded ≤ physAfter ∧
            sa - polyDecodedMsgPoolSlots dec.ptsNeeded ≤ slotsAfter⌝ ∗
          SpqrOptByteVecOwn (MallocngBlock γ) sretPtr .full optMsg ∗
          PolyDecoderOwn (MallocngBlock γ) selfPtr dqDec dec ∗
          (mS.Heap physAfter slotsAfter ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            SpqrOnceStorageInv pl ∗ hwcapInv)) := fun _ => by
      dsimp only [polyDecoderDecodedMsgOnceInvSpec, mS, SpqrPoolEnv.mShared_block]
      refine Entails.trans ?_ (sepExists_intro _ (pa - decodedMsgPhysNeed dec.ptsNeeded))
      refine Entails.trans ?_ (sepExists_intro _ (sa - decodedMsgSlotsNeed dec.ptsNeeded))
      exact pure_sepConj_intro_left ⟨by clear *- hp_f; omega, by clear *- hs_f; omega⟩ (by sep_perm)
    exact Reaches.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
      (fun _ => sepConj_mono_right _ (sepExists_mono fun rb1 =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb1)))))
      (hraw rb0 (polyDecodedMsgPoolSN hwcapStackNeed) hsp0 (Nat.le_refl _))

/-- Direct `mSharedOnce`-shaped corollary when `ptsToU8 lseAddr .discarded lseFlag` is persistent in `ctx`
and `hwcapInv = emp`, matching `SpqrPooledSiblingDeps.poly_decoded_msg_once_ok`. -/
theorem poly_decoded_msg_mSharedOnce_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (lseAddr : BitVec 64) (lseFlag : BitVec 8) (hwcapStackNeed : Nat)
    (hlse_ctx : ctx ⊢ ptsToU8 lseAddr .discarded lseFlag)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr .discarded lseFlag 0x2319fb#64 hwcapStackNeed emp emp)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (optMsg : Option (List (BitVec 8))) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderDecodedMsgSym) ctx
      (polyDecoderDecodedMsgCallSpec
        (fun pa0 sa0 => (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa0 sa0 ∗ SpqrOnceStorageInv pl)
        (MallocngBlock γ) selfPtr sretPtr dqDec dec optMsg pa sa
        (polyDecodedMsgPoolPhys dec.ptsNeeded) (polyDecodedMsgPoolSlots dec.ptsNeeded)
        (polyDecodedMsgPoolSN hwcapStackNeed)) := by
  have hbase := poly_decoded_msg_shared_once_ok env gid0 ma0 m0 paFloor saFloor
    hpl hctx hmemset hmemmove lseAddr .discarded lseFlag hwcapStackNeed emp hcpu selfPtr sretPtr dqDec dec optMsg pa sa
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hdup : ctx ⊢ ctx ∗ ptsToU8 lseAddr .discarded lseFlag :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hlse_ctx)
  refine Reaches.conseq
    (P' := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (polyDecodedMsgPoolSN hwcapStackNeed) ∗
      (polyDecoderDecodedMsgOnceCallSpec env gid0 ma0 m0 paFloor saFloor
        selfPtr sretPtr dqDec dec optMsg pa sa lseAddr .discarded lseFlag hwcapStackNeed emp).pre rb0)
    (by dsimp only [polyDecoderDecodedMsgOnceCallSpec, polyDecoderDecodedMsgCallSpec]; sep_rw [hdup]; sep_perm)
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_mono fun _ => sepExists_mono fun _ => by dsimp only; sep_cancel)))))
    (hbase rb0 (polyDecodedMsgPoolSN hwcapStackNeed) hsp0 (Nat.le_refl _))

end LibsignalBinary.Proofs.Spqr.PoolAlloc3g
