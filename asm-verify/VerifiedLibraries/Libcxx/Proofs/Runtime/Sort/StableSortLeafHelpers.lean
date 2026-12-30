/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdIterSwapMov64Sp3Decomp
import VerifiedLibraries.Libcxx.Generated.StdDestructNMov64Sp3Decomp

/-!
# V5 Leaf Proofs for `libc++` 64-Byte 3-`shared_ptr` Stable Sort Helpers

Verifies the two 0-callee leaves in ProofLib V5 Tier 0 (`MidProg`) with zero veneer hypotheses:
1. `stdIterSwapMov64Sp3CanonAtom` (`130` insns, `std::_IterOps::iter_swap`):
   - `libcxx_std_iter_swap_mov64_sp3_fnSpecAt` / `libcxx_std_iter_swap_mov64_sp3_abi_ok`
     (distinct slots `p1`, `p2`).
   - `libcxx_std_iter_swap_mov64_sp3_self_fnSpecAt` / `libcxx_std_iter_swap_mov64_sp3_self_abi_ok`
     (aliased iterators `p1 = p2 = p`).
2. `stdDestructNMov64Sp3CanonAtom` (`67` insns, `unique_ptr<T, __destruct_n&>::~unique_ptr`):
   - `libcxx_std_destruct_n_mov64_sp3_fnSpecAt` / `libcxx_std_destruct_n_mov64_sp3_abi_ok`
     (on `Movable64Sp3MovedArray bufPtr n`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdIterSwapMov64Sp3Decomp
open VerifiedLibraries.Libcxx.Generated.StdDestructNMov64Sp3Decomp

/-! ## 1. Live-Veneer, Placement, & 16-Byte Pair Helpers -/

private theorem iterSwap_liveVeneers {ctx : SepProp} {pl : LinkPlacement} :
    ctx ⊢ AtomLiveVeneersLoaded stdIterSwapMov64Sp3CanonAtom stdIterSwapMov64Sp3_hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded stdIterSwapMov64Sp3CanonAtom
      stdIterSwapMov64Sp3_hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hall : ∀ r ∈ stdIterSwapMov64Sp3CanonAtom.relocs,
          ¬ isLiveAtomOffset stdIterSwapMov64Sp3_hints r.offset := by
        unfold isLiveAtomOffset; decide
      exact (hall r hr hLive).elim
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem destructN_liveVeneers {ctx : SepProp} {pl : LinkPlacement} :
    ctx ⊢ AtomLiveVeneersLoaded stdDestructNMov64Sp3CanonAtom stdDestructNMov64Sp3_hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded stdDestructNMov64Sp3CanonAtom
      stdDestructNMov64Sp3_hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hall : ∀ r ∈ stdDestructNMov64Sp3CanonAtom.relocs,
          ¬ isLiveAtomOffset stdDestructNMov64Sp3_hints r.offset := by
        unfold isLiveAtomOffset; decide
      exact (hall r hr hLive).elim
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem iterSwap_frameSize :
    stdIterSwapMov64Sp3_hints.frameSize + stdIterSwapMov64Sp3_hints.maxCalleeStack = 112 := by
  decide

private theorem destructN_frameSize :
    stdDestructNMov64Sp3_hints.frameSize + stdDestructNMov64Sp3_hints.maxCalleeStack = 48 := by
  decide

private theorem iterSwap_cc_eq :
    stdIterSwapMov64Sp3_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem destructN_cc_eq :
    stdDestructNMov64Sp3_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem iterSwap_ccTable_0 :
    stdIterSwapMov64Sp3_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem destructN_ccTable_0 :
    stdDestructNMov64Sp3_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem iterSwap_placement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (releaseWeakTgt : TargetRef) :
    (iterSwapMov64Sp3Placement pl realId releaseWeakTgt).atomAddr
      stdIterSwapMov64Sp3CanonAtom.id = pl.atomAddr realId := by
  have hid : stdIterSwapMov64Sp3CanonAtom.id = canonStdIterSwapMov64Sp3Id := rfl
  rw [hid]; simp [iterSwapMov64Sp3Placement, mov64Sp3Placement]

private theorem destructN_placement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (releaseWeakTgt : TargetRef) :
    (destructNMov64Sp3Placement pl realId releaseWeakTgt).atomAddr
      stdDestructNMov64Sp3CanonAtom.id = pl.atomAddr realId := by
  have hid : stdDestructNMov64Sp3CanonAtom.id = canonStdDestructNMov64Sp3Id := rfl
  rw [hid]; simp [destructNMov64Sp3Placement, mov64Sp3Placement]

private theorem ptsTo_128_zero_to_pair64 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) = (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  have h0 : (0#128 : BitVec 128) = 0#64 ++ 0#64 := rfl
  rw [h0, leBytes128_append64, ptsTo_pair64_split]

private theorem slice0_w128_zero_zero :
    List.take 0 (leBytes128 0#128) ++ leBytes64 0#64 ++ List.drop (0 + 8) (leBytes128 0#128) =
      leBytes128 0#128 := by decide

private theorem slice8_w128_zero_zero :
    List.take 8 (leBytes128 0#128) ++ leBytes64 0#64 ++ List.drop (8 + 8) (leBytes128 0#128) =
      leBytes128 0#128 := by decide

private theorem ptsTo_slice0_w128_zero (p a : BitVec 64) :
    ptsTo p .full (List.take 0 (leBytes128 0#128) ++ leBytes64 a ++ List.drop (0 + 8) (leBytes128 0#128)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  have hdrop : List.drop (0 + 8) (leBytes128 0#128) = leBytes64 0#64 := by decide
  rw [List.take_zero, List.nil_append, hdrop, ptsTo_pair64_split]

private theorem decode_drop0_leBytes128_zero :
    Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes128 0#128))) = Val.int W.w64 0#64 := by
  decide

private theorem decode_drop8_leBytes128_zero :
    Val.decodeLE MemW.w64 (List.take 8 (List.drop 8 (leBytes128 0#128))) = Val.int W.w64 0#64 := by
  decide

private theorem val_encodeLE_w64_zero :
    Val.encodeLE MemW.w64 (Val.int W.w64 0#64) = leBytes64 0#64 := rfl

private theorem mov64Sp3At_to_pairs_form (p : BitVec 64) (e : Movable64Sp3Val) :
    Movable64Sp3At p e =
      (ptsToU64 p .full e.p0 ∗ ptsToU64 (p + 8#64) .full e.c0 ∗
       ptsToU64 (p + 16#64) .full e.w2 ∗
       ptsToU64 (p + 24#64) .full e.p3 ∗ ptsToU64 ((p + 24#64) + 8#64) .full e.c3 ∗
       ptsToU64 (p + 40#64) .full e.p5 ∗ ptsToU64 ((p + 40#64) + 8#64) .full e.c5 ∗
       ptsToU32 (p + 56#64) .full e.w7 ∗ ptsToUninit (p + 60#64) 4) := by
  have h32 : (p + 24#64) + 8#64 = p + 32#64 := by bv_omega
  have h48 : (p + 40#64) + 8#64 = p + 48#64 := by bv_omega
  rw [h32, h48]; rfl

/-! ## 2. `std::_IterOps::iter_swap` (`stdIterSwapMov64Sp3_l2`) -/

private abbrev iterSwapProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdIterSwapMov64Sp3_l2, cc := 0 }

private theorem iterSwap_distinct_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {dq1 dq2 : Dfrac} {a0 a1 p1 p2 : BitVec 64}
    {e1 e2 : Movable64Sp3Val} :
    (ptsToU64 a0 dq1 p1 ∗ ptsToU64 a1 dq2 p2 ∗ Movable64Sp3At p1 e1 ∗ Movable64Sp3At p2 e2) ⊢
      wpProgCall arm64V4Arch .erased iterSwapProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 0 [.int .w64 a0, .int .w64 a1]
        (fun rets => matchGprList 0 rets fun _ =>
          ptsToU64 a0 dq1 p1 ∗ ptsToU64 a1 dq2 p2 ∗ Movable64Sp3At p1 e2 ∗ Movable64Sp3At p2 e1) := by
  prog_inline
  intro ab hAb
  prog_alloca_split (ab 0) into [12, 4]
  rw [mov64Sp3At_to_pairs_form p1 e1, mov64Sp3At_to_pairs_form p2 e2]
  repeat (first
    | rw [slice0_w128_zero_zero]
    | rw [slice8_w128_zero_zero]
    | rw [ptsTo_128_zero_to_pair64]
    | rw [ptsTo_slice0_w128_zero]
    | rw [decode_drop0_leBytes128_zero]
    | rw [decode_drop8_leBytes128_zero]
    | rw [val_encodeLE_w64_zero]
    | simp only [↓reduceDIte, beq_self_eq_true]
    | prog_steps)
  prog_reclaim
  rw [mov64Sp3At_to_pairs_form p1 e2, mov64Sp3At_to_pairs_form p2 e1]
  dsimp only [matchGprList, Val.encodeLE, ptsToU64, ptsToU32]
  sep_perm

private theorem iterSwap_self_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {dq1 dq2 : Dfrac} {a0 a1 p : BitVec 64}
    {e : Movable64Sp3Val} :
    (ptsToU64 a0 dq1 p ∗ ptsToU64 a1 dq2 p ∗ Movable64Sp3At p e) ⊢
      wpProgCall arm64V4Arch .erased iterSwapProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 0 [.int .w64 a0, .int .w64 a1]
        (fun rets => matchGprList 0 rets fun _ =>
          ptsToU64 a0 dq1 p ∗ ptsToU64 a1 dq2 p ∗ Movable64Sp3At p e) := by
  prog_inline
  intro ab hAb
  prog_alloca_split (ab 0) into [12, 4]
  rw [mov64Sp3At_to_pairs_form p e]
  repeat (first
    | rw [slice0_w128_zero_zero]
    | rw [slice8_w128_zero_zero]
    | rw [ptsTo_128_zero_to_pair64]
    | rw [ptsTo_slice0_w128_zero]
    | rw [decode_drop0_leBytes128_zero]
    | rw [decode_drop8_leBytes128_zero]
    | rw [val_encodeLE_w64_zero]
    | simp only [↓reduceDIte, beq_self_eq_true]
    | simp only [↓reduceIte]
    | prog_steps)
  prog_reclaim
  dsimp only [matchGprList, Val.encodeLE, ptsToU64, ptsToU32]
  sep_perm

/-- Placement-generic `FnSpecAt` for `std::_IterOps::iter_swap` on two distinct `Movable64Sp3`
    slots (`p1`, `p2`). Needs zero veneer hypotheses. -/
public theorem libcxx_std_iter_swap_mov64_sp3_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq1 dq2 : Dfrac) (p1 p2 : BitVec 64) (e1 e2 : Movable64Sp3Val)
    {real : CodeAtom} {releaseWeakTgt : TargetRef}
    (hMatch : isStdIterSwapMov64Sp3Atom releaseWeakTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2) := by
  let pl' := iterSwapMov64Sp3Placement pl real.id releaseWeakTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdIterSwapMov64Sp3CanonAtom pl' :=
    Entails.trans hCode (stdIterSwapMov64Sp3_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stdIterSwapMov64Sp3CanonAtom
      stdIterSwapMov64Sp3_hints pl' := iterSwap_liveVeneers
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr real.id
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr stdIterSwapMov64Sp3_ccTable
  let stackOf : SymId → Nat := fun _ => 112
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := fun _ _ _ _ _ h => nomatch h
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 0) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 0) .sysv stdIterSwapMov64Sp3_l2 := by
    intro envCtx _ _ _ _
    have hLo := (stdIterSwapMov64Sp3_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
      hCode' hVen').forget
    have hEntry : pl'.atomAddr stdIterSwapMov64Sp3CanonAtom.id = ext.symAddr 0 :=
      iterSwap_placement_atomAddr pl real.id releaseWeakTgt
    simpa [hEntry, iterSwap_cc_eq, iterSwap_frameSize, stackOf] using hLo
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 0) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 112)
    (fn := stdIterSwapMov64Sp3_l2)
    (spec := stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2)
    hExt iterSwap_ccTable_0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdIterSwapMov64Sp3Spec, CallSpec.fn2_void]
  refine matchGprList_elim 2 args _
    (fun a =>
      wpProgCall arm64V4Arch .erased iterSwapProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 a
        (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0) dq1 p1 ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dq2 p2 ∗
          Movable64Sp3At p1 e2 ∗ Movable64Sp3At p2 e1))
    fun xs hLen => ?_
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hLen <;> try omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  exact iterSwap_distinct_wp

/-- Placement-generic `AbiCallOk` for `std::_IterOps::iter_swap` on distinct slots (`p1`, `p2`). -/
public theorem libcxx_std_iter_swap_mov64_sp3_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq1 dq2 : Dfrac) (p1 p2 : BitVec 64) (e1 e2 : Movable64Sp3Val)
    {real : CodeAtom} {releaseWeakTgt : TargetRef}
    (hMatch : isStdIterSwapMov64Sp3Atom releaseWeakTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_iter_swap_mov64_sp3_fnSpecAt dq1 dq2 p1 p2 e1 e2 hMatch hCode)

/-- Placement-generic `FnSpecAt` for `std::_IterOps::iter_swap` on aliased iterators
    (`*x0 = *x1 = p`). Needs zero veneer hypotheses. -/
public theorem libcxx_std_iter_swap_mov64_sp3_self_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq1 dq2 : Dfrac) (p : BitVec 64) (e : Movable64Sp3Val)
    {real : CodeAtom} {releaseWeakTgt : TargetRef}
    (hMatch : isStdIterSwapMov64Sp3Atom releaseWeakTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIterSwapMov64Sp3SelfSpec dq1 dq2 p e) := by
  let pl' := iterSwapMov64Sp3Placement pl real.id releaseWeakTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdIterSwapMov64Sp3CanonAtom pl' :=
    Entails.trans hCode (stdIterSwapMov64Sp3_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stdIterSwapMov64Sp3CanonAtom
      stdIterSwapMov64Sp3_hints pl' := iterSwap_liveVeneers
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr real.id
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr stdIterSwapMov64Sp3_ccTable
  let stackOf : SymId → Nat := fun _ => 112
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := fun _ _ _ _ _ h => nomatch h
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 0) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 0) .sysv stdIterSwapMov64Sp3_l2 := by
    intro envCtx _ _ _ _
    have hLo := (stdIterSwapMov64Sp3_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
      hCode' hVen').forget
    have hEntry : pl'.atomAddr stdIterSwapMov64Sp3CanonAtom.id = ext.symAddr 0 :=
      iterSwap_placement_atomAddr pl real.id releaseWeakTgt
    simpa [hEntry, iterSwap_cc_eq, iterSwap_frameSize, stackOf] using hLo
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 0) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 112)
    (fn := stdIterSwapMov64Sp3_l2)
    (spec := stdIterSwapMov64Sp3SelfSpec dq1 dq2 p e)
    hExt iterSwap_ccTable_0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdIterSwapMov64Sp3SelfSpec, CallSpec.fn2_void]
  refine matchGprList_elim 2 args _
    (fun a =>
      wpProgCall arm64V4Arch .erased iterSwapProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 a
        (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0) dq1 p ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dq2 p ∗
          Movable64Sp3At p e))
    fun xs hLen => ?_
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hLen <;> try omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  exact iterSwap_self_wp

/-- Placement-generic `AbiCallOk` for `std::_IterOps::iter_swap` on aliased iterators (`p1 = p2 = p`). -/
public theorem libcxx_std_iter_swap_mov64_sp3_self_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq1 dq2 : Dfrac) (p : BitVec 64) (e : Movable64Sp3Val)
    {real : CodeAtom} {releaseWeakTgt : TargetRef}
    (hMatch : isStdIterSwapMov64Sp3Atom releaseWeakTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdIterSwapMov64Sp3SelfSpec dq1 dq2 p e).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_iter_swap_mov64_sp3_self_fnSpecAt dq1 dq2 p e hMatch hCode)

/-! ## 3. `std::unique_ptr<Movable64Sp3, __destruct_n&>::~unique_ptr()` (`stdDestructNMov64Sp3_l2`) -/

private abbrev destructNProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdDestructNMov64Sp3_l2, cc := 0 }

private theorem destructN_loop_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {uptrPtr bufPtr countPtr : BitVec 64} {dqDel : Dfrac} {n : Nat}
    (hn : n < 2 ^ 64) (k i : Nat) (hki : i + k + 1 = n) :
    (ptsToU64 uptrPtr .full 0#64 ∗ ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
      ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗
      Movable64Sp3MovedArray bufPtr i ∗
      Movable64Sp3MovedArray (bufPtr + BitVec.ofNat 64 (64 * i)) (k + 1)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased destructNProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } stdDestructNMov64Sp3_l2 ab
        (fun rets => matchGprList 0 rets fun _ =>
          ptsToU64 uptrPtr .full 0#64 ∗ ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
          ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗ Movable64Sp3MovedArray bufPtr n)
        (fun rets => matchGprList 0 rets fun _ =>
          ptsToU64 uptrPtr .full 0#64 ∗ ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
          ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗ Movable64Sp3MovedArray bufPtr n)
        (fun o _ => onExit o) 4
        [.int .w64 (bufPtr + BitVec.ofNat 64 (64 * i)),
         .int .w64 countPtr,
         .int .w64 (BitVec.ofNat 64 i)] := by
  induction k generalizing i with
  | zero =>
    have hi1 : i + 1 = n := by omega
    rw [mov64Sp3MovedArray_succ]
    ipm enter as [hu, hd, hc, hpre, ⟨pure e, pure hm, he⟩, hnil]
    ipm exit
    unfold Movable64Sp3At
    rw [hm.1, hm.2.1, hm.2.2]
    prog_steps
    have hle : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 i + 1#64) = true := by
      have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 n := by
        rw [← hi1]; bv_omega
      rw [hadd]; simp [BitVec.ule]
    simp only [hle, ↓reduceIte]
    prog_steps_block
    dsimp only [matchGprList]
    have hpack :
        (Movable64Sp3MovedArray bufPtr i ∗
         Movable64Sp3At (bufPtr + BitVec.ofNat 64 (64 * i)) e ∗
         Movable64Sp3MovedArray (bufPtr + BitVec.ofNat 64 (64 * i) + 64#64) 0) ⊢
        Movable64Sp3MovedArray bufPtr n := by
      rw [mov64Sp3MovedArray_zero, sepConj_emp, ← hi1, mov64Sp3MovedArray_append bufPtr i 1,
          mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp]
      exact sepConj_mono Entails.rfl (mov64Sp3MovedAt_of_at _ e hm)
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hpack)))
    unfold Movable64Sp3At
    rw [hm.1, hm.2.1, hm.2.2]
    sep_perm
  | succ k ih =>
    rw [mov64Sp3MovedArray_succ]
    ipm enter as [hu, hd, hc, hpre, ⟨pure e, pure hm, he⟩, hrest]
    ipm exit
    unfold Movable64Sp3At
    rw [hm.1, hm.2.1, hm.2.2]
    prog_steps
    have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
    have hgt : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 i + 1#64) = false := by
      rw [hadd1, BitVec.ule, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
      omega
    rw [hgt]
    simp only [Bool.false_eq_true, ↓reduceIte, hadd1]
    have haddr : bufPtr + BitVec.ofNat 64 (64 * i) + 64#64 =
        bufPtr + BitVec.ofNat 64 (64 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [haddr]
    have hstep := ih (i + 1) (by omega)
    refine Entails.trans (sepConj_elim_right _ _) (Entails.trans ?_ hstep)
    have hgrow :
        (Movable64Sp3MovedArray bufPtr i ∗
         Movable64Sp3At (bufPtr + BitVec.ofNat 64 (64 * i)) e) ⊢
        Movable64Sp3MovedArray bufPtr (i + 1) := by
      rw [mov64Sp3MovedArray_append bufPtr i 1, mov64Sp3MovedArray_succ,
          mov64Sp3MovedArray_zero, sepConj_emp]
      exact sepConj_mono Entails.rfl (mov64Sp3MovedAt_of_at _ e hm)
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono hgrow Entails.rfl))))
    unfold Movable64Sp3At
    rw [hm.1, hm.2.1, hm.2.2]
    sep_perm

private theorem destructN_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {uptrPtr bufPtr countPtr : BitVec 64} {dqDel : Dfrac} {n : Nat}
    (hn : n < 2 ^ 64) :
    (ptsToU64 uptrPtr .full bufPtr ∗
      if bufPtr = 0#64 then emp
      else (ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
            ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗
            Movable64Sp3MovedArray bufPtr n)) ⊢
      wpProgCall arm64V4Arch .erased destructNProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 0 [.int .w64 uptrPtr]
        (fun rets => matchGprList 0 rets fun _ =>
          ptsToU64 uptrPtr .full 0#64 ∗
          if bufPtr = 0#64 then emp
          else (ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
                ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗
                Movable64Sp3MovedArray bufPtr n)) := by
  by_cases hbuf : bufPtr = 0#64
  · simp only [hbuf, ↓reduceIte]
    prog_inline
    intro ab hAb
    prog_steps_block
    prog_steps_block
    dsimp only [matchGprList, Val.encodeLE, ptsToU64]
    sep_perm
  · simp only [hbuf, ↓reduceIte]
    prog_inline
    intro ab hAb
    prog_steps_block
    have hne : (bufPtr == 0#64) = false := beq_false_of_ne hbuf
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    cases n with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      dsimp only [matchGprList, Val.encodeLE, ptsToU64]
      sep_perm
    | succ m =>
      have hmNe : (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
        refine beq_false_of_ne (fun h => ?_)
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
        omega
      simp only [hmNe, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hloop := destructN_loop_wp (onExit := onExit) (ext := ext) (ab := ab)
        (uptrPtr := uptrPtr) (bufPtr := bufPtr) (countPtr := countPtr) (dqDel := dqDel)
        (n := m + 1) hn m 0 (by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at hloop
      refine Entails.trans ?_ hloop
      rw [mov64Sp3MovedArray_zero]
      dsimp only [Val.encodeLE, ptsToU64]
      sep_perm

/-- Placement-generic `FnSpecAt` for `std::unique_ptr<Movable64Sp3, __destruct_n&>::~unique_ptr()`
    on a `Movable64Sp3MovedArray` of length `n`. Needs zero veneer hypotheses. -/
public theorem libcxx_std_destruct_n_mov64_sp3_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr countPtr : BitVec 64) (dqDel : Dfrac) (n : Nat)
    {real : CodeAtom} {releaseWeakTgt : TargetRef}
    (hMatch : isStdDestructNMov64Sp3Atom releaseWeakTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n) := by
  let pl' := destructNMov64Sp3Placement pl real.id releaseWeakTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdDestructNMov64Sp3CanonAtom pl' :=
    Entails.trans hCode (stdDestructNMov64Sp3_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stdDestructNMov64Sp3CanonAtom
      stdDestructNMov64Sp3_hints pl' := destructN_liveVeneers
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr real.id
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr stdDestructNMov64Sp3_ccTable
  let stackOf : SymId → Nat := fun _ => 48
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := fun _ _ _ _ _ h => nomatch h
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 0) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 0) .sysv stdDestructNMov64Sp3_l2 := by
    intro envCtx _ _ _ _
    have hLo := (stdDestructNMov64Sp3_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
      hCode' hVen').forget
    have hEntry : pl'.atomAddr stdDestructNMov64Sp3CanonAtom.id = ext.symAddr 0 :=
      destructN_placement_atomAddr pl real.id releaseWeakTgt
    simpa [hEntry, destructN_cc_eq, destructN_frameSize, stackOf] using hLo
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 0) (ccId := 0) (nArgs := 1) (nRets := 0) (sn := 48)
    (fn := stdDestructNMov64Sp3_l2)
    (spec := stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n)
    hExt destructN_ccTable_0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdDestructNMov64Sp3Spec, CallSpec.fn1_void]
  refine matchGprList_elim 1 args _
    (fun a =>
      wpProgCall arm64V4Arch .erased destructNProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 a
        (fun rets => matchGprList 1 a fun xs => matchGprList 0 rets fun _ =>
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0) .full 0#64 ∗
          if bufPtr = 0#64 then emp
          else (ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 0 + 8#64) dqDel countPtr ∗
                ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗
                Movable64Sp3MovedArray bufPtr n)))
    fun xs hLen => ?_
  rcases xs with _ | ⟨uptrPtr, _ | _⟩ <;>
    simp only [List.length_cons, List.length_nil] at hLen <;> try omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun hn => ?_
  exact destructN_wp hn

/-- Placement-generic `AbiCallOk` for `std::unique_ptr<Movable64Sp3, __destruct_n&>::~unique_ptr()`
    on a `Movable64Sp3MovedArray` of length `n`. -/
public theorem libcxx_std_destruct_n_mov64_sp3_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bufPtr countPtr : BitVec 64) (dqDel : Dfrac) (n : Nat)
    {real : CodeAtom} {releaseWeakTgt : TargetRef}
    (hMatch : isStdDestructNMov64Sp3Atom releaseWeakTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_destruct_n_mov64_sp3_fnSpecAt bufPtr countPtr dqDel n hMatch hCode)

end VerifiedLibraries.Libcxx.Sort
