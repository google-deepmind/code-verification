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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdSortU64Decomp

/-!
# V5 Proof of `std::__1::__sort<uint64_t*>`

Verifies `std::__1::__sort<ranges::less, uint64_t*>` (`11` insns, `0` allocas,
tail-calling `std::__1::__introsort<uint64_t*>`) on ProofLib V5 Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSortU64Decomp

private theorem bvClz_go_eq_clz64_go (x : BitVec 64) :
    ∀ k : Nat, bvClz.go x k = clz64.go x k
  | 0 => rfl
  | k + 1 => by
      simp only [bvClz.go, clz64.go]
      rw [bvClz_go_eq_clz64_go x k]

private theorem bvClz_eq_clz64 (x : BitVec 64) : bvClz x = clz64 x :=
  bvClz_go_eq_clz64_go x 64

private theorem bv64_clz_xor_7e_fin :
    ∀ c : Fin 64,
      (BitVec.ofNat 64 c.val <<< 1) ^^^ 0x7e#64 =
        BitVec.ofNat 64 (2 * (63 - c.val)) := by
  decide

private theorem bv64_clz_depth_eq {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 n)) <<< 1) ^^^ 0x7e#64 =
      BitVec.ofNat 64 (introsortDepth n) := by
  rw [bvClz_eq_clz64, introsortDepth_eq_two_mul_63_sub_clz hpos hlt]
  have hne : BitVec.ofNat 64 n ≠ 0#64 := by
    intro hEq
    have hNat := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hNat
    omega
  have hclz : clz64 (BitVec.ofNat 64 n) < 64 := (clz64_spec hne).1
  exact bv64_clz_xor_7e_fin ⟨clz64 (BitVec.ofNat 64 n), hclz⟩

private theorem bv64_asr3_eight_mul (n : Nat) (hBound : 8 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt64 : 8 * n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

private theorem ptsTo_u64List_va_bound_local (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢ ⌜8 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by simp))
  | cons x tl =>
    have hne : u64ListBytes (x :: tl) ≠ [] := by simp [u64ListBytes_cons, Arm64.leBytes64]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun hva => pure_intro ?_)
    rw [u64ListBytes_length] at hva
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

private theorem sortU64EntryPlacement_symAddr (pl : LinkPlacement) (atomId : AtomId)
    (introsortTgt : TargetRef) :
    (sortU64EntryPlacement pl atomId introsortTgt).symAddr stdIntrosortU64Sym =
      pl.resolveTarget introsortTgt 0 := by
  simp [sortU64EntryPlacement, sortU64Placement]

private theorem sortU64EntryPlacement_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (introsortTgt : TargetRef) :
    (sortU64EntryPlacement pl atomId introsortTgt).atomAddr stdSortU64CanonAtom.id =
      pl.atomAddr atomId := by
  simp [sortU64EntryPlacement, sortU64Placement, stdSortU64CanonAtom, canonStdSortU64Id]

private theorem sortU64EntryPlacement_undefWeak (pl : LinkPlacement) (atomId : AtomId)
    (introsortTgt : TargetRef) :
    (sortU64EntryPlacement pl atomId introsortTgt).isUndefWeakTarget
        (.sym stdIntrosortU64Sym true) =
      pl.isUndefWeakTarget introsortTgt := by
  simp [sortU64EntryPlacement, sortU64Placement, LinkPlacement.isUndefWeakTarget]

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__sort<uint64_t*>`, verified on ProofLib V5
    Tier 0 (`MidProg`). -/
theorem libcxx_std_sort_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    {atom : CodeAtom}
    (hMatch : isStdSortU64Atom introsortTgt atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeak : pl.isUndefWeakTarget introsortTgt = false)
    (hIntrosort : ∀ depth < 127,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget introsortTgt 0)
        (stdIntrosortU64Spec xs depth true .full 0#64 stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdSortU64Spec xs stackNeed) := by
  let depth0 : Nat := if xs.length < 2 ^ 64 then introsortDepth xs.length else 0
  have hDepth0 : depth0 < 127 := by
    dsimp only [depth0]
    split
    · exact introsortDepth_lt_127 ‹_›
    · omega
  let pl' := sortU64EntryPlacement pl atom.id introsortTgt
  have hCode' : ctx ⊢ CodeAtomLoaded stdSortU64CanonAtom pl' :=
    Entails.trans hCode (stdSortU64_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdSortU64CanonAtom pl' :=
    Entails.trans hVen (stdSortU64_atomVeneersLoaded hMatch)
  have hLookup0 : stdSortU64_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  have hLookup1 : stdSortU64_ccTable.lookup 1 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.resolveTarget introsortTgt 0 else pl.atomAddr atom.id
  let introsortV4 := V4CallSpec.ofCallSpecExact 1 5 0
    (stdIntrosortU64Spec xs depth0 true .full 0#64 stackNeed)
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall (Arm64EnvCtx.empty symAddr stdSortU64_ccTable) 0 1 introsortV4
  let stackOf : SymId → Nat := fun _ => stackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec (arm64ExtSound_empty symAddr stdSortU64_ccTable stackOf)
      hLookup1 rfl (Nat.le_refl _) (hIntrosort depth0 hDepth0)
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 1) .sysv stdSortU64_l2 := by
    intro envCtx hSymAddr _ _ hEnvCalls
    have hLo := stdSortU64_lowerSoundWith onExit pl' ctx envCtx stackNeed (fun _ => stackNeed)
      hCode' hVen' (fun _ _ => Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stdSortU64_hints, List.mem_singleton] at hMem
        subst hMem
        refine ⟨?_, ?_⟩
        · exact (sortU64EntryPlacement_undefWeak pl atom.id introsortTgt).trans hWeak
        · have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
          have hAddr : pl'.resolveTarget (.sym stdIntrosortU64Sym true) 0 = ext.symAddr 0 := by
            change pl'.symAddr stdIntrosortU64Sym + 0#64 = pl.resolveTarget introsortTgt 0
            rw [BitVec.add_zero]
            exact sortU64EntryPlacement_symAddr pl atom.id introsortTgt
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdIntrosortU64Sym true) 0)
            (V4CallSpec.toCallSpec sig spec)
          rw [hAddr]
          exact hSpec)
    have hEntryEq : pl'.atomAddr stdSortU64CanonAtom.id = ext.symAddr 1 := by
      change pl'.atomAddr stdSortU64CanonAtom.id = pl.atomAddr atom.id
      exact sortU64EntryPlacement_atomAddr pl atom.id introsortTgt
    have hCcEq : stdSortU64_cc = aapcs64CallConv 2 0 0 0 false := by decide
    have hSnEq : stdSortU64_hints.frameSize + stackNeed = stackOf 1 := by
      simp [stdSortU64_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  have hMain := fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := stackNeed)
    (fn := stdSortU64_l2) (spec := stdSortU64Spec xs stackNeed)
    hExt hLookup0 rfl (Nat.le_refl _) hLower ?_
  · exact hMain
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSortU64Spec, CallSpec.fn2_void]
    refine matchGprList_elim2 (Q := fun a =>
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 1 { fn := stdSortU64_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
        (fun rets => matchGprList 2 a fun xs_1 => matchGprList 0 rets fun _ =>
          ∃ₛ sorted, ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
            ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full (u64ListBytes sorted)))
      fun first last => ?_
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
    refine pure_sepConj_elim_left fun hLast => ?_
    have hVa : ptsTo first .full (u64ListBytes xs) ⊢
        ⌜8 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo first .full (u64ListBytes xs) := by
      rw [← pers_and_eq_sepConj]
      exact sepAnd_intro (ptsTo_u64List_va_bound_local first .full xs) (Entails.refl _)
    refine Entails.trans hVa (pure_sepConj_elim_left fun hVaBound => ?_)
    prog_inline
    intro ab _
    prog_steps_block
    cases hXs : xs with
    | nil =>
      have hEq : last = first := by simpa [hXs] using hLast
      subst hEq
      simp only [beq_self_eq_true, ite_true]
      prog_steps_block
      dsimp only [matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ [])
      exact pure_sepConj_intro_left ⟨List.Perm.refl _, List.Pairwise.nil⟩ (Entails.refl _)
    | cons hd tl =>
      have hLenPos : 0 < (hd :: tl).length := by simp
      have hLenBound : 8 * (hd :: tl).length ≤ 2 ^ 48 := by simpa [hXs] using hVaBound
      have hNe : (first == last) = false := by
        rw [hXs] at hLast
        subst hLast
        rw [beq_eq_false_iff_ne]
        bv_omega
      simp only [hNe, Bool.false_eq_true, ite_false]
      prog_steps_block
      have hSub : last - first = BitVec.ofNat 64 (8 * (hd :: tl).length) := by
        rw [hXs] at hLast; rw [hLast]; bv_omega
      have hAsr : (last - first).sshiftRight 3 = BitVec.ofNat 64 (hd :: tl).length := by
        rw [hSub]
        exact bv64_asr3_eight_mul (hd :: tl).length (by omega)
      have hDepthEq :
          (BitVec.ofNat 64 (bvClz ((last - first).sshiftRight 3)) <<< 1) ^^^ 0x7e#64 =
            BitVec.ofNat 64 depth0 := by
        rw [hAsr, bv64_clz_depth_eq hLenPos (by omega)]
        dsimp only [depth0]
        rw [hXs, ite_eq_left (by omega)]
      refine wpProgTerm_tailCall_ext_gpr0 (F := emp)
        (xs := [first, last, 0#64, BitVec.ofNat 64 depth0, 1#64])
        rfl (Or.inl ⟨rfl, rfl, rfl⟩) ?_ rfl ?_ ?_
      · simp [envGetList, envGet, hDepthEq]
      · dsimp only [stdIntrosortU64Spec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD,
          AbiVal.as64, List.map]
        rw [hXs] at hLast ⊢
        simp only [ite_true]
        refine Entails.trans (by sep_perm : ptsTo first .full (u64ListBytes (hd :: tl)) ⊢
          ptsTo first .full (u64ListBytes (hd :: tl)) ∗ emp) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hLast, trivial, rfl, fun h => by cases h⟩
          (by sep_perm))
      · dsimp only [stdIntrosortU64Spec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD,
          AbiVal.as64, List.map, matchGprList, ite_true]
        rw [hXs]
        refine Entails.trans (sepConj_elim_left _ emp) (sepExists_elim fun sorted => ?_)
        refine pure_sepConj_elim_left fun hPost => ?_
        refine Entails.trans ?_ (sepExists_intro _ sorted)
        exact pure_sepConj_intro_left hPost (by sep_perm)

/-- Placement-generic `AbiCallOk` for `std::__1::__sort<uint64_t*>`, derived in 1 line from
    `libcxx_std_sort_u64_fnSpecAt`. -/
theorem libcxx_std_sort_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (introsortTgt : TargetRef := .sym stdIntrosortU64Sym true)
    {atom : CodeAtom}
    (hMatch : isStdSortU64Atom introsortTgt atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeak : pl.isUndefWeakTarget introsortTgt = false)
    (hIntrosort : ∀ depth < 127,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget introsortTgt 0)
        (stdIntrosortU64Spec xs depth true .full 0#64 stackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdSortU64Spec xs stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort_u64_fnSpecAt xs stackNeed introsortTgt hMatch hCode hVen hWeak hIntrosort)

end

end VerifiedLibraries.Libcxx.SortU64
