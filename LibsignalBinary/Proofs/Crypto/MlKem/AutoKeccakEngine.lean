/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Generalized 24-Round Dual-Lane NEON `Keccak-f[1600]` Proof Engine (`AutoKeccakEngine`)

Provides parametric 24-round loop drivers and `MetaM` automation (`keccak_exit_to_entry`,
`keccak_auto_close_regs`, `step_keccak24_inlined_loop`, `keccak_auto_inlined_loop`,
`KeccakKeepX8X9`, `KeccakKeepX10X11`, `step_keccak24_kyber_loop`) collapsing all inline and
standalone NEON `Keccak-f[1600]` loops across ML-KEM-768, Kyber-1024, and `KeccakNeon`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp SimdRegs ptsTo ptsToUninit regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  bv64_eight_mul_succ bne_0xc0_true_of_lt simd_ext_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot keccak_branch_back keccak_branch_exit
  step_with_keccakRc step_keccak24_rounds step_keccak_parent_lift4
)

open LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine (codeAtomLoaded_subslice_any)

/-! ## 1. Universal 24-Round Inlined Loop Driver (`step_keccak24_inlined_loop`) -/

/-- Generic 24-round `Keccak-f[1600]` inlined-loop + parent-lift theorem: combines `step_body`,
    `step_sub_loop`, and `step_loop` into a single parametric theorem. -/
theorem step_keccak24_inlined_loop
    {onExit : ProcessOutcome → Prop} {parentAtom : CodeAtom} (sub : CodeAtom) {pl0 : LinkPlacement}
    {start bodyEnd loopLen : Nat}
    (regs : MachineRegs → BitVec 64 → KeccakState → KeccakState → MachineRegs)
    (entryStack exitStack : KeccakState → KeccakState → SepProp)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded sub
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 loopLen =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + loopLen))
    (hBody : ∀ (plSub : LinkPlacement) (r : Nat), r < 24 →
      ∀ (rbS : MachineRegs) (s0 s1 : KeccakState) (R' : SepProp),
      (∀ rbS' : MachineRegs,
        let rc := keccakRoundConstants.getD r 0#64
        Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
          (CodeAtomLoaded sub plSub ∗
            RODataAtomLoaded keccakRcAtom pl0 ∗
            regsOwn ({ regs rbS' (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
              pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
            exitStack (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R') post) →
      Reaches onExit (plSub.atomAddr sub.id)
        (CodeAtomLoaded sub plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (regs rbS (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
          entryStack s0 s1 ∗ R') post)
    (hBrBack : ∀ (plSub : LinkPlacement) (r : Nat), r < 23 →
      ∀ (rbS' : MachineRegs) (s0' s1' : KeccakState) (R' : SepProp),
      Reaches onExit (plSub.atomAddr sub.id)
        (CodeAtomLoaded sub plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (regs { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            (BitVec.ofNat 64 (8 * (r + 1))) s0' s1') ∗
          entryStack s0' s1' ∗ R') post →
      Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
        (CodeAtomLoaded sub plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ regs rbS' (BitVec.ofNat 64 (8 * r) + 8#64) s0' s1' with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          exitStack s0' s1' ∗ R') post)
    (hBrExit : ∀ (plSub : LinkPlacement) (rbS' : MachineRegs) (s0' s1' : KeccakState) (R' : SepProp),
      Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 loopLen)
        (CodeAtomLoaded sub plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (regs { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
            0xc0#64 s0' s1') ∗
          exitStack s0' s1' ∗ R') post →
      Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
        (CodeAtomLoaded sub plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ regs rbS' (BitVec.ofNat 64 (8 * 23) + 8#64) s0' s1' with
            pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }) ∗
          exitStack s0' s1' ∗ R') post)
    (rbS : MachineRegs) (s0 s1 : KeccakState)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + loopLen))
        (CodeAtomLoaded parentAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (regs rbS' 0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          exitStack (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (regs rbS 0#64 s0 s1) ∗
        entryStack s0 s1 ∗ R) post := by
  let plSub := shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
  have hDup : (CodeAtomLoaded parentAtom pl0 ∗ RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn (regs rbS 0#64 s0 s1) ∗ entryStack s0 s1 ∗ R) ⊢
      (CodeAtomLoaded sub plSub ∗ RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn (regs rbS 0#64 s0 s1) ∗ entryStack s0 s1 ∗ (CodeAtomLoaded parentAtom pl0 ∗ R)) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl0)]
    refine Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hDup ?_
  have hStart : pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start = plSub.atomAddr sub.id := rfl
  rw [hStart]
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded sub plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (regs rbI (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        entryStack a0 a1 ∗ (CodeAtomLoaded parentAtom pl0 ∗ R))
    (fun rbI a0 a1 =>
      CodeAtomLoaded sub plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (regs rbI 0xc0#64 a0 a1) ∗
        exitStack a0 a1 ∗ (CodeAtomLoaded parentAtom pl0 ∗ R))
    (fun r hr rbI a0 a1 hRec =>
      hBody plSub r (by omega) rbI a0 a1 (CodeAtomLoaded parentAtom pl0 ∗ R) fun rbS' =>
        hBrBack plSub r hr rbS' _ _ (CodeAtomLoaded parentAtom pl0 ∗ R) (hRec _))
    (fun rbI a0 a1 hDone2 =>
      hBody plSub 23 (by omega) rbI a0 a1 (CodeAtomLoaded parentAtom pl0 ∗ R) fun rbS' =>
        hBrExit plSub rbS' _ _ (CodeAtomLoaded parentAtom pl0 ∗ R) (hDone2 _))
    rbS s0 s1 fun rbS' => ?_
  change Reaches onExit ((pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 loopLen) _ _
  rw [hExitPc]
  refine Reaches.mono_pre ?_ (hNext rbS')
  sep_perm

theorem bv64_8_mul_23_add_8 : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide

/-! ## 2. Shared Kyber-1024 `KeccakKeep` Predicates & Generic 24-Round Loop Driver -/

/-- Standard GPR/SP/FPSR preservation predicate for inline Kyber Keccak loops using `x8, x9`. -/
@[expose] def KeccakKeepX8X9 (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧
  rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧
  rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.fpsr = rb.fpsr

theorem KeccakKeepX8X9_refl (rb : MachineRegs) : KeccakKeepX8X9 rb rb := by mlkem_regs_refl

theorem KeccakKeepX8X9_trans {a b c : MachineRegs}
    (h1 : KeccakKeepX8X9 a b) (h2 : KeccakKeepX8X9 b c) : KeccakKeepX8X9 a c := by
  mlkem_regs_trans h1 h2

/-- Standard GPR/SP/FPSR preservation predicate for inline Kyber Keccak loops using `x10, x11`. -/
@[expose] def KeccakKeepX10X11 (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧
  rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧
  rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.fpsr = rb.fpsr

theorem KeccakKeepX10X11_refl (rb : MachineRegs) : KeccakKeepX10X11 rb rb := by mlkem_regs_refl

theorem KeccakKeepX10X11_trans {a b c : MachineRegs}
    (h1 : KeccakKeepX10X11 a b) (h2 : KeccakKeepX10X11 b c) : KeccakKeepX10X11 a c := by
  mlkem_regs_trans h1 h2

/-! ## 3. `MetaM` Tactics (`keccak_exit_to_entry`, `keccak_auto_close_regs`, `keccak_auto_inlined_loop`) -/

macro "keccak_exit_to_entry" : tactic =>
  `(tactic| (
    repeat' apply AtomSep.sepConj_mono
    all_goals first | exact Entails.refl _ | exact ptsTo_to_scratchSlot _ _))

section MetaTactics
open Lean Meta Elab Tactic

/-- Given a goal `rbAct = rbTgt` (where `rbAct` is a `MachineRegs.mk` and `rbTgt` unfolds to a
    `MachineRegs.mk` whose 34 non-SIMD fields match `rbAct` by `isDefEq`), automatically emit
    `congrArg (fun sr => MachineRegs.mk ... sr) (simd_ext_eq h0 ... h31)` using `rfl` on defEq
    SIMD lanes and leaving/closing non-defEq SIMD lane goals with `close_keccak_lane_z`. -/
elab "keccak_auto_close_regs" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (_, lhsRaw, rhsRaw) := tgt.eq?
      | throwError "keccak_auto_close_regs: expected equality goal, got {tgt}"
    let lhs := lhsRaw.cleanupAnnotations
    let rhs := rhsRaw.cleanupAnnotations
    let lhsW ← if lhs.isAppOfArity ``AtomSep.MachineRegs.mk 35 then pure lhs else whnfR lhs
    let rhsW ← if rhs.isAppOfArity ``AtomSep.MachineRegs.mk 35 then pure rhs else whnfR rhs
    unless lhsW.isAppOfArity ``AtomSep.MachineRegs.mk 35 && rhsW.isAppOfArity ``AtomSep.MachineRegs.mk 35 do
      throwError "keccak_auto_close_regs: expected `MachineRegs.mk` on both sides"
    let lhsArgs := lhsW.getAppArgs
    let rhsArgs := rhsW.getAppArgs
    -- Verify the first 34 fields are defEq
    for i in [0 : 34] do
      unless ← isDefEq lhsArgs[i]! rhsArgs[i]! do
        throwError "keccak_auto_close_regs: scalar field {i} differs:\n  {lhsArgs[i]!}\nvs\n  {rhsArgs[i]!}"
    let simdL := lhsArgs[34]!.cleanupAnnotations
    let simdR := rhsArgs[34]!.cleanupAnnotations
    let simdLW ← if simdL.isAppOfArity ``AtomSep.SimdRegs.mk 32 then pure simdL else whnfR simdL
    let simdRW ← if simdR.isAppOfArity ``AtomSep.SimdRegs.mk 32 then pure simdR else whnfR simdR
    unless simdLW.isAppOfArity ``AtomSep.SimdRegs.mk 32 && simdRW.isAppOfArity ``AtomSep.SimdRegs.mk 32 do
      throwError "keccak_auto_close_regs: expected `SimdRegs.mk` on both sides"
    let vL := simdLW.getAppArgs
    let vR := simdRW.getAppArgs
    let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
    let mut laneProofs : Array Expr := #[]
    let mut subgoals : Array MVarId := #[]
    for i in [0 : 32] do
      if ← isDefEq vL[i]! vR[i]! then
        laneProofs := laneProofs.push (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty vL[i]!)
      else
        let eqTy := mkApp3 (mkConst ``Eq [Level.one]) bv128Ty vL[i]! vR[i]!
        let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
        laneProofs := laneProofs.push mv
        subgoals := subgoals.push mv.mvarId!
    let mut abInterleaved : Array Expr := #[]
    for i in [0 : 32] do
      abInterleaved := abInterleaved.push vL[i]! |>.push vR[i]!
    let simdEqPrf := mkAppN (mkConst ``simd_ext_eq) (abInterleaved ++ laneProofs)
    let srFn := Expr.lam `sr (mkConst ``AtomSep.SimdRegs)
      (mkAppN (mkConst ``AtomSep.MachineRegs.mk) (lhsArgs.extract 0 34 |>.push (.bvar 0)))
      .default
    let fullPrf := mkAppN (mkConst ``congrArg [Level.one, Level.one])
      #[mkConst ``AtomSep.SimdRegs, mkConst ``AtomSep.MachineRegs, simdLW, simdRW, srFn, simdEqPrf]
    g.assign fullPrf
    replaceMainGoal subgoals.toList

/-- One-line proof of an entire ML-KEM-768 inlined 24-round `Keccak-f[1600]` parent-atom loop. -/
elab "keccak_auto_inlined_loop" ppSpace subAtomId:ident ppSpace parentLenId:ident
    ppSpace regsId:ident ppSpace entryStackId:ident ppSpace exitStackId:ident
    ppSpace startNum:num ppSpace bodyEndNum:num ppSpace loopLenNum:num : tactic =>
  withMainContext do
    let rb0Id := mkIdent `rb0
    let rbSId := mkIdent `rbS
    let spId := mkIdent `sp
    let pl0Id := mkIdent `pl0
    let s0Id := mkIdent `s0
    let s1Id := mkIdent `s1
    let hNextId := mkIdent `hNext
    evalTactic (← `(tactic| (
      refine step_keccak24_inlined_loop $subAtomId (start := $startNum) (bodyEnd := $bodyEndNum) (loopLen := $loopLenNum)
        (fun rbI off a0 a1 => $regsId $rb0Id rbI $spId (($pl0Id).atomAddr keccakRcAtom.id) off a0 a1)
        (fun a0 a1 => $entryStackId $spId a0 a1)
        (fun a0 a1 => $exitStackId $spId a0 a1)
        (codeAtomLoaded_subslice_any (sub := $subAtomId) (start := $startNum) (len := $loopLenNum)
          (by decide +kernel) rfl rfl (by decide) (by decide) (by decide)
          (by rw [$parentLenId:term]; omega) (by decide))
        (by rw [BitVec.add_assoc]; rfl)
        (fun plSub r hr rbI a0 a1 R' hcont => ?_)
        (fun plSub r hr rbS' a0' a1' R' hRec => ?_)
        (fun plSub rbS' a0' a1' R' hDone => ?_)
        $rbSId $s0Id $s1Id $hNextId
      · refine step_with_keccakRc hr ?_
        unfold $entryStackId
        keccak_open_scratches
        unfold $regsId
        generalize hrc : keccakRoundConstants.getD r 0#64 = rc
        ntt768_chunk_steps to $bodyEndNum
        keccak_match_state $exitStackId (fun rbS' =>
          CodeAtomLoaded $subAtomId plSub ∗
            RODataAtomLoaded keccakRcAtom $pl0Id ∗
            regsOwn ({ $regsId $rb0Id rbS' $spId (($pl0Id).atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 rc) (keccakF1600Round a1 rc) with
              pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
            $exitStackId $spId (keccakF1600Round a0 rc) (keccakF1600Round a1 rc) ∗ R')
        · dsimp only [$regsId:term]
          keccak_auto_close_regs
          all_goals close_keccak_lane_z
        rotate_right 1
        · subst hrc; exact hcont _
        all_goals close_keccak_lane_z
      · unfold $regsId
        sym_branch hbr
        · rw [BitVec.add_zero]
          refine Reaches.mono_pre ?_ hRec
          exact keccak_branch_back
            (by dsimp only [$regsId:term]; rw [bv64_eight_mul_succ])
            (by try unfold $exitStackId
                try unfold $entryStackId
                keccak_exit_to_entry)
        · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
      · unfold $regsId
        sym_branch hbr
        refine Reaches.mono_pre ?_ hDone
        exact keccak_branch_exit
          (by dsimp only [$regsId:term]; rw [bv64_8_mul_23_add_8]))))

end MetaTactics

end LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine
