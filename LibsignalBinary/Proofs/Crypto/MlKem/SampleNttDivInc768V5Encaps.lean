/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.Core
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs

import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Core.V5.Tier1.FuncBuf
import ProofLib.Core.V5.Tier1.Mem2Reg
import ProofLib.Core.Sep.TacticsCore
import GeneratedLean.VDec.CryptoV5MlKemEncaps1TopDecomp
import GeneratedLean.VDec.MlKemV5Encaps1Decomp
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Sample
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# ProofLib V5 SampleNTT Divergence for ML-KEM-768 `encapsulate1`

Proves `step_encaps1_diverge_execAt_of_onStop` for `mlkem768::incremental::encapsulate1`
(`cryptoMlKemEncaps1Top_l1` calling `mlkemV5Encaps1_l1`) directly in ProofLib V5 using
coinductive partial correctness (`wpBlockPartial`,
`arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers`, and
`AtomSep.ExecAt.stop_of_partial_false_mt`), with zero legacy AtomSep stepping dependencies.
-/

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5Encaps
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64 (State Program Steps)
open AsmCore (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open AsmCore.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs SepProp SepNoStop SepPersistent StackBelow
  CodeAtomLoaded RODataAtomLoaded
  AbiFlavor AbiSpec AbiCallOk ExecAt
  emp ptsTo ptsToUninit regsOwn stopAllowed partialStopMon stopAllowedMon
  Entails
  sepConj_mono sepConj_comm sepConj_assoc emp_sepConj sepConj_emp
  pure_sepConj_elim_left pure_sepConj_intro_left false_elim
  sepExists_elim sepExists_intro sepForall_intro sepImp_intro sepImp_elim)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open CryptoGames.MLKEM (Mlkem768Encaps1Terminates Shake128MatrixTerminates Shake128SeedTerminates
  parseRej12Candidates shake128FirstBlocks mlkemQ)
open CryptoGames.SHA3 (KeccakState keccakZeroState keccakF1600 keccakF1600Round
  keccakRoundConstants keccakPermuteN keccakAbsorb keccakExtractRate keccakSqueezeBlocks
  shake128BlockAt sha3_512List packLane64 unpackLane64)
open ProofLib.V4 (V4Fn V4Block Op CorePureOp Term BlockId VarId AllocaId SymId CallConvId
  W MemW Val evalBinOp evalCmpPred evalOvfPred evalCorePureOp envGet envGetList
  wpBlockStep wpBlockPartial wpFnPartial wpBlockPartial_fold)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch)
open ProofLib.Core.V5 (Mem2RegPlan PromotedFn PromotedOp RegEnv StepOutcome FuncM
  BufCell BufMem BufRawSem BufFuncMReaches BufReaches
  promoteFn promoteBlock evalPromotedBlockStep evalPromotedOps evalPromotedTerm
  interpBufMem checkMem2Reg_empty mem2reg_blockStep_sound wpFuncM_of_bufFuncMReaches updateBytes)
open ProofLib.Arm64.V5 (arm64BufRawSem arm64WpFuncM arm64WpFuncM_call arm64WpSyscall_frame_l)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64 pack2x64 lane64_pack2x64)
open GeneratedLean.VDec.CryptoV5MlKemEncaps1TopDecomp (
  cryptoMlKemEncaps1Top_cc cryptoMlKemEncaps1Top_ccTable cryptoMlKemEncaps1Top_hints
  cryptoMlKemEncaps1Top_l1 cryptoMlKemEncaps1Top_atom_ok cryptoMlKemEncaps1Top_no_tpidr)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (
  mlkemV5Encaps1_cc mlkemV5Encaps1_ccTable mlkemV5Encaps1_hints
  mlkemV5Encaps1_l1 mlkemV5Encaps1_atom_ok mlkemV5Encaps1_no_tpidr)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  Encaps1Placement Encaps1LoadedCtx encapsulate1Atom encapsulate1SerializedAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane leBytes64_eq_unpackLane64)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Sample (
  encaps1SampleRo0Bytes encaps1SampleRo10Bytes encaps1SampleRo20Bytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  parseRej12Chunk24 parseRej12Chunk24_length_le_16
  parseRej12Candidates_eq_chunk24 parseRej12Candidates_append
  parseRej12Candidates_shake128_mono shake128FirstBlocks_length shake128FirstBlocks_succ
  shake128BlockAt_length keccakPermuteN_succ_right)

/-! ## Section 1: Generic V5 `wpBlockPartial` + `BufReaches` Bridges -/

open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak (
  bufReaches_mono bufReaches_bind planFieldsRes_empty wpBlockPartial_of_bufReaches
  KeccakLoopCfg checkKeccak24Flat checkRejLadder RVal)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
  list_slice_eq_of_getElem?)

private theorem promoteBlock_empty_ops (bid : BlockId) (blk : V4Block) :
    (promoteBlock Mem2RegPlan.empty bid blk).ops = blk.ops.map .orig :=
  ProofLib.Core.V5.promoteBlock_ops_empty Mem2RegPlan.empty bid blk rfl rfl

private theorem wpBlockStep_of_arm64WpFuncM_nil
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {fn : V4Fn}
    {post tailPost : List Val → SepProp} {jump : BlockId → List Val → SepProp}
    {blkId : BlockId} {args : List Val} :
    arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => ⌜nrs = []⌝ -∗ jump nb nvs
        | .ret vals _ => post vals)
      tailPost
      (evalPromotedBlockStep (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        blkId args [])
    ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o)
        jump blkId args := by
  have hFieldsEmp := planFieldsRes_empty fn.allocas ab
  have hM := mem2reg_blockStep_sound (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg (fun o _ => onExit o))
    fn Mem2RegPlan.empty (checkMem2Reg_empty fn) jump post tailPost blkId args []
    (ProofLib.Core.V5.regEnvWf_init Mem2RegPlan.empty)
    (by simpa [ProofLib.Core.V5.entryAbsAt, Mem2RegPlan.empty] using
      ProofLib.Core.V5.absEnvMatches_nil ab args.reverse)
  change (ProofLib.Core.V5.planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab [] ∗ _) ⊢ _ at hM
  rw [hFieldsEmp [], emp_sepConj] at hM
  refine Entails.trans ?_ hM
  refine ProofLib.Core.V5.wpFuncM_mono arm64V4Arch envCtx cfg (fun o _ => onExit o)
    (fun out => ?_) (fun vals => ?_) _
  · cases out with
    | jump nb nvs nrs =>
      refine sepImp_intro ?_; rw [sepConj_comm]
      refine pure_sepConj_elim_left fun hWfAbs => sepImp_intro ?_
      have hNil : nrs = [] := List.eq_nil_of_length_eq_zero hWfAbs.1.1
      rw [hFieldsEmp nrs, sepConj_emp]
      exact Entails.trans (pure_sepConj_intro_left hNil (Entails.refl _))
        (by rw [sepConj_comm]; exact sepImp_elim (Entails.refl _))
    | ret vals nrs =>
      refine sepImp_intro ?_; rw [hFieldsEmp nrs, sepConj_emp]; exact Entails.refl _
  · refine sepForall_intro fun nrs => sepImp_intro ?_
    rw [hFieldsEmp nrs, sepConj_emp]; exact Entails.refl _

private theorem wpBlockPartial_step_funcM
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {fn : V4Fn}
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} :
    arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs =>
          ⌜nrs = []⌝ -∗ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost
            (fun o _ => onExit o) nb nvs
        | .ret vals _ => post vals)
      tailPost
      (evalPromotedBlockStep (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        blkId args [])
    ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost
        (fun o _ => onExit o) blkId args :=
  Entails.trans wpBlockStep_of_arm64WpFuncM_nil
    (wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) blkId args)

/-- Coinductive cyclic-loop soundness for `wpBlockPartial` via `MlKemV5RejKeccak.wpBlockPartial_rejRefill_diverge`. -/
private theorem wpBlockPartial_coind_bufLoop
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {fn : V4Fn}
    {post tailPost : List Val → SepProp}
    {hdrBid : BlockId} {F : SepProp}
    (Inv : List Val → BufMem → Prop)
    (hLoop : ∀ vs m, Inv vs m →
      BufFuncMReaches m
        (evalPromotedBlockStep (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
          hdrBid vs [])
        (fun out m₁ => match out with
          | .ret _ _ => False
          | .jump nb nvs nrs =>
            BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
              (fun out₂ m₂ => match out₂ with
                | .jump nb₂ nvs₂ _ => nb₂ = hdrBid ∧ Inv nvs₂ m₂
                | .ret _ _ => False)
              nb nvs nrs m₁ arm64BufRawSem)
        arm64BufRawSem)
    {vs : List Val} {m : BufMem} (hInv : Inv vs m) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost
        (fun o _ => onExit o) hdrBid vs := by
  let RefillInv : Nat → List Val → SepProp := fun _ a =>
    ∃ₛ m', ⌜Inv a m'⌝ ∗ (interpBufMem arm64V4Arch.logic m' ∗ F)
  refine Entails.trans (Entails.trans (pure_sepConj_intro_left hInv (Entails.refl _))
      (sepExists_intro (fun m' => ⌜Inv vs m'⌝ ∗ (interpBufMem arm64V4Arch.logic m' ∗ F)) m))
    (MlKemV5RejKeccak.wpBlockPartial_rejRefill_diverge hdrBid RefillInv (r0 := 0) fun jump hBack _ hStep _ a => ?_)
  refine sepExists_elim fun m' => pure_sepConj_elim_left fun hI =>
    Entails.trans ?_ wpBlockStep_of_arm64WpFuncM_nil
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (hLoop a m' hI) fun out m₁ hOut => ?_
  cases out with
  | ret _ _ => exact False.elim hOut
  | jump nb nvs nrs =>
    refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hnrs => ?_))
    subst hnrs
    exact MlKemV5SymEngine.jump_of_bufReaches hStep hOut
      (fun nb₂ nvs₂ _ m₂ ⟨hEq, hI₂⟩ => hEq ▸ Entails.trans
        (Entails.trans (pure_sepConj_intro_left hI₂ (Entails.refl _))
          (sepExists_intro (fun m' => ⌜Inv nvs₂ m'⌝ ∗ (interpBufMem arm64V4Arch.logic m' ∗ F)) m₂))
        (hBack 0 nvs₂))
      (fun _ _ _ hF => False.elim hF)

/-! ## Section 2: Pure ML-KEM-768 SampleNTT Divergence Arithmetic -/

private def rowSeed (rho : List (BitVec 8)) (r j : Nat) : List (BitVec 8) :=
  rho.take 32 ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]

private def RowTerm3 (rho : List (BitVec 8)) (r : Nat) : Prop :=
  ∀ j : Nat, j < 3 → Shake128SeedTerminates (rowSeed rho r j)

private theorem exists_first_div_row3 {rho : List (BitVec 8)}
    (hdiv : ¬ Shake128MatrixTerminates rho 3) :
    ∃ r₀ : Nat, r₀ < 3 ∧ (∀ r, r < r₀ → RowTerm3 rho r) ∧ ¬ RowTerm3 rho r₀ := by
  by_cases h0 : RowTerm3 rho 0
  · by_cases h1 : RowTerm3 rho 1
    · by_cases h2 : RowTerm3 rho 2
      · exfalso; apply hdiv
        intro i j hi hj
        have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hcase with rfl | rfl | rfl
        · exact h0 j hj
        · exact h1 j hj
        · exact h2 j hj
      · exact ⟨2, by omega, fun r hr => by
          have hr01 : r = 0 ∨ r = 1 := by omega
          rcases hr01 with rfl | rfl
          · exact h0
          · exact h1, h2⟩
    · exact ⟨1, by omega, fun r hr => by
        have hr0 : r = 0 := by omega
        rw [hr0]; exact h0, h1⟩
  · exact ⟨0, by omega, fun r hr => by omega, h0⟩

private theorem rowTerm3_maxExtra {rho : List (BitVec 8)} {r : Nat}
    (ht : RowTerm3 rho r) :
    ∃ W : Nat, ∀ j < 3,
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r j) (W + 3))).length := by
  rcases ht 0 (by omega) with ⟨w0, hw0⟩
  rcases ht 1 (by omega) with ⟨w1, hw1⟩
  rcases ht 2 (by omega) with ⟨w2, hw2⟩
  refine ⟨max w0 (max w1 w2), fun j hj => ?_⟩
  have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact Nat.le_trans hw0 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw1 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw2 (parseRej12Candidates_shake128_mono (by omega))

private theorem not_rowTerm3_some_lt256 {rho : List (BitVec 8)} {r : Nat}
    (hdiv : ¬ RowTerm3 rho r) (extra : Nat) :
    (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (extra + 3))).length < 256 ∨
    (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (extra + 3))).length < 256 ∨
    (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (extra + 3))).length < 256 := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨h0, h1, h2⟩
  apply hdiv
  intro j hj
  have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact ⟨extra, h0⟩
  · exact ⟨extra, h1⟩
  · exact ⟨extra, h2⟩

private def RawCntInv (cands : List Nat) (c : Nat) : Prop :=
  c ≤ 272 ∧ (c < 256 → c = cands.length) ∧ (256 ≤ c → 256 ≤ cands.length)

private def ClampedCntInv (cands : List Nat) (c : Nat) : Prop :=
  c = min 256 cands.length

private theorem clampedCntInv_to_raw {cands : List Nat} {c : Nat}
    (h : ClampedCntInv cands c) : RawCntInv cands c := by
  unfold ClampedCntInv at h
  refine ⟨by omega, fun hlt => by omega, fun hge => by omega⟩

private theorem rawCntInv_step_chunk24 {cands : List Nat} {c : Nat} {chunk : List (BitVec 8)}
    (h : RawCntInv cands c) :
    RawCntInv (cands ++ parseRej12Chunk24 chunk)
      (if c < 256 then c + (parseRej12Chunk24 chunk).length else c) := by
  rcases h with ⟨h272, hlt, hge⟩
  have hle16 := parseRej12Chunk24_length_le_16 chunk
  split_ifs with hc
  · have heq := hlt hc
    refine ⟨by omega, fun _ => by simp [heq], fun h256 => by simp [heq] at h256 ⊢; omega⟩
  · have h256 := hge (by omega)
    refine ⟨h272, fun h' => by omega, fun _ => by simp; omega⟩

private theorem rawCntInv_clamp {cands : List Nat} {c : Nat}
    (h : RawCntInv cands c) : ClampedCntInv cands (min 256 c) := by
  rcases h with ⟨_, hlt, hge⟩
  unfold ClampedCntInv
  by_cases hc : c < 256
  · have := hlt hc; omega
  · have := hge (by omega); omega

private theorem shake128FirstBlocks_three_eq_extract (seed34 : List (BitVec 8)) :
    let s0 := keccakAbsorb 21 0x1f#8 seed34
    let s1 := keccakF1600 s0
    let s2 := keccakF1600 s1
    keccakExtractRate 21 s0 ++ keccakExtractRate 21 s1 ++ keccakExtractRate 21 s2 =
      shake128FirstBlocks seed34 3 := by
  simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_three,
    shake128BlockAt, keccakPermuteN]

private theorem shake128BlockAt_eq_extract_succ (seed34 : List (BitVec 8)) (n : Nat) :
    keccakExtractRate 21 (keccakF1600 (keccakPermuteN n (keccakAbsorb 21 0x1f#8 seed34))) =
      shake128BlockAt seed34 (n + 1) := by
  simp only [shake128BlockAt, keccakPermuteN_succ_right]

/-! ## Section 3: Shared `MlKemV5RejKeccak` Keccak-24 Checker & 8 Loop Configs -/

private theorem bv64_sub_eq_zero (a c : BitVec 64) : (a - c = 0#64) ↔ (a = c) :=
  ⟨fun h => by bv_omega, fun h => by subst h; simp⟩

private theorem rcBytes_eq_keccakRcAtom {rcBytes : List (BitVec 8)}
    (hLen : rcBytes.length = 192)
    (hAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64)) :
    rcBytes = keccakRcAtom.bytes := by
  have hAtomAll : ∀ r < 24, (keccakRcAtom.bytes.drop (8 * r)).take 8 =
      leBytes64 (keccakRoundConstants.getD r 0#64) :=
    fun r hr => by
      have hB : (List.range 24).all (fun k =>
        (keccakRcAtom.bytes.drop (8 * k)).take 8 == leBytes64 (keccakRoundConstants.getD k 0#64)) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hB r (List.mem_range.mpr hr))
  apply List.ext_getElem (by rw [hLen]; rfl)
  intro i hi _
  have hMod : i = 8 * (i / 8) + i % 8 := by omega
  have hGet := congrArg (fun l => l[i % 8]?)
    ((hAll (i / 8) (by omega)).trans (hAtomAll (i / 8) (by omega)).symm)
  simp only [List.getElem?_take, List.getElem?_drop, show i % 8 < 8 by omega, ↓reduceIte, ← hMod,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < keccakRcAtom.bytes.length by rw [show keccakRcAtom.bytes.length = 192 from rfl]; omega)] at hGet
  exact Option.some.inj hGet

private def LoopSlotsMatchBuf (s0 s1 : KeccakState)
    (specSlots : List (BitVec 64 × Option Nat)) (stack : List (BitVec 8)) : Prop :=
  stack.length = 16896 ∧
  ∀ p ∈ specSlots, p.1.toNat + 16 ≤ 16896 ∧
    ∀ k, p.2 = some k → (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k)

private theorem bufReaches_keccak24_flat
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rcPtr : BitVec 64} {rcBytes : List (BitVec 8)}
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    {hdrBid exitBid : BlockId} {fuel : Nat} (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat fn hdrBid exitBid 16896 kcfg fuel = true)
    (s0 s1 : KeccakState) (passVals : List Val)
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {stack : List (BitVec 8)}
    (hInit : LoopSlotsMatchBuf s0 s1 kcfg.inSlots stack)
    (hCont : ∀ stack' : List (BitVec 8),
      LoopSlotsMatchBuf (keccakF1600 s0) (keccakF1600 s1) kcfg.outSlots stack' →
      (∀ off n, (∀ p ∈ kcfg.outSlots, off + n ≤ p.1.toNat ∨ p.1.toNat + 16 ≤ off) →
        (stack'.drop off).take n = (stack.drop off).take n) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcPtr passVals kcfg.exitArgs)
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop hdrBid
      (evalLoopParams (ab 0) s0 s1 rcPtr 0#64 passVals kcfg.params)
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  have hRcEq := rcBytes_eq_keccakRcAtom hRcLen hRcAll
  subst hRcEq
  have hFlat : kcfg.flatValid 16896 = true := (Bool.and_eq_true .. |>.mp hchk).1
  have hDisjB : KeccakLoopCfg.slotsDisjointIn 16896 (kcfg.slots.map Prod.fst) = true :=
    (Bool.and_eq_true .. |>.mp hFlat).2
  have hSlotBnd : ∀ o ∈ kcfg.slots.map Prod.fst, o + 16 ≤ 16896 := by
    have hAux : ∀ (l : List Nat), KeccakLoopCfg.slotsDisjointIn 16896 l = true →
        ∀ o ∈ l, o + 16 ≤ 16896 := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hD o ho
        simp only [KeccakLoopCfg.slotsDisjointIn, Bool.and_eq_true, Nat.ble_eq] at hD
        rcases List.mem_cons.mp ho with rfl | htl
        · exact hD.1.1
        · exact ih hD.2 o htl
    exact hAux _ hDisjB
  refine MlKemV5RejKeccak.bufReaches_keccak24_of_check kcfg hchk (stkIdx := 0) (rcIdx := 1)
    (by decide) (by decide) hInit.1 (fun p hp k hk => (hInit.2 p hp).2 k hk) rfl rfl
    fun stack' hLen' hOut' hPres' => ?_
  refine hCont stack' ⟨hLen', fun p hp => ?_⟩ fun off n hDisj => ?_
  · rcases List.mem_map.mp hp with ⟨⟨o, inL, outL⟩, hMem, rfl⟩
    have ho : o + 16 ≤ 16896 := hSlotBnd o (List.mem_map.mpr ⟨(o, inL, outL), hMem, rfl⟩)
    have hToNat : (BitVec.ofNat 64 o).toNat = o := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨by rw [hToNat]; exact ho, fun k hk => hOut' _ hp k hk⟩
  · refine list_slice_eq_of_getElem? fun j hLo hHi => hPres' j fun o ho => ?_
    rcases List.mem_map.mp ho with ⟨⟨o', inL, outL⟩, hMem, rfl⟩
    have hoBnd : o' + 16 ≤ 16896 := hSlotBnd o' (List.mem_map.mpr ⟨(o', inL, outL), hMem, rfl⟩)
    have hToNat : (BitVec.ofNat 64 o').toNat = o' := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hD := hDisj (BitVec.ofNat 64 o', outL) (List.mem_map.mpr ⟨(o', inL, outL), hMem, rfl⟩)
    rw [hToNat] at hD; omega

-- The 8 verified NEON Keccak-f[1600] loop specs in `mlkemV5Encaps1_l1`
private abbrev kPfx : List LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute.KParamDesc :=
  [.abOff 16960#64, .rcBase, .abOff 4304#64, .abOff 12480#64, .pass 0,
   .abOff 2488#64, .pass 1, .abOff 14280#64, .abOff 14016#64]

private abbrev kParamToExit (dropLane : Nat → Bool := fun _ => false) :
    LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute.KParamDesc →
      Option LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute.KExitDesc
  | .lane k => if dropLane k then none else some (.lane k)
  | .rcBase => some .rcBase
  | .rcOff => none
  | .abOff off => some (.abOff off)
  | .pass i => some (.pass i)

private abbrev mkKSpec
    (tail : List LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute.KParamDesc)
    (slots : List (BitVec 64 × Option Nat))
    (dropLane : Nat → Bool := fun _ => false) : KeccakLoopSpec :=
  let ps := kPfx ++ tail
  { params := ps, slots := slots, exitArgs := ps.filterMap (kParamToExit dropLane) }

private def specB9 : KeccakLoopSpec :=
  mkKSpec [.lane 0, .rcOff, .abOff 14027#64, .pass 2, .lane 17, .lane 19, .lane 3, .lane 18,
    .lane 11, .lane 13, .lane 14, .lane 10, .lane 23, .lane 24, .lane 5, .lane 22, .lane 6,
    .lane 21, .lane 20, .lane 12, .lane 16, .lane 1, .lane 2, .lane 15]
    [(1504#64, none), (1536#64, some 7), (1552#64, none), (1776#64, some 8), (1808#64, some 9),
     (1872#64, some 4), (1904#64, none), (2160#64, none), (2192#64, none), (2208#64, none)]

private def specB14 : KeccakLoopSpec :=
  mkKSpec [.rcOff, .abOff 14027#64, .pass 2, .lane 15, .lane 3, .lane 14, .lane 12, .lane 16,
    .lane 7, .lane 9, .lane 0, .lane 5, .lane 23, .lane 24, .lane 20, .lane 17, .lane 11,
    .lane 21, .lane 8, .lane 13, .lane 1, .lane 2, .lane 18, .lane 19, .lane 6, .lane 22, .lane 10]
    [(1296#64, some 1), (1312#64, some 6), (1424#64, none), (1440#64, none), (1456#64, none),
     (1472#64, none), (1488#64, none), (1744#64, some 4), (2176#64, some 2), (2208#64, none)]
    (fun k => k == 1 || k == 2 || k == 6)

private def specB19 : KeccakLoopSpec :=
  mkKSpec [.rcOff, .abOff 14027#64, .pass 2, .lane 10, .lane 13, .lane 6, .lane 14, .lane 11,
    .lane 9, .lane 20, .lane 5, .lane 22, .lane 21, .lane 16, .lane 19, .lane 7, .lane 17,
    .lane 12, .lane 1, .lane 2, .lane 0, .lane 18, .lane 23, .lane 24, .lane 15]
    [(1264#64, some 1), (1280#64, some 2), (1344#64, none), (1360#64, none), (1376#64, none),
     (1392#64, none), (1408#64, none), (1520#64, some 3), (1840#64, some 8), (1856#64, some 4),
     (1904#64, none), (2192#64, none)]

private def specB24 : KeccakLoopSpec :=
  mkKSpec [.rcOff, .abOff 14027#64, .pass 2, .lane 8, .lane 2, .lane 6, .lane 10, .lane 5,
    .lane 22, .lane 21, .lane 4, .lane 16, .lane 18, .lane 20, .lane 17, .lane 12, .lane 3,
    .lane 19, .lane 0, .lane 23, .lane 24, .lane 9, .lane 13, .lane 11]
    [(1680#64, some 1), (1696#64, none), (1824#64, some 15), (1888#64, some 7), (1904#64, none),
     (2016#64, none), (2096#64, none), (2112#64, none), (2128#64, none), (2144#64, some 14),
     (2160#64, none), (2192#64, none)]

private def specB29 : KeccakLoopSpec :=
  mkKSpec [.rcOff, .abOff 14027#64, .pass 2, .lane 6, .lane 24, .lane 21, .lane 1, .lane 13,
    .lane 9, .lane 20, .lane 0, .lane 5, .lane 17, .lane 19, .lane 14, .lane 16, .lane 11,
    .lane 2, .lane 15, .lane 18, .lane 10, .lane 12, .lane 22, .lane 4]
    [(1200#64, none), (1216#64, none), (1232#64, none), (1248#64, none), (1328#64, some 3),
     (1712#64, some 7), (1728#64, some 8), (2032#64, none), (2048#64, none), (2064#64, none),
     (2080#64, none), (2208#64, some 23)]

private def specB34 : KeccakLoopSpec :=
  mkKSpec [.rcOff, .abOff 14027#64, .pass 2, .lane 20, .lane 4, .lane 24, .lane 21, .lane 17,
    .lane 15, .lane 16, .lane 14, .lane 11, .lane 18, .lane 19, .lane 12, .lane 0, .lane 2,
    .lane 22, .lane 9]
    [(1184#64, none), (1568#64, some 10), (1584#64, some 5), (1600#64, some 6),
     (1616#64, some 7), (1632#64, none), (1648#64, some 13), (1664#64, some 3),
     (1920#64, some 8), (1984#64, none), (2000#64, some 1), (2032#64, none),
     (2048#64, none), (2064#64, none), (2080#64, none), (2208#64, some 23)]

private def specB89 : KeccakLoopSpec :=
  mkKSpec [.pass 2, .abOff 14027#64, .pass 3, .lane 22, .lane 10, .lane 17, .lane 9, .lane 20,
    .lane 15, .lane 1, .lane 0, .lane 23, .lane 16, .lane 13, .lane 11, .lane 19, .lane 24,
    .lane 7, .rcOff, .lane 21, .lane 12, .lane 6, .lane 5, .lane 14, .lane 18, .lane 8]
    [(1936#64, none), (1952#64, none), (1968#64, none), (2016#64, some 2), (2096#64, none),
     (2112#64, none), (2128#64, some 3), (2144#64, none), (2160#64, none), (2176#64, none),
     (2192#64, some 4)]

private def specB95 : KeccakLoopSpec :=
  mkKSpec [.pass 2, .abOff 14027#64, .pass 3, .lane 19, .lane 21, .lane 5, .lane 2, .lane 10,
    .lane 14, .lane 4, .lane 8, .lane 0, .lane 24, .lane 17, .lane 11, .lane 16, .lane 6,
    .lane 1, .lane 20, .lane 7, .lane 22, .lane 15, .pass 4, .lane 18, .lane 3, .lane 12,
    .lane 13, .lane 9, .pass 5, .rcOff]
    [(1920#64, none), (1984#64, none), (2000#64, some 1), (2032#64, none), (2048#64, none),
     (2064#64, none), (2080#64, none), (2176#64, none), (2208#64, some 23)]

private def cfgB9 : KeccakLoopCfg := KeccakLoopCfg.ofKeccakLoopSpec specB9
private def cfgB14 : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut specB14.params
    [(1296, none), (1312, none), (1424, none), (1440, none), (1456, none),
     (1472, none), (1488, none), (1744, some 4), (2176, none), (2208, none)]
    (specB14.slots.map fun p => (p.1.toNat, p.2)) specB14.exitArgs
private def cfgB19 : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut specB19.params
    [(1264, none), (1280, none), (1344, none), (1360, none), (1376, none),
     (1392, none), (1408, none), (1520, some 3), (1840, some 8), (1856, some 4),
     (1904, none), (2192, none)]
    (specB19.slots.map fun p => (p.1.toNat, p.2)) specB19.exitArgs
private def cfgB24 : KeccakLoopCfg := KeccakLoopCfg.ofKeccakLoopSpec specB24
private def cfgB29 : KeccakLoopCfg := KeccakLoopCfg.ofKeccakLoopSpec specB29
private def cfgB34 : KeccakLoopCfg := KeccakLoopCfg.ofKeccakLoopSpec specB34
private def cfgB89 : KeccakLoopCfg := KeccakLoopCfg.ofKeccakLoopSpec specB89
private def cfgB95 : KeccakLoopCfg := KeccakLoopCfg.ofKeccakLoopSpec specB95

private def encForceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

private theorem encForceNat_eq {β : Type} (n : Nat) (k : Nat → β) : encForceNat n k = k n := by
  cases n <;> rfl

private def encForceIdxTree {α β : Type} : ProofLib.Arm64.V4.IdxTree α → (ProofLib.Arm64.V4.IdxTree α → β) → β
  | .empty, k => k .empty
  | .leaf a, k => k (.leaf a)
  | .node s l r, k => encForceNat s fun s' => encForceIdxTree l fun l' => encForceIdxTree r fun r' => k (.node s' l' r')

private theorem encForceIdxTree_eq {α β : Type} :
    ∀ (t : ProofLib.Arm64.V4.IdxTree α) (k : ProofLib.Arm64.V4.IdxTree α → β), encForceIdxTree t k = k t
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node s l r, k => by dsimp only [encForceIdxTree]; rw [encForceNat_eq, encForceIdxTree_eq l, encForceIdxTree_eq r]

private def encaps1BlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5Encaps1_l1.blocks

private theorem encaps1BlkTree_get? (bid : BlockId) :
    encaps1BlkTree.get? bid = mlkemV5Encaps1_l1.blocks[bid]? :=
  MlKemV5SymEngine.get?_idxTreeOfList mlkemV5Encaps1_l1.blocks bid

private def checkKeccak24FlatWith (bt : ProofLib.Arm64.V4.IdxTree V4Block)
    (bid exitBid : BlockId) (stkLen : Nat) (cfg : KeccakLoopCfg) (fuel : Nat := 10) : Bool :=
  cfg.flatValid stkLen &&
  MlKemV5RejKeccak.simKeccak24ChainFast bt bid exitBid cfg fuel bid
    (MlKemV5RejKeccak.ChunkEnv.ofArgs (cfg.params.map (fun p => .base p.initKVal)))
    (KeccakNeonPermute.initSymSlots 0 cfg.inSlots)

private def rejInitEnv (nPre : Nat) : List RVal :=
  (List.range nPre).map .pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass nPre]

private def rejExitEnv (nPre : Nat) : List RVal :=
  (List.range nPre).map .pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass nPre, .acc 0]

private def encaps1RejTopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28,
   14, 29, 15, 30, 16, 31, 17, 32, 18, 19, 33]

private def checkRejDagWith (bt : ProofLib.Arm64.V4.IdxTree V4Block) (base nPre : Nat) : Bool :=
  let exitEnv := rejExitEnv nPre
  let initEnv := rejInitEnv nPre
  let topoBids := encaps1RejTopoOffs.map (· + (base + 3))
  if !exitEnv.all RVal.isLive then false
  else
    match MlKemV5RejKeccak.buildRejRankTrie topoBids 0 MlKemV5SymEngine.NatTrie.empty with
    | none => false
    | some rank =>
      match rank.get? (base + 3) with
      | none => false
      | some _ =>
        let init : MlKemV5RejKeccak.RejNode :=
          { bid := base + 3, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
        MlKemV5RejKeccak.checkRejTopoFast bt base exitEnv rank 0
          (MlKemV5SymEngine.NatTrie.empty.set (base + 3) (some init)) topoBids

private theorem check_keccak_rej_all :
    (checkKeccak24FlatWith encaps1BlkTree 9 13 16896 cfgB9 10 &&
     checkKeccak24FlatWith encaps1BlkTree 14 18 16896 cfgB14 10 &&
     checkKeccak24FlatWith encaps1BlkTree 19 23 16896 cfgB19 10 &&
     checkKeccak24FlatWith encaps1BlkTree 24 28 16896 cfgB24 10 &&
     checkKeccak24FlatWith encaps1BlkTree 29 33 16896 cfgB29 10 &&
     checkKeccak24FlatWith encaps1BlkTree 34 38 16896 cfgB34 10 &&
     checkKeccak24FlatWith encaps1BlkTree 89 93 16896 cfgB89 10 &&
     checkKeccak24FlatWith encaps1BlkTree 95 99 16896 cfgB95 10 &&
     checkRejDagWith encaps1BlkTree 46 36 &&
     checkRejDagWith encaps1BlkTree 103 35) = true := by
  have h : encForceIdxTree encaps1BlkTree (fun bt =>
      checkKeccak24FlatWith bt 9 13 16896 cfgB9 10 &&
      checkKeccak24FlatWith bt 14 18 16896 cfgB14 10 &&
      checkKeccak24FlatWith bt 19 23 16896 cfgB19 10 &&
      checkKeccak24FlatWith bt 24 28 16896 cfgB24 10 &&
      checkKeccak24FlatWith bt 29 33 16896 cfgB29 10 &&
      checkKeccak24FlatWith bt 34 38 16896 cfgB34 10 &&
      checkKeccak24FlatWith bt 89 93 16896 cfgB89 10 &&
      checkKeccak24FlatWith bt 95 99 16896 cfgB95 10 &&
      checkRejDagWith bt 46 36 &&
      checkRejDagWith bt 103 35) = true := by
    rfl_kernel
  rw [encForceIdxTree_eq] at h
  exact h

private theorem check_cfgB9 : checkKeccak24Flat mlkemV5Encaps1_l1 9 13 16896 cfgB9 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      check_keccak_rej_all).1).1).1).1).1).1).1).1).1
private theorem check_cfgB14 : checkKeccak24Flat mlkemV5Encaps1_l1 14 18 16896 cfgB14 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      check_keccak_rej_all).1).1).1).1).1).1).1).1).2
private theorem check_cfgB19 : checkKeccak24Flat mlkemV5Encaps1_l1 19 23 16896 cfgB19 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      check_keccak_rej_all).1).1).1).1).1).1).1).2
private theorem check_cfgB24 : checkKeccak24Flat mlkemV5Encaps1_l1 24 28 16896 cfgB24 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp check_keccak_rej_all).1).1).1).1).1).1).2
private theorem check_cfgB29 : checkKeccak24Flat mlkemV5Encaps1_l1 29 33 16896 cfgB29 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp check_keccak_rej_all).1).1).1).1).1).2
private theorem check_cfgB34 : checkKeccak24Flat mlkemV5Encaps1_l1 34 38 16896 cfgB34 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_keccak_rej_all).1).1).1).1).2
private theorem check_cfgB89 : checkKeccak24Flat mlkemV5Encaps1_l1 89 93 16896 cfgB89 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp check_keccak_rej_all).1).1).1).2
private theorem check_cfgB95 : checkKeccak24Flat mlkemV5Encaps1_l1 95 99 16896 cfgB95 10 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp check_keccak_rej_all).1).1).2

/-! ### Section 4: Shared `MlKemV5RejKeccak` 24-byte Rejection Sampling DAG & Loops -/

private def checkRejDag (fn : V4Fn) (base nPre : Nat) : Bool :=
  MlKemV5RejKeccak.checkRejLadderWith fn (base + 3) base (rejInitEnv nPre) (rejExitEnv nPre)
    (encaps1RejTopoOffs.map (· + (base + 3)))

private theorem checkRejDag_init : checkRejDag mlkemV5Encaps1_l1 46 36 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_keccak_rej_all).1).2
private theorem checkRejDag_refill : checkRejDag mlkemV5Encaps1_l1 103 35 = true :=
  ((Bool.and_eq_true _ _).mp check_keccak_rej_all).2

private theorem exists_hws_packHalfwordsLE : ∀ {n : Nat} {bs : List (BitVec 8)},
    bs.length = 2 * n →
    ∃ hws : List (BitVec 16), hws.length = n ∧
      bs = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | n + 1, b0 :: b1 :: rest, hLen => by
    obtain ⟨hws, hL, hE⟩ := exists_hws_packHalfwordsLE (n := n) (bs := rest) (by simp at hLen; omega)
    let w : BitVec 16 := b0.zeroExtend 16 ||| (b1.zeroExtend 16 <<< 8)
    refine ⟨w :: hws, by simp [hL], ?_⟩
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_cons,
      List.cons_append, List.nil_append, ← hE]
    have h0 : w.truncate 8 = b0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [w, hi]
    have h1 : (w >>> 8).truncate 8 = b1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [w, hi]
      have h16 : 8 + i < 16 := by omega
      have hi16 : i < 16 := by omega
      simp [h16, hi16]
    rw [h0, h1]

private theorem rejDag_buf_sound
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {extraCells : BufMem} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base nPre : Nat}
    (hDag : checkRejDag fn base nPre = true)
    {pre : List Val} (hPreLen : pre.length = nPre)
    {sampled hwsOff bufOff : Nat} {remVal : Val}
    (hSamp : sampled < 256)
    (hHwsRange : hwsOff + 544 ≤ 16896)
    (hBufRange : bufOff + 24 ≤ 16896)
    (hDisj : bufOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ bufOff)
    {chunk stack : List (BitVec 8)}
    (_hChunkLen : chunk.length = 24)
    (hStLen : stack.length = 16896)
    (hChunkEq : (stack.drop bufOff).take 24 = chunk)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (∀ off n, (off + n ≤ hwsOff ∨ hwsOff + 544 ≤ off) →
        (stack'.drop off).take n = (stack.drop off).take n) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop base
        (pre ++ [.int .w64 (BitVec.ofNat 64 sampled),
                 .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
                 .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)),
                 remVal,
                 .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)])
        rs (.init (ab 0) .full stack' :: extraCells) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 3)
      (pre ++ [.int .w64 (BitVec.ofNat 64 sampled),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)),
               remVal])
      rs (.init (ab 0) .full stack :: extraCells) arm64BufRawSem := by
  have hSl544 : ((stack.drop hwsOff).take 544).length = 2 * 272 := by simp [hStLen]; omega
  obtain ⟨hws, hHwsLen, hHwsEq⟩ := exists_hws_packHalfwordsLE hSl544
  have hDisj' : hwsOff + 544 ≤ bufOff ∨ bufOff + 24 ≤ hwsOff := hDisj.symm
  let passVals := pre ++ [remVal]
  have hMapPass : ∀ ch acc,
      ((List.range nPre).map RVal.pass).map
        (RVal.denote passVals sampled (ab 0 + BitVec.ofNat 64 hwsOff)
          (ab 0 + BitVec.ofNat 64 bufOff) ch acc) = pre := by
    intro ch acc
    apply List.ext_getElem (by simp [hPreLen])
    intro i hi _
    have hi' : i < pre.length := by simpa [hPreLen] using hi
    simp only [List.getElem_map, List.getElem_range, RVal.denote, passVals,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hi', List.getElem?_eq_getElem hi',
      Option.getD_some]
  have hRemDenote : passVals.getD nPre (.int .w64 0#64) = remVal := by
    simp [passVals, List.getD_eq_getElem?_getD, hPreLen]
  have hPtr11 : ab 0 + BitVec.ofNat 64 bufOff + BitVec.ofNat 64 11 =
      ab 0 + BitVec.ofNat 64 (bufOff + 11) :=
    MlKemV5SymEngine.bv64_add_ofNat_add (ab 0) bufOff 11
  have hInitEq : (rejInitEnv nPre).map
      (RVal.denote passVals sampled (ab 0 + BitVec.ofNat 64 hwsOff)
        (ab 0 + BitVec.ofNat 64 bufOff) ((stack.drop bufOff).take 24) 0) =
      pre ++ [.int .w64 (BitVec.ofNat 64 sampled),
              .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
              .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)),
              remVal] := by
    simp only [rejInitEnv, List.map_append, List.map_cons, List.map_nil, hMapPass,
      RVal.denote, hRemDenote, hPtr11]
  rw [← hInitEq]
  refine MlKemV5RejKeccak.bufReaches_rejLadderWith_flat_of_check hDag hSamp (stkIdx := 0)
    hHwsRange hBufRange hDisj' hStLen (by decide) hHwsLen hHwsEq rfl
    fun stack' hLen' _ hPres' => ?_
  have hExitEq : (rejExitEnv nPre).map
      (RVal.denote passVals sampled (ab 0 + BitVec.ofNat 64 hwsOff)
        (ab 0 + BitVec.ofNat 64 bufOff) ((stack.drop bufOff).take 24)
        (parseRej12Chunk24 ((stack.drop bufOff).take 24)).length) =
      pre ++ [.int .w64 (BitVec.ofNat 64 sampled),
              .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
              .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)),
              remVal,
              .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)] := by
    simp only [rejExitEnv, List.map_append, List.map_cons, List.map_nil, hMapPass,
      RVal.denote, hRemDenote, hPtr11, hChunkEq, Nat.add_zero]
  rw [hExitEq]
  exact hCont stack' hLen' fun off n hO =>
    list_slice_eq_of_getElem? fun j hLo hHi => hPres' j (by omega)

/-- Check the ops and terminators of the 3 inner rejection loop blocks `base` (`b46`/`b103`),
    `base+1` (`b47`/`b104`), and `base+2` (`b48`/`b105`), independent of `params` types. -/
private def checkRejLoopBlocks (fn : V4Fn) (base exitBid nPre : Nat) : Bool :=
  match fn.blocks[base]?, fn.blocks[base + 1]?, fn.blocks[base + 2]? with
  | some b0, some b1, some b2 =>
    (b0.ops == [.pure (.bin .add .w64) [0, 4]]) &&
    (b0.term == .br (base + 1) ((List.range nPre).map (fun i => nPre + 5 - i) ++ [0, 4, 3, 2])) &&
    (b1.ops == [.pure (.const .w64 1#64) [],
                .pure (.bin .sub .w64) [1, 0],
                .pure (.const .w64 0#64) [],
                .pure (.cmp .slt .w64) [1, 0],
                .pure (.cmp .eq .w64) [2, 1],
                .pure (.cmp .uge .w64) [5, 4],
                .pure (.ovf .subS .w64) [6, 5],
                .pure (.const .w64 24#64) [],
                .pure (.bin .add .w64) [9, 0]]) &&
    (b1.term == .condBr 4 exitBid ((List.range (nPre + 1)).map (fun i => nPre + 12 - i))
                  (base + 2) ((List.range (nPre + 2)).map (fun i => nPre + 12 - i) ++ [0, 7])) &&
    (b2.ops == [.pure (.const .w64 256#64) [],
                .pure (.bin .sub .w64) [4, 0],
                .pure (.const .w64 0#64) [],
                .pure (.cmp .slt .w64) [1, 0],
                .pure (.cmp .eq .w64) [2, 1],
                .pure (.cmp .uge .w64) [8, 4],
                .pure (.ovf .subS .w64) [9, 5]]) &&
    (b2.term == .condBr 1 (base + 1) ((List.range (nPre + 4)).map (fun i => nPre + 10 - i))
                  (base + 3) ((List.range (nPre + 4)).map (fun i => nPre + 10 - i)))
  | _, _, _ => false

private theorem checkRejLoopBlocks_init :
    checkRejLoopBlocks mlkemV5Encaps1_l1 46 44 36 = true := by decide
private theorem checkRejLoopBlocks_refill :
    checkRejLoopBlocks mlkemV5Encaps1_l1 103 101 35 = true := by decide

private theorem envGet_prepend_rev {pre tail : List Val} {k : Nat} (hk : k < pre.length) :
    envGet (tail ++ pre.reverse) (tail.length + (pre.length - 1 - k)) = pre[k] := by
  unfold envGet
  have hlen : tail.length + (pre.length - 1 - k) < (tail ++ pre.reverse).length := by
    simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  rw [List.getElem_append_right (by omega)]
  have hidx : tail.length + (pre.length - 1 - k) - tail.length = pre.length - 1 - k := by omega
  simp only [hidx, List.getElem_reverse]
  congr 1; omega

private theorem envGetList_map_rev {pre tail : List Val} {nPre : Nat} (hPre : pre.length = nPre) :
    envGetList (tail ++ pre.reverse) ((List.range nPre).map (fun i => tail.length + nPre - 1 - i)) = pre := by
  apply List.ext_getElem (by simp [envGetList, hPre])
  intro i hi _
  simp only [envGetList, List.getElem_map, List.getElem_range]
  have hi' : i < pre.length := by simpa [envGetList, hPre] using hi
  have h1 : tail.length + nPre - 1 - i = tail.length + (pre.length - 1 - i) := by omega
  rw [h1]
  exact envGet_prepend_rev hi'

/-- Concrete inner-loop specification for `b48..b82 -> b44` (`base=46, exitBid=44, nPre=36`)
    and `b105..b139 -> b101` (`base=103, exitBid=101, nPre=35`). -/
private theorem rejInnerLoop_buf_sound
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {extraCells : BufMem} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (base exitBid nPre : Nat)
    (hDag : checkRejDag fn base nPre = true)
    (hLoop : checkRejLoopBlocks fn base exitBid nPre = true)
    {pre : List Val} (hPreLen : pre.length = nPre)
    {hwsOff bufOff0 sampled0 nChunks : Nat}
    {prevBytes sliceBytes : List (BitVec 8)}
    (hPos : 0 < nChunks) (hNLe : nChunks ≤ 21)
    (hHwsRange : hwsOff + 544 ≤ 16896)
    (hBufRange : bufOff0 + 24 * nChunks ≤ 16896)
    (hDisj : bufOff0 + 24 * nChunks ≤ hwsOff ∨ hwsOff + 544 ≤ bufOff0)
    (hPrevMod : prevBytes.length % 3 = 0)
    (hSliceLen : sliceBytes.length = 24 * nChunks)
    (hInv0 : RawCntInv (parseRej12Candidates prevBytes) sampled0)
    {stack : List (BitVec 8)}
    (hStLen : stack.length = 16896)
    (hSliceEq : (stack.drop bufOff0).take (24 * nChunks) = sliceBytes)
    (hExit : ∀ (sampled' : Nat) (stack' : List (BitVec 8)),
      RawCntInv (parseRej12Candidates (prevBytes ++ sliceBytes)) sampled' →
      stack'.length = 16896 →
      (∀ off n, (off + n ≤ hwsOff ∨ hwsOff + 544 ≤ off) →
        (stack'.drop off).take n = (stack.drop off).take n) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (pre ++ [.int .w64 (BitVec.ofNat 64 sampled')])
        rs (.init (ab 0) .full stack' :: extraCells) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 2)
      (pre ++ [.int .w64 (BitVec.ofNat 64 sampled0),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff0 + 11)),
               .int .w64 (BitVec.ofNat 64 nChunks)])
      rs (.init (ab 0) .full stack :: extraCells) arm64BufRawSem := by
  unfold checkRejLoopBlocks at hLoop
  cases hB0 : fn.blocks[base]? with | none => simp [hB0] at hLoop | some b0 =>
  cases hB1 : fn.blocks[base + 1]? with | none => simp [hB0, hB1] at hLoop | some b1 =>
  cases hB2 : fn.blocks[base + 2]? with | none => simp [hB0, hB1, hB2] at hLoop | some b2 =>
  rw [hB0, hB1, hB2] at hLoop; simp only [Bool.and_eq_true, beq_iff_eq] at hLoop
  rcases hLoop with ⟨⟨⟨⟨⟨hB0Ops, hB0Term⟩, hB1Ops⟩, hB1Term⟩, hB2Ops⟩, hB2Term⟩
  let loopArgs (sampled bufOff rem : Nat) : List Val :=
    pre ++ [.int .w64 (BitVec.ofNat 64 sampled), .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
            .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), .int .w64 (BitVec.ofNat 64 rem)]
  have hStepB1 : ∀ (sampled bufOff rem : Nat) (st : List (BitVec 8)), 0 < rem → rem ≤ 21 →
      (if rem = 1 then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
          (pre ++ [.int .w64 (BitVec.ofNat 64 sampled)]) rs (.init (ab 0) .full st :: extraCells) arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 2)
          (loopArgs sampled (bufOff + 24) (rem - 1)) rs (.init (ab 0) .full st :: extraCells) arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 1)
        (loopArgs sampled bufOff rem) rs (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
    intro sampled bufOff rem st hRemPos hRemLe hNext
    refine ProofLib.Core.V5.BufReaches.step_blk_eq hB1 (promoteBlock_empty_ops (base + 1) b1) ?_
    rw [hB1Ops, hB1Term]
    simp only [loopArgs, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, evalPromotedOps,
      ProofLib.Core.V5.evalCorePureOp_const, ProofLib.Core.V5.evalCorePureOp_bin,
      ProofLib.Core.V5.evalCorePureOp_cmp, ProofLib.Core.V5.evalCorePureOp_ovf,
      evalBinOp, evalCmpPred, evalOvfPred, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalPromotedTerm]
    have hSubEq : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    have hZeroDec : (BitVec.ofNat 64 rem - 1#64 == 0#64) = decide (rem = 1) := by
      rw [hSubEq]
      have h1 : (BitVec.ofNat 64 (rem - 1)).toNat = rem - 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hr1 : rem = 1
      · subst hr1; simp
      · have hne : BitVec.ofNat 64 (rem - 1) ≠ 0#64 := fun he => by have := congrArg BitVec.toNat he; rw [h1] at this; simp at this; omega
        simp [hr1, hne]
    have hPtrAdd : ab 0 + BitVec.ofNat 64 (bufOff + 11) + 24#64 = ab 0 + BitVec.ofNat 64 (bufOff + 24 + 11) := by
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show bufOff + 11 + 24 = bufOff + 24 + 11 by omega]
    have hPreMap : ∀ (tail : List Val), tail.length = 13 →
        List.map (envGet (tail ++ pre.reverse)) ((List.range nPre).map (fun i => nPre + 12 - i)) = pre := fun tail hT => by
      rw [show (fun i => nPre + 12 - i) = (fun i => tail.length + nPre - 1 - i) by funext i; omega]
      exact envGetList_map_rev (tail := tail) hPreLen
    rw [hZeroDec]
    by_cases hr1 : rem = 1
    · simp only [hr1, ↓reduceIte] at hNext
      simp only [show decide (rem = 1) = true from decide_eq_true hr1, ↓reduceIte]
      refine BufFuncMReaches.ret ?_
      suffices hEq : List.map (envGet _) _ = pre ++ [.int .w64 (BitVec.ofNat 64 sampled)] by rw [hEq]; exact hNext
      rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
      exact congrArg₂ List.append (hPreMap [_, _, _, _, _, _, _, _, _, _, _, _, _] rfl)
        (by rw [show nPre + 12 - nPre = 12 by omega]; rfl)
    · simp only [hr1, ↓reduceIte] at hNext
      simp only [show decide (rem = 1) = false from decide_eq_false hr1, Bool.false_eq_true, ↓reduceIte]
      refine BufFuncMReaches.ret ?_
      suffices hEq : List.map (envGet _) _ = loopArgs sampled (bufOff + 24) (rem - 1) by rw [hEq]; exact hNext
      rw [List.map_append, List.range_succ, List.map_append, List.range_succ, List.map_append, List.map_append, List.map_append]
      simp only [List.map_singleton, List.append_assoc]
      exact congrArg₂ List.append (hPreMap [_, _, _, _, _, _, _, _, _, _, _, _, _] rfl)
        (by simp [show nPre + 12 - nPre = 12 by omega, show nPre + 12 - (nPre + 1) = 11 by omega, envGet, hPtrAdd, hSubEq])
  have hStepB0 : ∀ (sampled bufOff rem added : Nat) (st : List (BitVec 8)),
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 1)
        (loopArgs (sampled + added) bufOff rem) rs (.init (ab 0) .full st :: extraCells) arm64BufRawSem →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop base
        (loopArgs sampled bufOff rem ++ [.int .w64 (BitVec.ofNat 64 added)])
        rs (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
    intro sampled bufOff rem added st hNext
    refine ProofLib.Core.V5.BufReaches.step_blk_eq hB0 (promoteBlock_empty_ops base b0) ?_
    rw [hB0Ops, hB0Term]
    simp only [loopArgs, List.append_assoc, List.cons_append, List.nil_append, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, evalPromotedOps,
      ProofLib.Core.V5.evalCorePureOp_bin, evalBinOp, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalPromotedTerm]
    refine BufFuncMReaches.ret ?_
    suffices hEq : List.map (envGet _) _ = loopArgs (sampled + added) bufOff rem by rw [hEq]; exact hNext
    rw [List.map_append]
    exact congrArg₂ List.append
      (by rw [show (fun i => nPre + 5 - i) = (fun i => 6 + nPre - 1 - i) by funext i; omega]; exact envGetList_map_rev (tail := [_, _, _, _, _, _]) hPreLen)
      (by simp [envGet, ← BitVec.ofNat_add, Nat.add_comm])
  have hInd : ∀ (rem idx sampled : Nat) (st : List (BitVec 8)), 0 < rem → idx + rem = nChunks →
      RawCntInv (parseRej12Candidates (prevBytes ++ sliceBytes.take (24 * idx))) sampled → st.length = 16896 →
      (∀ off n, (off + n ≤ hwsOff ∨ hwsOff + 544 ≤ off) → (st.drop off).take n = (stack.drop off).take n) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 2)
        (loopArgs sampled (bufOff0 + 24 * idx) rem) rs (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
    intro rem; induction rem with
    | zero => intro _ _ _ hP; omega
    | succ rem' ih =>
      intro idx sampled st _ hSum hInv hStL hPres
      let chunk := (sliceBytes.drop (24 * idx)).take 24
      have hChunkLen : chunk.length = 24 := by simp only [chunk, List.length_take, List.length_drop, hSliceLen]; omega
      have hChunkSt : (st.drop (bufOff0 + 24 * idx)).take 24 = chunk := by
        rw [hPres (bufOff0 + 24 * idx) 24 (by omega), show (stack.drop (bufOff0 + 24 * idx)).take 24 =
            ((stack.drop bufOff0).take (24 * nChunks) |>.drop (24 * idx)).take 24 by
          rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)], hSliceEq]
      have hStepInv : RawCntInv (parseRej12Candidates (prevBytes ++ sliceBytes.take (24 * (idx + 1))))
          (if sampled < 256 then sampled + (parseRej12Chunk24 chunk).length else sampled) := by
        rw [show sliceBytes.take (24 * (idx + 1)) = sliceBytes.take (24 * idx) ++ chunk by
            rw [show 24 * (idx + 1) = 24 * idx + 24 by omega, List.take_add],
          ← List.append_assoc, parseRej12Candidates_append (by rw [List.length_append, List.length_take, hSliceLen, Nat.min_eq_left (by omega)]; omega),
          parseRej12Candidates_eq_chunk24 hChunkLen]
        exact rawCntInv_step_chunk24 (chunk := chunk) hInv
      have hUge : (256#64 : BitVec 64).ule (BitVec.ofNat 64 sampled) = decide (256 ≤ sampled) := by
        have hS := hInv.1
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sampled < 2 ^ 64)]
      refine ProofLib.Core.V5.BufReaches.step_blk_eq hB2 (promoteBlock_empty_ops (base + 2) b2) ?_
      rw [hB2Ops, hB2Term]
      simp only [loopArgs, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, evalPromotedOps,
        ProofLib.Core.V5.evalCorePureOp_const, ProofLib.Core.V5.evalCorePureOp_bin,
        ProofLib.Core.V5.evalCorePureOp_cmp, ProofLib.Core.V5.evalCorePureOp_ovf,
        evalBinOp, evalCmpPred, Val.asBool, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalPromotedTerm]
      have hArgs2 : ∀ (e : List Val),
          e = .bool (evalOvfPred .subS .w64 (BitVec.ofNat 64 sampled) 256#64) ::
              .bool ((256#64 : BitVec 64).ule (BitVec.ofNat 64 sampled)) ::
              .bool (BitVec.ofNat 64 sampled - 256#64 == 0#64) ::
              .bool ((BitVec.ofNat 64 sampled - 256#64).slt 0#64) ::
              .int .w64 0#64 :: .int .w64 (BitVec.ofNat 64 sampled - 256#64) :: .int .w64 256#64 ::
              .int .w64 (BitVec.ofNat 64 (rem' + 1)) ::
              .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff0 + 24 * idx + 11)) ::
              .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff) ::
              .int .w64 (BitVec.ofNat 64 sampled) :: pre.reverse →
          List.map (envGet e) ((List.range (nPre + 4)).map (fun i => nPre + 10 - i)) = loopArgs sampled (bufOff0 + 24 * idx) (rem' + 1) := by
        intro e he; subst he
        repeat (rw [List.range_succ, List.map_append, List.map_append])
        simp only [List.map_singleton, List.append_assoc]
        exact congrArg₂ List.append
          (by rw [show (fun i => nPre + 10 - i) = (fun i => 11 + nPre - 1 - i) by funext i; omega]; exact envGetList_map_rev (tail := [_, _, _, _, _, _, _, _, _, _, _]) hPreLen)
          (by simp [show nPre + 10 - nPre = 10 by omega, show nPre + 10 - (nPre + 1) = 9 by omega,
              show nPre + 10 - (nPre + 2) = 8 by omega, show nPre + 10 - (nPre + 3) = 7 by omega, envGet])
      have hFinish : ∀ (samp' : Nat) (st' : List (BitVec 8)),
          RawCntInv (parseRej12Candidates (prevBytes ++ sliceBytes.take (24 * (idx + 1)))) samp' → st'.length = 16896 →
          (∀ off n, (off + n ≤ hwsOff ∨ hwsOff + 544 ≤ off) → (st'.drop off).take n = (stack.drop off).take n) →
          BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop (base + 1)
            (loopArgs samp' (bufOff0 + 24 * idx) (rem' + 1)) rs (.init (ab 0) .full st' :: extraCells) arm64BufRawSem :=
        fun samp' st' hI' hL' hP' => hStepB1 samp' (bufOff0 + 24 * idx) (rem' + 1) st' (by omega) (by omega) (by
          split_ifs with hr1
          · rw [show sliceBytes.take (24 * (idx + 1)) = sliceBytes by rw [show 24 * (idx + 1) = sliceBytes.length by omega, List.take_length]] at hI'
            exact hExit samp' st' hI' hL' hP'
          · rw [show bufOff0 + 24 * idx + 24 = bufOff0 + 24 * (idx + 1) by omega, show rem' + 1 - 1 = rem' by omega]
            exact ih (idx + 1) samp' st' (by omega) (by omega) hI' hL' hP')
      rw [hArgs2 _ rfl, hUge]
      by_cases hGe : 256 ≤ sampled
      · simp only [hGe, decide_true, ↓reduceIte]
        exact BufFuncMReaches.ret (hFinish sampled st (by simpa [show ¬ sampled < 256 by omega] using hStepInv) hStL hPres)
      · simp only [hGe, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact BufFuncMReaches.ret (rejDag_buf_sound hDag hPreLen (by omega) hHwsRange (by omega) (by omega)
          hChunkLen hStL hChunkSt fun st' hStL' hPres' => by
            simpa [loopArgs, List.append_assoc] using hStepB0 sampled (bufOff0 + 24 * idx) (rem' + 1) (parseRej12Chunk24 chunk).length st'
              (hFinish _ st' (by simpa [show sampled < 256 by omega] using hStepInv) hStL' fun off n hO => (hPres' off n hO).trans (hPres off n hO)))
  simpa [loopArgs] using hInd nChunks 0 sampled0 stack hPos (by omega) (by simpa using hInv0) hStLen (fun _ _ _ => rfl)

private theorem val_decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
  have hEnc : leBytes64 v = Val.encodeLE .w64 (.int .w64 v) := rfl
  rw [hEnc]
  exact ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

/-! ### Section 5: Shared `MlKemV5SymEngine` Glue for the 16896-byte Stack -/

private abbrev EncSlot := Nat × MemW × MlKemV5SymEngine.ExtVal

private def refillBases (ab0 rcPtr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0
  | _ => rcPtr

private def encAllocaMap : AllocaId → Int → Option MlKemV5SymEngine.ExtVal :=
  MlKemV5SymEngine.allocaMapOfBase fun
    | 0 => some (.ptr 0 0)
    | _ => none

private abbrev encRcBuf (rcPtr : BitVec 64) (rcBytes : List (BitVec 8)) : MlKemV5SymEngine.ExtBuf :=
  { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }

private abbrev encBufs (ab0 rcPtr : BitVec 64) (st rcBytes : List (BitVec 8))
    (slots : List EncSlot := []) : List MlKemV5SymEngine.ExtBuf :=
  [{ base := ab0, len := 16896, slots := slots, constBytes := some st, readConst := false },
   encRcBuf rcPtr rcBytes]

private abbrev encStepBr (bid : BlockId) (sargs : List MlKemV5SymEngine.ExtVal)
    (ebs : List MlKemV5SymEngine.ExtBuf) :=
  MlKemV5SymEngine.stepExtBr { align0 := true, allowAny := false } (fun _ _ => none) encAllocaMap
    (mlkemV5Encaps1_l1.blocks.getD bid ⟨[], [], .unreachable⟩) sargs ebs

private abbrev encStepCondBr (bid : BlockId) (sargs : List MlKemV5SymEngine.ExtVal)
    (ebs : List MlKemV5SymEngine.ExtBuf) :=
  MlKemV5SymEngine.stepExtCondBr { align0 := true, allowAny := false } (fun _ _ => none) encAllocaMap
    (mlkemV5Encaps1_l1.blocks.getD bid ⟨[], [], .unreachable⟩) sargs ebs

private abbrev encRunBrChain (steps : Nat) (bid : BlockId) (sargs : List MlKemV5SymEngine.ExtVal)
    (ebs : List MlKemV5SymEngine.ExtBuf) :=
  MlKemV5SymEngine.runExtBrChain { align0 := true, allowAny := false } mlkemV5Encaps1_l1
    (fun _ _ => none) encAllocaMap steps bid sargs ebs

private abbrev encEval (ab0 rcPtr : BitVec 64) (sargs : List MlKemV5SymEngine.ExtVal) : List Val :=
  sargs.map (MlKemV5SymEngine.ExtVal.eval (refillBases ab0 rcPtr))

private abbrev EncReach (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls rcPtr : BitVec 64) (rcBytes : List (BitVec 8))
    (Stop : StepOutcome → BufMem → Prop) (rs : RegEnv)
    (bid : BlockId) (args : List Val) (st : List (BitVec 8)) : Prop :=
  BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid args
    rs [.init (ab 0) .full st, .init rcPtr .discarded rcBytes] arm64BufRawSem

private abbrev EncWp (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockPartial arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab post tailPost (fun o _ => onExit o) bid args

private theorem encBufMem_eq (ab0 rcPtr : BitVec 64) (st rcBytes : List (BitVec 8)) (F : SepProp) :
    (ptsTo ab0 .full st ∗ ptsTo rcPtr .discarded rcBytes ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init ab0 .full st, .init rcPtr .discarded rcBytes] ∗ F) := by
  simp [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp, sepConj_assoc]

private theorem encAllocaMap_ok {ab : AllocaId → BitVec 64} {rcPtr : BitVec 64} :
    ∀ slot off ev, encAllocaMap slot off = some ev →
      ev.Matches (refillBases (ab 0) rcPtr) (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  MlKemV5SymEngine.allocaMapOfBase_sound fun slot ev h => by
    cases slot with
    | zero => simp at h; subst h; simp [MlKemV5SymEngine.ExtVal.Matches, refillBases]
    | succ _ => simp at h

private theorem envGetList_map_extEval (bases : Nat → BitVec 64) (senv : List MlKemV5SymEngine.ExtVal)
    (idxs : List VarId) :
    envGetList (senv.map (MlKemV5SymEngine.ExtVal.eval bases)) idxs =
      (idxs.map (MlKemV5SymEngine.extEnvGet senv)).map (MlKemV5SymEngine.ExtVal.eval bases) := by
  simp only [envGetList, List.map_map]; congr 1; funext i
  simp only [Function.comp_apply, envGet, MlKemV5SymEngine.extEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[i]? <;> rfl

private theorem extBuf_unchanged_eq {bases : Nat → BitVec 64} {eb : MlKemV5SymEngine.ExtBuf}
    {c : BufCell} {bs : List (BitVec 8)}
    (hM : eb.Matches bases c) (hCb : eb.constBytes = some bs)
    (hLen : bs.length = eb.len) (hClob : eb.clobbered = []) :
    c = .init eb.base eb.dq bs := by
  rcases hM with ⟨bs', rfl, hL', _, hConst, _, _⟩
  have hEq := hConst bs 0 eb.len hCb (by simp [hClob, MlKemV5SymEngine.allDisjoint])
  rw [List.drop_zero, List.drop_zero, ← hL', List.take_length, hL', ← hLen, List.take_length] at hEq
  rw [hEq]

private def SlotsInv (bases : Nat → BitVec 64) (stack : List (BitVec 8))
    (es : List EncSlot) : Prop :=
  ∀ o w ev, (o, w, ev) ∈ es →
    o + w.bytes ≤ stack.length ∧ ev.Matches bases (Val.decodeLE w ((stack.drop o).take w.bytes))

private def SlotsMatchExtBuf (eb : MlKemV5SymEngine.ExtBuf) : List EncSlot → Prop
  | [] => True
  | (o, w, ev) :: rest =>
      MlKemV5SymEngine.lookupSlot o w eb.slots = some ev ∧ SlotsMatchExtBuf eb rest

private def SlotsMatchList (sl : List EncSlot) : List EncSlot → Prop
  | [] => True
  | (o, w, ev) :: rest => MlKemV5SymEngine.lookupSlot o w sl = some ev ∧ SlotsMatchList sl rest

private theorem lookupSlot_v128_eq {o : Nat} {sl : List EncSlot} {v w : BitVec 128}
    (h : MlKemV5SymEngine.lookupSlot o .w128 sl = some (.val (.v128 w))) (hw : w = v) :
    MlKemV5SymEngine.lookupSlot o .w128 sl = some (.val (.v128 v)) := by
  rw [h, hw]

private theorem slotsMatchExtBuf_of_list {eb : MlKemV5SymEngine.ExtBuf} {sl es : List EncSlot}
    (hEq : eb.slots = sl) (h : SlotsMatchList sl es) : SlotsMatchExtBuf eb es := by
  rw [← hEq] at h; induction es with
  | nil => trivial
  | cons e rest ih => exact ⟨h.1, ih h.2⟩

private theorem list_set_eq_self {α : Type} {l : List α} {i : Nat} {v : α}
    (h : l[i]? = some v) : l.set i v = l := by
  induction l generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ n => simp [List.set, ih h]

private theorem stepExtOpsFast_clamp3 {ecfg : MlKemV5SymEngine.ExtCfg}
    {symMap : SymId → Int → Option MlKemV5SymEngine.ExtVal}
    {allocaMap : AllocaId → Int → Option MlKemV5SymEngine.ExtVal}
    {ops ops1 ops2 ops3 ops4 : List Op}
    {s0 s1 s2 s3 s4 : List MlKemV5SymEngine.ExtVal}
    {eb0 eb1 eb2 eb3 eb4 : List MlKemV5SymEngine.ExtBuf}
    {i0 i1 i2 : Nat} {v0 v1 v2 : MlKemV5SymEngine.ExtVal}
    (hOps : ops = ops1 ++ (ops2 ++ (ops3 ++ ops4)))
    (h1 : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap ops1 s0 eb0 = some (s1, eb1))
    (hV0 : s1[i0]? = some v0)
    (h2 : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap ops2 (s1.set i0 v0) eb1 = some (s2, eb2))
    (hV1 : s2[i1]? = some v1)
    (h3 : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap ops3 (s2.set i1 v1) eb2 = some (s3, eb3))
    (hV2 : s3[i2]? = some v2)
    (h4 : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap ops4 (s3.set i2 v2) eb3 = some (s4, eb4)) :
    MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap ops s0 eb0 = some (s4, eb4) := by
  rw [hOps, MlKemV5SymEngine.stepExtOpsFast_append, h1]; dsimp [Option.bind]
  rw [← list_set_eq_self hV0, MlKemV5SymEngine.stepExtOpsFast_append, h2]; dsimp [Option.bind]
  rw [← list_set_eq_self hV1, MlKemV5SymEngine.stepExtOpsFast_append, h3]; dsimp [Option.bind]
  rw [← list_set_eq_self hV2, h4]

private theorem stepExtCondBr_of_ops {ecfg : MlKemV5SymEngine.ExtCfg}
    {symMap : SymId → Int → Option MlKemV5SymEngine.ExtVal}
    {allocaMap : AllocaId → Int → Option MlKemV5SymEngine.ExtVal}
    {blk : V4Block} {sargs senv' ta' ea' : List MlKemV5SymEngine.ExtVal}
    {ebufs ebufs' ebufs'' : List MlKemV5SymEngine.ExtBuf}
    {cv : VarId} {tb eb : BlockId} {ta ea : List VarId} {cv' : MlKemV5SymEngine.ExtVal}
    (hTerm : blk.term = .condBr cv tb ta eb ea)
    (hOps : MlKemV5SymEngine.stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs = some (senv', ebufs'))
    (hRes : (MlKemV5SymEngine.strictExtVal (MlKemV5SymEngine.extEnvGet senv' cv) fun cv0 =>
      MlKemV5SymEngine.strictExtValList (ta.map (MlKemV5SymEngine.extEnvGet senv')) fun ta0 =>
      MlKemV5SymEngine.strictExtValList (ea.map (MlKemV5SymEngine.extEnvGet senv')) fun ea0 =>
      MlKemV5SymEngine.strictExtBufs ebufs' fun ebs0 =>
      some (cv0, tb, ta0, eb, ea0, ebs0)) = some (cv', tb, ta', eb, ea', ebufs'')) :
    MlKemV5SymEngine.stepExtCondBr ecfg symMap allocaMap blk sargs ebufs =
      some (cv', tb, ta', eb, ea', ebufs'') := by
  unfold MlKemV5SymEngine.stepExtCondBr; rw [hTerm, hOps]; exact hRes

private def slotsDisjointClob (clob : List (Nat × Nat)) (es : List EncSlot) : Bool :=
  es.all fun e => MlKemV5SymEngine.allDisjoint clob e.1 e.2.1.bytes

private def rangeDisj (a la b lb : Nat) : Bool :=
  Nat.ble (a + la) b || Nat.ble (b + lb) a

private theorem rangeDisj_iff (a la b lb : Nat) :
    rangeDisj a la b lb = true ↔ a + la ≤ b ∨ b + lb ≤ a := by
  simp [rangeDisj, Bool.or_eq_true, Nat.ble_eq]

private def slotsDisjointKeccak (kslots : List (BitVec 64 × Option Nat)) (es : List EncSlot) : Bool :=
  es.all fun e => kslots.all fun p =>
    rangeDisj e.1 e.2.1.bytes p.1.toNat 16

private def LoopSlotsMatchExtBuf (s0 s1 : KeccakState) (eb : MlKemV5SymEngine.ExtBuf) :
    List (BitVec 64 × Option Nat) → Prop
  | [] => True
  | (o, none) :: rest => o.toNat + 16 ≤ 16896 ∧ LoopSlotsMatchExtBuf s0 s1 eb rest
  | (o, some k) :: rest =>
      o.toNat + 16 ≤ 16896 ∧
      MlKemV5SymEngine.lookupSlot o.toNat .w128 eb.slots = some (.val (.v128 (dualLane s0 s1 k))) ∧
      LoopSlotsMatchExtBuf s0 s1 eb rest

private theorem slotsInv_nil {bases : Nat → BitVec 64} {stack : List (BitVec 8)} :
    SlotsInv bases stack [] := fun _ _ _ h => nomatch h

private theorem slotsInv_cons_iff {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {o : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal} {rest : List EncSlot} :
    SlotsInv bases stack ((o, w, ev) :: rest) ↔
      (o + w.bytes ≤ stack.length ∧ ev.Matches bases (Val.decodeLE w ((stack.drop o).take w.bytes))) ∧
      SlotsInv bases stack rest := by
  constructor
  · intro h; exact ⟨h o w ev (List.mem_cons_self ..), fun o' w' ev' hm => h o' w' ev' (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨h1, h2⟩ o' w' ev' hm
    rcases List.mem_cons.mp hm with hEq | hT
    · cases hEq; exact h1
    · exact h2 o' w' ev' hT

private theorem slotsInv_append_iff {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {es1 es2 : List EncSlot} :
    SlotsInv bases stack (es1 ++ es2) ↔ SlotsInv bases stack es1 ∧ SlotsInv bases stack es2 := by
  constructor
  · intro h; exact ⟨fun o w ev hm => h o w ev (List.mem_append_left _ hm),
      fun o w ev hm => h o w ev (List.mem_append_right _ hm)⟩
  · rintro ⟨h1, h2⟩ o w ev hm
    rcases List.mem_append.mp hm with h | h
    · exact h1 o w ev h
    · exact h2 o w ev h

private theorem slotsInv_of_matchExtBuf {bases : Nat → BitVec 64} {eb : MlKemV5SymEngine.ExtBuf}
    {ab0 : BitVec 64} {st : List (BitVec 8)} :
    ∀ {es : List EncSlot},
      eb.Matches bases (.init ab0 .full st) → SlotsMatchExtBuf eb es → SlotsInv bases st es
  | [], _, _ => slotsInv_nil
  | (_, _, _) :: _, hM, ⟨hLk, hRest⟩ =>
      slotsInv_cons_iff.mpr ⟨hM.get_slot hLk, slotsInv_of_matchExtBuf hM hRest⟩

private theorem slotsInv_pres_of_clob {bases : Nat → BitVec 64} {eb : MlKemV5SymEngine.ExtBuf}
    {ab0 : BitVec 64} {st0 st1 : List (BitVec 8)} {es : List EncSlot}
    (hLen : st0.length = st1.length)
    (hM : eb.Matches bases (.init ab0 .full st1)) (hCb : eb.constBytes = some st0)
    (hPrev : SlotsInv bases st0 es) (hDisj : slotsDisjointClob eb.clobbered es = true) :
    SlotsInv bases st1 es := by
  intro o w ev hm
  have h0 := hPrev o w ev hm
  have hD : MlKemV5SymEngine.allDisjoint eb.clobbered o w.bytes = true :=
    (List.all_eq_true.mp hDisj) (o, w, ev) hm
  exact ⟨by omega, by rw [hM.get_untouched hCb hD]; exact h0.2⟩

private theorem slotsInv_of_keccak_pres {bases : Nat → BitVec 64}
    {kslots : List (BitVec 64 × Option Nat)} {st0 st1 : List (BitVec 8)} {es : List EncSlot}
    (hLen : st0.length = st1.length)
    (hPres : ∀ off n, (∀ p ∈ kslots, off + n ≤ p.1.toNat ∨ p.1.toNat + 16 ≤ off) →
      (st1.drop off).take n = (st0.drop off).take n)
    (hPrev : SlotsInv bases st0 es) (hDisj : slotsDisjointKeccak kslots es = true) :
    SlotsInv bases st1 es := by
  intro o w ev hm
  have h0 := hPrev o w ev hm
  have hD : ∀ p ∈ kslots, o + w.bytes ≤ p.1.toNat ∨ p.1.toNat + 16 ≤ o := by
    intro p hp
    have hB := (List.all_eq_true.mp ((List.all_eq_true.mp hDisj) (o, w, ev) hm)) p hp
    exact (rangeDisj_iff o w.bytes p.1.toNat 16).mp hB
  exact ⟨by omega, by rw [hPres o w.bytes hD]; exact h0.2⟩

private theorem slotsInv_of_pres_le {bases : Nat → BitVec 64} {bound : Nat}
    {st0 st1 : List (BitVec 8)} {es : List EncSlot}
    (hLen : st0.length = st1.length)
    (hPres : ∀ off n, off + n ≤ bound → (st1.drop off).take n = (st0.drop off).take n)
    (hPrev : SlotsInv bases st0 es)
    (hBnd : es.all (fun e => Nat.ble (e.1 + e.2.1.bytes) bound) = true) :
    SlotsInv bases st1 es := by
  intro o w ev hm
  have h0 := hPrev o w ev hm
  have hLe : o + w.bytes ≤ bound := Nat.ble_eq.mp ((List.all_eq_true.mp hBnd) (o, w, ev) hm)
  exact ⟨by omega, by rw [hPres o w.bytes hLe]; exact h0.2⟩

private theorem slotsInv_of_loopSlot {bases : Nat → BitVec 64} {s0 s1 : KeccakState}
    {kslots : List (BitVec 64 × Option Nat)} {st : List (BitVec 8)}
    {o : Nat} {k : Nat}
    (hL : LoopSlotsMatchBuf s0 s1 kslots st)
    (hMem : (BitVec.ofNat 64 o, some k) ∈ kslots) (hLt : o < 2 ^ 64) :
    o + MemW.w128.bytes ≤ st.length ∧
    (MlKemV5SymEngine.ExtVal.val (.v128 (dualLane s0 s1 k))).Matches bases
      (Val.decodeLE .w128 ((st.drop o).take MemW.w128.bytes)) := by
  have hP := hL.2 (BitVec.ofNat 64 o, some k) hMem
  have hTo : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hLt
  rw [hTo] at hP
  refine ⟨by rw [hL.1]; exact hP.1, ?_⟩
  dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.Matches]
  rw [hP.2 k rfl]
  exact ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 (dualLane s0 s1 k)) rfl

private theorem slotsInv_of_loopSlots {bases : Nat → BitVec 64} {s0 s1 : KeccakState}
    {kslots : List (BitVec 64 × Option Nat)} {st : List (BitVec 8)}
    (hL : LoopSlotsMatchBuf s0 s1 kslots st) :
    ∀ {want : List (Nat × Nat)},
      (∀ p ∈ want, (BitVec.ofNat 64 p.1, some p.2) ∈ kslots ∧ p.1 < 2 ^ 64) →
      SlotsInv bases st (want.map fun p => (p.1, .w128, .val (.v128 (dualLane s0 s1 p.2))))
  | [], _ => slotsInv_nil
  | (o, k) :: _, h =>
      slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hL (h (o, k) (List.mem_cons_self ..)).1 (h (o, k) (List.mem_cons_self ..)).2,
        slotsInv_of_loopSlots hL fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private theorem slotsInv_w64_of_bytes {bases : Nat → BitVec 64} {st : List (BitVec 8)}
    {o : Nat} {v : BitVec 64} (hLen : o + 8 ≤ st.length) (hEq : (st.drop o).take 8 = leBytes64 v) :
    o + MemW.w64.bytes ≤ st.length ∧
    (MlKemV5SymEngine.ExtVal.val (.int .w64 v)).Matches bases (Val.decodeLE .w64 ((st.drop o).take MemW.w64.bytes)) :=
  ⟨hLen, by dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.Matches]; rw [hEq]; exact val_decodeLE_w64_leBytes64 _⟩

private theorem loopSlots_of_extBuf {bases : Nat → BitVec 64} {s0 s1 : KeccakState}
    {eb : MlKemV5SymEngine.ExtBuf} {ab0 : BitVec 64} {st : List (BitVec 8)}
    (hLen : st.length = 16896) (hM : eb.Matches bases (.init ab0 .full st)) :
    ∀ {kslots : List (BitVec 64 × Option Nat)},
      LoopSlotsMatchExtBuf s0 s1 eb kslots → LoopSlotsMatchBuf s0 s1 kslots st := by
  intro kslots hL
  refine ⟨hLen, ?_⟩
  induction kslots with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨o, mk⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hT
    · cases mk with
      | none => exact ⟨hL.1, fun _ hk => by cases hk⟩
      | some k =>
        refine ⟨hL.1, fun k' hk => ?_⟩
        cases hk
        exact (hM.get_slot128 hL.2.1).2
    · cases mk with
      | none => exact ih hL.2 q hT
      | some k => exact ih hL.2.2 q hT

private theorem encaps1_ebufs_agree (ab0 rcPtr : BitVec 64)
    (eb0 : MlKemV5SymEngine.ExtBuf) (hB0 : eb0.base = ab0) (rcBytes : List (BitVec 8)) :
    ∀ i eb, ([eb0, { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }] :
      List MlKemV5SymEngine.ExtBuf)[i]? = some eb →
      eb.base = refillBases ab0 rcPtr i := by
  intro i eb hi
  cases i with
  | zero => simp at hi; subst hi; simpa [refillBases] using hB0
  | succ i' =>
    cases i' with
    | zero => simp at hi; subst hi; rfl
    | succ _ => simp at hi

private theorem encaps1_ebufs_match {ab0 rcPtr : BitVec 64} {stack rcBytes : List (BitVec 8)}
    {inSlots : List EncSlot} (hLen : stack.length = 16896) (hRcLen : rcBytes.length = 192)
    (hIn : SlotsInv (refillBases ab0 rcPtr) stack inSlots) :
    MlKemV5SymEngine.ExtBufsMatch (refillBases ab0 rcPtr)
      [{ base := ab0, len := 16896, slots := inSlots, constBytes := some stack, readConst := false },
       { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }]
      [.init ab0 .full stack, .init rcPtr .discarded rcBytes] := by
  refine MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_nil _))
  · simpa [hLen] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := refillBases ab0 rcPtr)
      (base := ab0) (dq := .full) (bs := stack) (slots := inSlots) (by omega) hIn (keepOrig := true)
  · simpa [hRcLen] using MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (bases := refillBases ab0 rcPtr)
      (base := rcPtr) (dq := .discarded) (bs := rcBytes) (by omega) (readConst := false)

private theorem encaps1_stepBr
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {allowAny : Bool} {bid nextBid : BlockId} {sargs nextSArgs : List MlKemV5SymEngine.ExtVal}
    {inSlots : List EncSlot} {eb1 : MlKemV5SymEngine.ExtBuf}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen : stack.length = 16896) (hRcLen : rcBytes.length = 192)
    (hIn : SlotsInv (refillBases (ab 0) rcPtr) stack inSlots)
    (hBlk : mlkemV5Encaps1_l1.blocks[bid]? = some (mlkemV5Encaps1_l1.blocks.getD bid ⟨[], [], .unreachable⟩))
    (hStep : MlKemV5SymEngine.stepExtBr { align0 := true, allowAny := allowAny } (fun _ _ => none) encAllocaMap
      (mlkemV5Encaps1_l1.blocks.getD bid ⟨[], [], .unreachable⟩) sargs
      [{ base := ab 0, len := 16896, slots := inSlots, constBytes := some stack, readConst := false },
       { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }] =
      some (nextBid, nextSArgs,
        [eb1, { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }]))
    (hEx0 : MlKemV5SymEngine.extEnvAllExact sargs = true)
    (hEx1 : MlKemV5SymEngine.extEnvAllExact nextSArgs = true)
    (hEbBase : eb1.base = ab 0) (hEbLen : eb1.len = 16896) (hEbDq : eb1.dq = .full)
    (hCont : ∀ st1 : List (BitVec 8), st1.length = 16896 →
      eb1.Matches (refillBases (ab 0) rcPtr) (.init (ab 0) .full st1) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop nextBid
        (nextSArgs.map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full st1, .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid
      (sargs.map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  refine MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast
    (ecfg := { align0 := true, allowAny := allowAny }) (bases := refillBases (ab 0) rcPtr)
    (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
    hBlk (fun _ => hAlign0) (encaps1_ebufs_agree (ab 0) rcPtr _ rfl rcBytes)
    (fun _ _ _ h => by cases h) encAllocaMap_ok hEx0 hEx1 hStep
    (encaps1_ebufs_match hLen hRcLen hIn) fun m' hM' => ?_
  obtain ⟨c0, rest1, rfl, hM0, hMRest⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM'
  obtain ⟨c1, rest2, rfl, hM1, hMNil⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hMRest
  have hNil := MlKemV5SymEngine.extBufsMatch_nil_elim hMNil; subst hNil
  have hC1 := extBuf_unchanged_eq hM1 rfl (by omega) rfl; subst hC1
  have ⟨st1, hC0, hL1, _⟩ := hM0
  rw [hEbBase, hEbDq] at hC0; rw [hEbLen] at hL1; subst hC0
  exact hCont st1 hL1 hM0


private theorem encaps1_stepCondBr
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {allowAny : Bool} {bid tb eb_ : BlockId} {cv : MlKemV5SymEngine.ExtVal} {cond : Bool}
    {sargs tSArgs eSArgs : List MlKemV5SymEngine.ExtVal}
    {inSlots : List EncSlot} {eb1 : MlKemV5SymEngine.ExtBuf}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen : stack.length = 16896) (hRcLen : rcBytes.length = 192)
    (hIn : SlotsInv (refillBases (ab 0) rcPtr) stack inSlots)
    (hBlk : mlkemV5Encaps1_l1.blocks[bid]? = some (mlkemV5Encaps1_l1.blocks.getD bid ⟨[], [], .unreachable⟩))
    (hStep : MlKemV5SymEngine.stepExtCondBr { align0 := true, allowAny := allowAny } (fun _ _ => none) encAllocaMap
      (mlkemV5Encaps1_l1.blocks.getD bid ⟨[], [], .unreachable⟩) sargs
      [{ base := ab 0, len := 16896, slots := inSlots, constBytes := some stack, readConst := false },
       { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }] =
      some (cv, tb, tSArgs, eb_, eSArgs,
        [eb1, { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }]))
    (hEx0 : MlKemV5SymEngine.extEnvAllExact sargs = true)
    (hExT : MlKemV5SymEngine.extEnvAllExact tSArgs = true)
    (hExE : MlKemV5SymEngine.extEnvAllExact eSArgs = true)
    (hCondEx : MlKemV5SymEngine.extValIsExact cv = true)
    (hCond : cv.eval (refillBases (ab 0) rcPtr) = .bool cond)
    (hEbBase : eb1.base = ab 0) (hEbLen : eb1.len = 16896) (hEbDq : eb1.dq = .full)
    (hCont : ∀ st1 : List (BitVec 8), st1.length = 16896 →
      eb1.Matches (refillBases (ab 0) rcPtr) (.init (ab 0) .full st1) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if cond then tb else eb_)
        ((if cond then tSArgs else eSArgs).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full st1, .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid
      (sargs.map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  refine MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast
    (ecfg := { align0 := true, allowAny := allowAny }) (bases := refillBases (ab 0) rcPtr)
    (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
    hBlk (fun _ => hAlign0) (encaps1_ebufs_agree (ab 0) rcPtr _ rfl rcBytes)
    (fun _ _ _ h => by cases h) encAllocaMap_ok hEx0 hExT hExE hStep hCondEx hCond
    (encaps1_ebufs_match hLen hRcLen hIn) fun m' hM' => ?_
  obtain ⟨c0, rest1, rfl, hM0, hMRest⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM'
  obtain ⟨c1, rest2, rfl, hM1, hMNil⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hMRest
  have hNil := MlKemV5SymEngine.extBufsMatch_nil_elim hMNil; subst hNil
  have hC1 := extBuf_unchanged_eq hM1 rfl (by omega) rfl; subst hC1
  have ⟨st1, hC0, hL1, _⟩ := hM0
  rw [hEbBase, hEbDq] at hC0; rw [hEbLen] at hL1; subst hC0
  cases cond <;> exact hCont st1 hL1 hM0

private theorem encaps1_runBrChain
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {allowAny : Bool} (n : Nat) {bid endBid : BlockId} {sargs endSArgs : List MlKemV5SymEngine.ExtVal}
    {inSlots : List EncSlot} {eb1 : MlKemV5SymEngine.ExtBuf}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen : stack.length = 16896) (hRcLen : rcBytes.length = 192)
    (hIn : SlotsInv (refillBases (ab 0) rcPtr) stack inSlots)
    (hChain : MlKemV5SymEngine.runExtBrChain { align0 := true, allowAny := allowAny } mlkemV5Encaps1_l1 (fun _ _ => none) encAllocaMap
      n bid sargs
      [{ base := ab 0, len := 16896, slots := inSlots, constBytes := some stack, readConst := false },
       { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }] =
      some (endBid, endSArgs,
        [eb1, { base := rcPtr, len := 192, dq := .discarded, constBytes := some rcBytes, readConst := false }]))
    (hEx0 : MlKemV5SymEngine.extEnvAllExact sargs = true)
    (hEx1 : MlKemV5SymEngine.extEnvAllExact endSArgs = true)
    (hEbBase : eb1.base = ab 0) (hEbLen : eb1.len = 16896) (hEbDq : eb1.dq = .full)
    (hCont : ∀ st1 : List (BitVec 8), st1.length = 16896 →
      eb1.Matches (refillBases (ab 0) rcPtr) (.init (ab 0) .full st1) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop endBid
        (endSArgs.map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full st1, .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid
      (sargs.map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  refine MlKemV5SymEngine.bufReaches_runExtBrChain_rel
    (ecfg := { align0 := true, allowAny := allowAny }) (bases := refillBases (ab 0) rcPtr)
    (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
    (fun _ => hAlign0) (fun _ _ _ h => by cases h) encAllocaMap_ok n
    (encaps1_ebufs_agree (ab 0) rcPtr _ rfl rcBytes) hChain
    (MlKemV5SymEngine.extEnvMatches_map_eval hEx0)
    (encaps1_ebufs_match hLen hRcLen hIn) fun argsEnd m' hEnvEnd hM' => ?_
  rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval hEx1 hEnvEnd]
  obtain ⟨c0, rest1, rfl, hM0, hMRest⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM'
  obtain ⟨c1, rest2, rfl, hM1, hMNil⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hMRest
  have hNil := MlKemV5SymEngine.extBufsMatch_nil_elim hMNil; subst hNil
  have hC1 := extBuf_unchanged_eq hM1 rfl (by omega) rfl; subst hC1
  have ⟨st1, hC0, hL1, _⟩ := hM0
  rw [hEbBase, hEbDq] at hC0; rw [hEbLen] at hL1; subst hC0
  exact hCont st1 hL1 hM0

/-! ### Section 5b: Kernel-Fast `DChunkEnv` + `NatTrie` (`off >>> 3`) + `IdxTree` Log Engine -/

private structure EChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def EChunk8.get {α : Type} (c : EChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def eChunksToList {α : Type} : List (EChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: eChunksToList rest

private def eChunksGetD {α : Type} (dflt : α) : List (EChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => eChunksGetD dflt rest q m

private theorem eChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (EChunk8 α)) (j : Nat),
      eChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (eChunksToList cs).getD j dflt
  | [], _ => by simp [eChunksGetD, eChunksToList]
  | c :: rest, j => by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hDiv : Nat.div (k + 8) 8 = Nat.div k 8 + 1 := by change (k + 8) / 8 = k / 8 + 1; omega
        have hMod : Nat.mod (k + 8) 8 = Nat.mod k 8 := by change (k + 8) % 8 = k % 8; omega
        rw [hDiv, hMod]
        exact eChunksGetD_eq dflt rest k

private inductive EChunkEnv (α : Type) where
  | c0 (r : List (EChunk8 α))
  | c1 (a0 : α) (r : List (EChunk8 α))
  | c2 (a0 a1 : α) (r : List (EChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (EChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (EChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (EChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (EChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (EChunk8 α))

private def EChunkEnv.push {α : Type} (e : EChunkEnv α) (v : α) : EChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def EChunkEnv.pushList {α : Type} (e : EChunkEnv α) : List α → EChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def EChunkEnv.ofArgs {α : Type} (args : List α) : EChunkEnv α :=
  (EChunkEnv.c0 []).pushList args

private def EChunkEnv.getD {α : Type} (e : EChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => eChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => eChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def EChunkEnv.toList {α : Type} : EChunkEnv α → List α
  | .c0 r => eChunksToList r
  | .c1 a0 r => a0 :: eChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: eChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: eChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: eChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: eChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: eChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: eChunksToList r

private theorem EChunkEnv.toList_push {α : Type} (e : EChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem EChunkEnv.toList_pushList {α : Type} :
    ∀ (e : EChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [EChunkEnv.pushList, toList_pushList, toList_push]

private theorem EChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (EChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [EChunkEnv.ofArgs, EChunkEnv.toList, eChunksToList] using
    EChunkEnv.toList_pushList (EChunkEnv.c0 []) args

private theorem EChunkEnv.getD_eq {α : Type} (e : EChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [EChunkEnv.getD, EChunkEnv.toList]
  · exact eChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact eChunksGetD_eq dflt _ j

private def extEnvGetEFE (fe : EChunkEnv MlKemV5SymEngine.ExtVal) (v : VarId) : MlKemV5SymEngine.ExtVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem extEnvGetEFE_eq {fe : EChunkEnv MlKemV5SymEngine.ExtVal} {senv : List MlKemV5SymEngine.ExtVal}
    (hE : fe.toList = senv) (v : VarId) : extEnvGetEFE fe v = MlKemV5SymEngine.extEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private def strictEFE {β : Type} (fe : EChunkEnv MlKemV5SymEngine.ExtVal)
    (k : EChunkEnv MlKemV5SymEngine.ExtVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictEFE_eq {β : Type} (fe : EChunkEnv MlKemV5SymEngine.ExtVal)
    (k : EChunkEnv MlKemV5SymEngine.ExtVal → β) : strictEFE fe k = k fe := by
  cases fe <;> rfl

private theorem eForceTrie_eq {α β : Type} (t : MlKemV5SymEngine.NatTrie α)
    (k : MlKemV5SymEngine.NatTrie α → β) : MlKemV5RejKeccak.forceTrie t k = k t := by
  cases t <;> rfl

private def eMemWEq : MemW → MemW → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 | .w128, .w128 => true
  | _, _ => false

private theorem eMemWEq_iff (a b : MemW) : eMemWEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem e_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem e_shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 :=
  Nat.shiftRight_eq_div_pow n 3

private theorem e_or_ble_false {a b c d : Nat} (h1 : ¬ a ≤ b) (h2 : ¬ c ≤ d) :
    (Nat.ble a b || Nat.ble c d) = false := by
  cases ha : Nat.ble a b <;> cases hc : Nat.ble c d <;> simp_all [Nat.ble_eq] <;> omega

private def eWlogAllAligned8 : List MlKemV5SymEngine.WriteEntry → Bool
  | [] => true
  | e :: rest =>
      Nat.beq (Nat.land e.off 7) 0 && (eMemWEq e.w .w64 || eMemWEq e.w .w128) && eWlogAllAligned8 rest

private def eWlogTrieInsert (e : MlKemV5SymEngine.WriteEntry)
    (t : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) :
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry :=
  let t1 := t.set (Nat.shiftRight e.off 3) (some e)
  match e.w with
  | .w128 => t1.set (Nat.shiftRight (e.off + 8) 3) (some e)
  | _ => t1

private def eWlogToTrie : List MlKemV5SymEngine.WriteEntry →
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry
  | [] => .empty
  | e :: rest => eWlogTrieInsert e (eWlogToTrie rest)

private def eLoadWlogSpec (off : Nat) (w : MemW)
    (rd0 : MemW → Nat → Option MlKemV5SymEngine.ExtVal)
    (wlog : List MlKemV5SymEngine.WriteEntry) : Option MlKemV5SymEngine.ExtVal :=
  match MlKemV5SymEngine.lookupWlog off w wlog with
  | some ev => some ev
  | none =>
      if MlKemV5SymEngine.wlogDisjoint off w.bytes wlog then
        (rd0 w off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
      else none

private def eLoadWlogTrie (off : Nat) (w : MemW)
    (rd0 : MemW → Nat → Option MlKemV5SymEngine.ExtVal)
    (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) : Option MlKemV5SymEngine.ExtVal :=
  match w with
  | .w64 =>
      match wt.get? (Nat.shiftRight off 3) with
      | none => (rd0 .w64 off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
      | some e =>
          if Nat.beq e.off off && eMemWEq e.w .w64 && MlKemV5SymEngine.extValMatchesWidth .w64 e.sval then some e.sval
          else none
  | .w128 =>
      match wt.get? (Nat.shiftRight off 3), wt.get? (Nat.shiftRight (off + 8) 3) with
      | none, none => (rd0 .w128 off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some ev else none
      | some e1, some e2 =>
          if Nat.beq e1.off off && Nat.beq e2.off off && eMemWEq e1.w .w128 && eMemWEq e2.w .w128 &&
              MlKemV5SymEngine.extValMatchesWidth .w128 e1.sval then some e1.sval
          else none
      | _, _ => none
  | _ => none

private def eLookupWlogTrie (off : Nat) (w : MemW)
    (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) : Option MlKemV5SymEngine.ExtVal :=
  match w with
  | .w64 =>
      match wt.get? (Nat.shiftRight off 3) with
      | some e =>
          if Nat.beq e.off off && eMemWEq e.w .w64 && MlKemV5SymEngine.extValMatchesWidth .w64 e.sval then some e.sval
          else none
      | none => none
  | .w128 =>
      match wt.get? (Nat.shiftRight off 3), wt.get? (Nat.shiftRight (off + 8) 3) with
      | some e1, some e2 =>
          if Nat.beq e1.off off && Nat.beq e2.off off && eMemWEq e1.w .w128 && eMemWEq e2.w .w128 &&
              MlKemV5SymEngine.extValMatchesWidth .w128 e1.sval then some e1.sval
          else none
      | _, _ => none
  | _ => none

private theorem eWlogDisjoint_cons (off len : Nat) (e : MlKemV5SymEngine.WriteEntry)
    (rest : List MlKemV5SymEngine.WriteEntry) :
    MlKemV5SymEngine.wlogDisjoint off len (e :: rest) =
      (MlKemV5BufSim.disjointRange off len e.off e.w.bytes && MlKemV5SymEngine.wlogDisjoint off len rest) := rfl

private theorem eLoadWlogTrie_eq (off : Nat) (hOff : off % 8 = 0) (w : MemW)
    (hW0 : w = .w64 ∨ w = .w128) (rd0 : MemW → Nat → Option MlKemV5SymEngine.ExtVal) :
    ∀ (wlog : List MlKemV5SymEngine.WriteEntry), eWlogAllAligned8 wlog = true →
      eLoadWlogTrie off w rd0 (eWlogToTrie wlog) = eLoadWlogSpec off w rd0 wlog
  | [], _ => by
      rcases hW0 with rfl | rfl <;>
        simp [eLoadWlogTrie, eLoadWlogSpec, eWlogToTrie, MlKemV5SymEngine.lookupWlog,
          MlKemV5SymEngine.wlogDisjoint, MlKemV5SymEngine.NatTrie.get?]
  | e :: rest, hAl => by
      simp only [eWlogAllAligned8, Bool.and_eq_true, Nat.beq_eq, e_land7_eq_mod8] at hAl
      rcases hAl with ⟨⟨hEOff, hEW⟩, hRest⟩
      have ih := eLoadWlogTrie_eq off hOff w hW0 rd0 rest hRest
      rcases hW0 with rfl | rfl
      · unfold eLoadWlogTrie eLoadWlogSpec eWlogToTrie eWlogTrieInsert MlKemV5SymEngine.lookupWlog
        rw [eWlogDisjoint_cons]
        cases hW : e.w with
        | w64 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, e_shr3_eq_div8, MemW.bytes, eMemWEq, MlKemV5BufSim.disjointRange]
            by_cases hEq : e.off = off
            · have hDiv : off / 8 = e.off / 8 := by omega
              have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = false := e_or_ble_false (by omega) (by omega)
              cases hMW : MlKemV5SymEngine.extValMatchesWidth .w64 e.sval <;> simp [hW, hDiv, hEq, hMW]
            · have hNeDiv : off / 8 ≠ e.off / 8 := by omega
              have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 8) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
              have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) hEq
              simp only [hNeDiv, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
              simpa only [eLoadWlogTrie, eLoadWlogSpec, e_shr3_eq_div8, MemW.bytes, eMemWEq] using ih
        | w128 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, e_shr3_eq_div8, MemW.bytes, eMemWEq, MlKemV5BufSim.disjointRange]
            by_cases h1 : e.off = off
            · have hDiv : off / 8 = e.off / 8 := by omega
              have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = false := e_or_ble_false (by omega) (by omega)
              simp [hW, hDiv, hNoD]
            · by_cases h2 : e.off + 8 = off
              · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
                have hNoD : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = false := e_or_ble_false (by omega) (by omega)
                simp [hW, hDiv, hNoD]
              · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
                have hNeB : off / 8 ≠ e.off / 8 := by omega
                have hDisj : (Nat.ble (off + 8) e.off || Nat.ble (e.off + 16) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hNeA, hNeB, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
                simpa only [eLoadWlogTrie, eLoadWlogSpec, e_shr3_eq_div8, MemW.bytes, eMemWEq] using ih
        | w8 | w16 | w32 => simp [hW, eMemWEq] at hEW
      · unfold eLoadWlogTrie eLoadWlogSpec eWlogToTrie eWlogTrieInsert MlKemV5SymEngine.lookupWlog
        rw [eWlogDisjoint_cons]
        cases hW : e.w with
        | w64 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, e_shr3_eq_div8, MemW.bytes, eMemWEq, MlKemV5BufSim.disjointRange]
            by_cases h1 : e.off = off
            · have hDiv : off / 8 = e.off / 8 := by omega
              have hNe : (off + 8) / 8 ≠ e.off / 8 := by omega
              have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false := e_or_ble_false (by omega) (by omega)
              simp only [hDiv, hNe, ↓reduceIte, hNoD, Bool.false_and, Bool.false_eq_true]
              cases (eWlogToTrie rest).get? ((off + 8) / 8) <;> simp [hW]
            · by_cases h2 : e.off = off + 8
              · have hDiv : (off + 8) / 8 = e.off / 8 := by omega
                have hNe : off / 8 ≠ e.off / 8 := by omega
                have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = false := e_or_ble_false (by omega) (by omega)
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hNe, hDiv, ↓reduceIte, hNoD, hBeqF, Bool.false_and, Bool.false_eq_true]
                cases (eWlogToTrie rest).get? (off / 8) <;> simp [hW, hBeqF]
              · have hNeA : off / 8 ≠ e.off / 8 := by omega
                have hNeB : (off + 8) / 8 ≠ e.off / 8 := by omega
                have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 8) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hNeA, hNeB, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
                simpa only [eLoadWlogTrie, eLoadWlogSpec, e_shr3_eq_div8, MemW.bytes, eMemWEq] using ih
        | w128 =>
            simp only [MlKemV5SymEngine.NatTrie.get?_set, e_shr3_eq_div8, MemW.bytes, eMemWEq, MlKemV5BufSim.disjointRange]
            by_cases h1 : e.off = off
            · have hDiv1 : off / 8 = e.off / 8 := by omega
              have hDiv2 : (off + 8) / 8 = (e.off + 8) / 8 := by omega
              cases hMW : MlKemV5SymEngine.extValMatchesWidth .w128 e.sval <;> simp [hW, hDiv1, hDiv2, h1, hMW]
            · by_cases h2 : e.off + 8 = off
              · have hDiv : off / 8 = (e.off + 8) / 8 := by omega
                have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false := e_or_ble_false (by omega) (by omega)
                have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                simp only [hDiv, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hNoD]
                cases (if (off + 8) / 8 = (e.off + 8) / 8 then some e
                       else if (off + 8) / 8 = e.off / 8 then some e else (eWlogToTrie rest).get? ((off + 8) / 8)) <;> simp [hBeqF]
              · by_cases h3 : e.off = off + 8
                · have hNoD : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = false := e_or_ble_false (by omega) (by omega)
                  have hNe1 : off / 8 ≠ (e.off + 8) / 8 := by omega
                  have hNe2 : off / 8 ≠ e.off / 8 := by omega
                  have hDiv4 : (off + 8) / 8 = e.off / 8 := by omega
                  have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                  simp only [hNe1, hNe2, hDiv4, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hNoD]
                  cases (eWlogToTrie rest).get? (off / 8) <;> simp [hBeqF]
                · have hNeA : off / 8 ≠ (e.off + 8) / 8 := by omega
                  have hNeB : off / 8 ≠ e.off / 8 := by omega
                  have hNeC : (off + 8) / 8 ≠ (e.off + 8) / 8 := by omega
                  have hNeD : (off + 8) / 8 ≠ e.off / 8 := by omega
                  have hDisj : (Nat.ble (off + 16) e.off || Nat.ble (e.off + 16) off) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; omega
                  have hBeqF : Nat.beq e.off off = false := by cases hB : Nat.beq e.off off with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hB) h1
                  simp only [hNeA, hNeB, hNeC, hNeD, ↓reduceIte, hBeqF, Bool.false_and, Bool.false_eq_true, hDisj, Bool.true_and]
                  simpa only [eLoadWlogTrie, eLoadWlogSpec, e_shr3_eq_div8, MemW.bytes, eMemWEq] using ih
        | w8 | w16 | w32 => simp [hW, eMemWEq] at hEW

private theorem eLookupWlogTrie_eq (off : Nat) (hOff : off % 8 = 0) (w : MemW)
    (hW0 : w = .w64 ∨ w = .w128) (wlog : List MlKemV5SymEngine.WriteEntry) (hAl : eWlogAllAligned8 wlog = true) :
    eLookupWlogTrie off w (eWlogToTrie wlog) = MlKemV5SymEngine.lookupWlog off w wlog := by
  have h := eLoadWlogTrie_eq off hOff w hW0 (fun _ _ => none) wlog hAl
  have h1 : eLoadWlogTrie off w (fun _ _ => none) (eWlogToTrie wlog) = eLookupWlogTrie off w (eWlogToTrie wlog) := by
    rcases hW0 with rfl | rfl <;> unfold eLoadWlogTrie eLookupWlogTrie
    · cases (eWlogToTrie wlog).get? (Nat.shiftRight off 3) <;> rfl
    · cases (eWlogToTrie wlog).get? (Nat.shiftRight off 3) <;>
        cases (eWlogToTrie wlog).get? (Nat.shiftRight (off + 8) 3) <;> rfl
  have h2 : eLoadWlogSpec off w (fun _ _ => none) wlog = MlKemV5SymEngine.lookupWlog off w wlog := by
    unfold eLoadWlogSpec; cases MlKemV5SymEngine.lookupWlog off w wlog <;> simp
  rw [← h1, h, h2]

private theorem eExtValMatchesWidth_ty {bases : Nat → BitVec 64} {w : MemW} {ev : MlKemV5SymEngine.ExtVal} {v : Val}
    (hW : MlKemV5SymEngine.extValMatchesWidth w ev = true) (hM : ev.Matches bases v) : v.ty = w.toTy := by
  cases w <;> cases ev <;> try (simp [MlKemV5SymEngine.extValMatchesWidth] at hW; done)
  case w8.val x => cases x with | int wi _ => cases wi <;> simp [MlKemV5SymEngine.extValMatchesWidth] at hW; subst hM; rfl | _ => simp [MlKemV5SymEngine.extValMatchesWidth] at hW
  case w16.val x => cases x with | int wi _ => cases wi <;> simp [MlKemV5SymEngine.extValMatchesWidth] at hW; subst hM; rfl | _ => simp [MlKemV5SymEngine.extValMatchesWidth] at hW
  case w32.val x => cases x with | int wi _ => cases wi <;> simp [MlKemV5SymEngine.extValMatchesWidth] at hW; subst hM; rfl | _ => simp [MlKemV5SymEngine.extValMatchesWidth] at hW
  case w64.val x => cases x with | int wi _ => cases wi <;> simp [MlKemV5SymEngine.extValMatchesWidth] at hW; subst hM; rfl | _ => simp [MlKemV5SymEngine.extValMatchesWidth] at hW
  case w64.ptr _ _ | w64.ptrPage _ _ | w64.ptrPageOff _ _ => subst hM; rfl
  case w128.val x => cases x with | v128 _ => subst hM; rfl | _ => simp [MlKemV5SymEngine.extValMatchesWidth] at hW

private theorem eLookupWlog_sound (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    {off : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal} :
    ∀ {wlog : List MlKemV5SymEngine.WriteEntry},
      MlKemV5SymEngine.wlogValid bs.length wlog = true →
      MlKemV5SymEngine.lookupWlog off w wlog = some ev →
      off + w.bytes ≤ bs.length ∧ MlKemV5SymEngine.extValIsExact ev = true ∧
      Val.decodeLE w (((MlKemV5SymEngine.applyWritesRev bases bs wlog).drop off).take w.bytes) = ev.eval bases
  | [], _, h => by cases h
  | e :: rest, hVal, h => by
      simp only [MlKemV5SymEngine.wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hRestLen := MlKemV5SymEngine.applyWritesRev_length bases bs rest hVal.2
      simp only [MlKemV5SymEngine.lookupWlog] at h; split at h
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨rfl, rfl⟩, hMW⟩; cases h
        refine ⟨hVal.1.1, hVal.1.2, ?_⟩; simp only [MlKemV5SymEngine.applyWritesRev]
        have hPLen : (Val.encodeLE e.w (e.sval.eval bases)).length = e.w.bytes := Val.encodeLE_length _ _
        rw [← hPLen, MlKemV5SymEngine.updateBytes_slice_eq (by rw [hPLen, hRestLen]; exact hVal.1.1)]
        exact Val.decodeLE_encodeLE e.w
          (eExtValMatchesWidth_ty hMW (MlKemV5SymEngine.ExtVal.matches_of_exact hVal.1.2))
      · split at h
        · rename_i _ hDisj
          have ⟨hLe, hEx, hDec⟩ := eLookupWlog_sound bases bs hVal.2 h
          have hD := (MlKemV5SymEngine.disjointRange_iff off w.bytes e.off e.w.bytes).mp hDisj
          refine ⟨hLe, hEx, ?_⟩; simp only [MlKemV5SymEngine.applyWritesRev]
          rw [MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [Val.encodeLE_length, hRestLen]; exact hVal.1.1)
                (by rw [Val.encodeLE_length]; omega)]
          exact hDec
        · cases h

private def encStepLogOpFE (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal)
    (op : Op) (fe : EChunkEnv MlKemV5SymEngine.ExtVal) (wlog : List MlKemV5SymEngine.WriteEntry) :
    Option (EChunkEnv MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry) :=
  match op with
  | .pure p argVars =>
      match MlKemV5SymEngine.stepExtPure { align0 := true, allowAny := false } (fun _ _ => none) encAllocaMap p
          (argVars.map (extEnvGetEFE fe)) with
      | some ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog) else none
      | none => none
  | .isaRaw id argVars =>
      match argVars with
      | [v1, v2] =>
          if Nat.beq id 835 && Nat.beq v1 v2 then
            match extEnvGetEFE fe v1 with
            | .val (.v128 x) => some (fe.push (.val (.v128 x)), wlog)
            | _ =>
              (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetEFE fe))).bind fun vals =>
                (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)
          else
            (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetEFE fe))).bind fun vals =>
              (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)
      | _ =>
          (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetEFE fe))).bind fun vals =>
            (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)
  | .load w addrVar =>
      match extEnvGetEFE fe addrVar with
      | .ptr 0 off =>
          match MlKemV5SymEngine.lookupWlog off w wlog with
          | some ev => some (fe.push ev, wlog)
          | none =>
              if MlKemV5SymEngine.wlogDisjoint off w.bytes wlog then
                (rd 0 w off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog) else none
              else none
      | .ptr bi off =>
          (rd bi w off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog) else none
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGetEFE fe addrVar with
      | .ptr 0 off =>
          let sv := extEnvGetEFE fe valVar
          if Nat.ble (off + w.bytes) 16896 && MlKemV5SymEngine.extValIsExact sv then
            some (fe, { off := off, w := w, sval := sv } :: wlog)
          else none
      | _ => none
  | _ => none

private theorem encStepLogOpFE_eq {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal}
    {op : Op} {fe : EChunkEnv MlKemV5SymEngine.ExtVal} {senv : List MlKemV5SymEngine.ExtVal}
    {wlog : List MlKemV5SymEngine.WriteEntry} (hE : fe.toList = senv) :
    match encStepLogOpFE rd op fe wlog,
          MlKemV5SymEngine.stepLogOp { align0 := true, allowAny := false } 16896 (fun _ _ => none) encAllocaMap rd op senv wlog with
    | none, none => True
    | some (fe', wl1), some (senv', wl2) => fe'.toList = senv' ∧ wl1 = wl2
    | _, _ => False := by
  have hMap : ∀ vs : List VarId, vs.map (extEnvGetEFE fe) = vs.map (MlKemV5SymEngine.extEnvGet senv) :=
    fun vs => List.map_congr_left fun v _ => extEnvGetEFE_eq hE v
  cases op with
  | pure p argVars =>
      simp only [encStepLogOpFE, MlKemV5SymEngine.stepLogOp, hMap]
      cases MlKemV5SymEngine.stepExtPure { align0 := true, allowAny := false } (fun _ _ => none) encAllocaMap p
          (argVars.map (MlKemV5SymEngine.extEnvGet senv)) with
      | none => trivial
      | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev <;> simp [hEx, EChunkEnv.toList_push, hE]
  | isaRaw id argVars =>
      have hFallback : match (MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetEFE fe))).bind fun vals =>
            (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog),
            MlKemV5SymEngine.stepLogOp { align0 := true, allowAny := false } 16896 (fun _ _ => none) encAllocaMap rd (.isaRaw id argVars) senv wlog with
          | none, none => True
          | some (fe', wl1), some (senv', wl2) => fe'.toList = senv' ∧ wl1 = wl2
          | _, _ => False := by
        simp only [MlKemV5SymEngine.stepLogOp, hMap]
        cases MlKemV5SymEngine.extractExtVals (argVars.map (MlKemV5SymEngine.extEnvGet senv)) with
        | none => trivial
        | some vals =>
            simp only [Option.bind_some]
            cases MlKemV5BufSim.evalMlKemRaw id vals with
            | none => trivial
            | some outs => simp [EChunkEnv.toList_pushList, hE, List.map_reverse]
      rcases argVars with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
      · exact hFallback
      · exact hFallback
      · dsimp only [encStepLogOpFE]
        by_cases hCond : (Nat.beq id 835 && Nat.beq v1 v2) = true
        · simp only [hCond, ↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hCond; rcases hCond with ⟨rfl, rfl⟩
          cases hG : extEnvGetEFE fe v1 with
          | val v =>
              cases v with
              | v128 x =>
                  have hG' : MlKemV5SymEngine.extEnvGet senv v1 = .val (.v128 x) := by rw [← extEnvGetEFE_eq hE v1, hG]
                  simp only [MlKemV5SymEngine.stepLogOp, List.map, hG', MlKemV5SymEngine.extractExtVals, Option.map_some, Option.bind_some]
                  rw [show MlKemV5BufSim.evalMlKemRaw 835 [.v128 x, .v128 x] = some [.v128 (x ||| x)] from rfl]
                  simp [BitVec.or_self, EChunkEnv.toList_push, hE]
              | _ => exact hFallback
          | _ => exact hFallback
        · simp only [hCond]; exact hFallback
      · exact hFallback
  | load w addrVar =>
      simp only [encStepLogOpFE, MlKemV5SymEngine.stepLogOp, extEnvGetEFE_eq hE]
      cases MlKemV5SymEngine.extEnvGet senv addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              cases hLk : MlKemV5SymEngine.lookupWlog off w wlog with
              | some ev => simp [hLk, EChunkEnv.toList_push, hE]
              | none =>
                  simp only [hLk]
                  cases hD : MlKemV5SymEngine.wlogDisjoint off w.bytes wlog with
                  | false => simp
                  | true =>
                      simp only [↓reduceIte]
                      cases hR : rd 0 w off with
                      | none => simp
                      | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev <;> simp [hEx, EChunkEnv.toList_push, hE]
          | succ bi' =>
              cases hR : rd (bi' + 1) w off with
              | none => simp [hR]
              | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev <;> simp [hR, hEx, EChunkEnv.toList_push, hE]
      | _ => trivial
  | store w addrVar valVar =>
      simp only [encStepLogOpFE, MlKemV5SymEngine.stepLogOp, extEnvGetEFE_eq hE]
      cases MlKemV5SymEngine.extEnvGet senv addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              cases hOk : (Nat.ble (off + w.bytes) 16896 && MlKemV5SymEngine.extValIsExact (MlKemV5SymEngine.extEnvGet senv valVar)) <;>
                simp [hOk, hE]
          | succ _ => trivial
      | _ => trivial
  | _ => trivial

private def encStepLogOpsFE (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal) :
    List Op → EChunkEnv MlKemV5SymEngine.ExtVal → List MlKemV5SymEngine.WriteEntry →
    Option (EChunkEnv MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry)
  | [], fe, wlog => some (fe, wlog)
  | op :: rest, fe, wlog =>
      match encStepLogOpFE rd op fe wlog with
      | none => none
      | some (fe', wlog') =>
          strictEFE fe' fun fe'' => MlKemV5SymEngine.strictWlog wlog' fun wlog'' =>
            encStepLogOpsFE rd rest fe'' wlog''

private theorem encStepLogOpsFE_eq {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal} :
    ∀ (ops : List Op) {fe : EChunkEnv MlKemV5SymEngine.ExtVal} {senv : List MlKemV5SymEngine.ExtVal}
      {wlog : List MlKemV5SymEngine.WriteEntry},
      fe.toList = senv →
      match encStepLogOpsFE rd ops fe wlog,
            MlKemV5SymEngine.stepLogOps { align0 := true, allowAny := false } 16896 (fun _ _ => none) encAllocaMap rd ops senv wlog with
      | none, none => True
      | some (fe', wl1), some (senv', wl2) => fe'.toList = senv' ∧ wl1 = wl2
      | _, _ => False
  | [], _, _, _, hE => ⟨hE, rfl⟩
  | op :: rest, fe, senv, wlog, hE => by
      simp only [encStepLogOpsFE, MlKemV5SymEngine.stepLogOps]
      have h1 := encStepLogOpFE_eq (rd := rd) (op := op) (wlog := wlog) hE
      cases hA : encStepLogOpFE rd op fe wlog <;>
        cases hB : MlKemV5SymEngine.stepLogOp { align0 := true, allowAny := false } 16896 (fun _ _ => none) encAllocaMap rd op senv wlog <;>
        simp only [hA, hB] at h1
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe1, wl1⟩; rcases p2 with ⟨senv1, wl2⟩
        rcases h1 with ⟨hE1, rfl⟩
        simp only [strictEFE_eq, MlKemV5SymEngine.strictWlog_eq, Option.bind_some]
        exact encStepLogOpsFE_eq rest hE1

private def encStepLogOpFET (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal)
    (op : Op) (fe : EChunkEnv MlKemV5SymEngine.ExtVal) (wlog : List MlKemV5SymEngine.WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (al : Bool) :
    Option (EChunkEnv MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry ×
      MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool) :=
  match op with
  | .load w addrVar =>
      match extEnvGetEFE fe addrVar with
      | .ptr 0 off =>
          let res :=
            if al && Nat.beq (Nat.land off 7) 0 && (eMemWEq w .w64 || eMemWEq w .w128) then
              eLoadWlogTrie off w (rd 0) wt
            else eLoadWlogSpec off w (rd 0) wlog
          res.map fun ev => (fe.push ev, wlog, wt, al)
      | .ptr bi off =>
          (rd bi w off).bind fun ev => if MlKemV5SymEngine.extValIsExact ev then some (fe.push ev, wlog, wt, al) else none
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGetEFE fe addrVar with
      | .ptr 0 off =>
          let sv := extEnvGetEFE fe valVar
          if Nat.ble (off + w.bytes) 16896 && MlKemV5SymEngine.extValIsExact sv then
            let entry : MlKemV5SymEngine.WriteEntry := { off := off, w := w, sval := sv }
            let al' := al && Nat.beq (Nat.land off 7) 0 && (eMemWEq w .w64 || eMemWEq w .w128)
            let wt' := if al' then eWlogTrieInsert entry wt else .empty
            some (fe, entry :: wlog, wt', al')
          else none
      | _ => none
  | _ => (encStepLogOpFE rd op fe wlog).map fun (fe', wl') => (fe', wl', wt, al)

private theorem encStepLogOpFET_eq {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal}
    {op : Op} {fe : EChunkEnv MlKemV5SymEngine.ExtVal}
    {wlog : List MlKemV5SymEngine.WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {al : Bool}
    (hAl : al = eWlogAllAligned8 wlog) (hWt : al = true → wt = eWlogToTrie wlog) :
    match encStepLogOpFET rd op fe wlog wt al, encStepLogOpFE rd op fe wlog with
    | none, none => True
    | some (fe1, wl1, wt1, al1), some (fe2, wl2) =>
        fe1 = fe2 ∧ wl1 = wl2 ∧ al1 = eWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = eWlogToTrie wl1)
    | _, _ => False := by
  subst hAl
  cases op with
  | load w addrVar =>
      cases hG : extEnvGetEFE fe addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              simp only [encStepLogOpFET, encStepLogOpFE, hG]
              have hEq : (if eWlogAllAligned8 wlog && Nat.beq (Nat.land off 7) 0 && (eMemWEq w .w64 || eMemWEq w .w128) then
                    eLoadWlogTrie off w (rd 0) wt else eLoadWlogSpec off w (rd 0) wlog) =
                  eLoadWlogSpec off w (rd 0) wlog := by
                split
                · rename_i hC
                  simp only [Bool.and_eq_true, Nat.beq_eq, e_land7_eq_mod8, Bool.or_eq_true] at hC
                  have hWOr : w = .w64 ∨ w = .w128 := by cases w <;> simp [eMemWEq] at hC ⊢
                  rw [hWt hC.1.1]; exact eLoadWlogTrie_eq off hC.1.2 w hWOr (rd 0) wlog hC.1.1
                · rfl
              rw [hEq]
              unfold eLoadWlogSpec
              cases MlKemV5SymEngine.lookupWlog off w wlog with
              | some ev => simp; exact hWt
              | none =>
                  cases MlKemV5SymEngine.wlogDisjoint off w.bytes wlog with
                  | false => simp
                  | true =>
                      simp only [↓reduceIte]
                      cases rd 0 w off with
                      | none => simp
                      | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev with
                        | false => simp [hEx]
                        | true => simp [hEx]; exact hWt
          | succ bi' =>
              simp only [encStepLogOpFET, encStepLogOpFE, hG]
              cases rd (bi' + 1) w off with
              | none => simp
              | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev with
                | false => simp [hEx]
                | true => simp [hEx]; exact hWt
      | _ => simp only [encStepLogOpFET, encStepLogOpFE, hG]
  | store w addrVar valVar =>
      simp only [encStepLogOpFET, encStepLogOpFE]
      cases extEnvGetEFE fe addrVar with
      | ptr bi off =>
          cases bi with
          | zero =>
              cases hOk : (Nat.ble (off + w.bytes) 16896 && MlKemV5SymEngine.extValIsExact (extEnvGetEFE fe valVar)) with
              | false => simp [hOk]
              | true =>
                  simp only [hOk, ↓reduceIte]
                  refine ⟨trivial, trivial, by simp [eWlogAllAligned8, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc], ?_⟩
                  intro hAl'
                  simp only [hAl', ↓reduceIte]
                  simp only [Bool.and_eq_true] at hAl'
                  rw [hWt hAl'.1.1]; rfl
          | succ _ => trivial
      | _ => trivial
  | pure p argVars =>
      simp only [encStepLogOpFET, encStepLogOpFE]
      cases MlKemV5SymEngine.stepExtPure { align0 := true, allowAny := false } (fun _ _ => none) encAllocaMap p
          (argVars.map (extEnvGetEFE fe)) with
      | none => trivial
      | some ev => cases hEx : MlKemV5SymEngine.extValIsExact ev with
        | false => simp [hEx]
        | true => simp [hEx]; exact hWt
  | isaRaw id argVars =>
      have hFb : ∀ h : Option (EChunkEnv MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry),
          (∀ fe1 wl1, h = some (fe1, wl1) → wl1 = wlog) →
          match h.map (fun (fe', wl') => (fe', wl', wt, eWlogAllAligned8 wlog)), h with
          | none, none => True
          | some (fe1, wl1, wt1, al1), some (fe2, wl2) =>
              fe1 = fe2 ∧ wl1 = wl2 ∧ al1 = eWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = eWlogToTrie wl1)
          | _, _ => False := by
        intro h hW; cases h with
        | none => trivial
        | some p => rcases p with ⟨fe1, wl1⟩; have := hW fe1 wl1 rfl; subst this; exact ⟨rfl, rfl, rfl, hWt⟩
      refine hFb _ fun fe1 wl1 h => ?_
      have hSub : ∀ (_ : True),
          ((MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGetEFE fe))).bind fun vals =>
            (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), wlog)) = some (fe1, wl1) →
          wl1 = wlog := by
        intro _ h0
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h0
        rcases h0 with ⟨_, _, _, _, _, rfl⟩; rfl
      unfold encStepLogOpFE at h
      match argVars with
      | [v1, v2] =>
          dsimp only at h
          split at h
          · cases hG : extEnvGetEFE fe v1 with
            | val v => cases v with
              | v128 x => rw [hG] at h; cases h; rfl
              | _ => rw [hG] at h; exact hSub trivial h
            | _ => rw [hG] at h; exact hSub trivial h
          · exact hSub trivial h
      | [] | [_] | _ :: _ :: _ :: _ => exact hSub trivial h
  | _ => trivial

private def encStepLogOpsFET (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal) :
    List Op → EChunkEnv MlKemV5SymEngine.ExtVal → List MlKemV5SymEngine.WriteEntry →
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry → Bool →
    Option (EChunkEnv MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry ×
      MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool)
  | [], fe, wlog, wt, al => some (fe, wlog, wt, al)
  | op :: rest, fe, wlog, wt, al =>
      match encStepLogOpFET rd op fe wlog wt al with
      | none => none
      | some (fe', wlog', wt', al') =>
          match op with
          | .store _ _ _ =>
              MlKemV5RejKeccak.forceTrie wt' fun wt'' =>
                encStepLogOpsFET rd rest fe' wlog' wt'' al'
          | _ =>
              strictEFE fe' fun fe'' =>
                encStepLogOpsFET rd rest fe'' wlog' wt' al'

private theorem encStepLogOpsFET_eq {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal} :
    ∀ (ops : List Op) {fe : EChunkEnv MlKemV5SymEngine.ExtVal} {wlog : List MlKemV5SymEngine.WriteEntry}
      {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {al : Bool},
      al = eWlogAllAligned8 wlog → (al = true → wt = eWlogToTrie wlog) →
      match encStepLogOpsFET rd ops fe wlog wt al, encStepLogOpsFE rd ops fe wlog with
      | none, none => True
      | some (fe1, wl1, wt1, al1), some (fe2, wl2) =>
          fe1 = fe2 ∧ wl1 = wl2 ∧ al1 = eWlogAllAligned8 wl1 ∧ (al1 = true → wt1 = eWlogToTrie wl1)
      | _, _ => False
  | [], _, _, _, _, hAl, hWt => ⟨rfl, rfl, hAl, hWt⟩
  | op :: rest, fe, wlog, wt, al, hAl, hWt => by
      simp only [encStepLogOpsFET, encStepLogOpsFE]
      have h1 := encStepLogOpFET_eq (rd := rd) (op := op) (fe := fe) hAl hWt
      cases hA : encStepLogOpFET rd op fe wlog wt al <;>
        cases hB : encStepLogOpFE rd op fe wlog <;>
        simp only [hA, hB] at h1
      · trivial
      · rename_i p1 p2; rcases p1 with ⟨fe1, wl1, wt1, al1⟩; rcases p2 with ⟨fe2, wl2⟩
        rcases h1 with ⟨rfl, rfl, hAl1, hWt1⟩
        cases op <;> simp only [strictEFE_eq, eForceTrie_eq, MlKemV5SymEngine.strictWlog_eq] <;>
          exact encStepLogOpsFET_eq rest hAl1 hWt1

private def encStepLogBrT (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal)
    (bid : BlockId) (sargs : List MlKemV5SymEngine.ExtVal)
    (wlog : List MlKemV5SymEngine.WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (al : Bool) :
    Option (BlockId × List MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry ×
      MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool) :=
  match mlkemV5Encaps1_l1.blocks[bid]? with
  | none => none
  | some blk =>
      match blk.term with
      | .br nb na =>
          match encStepLogOpsFET rd blk.ops (EChunkEnv.ofArgs sargs) wlog wt al with
          | none => none
          | some (fe', wlog', wt', al') => some (nb, na.map (extEnvGetEFE fe'), wlog', wt', al')
      | _ => none

private def encStepLogCondBrT (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal)
    (bid : BlockId) (sargs : List MlKemV5SymEngine.ExtVal)
    (wlog : List MlKemV5SymEngine.WriteEntry)
    (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry) (al : Bool) :
    Option (MlKemV5SymEngine.ExtVal × BlockId × List MlKemV5SymEngine.ExtVal ×
      BlockId × List MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry ×
      MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool) :=
  match mlkemV5Encaps1_l1.blocks[bid]? with
  | none => none
  | some blk =>
      match blk.term with
      | .condBr cv tb ta eb ea =>
          match encStepLogOpsFET rd blk.ops (EChunkEnv.ofArgs sargs) wlog wt al with
          | none => none
          | some (fe', wlog', wt', al') =>
              some (extEnvGetEFE fe' cv, tb, ta.map (extEnvGetEFE fe'), eb, ea.map (extEnvGetEFE fe'), wlog', wt', al')
      | _ => none

private def encRunLogBrChainT (rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal) :
    Nat → BlockId → List MlKemV5SymEngine.ExtVal → List MlKemV5SymEngine.WriteEntry →
    MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry → Bool →
    Option (BlockId × List MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.WriteEntry ×
      MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry × Bool)
  | 0, b, sargs, wlog, wt, al => some (b, sargs, wlog, wt, al)
  | n + 1, b, sargs, wlog, wt, al =>
      match encStepLogBrT rd b sargs wlog wt al with
      | none => none
      | some (nb, ns, nw, wt', al') =>
          if MlKemV5SymEngine.extEnvAllExact ns then
            encRunLogBrChainT rd n nb ns nw wt' al'
          else none

private theorem eExtEnvAllExact_append (a b : List MlKemV5SymEngine.ExtVal) :
    MlKemV5SymEngine.extEnvAllExact (a ++ b) =
      (MlKemV5SymEngine.extEnvAllExact a && MlKemV5SymEngine.extEnvAllExact b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [MlKemV5SymEngine.extEnvAllExact, ih, Bool.and_assoc]

private theorem eExtEnvAllExact_reverse (xs : List MlKemV5SymEngine.ExtVal) :
    MlKemV5SymEngine.extEnvAllExact xs.reverse = MlKemV5SymEngine.extEnvAllExact xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, eExtEnvAllExact_append, ih]
      simp [MlKemV5SymEngine.extEnvAllExact, Bool.and_comm]

private theorem encaps1_bufReaches_br_of_stepLogBrT
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack0 : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal}
    {bid nb : BlockId} {sargs ns : List MlKemV5SymEngine.ExtVal}
    {wlog wlog' : List MlKemV5SymEngine.WriteEntry}
    {wt wt' : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {al al' : Bool}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen0 : stack0.length = 16896)
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ 16896 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval (refillBases (ab 0) rcPtr))
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hEx0 : MlKemV5SymEngine.extEnvAllExact sargs = true)
    (hVal0 : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl0 : al = eWlogAllAligned8 wlog) (hWt0 : al = true → wt = eWlogToTrie wlog)
    (hStep : encStepLogBrT rd bid sargs wlog wt al = some (nb, ns, wlog', wt', al'))
    (hCont : MlKemV5SymEngine.wlogValid 16896 wlog' = true →
      al' = eWlogAllAligned8 wlog' → (al' = true → wt' = eWlogToTrie wlog') →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs nb (encEval (ab 0) rcPtr ns)
        (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack0 wlog')) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs bid (encEval (ab 0) rcPtr sargs)
      (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack0 wlog) := by
  unfold encStepLogBrT at hStep
  cases hBlk : mlkemV5Encaps1_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
      rw [hBlk] at hStep; dsimp only at hStep
      cases hTerm : blk.term with
      | br nb0 argVars =>
          rw [hTerm] at hStep
          cases hFET : encStepLogOpsFET rd blk.ops (EChunkEnv.ofArgs sargs) wlog wt al with
          | none => simp [hFET] at hStep
          | some p1 =>
              rcases p1 with ⟨fe', wlog1, wt1, al1⟩
              simp only [hFET, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl⟩
              have hEqT := encStepLogOpsFET_eq (rd := rd) blk.ops (fe := EChunkEnv.ofArgs sargs) hAl0 hWt0
              rw [hFET] at hEqT
              cases hFE : encStepLogOpsFE rd blk.ops (EChunkEnv.ofArgs sargs) wlog with
              | none => rw [hFE] at hEqT; exact False.elim hEqT
              | some p2 =>
                  rcases p2 with ⟨fe2, wl2⟩
                  rw [hFE] at hEqT; rcases hEqT with ⟨rfl, rfl, hAl', hWt'⟩
                  have hEqO := encStepLogOpsFE_eq (rd := rd) blk.ops (EChunkEnv.toList_ofArgs sargs) (wlog := wlog)
                  rw [hFE] at hEqO
                  cases hO : MlKemV5SymEngine.stepLogOps { align0 := true, allowAny := false } 16896
                      (fun _ _ => none) encAllocaMap rd blk.ops sargs.reverse wlog with
                  | none => rw [hO] at hEqO; exact False.elim hEqO
                  | some p3 =>
                      rcases p3 with ⟨senv', wl3⟩
                      rw [hO] at hEqO; rcases hEqO with ⟨hE', rfl⟩
                      have hOpsFast : MlKemV5SymEngine.stepLogOpsFast { align0 := true, allowAny := false } 16896
                          (fun _ _ => none) encAllocaMap rd blk.ops sargs.reverse wlog = some (senv', wlog1) := by
                        rw [MlKemV5SymEngine.stepLogOpsFast_eq]; exact hO
                      have hExRev : MlKemV5SymEngine.extEnvAllExact sargs.reverse = true := by
                        rwa [eExtEnvAllExact_reverse]
                      have hMapEq : argVars.map (extEnvGetEFE fe') = argVars.map (MlKemV5SymEngine.extEnvGet senv') :=
                        List.map_congr_left fun v _ => extEnvGetEFE_eq hE' v
                      refine BufReaches.step_blk_eq hBlk (promoteBlock_empty_ops bid blk) ?_
                      rw [hTerm, ← List.map_reverse, ← List.append_nil (blk.ops.map PromotedOp.orig)]
                      refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast
                        (ecfg := { align0 := true, allowAny := false }) (bases := refillBases (ab 0) rcPtr)
                        (stackLen := 16896) (symMap := fun _ _ => none) (allocaMap := encAllocaMap) (rd := rd)
                        (fun _ => hAlign0) hLen0 (by omega) (fun _ _ _ h => by cases h) encAllocaMap_ok
                        hRd0 (fun bi w off ev h => False.elim (hRdTail bi w off ev h)) hExRev hVal0 hOpsFast ?_
                      intro hVal'
                      simp only [evalPromotedOps, evalPromotedTerm]
                      rw [envGetList_map_extEval, ← hMapEq]
                      exact .ret (hCont hVal' hAl' hWt')
      | condBr _ _ _ _ _ | ret _ | switch _ _ _ | tailCall _ _ | tailCallInd _ _ | unreachable =>
          rw [hTerm] at hStep; cases hStep

private theorem encaps1_bufReaches_condBr_of_stepLogCondBrT
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack0 : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal}
    {bid tb eb : BlockId} {cv : MlKemV5SymEngine.ExtVal} {cond : Bool}
    {sargs tS eS : List MlKemV5SymEngine.ExtVal}
    {wlog wlog' : List MlKemV5SymEngine.WriteEntry}
    {wt wt' : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {al al' : Bool}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen0 : stack0.length = 16896)
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ 16896 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval (refillBases (ab 0) rcPtr))
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hEx0 : MlKemV5SymEngine.extEnvAllExact sargs = true)
    (hVal0 : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl0 : al = eWlogAllAligned8 wlog) (hWt0 : al = true → wt = eWlogToTrie wlog)
    (hStep : encStepLogCondBrT rd bid sargs wlog wt al = some (cv, tb, tS, eb, eS, wlog', wt', al'))
    (hCond : cv.eval (refillBases (ab 0) rcPtr) = .bool cond)
    (hCont : MlKemV5SymEngine.wlogValid 16896 wlog' = true →
      al' = eWlogAllAligned8 wlog' → (al' = true → wt' = eWlogToTrie wlog') →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs (if cond then tb else eb)
        (encEval (ab 0) rcPtr (if cond then tS else eS))
        (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack0 wlog')) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs bid (encEval (ab 0) rcPtr sargs)
      (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack0 wlog) := by
  unfold encStepLogCondBrT at hStep
  cases hBlk : mlkemV5Encaps1_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
      rw [hBlk] at hStep; dsimp only at hStep
      cases hTerm : blk.term with
      | condBr cvIdx tb0 ta0 eb0 ea0 =>
          rw [hTerm] at hStep
          cases hFET : encStepLogOpsFET rd blk.ops (EChunkEnv.ofArgs sargs) wlog wt al with
          | none => simp [hFET] at hStep
          | some p1 =>
              rcases p1 with ⟨fe', wlog1, wt1, al1⟩
              simp only [hFET, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hEqT := encStepLogOpsFET_eq (rd := rd) blk.ops (fe := EChunkEnv.ofArgs sargs) hAl0 hWt0
              rw [hFET] at hEqT
              cases hFE : encStepLogOpsFE rd blk.ops (EChunkEnv.ofArgs sargs) wlog with
              | none => rw [hFE] at hEqT; exact False.elim hEqT
              | some p2 =>
                  rcases p2 with ⟨fe2, wl2⟩
                  rw [hFE] at hEqT; rcases hEqT with ⟨rfl, rfl, hAl', hWt'⟩
                  have hEqO := encStepLogOpsFE_eq (rd := rd) blk.ops (EChunkEnv.toList_ofArgs sargs) (wlog := wlog)
                  rw [hFE] at hEqO
                  cases hO : MlKemV5SymEngine.stepLogOps { align0 := true, allowAny := false } 16896
                      (fun _ _ => none) encAllocaMap rd blk.ops sargs.reverse wlog with
                  | none => rw [hO] at hEqO; exact False.elim hEqO
                  | some p3 =>
                      rcases p3 with ⟨senv', wl3⟩
                      rw [hO] at hEqO; rcases hEqO with ⟨hE', rfl⟩
                      have hOpsFast : MlKemV5SymEngine.stepLogOpsFast { align0 := true, allowAny := false } 16896
                          (fun _ _ => none) encAllocaMap rd blk.ops sargs.reverse wlog = some (senv', wlog1) := by
                        rw [MlKemV5SymEngine.stepLogOpsFast_eq]; exact hO
                      have hExRev : MlKemV5SymEngine.extEnvAllExact sargs.reverse = true := by
                        rwa [eExtEnvAllExact_reverse]
                      have hCvEq : envGet (senv'.map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr))) cvIdx =
                          (extEnvGetEFE fe' cvIdx).eval (refillBases (ab 0) rcPtr) := by
                        rw [extEnvGetEFE_eq hE' cvIdx]
                        simp only [envGet, MlKemV5SymEngine.extEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                        cases senv'[cvIdx]? <;> rfl
                      have hMapT : ta0.map (extEnvGetEFE fe') = ta0.map (MlKemV5SymEngine.extEnvGet senv') :=
                        List.map_congr_left fun v _ => extEnvGetEFE_eq hE' v
                      have hMapE : ea0.map (extEnvGetEFE fe') = ea0.map (MlKemV5SymEngine.extEnvGet senv') :=
                        List.map_congr_left fun v _ => extEnvGetEFE_eq hE' v
                      refine BufReaches.step_blk_eq hBlk (promoteBlock_empty_ops bid blk) ?_
                      rw [hTerm, ← List.map_reverse, ← List.append_nil (blk.ops.map PromotedOp.orig)]
                      refine MlKemV5SymEngine.bufFuncMReaches_of_stepLogOpsFast
                        (ecfg := { align0 := true, allowAny := false }) (bases := refillBases (ab 0) rcPtr)
                        (stackLen := 16896) (symMap := fun _ _ => none) (allocaMap := encAllocaMap) (rd := rd)
                        (fun _ => hAlign0) hLen0 (by omega) (fun _ _ _ h => by cases h) encAllocaMap_ok
                        hRd0 (fun bi w off ev h => False.elim (hRdTail bi w off ev h)) hExRev hVal0 hOpsFast ?_
                      intro hVal'
                      simp only [evalPromotedOps, evalPromotedTerm, hCvEq, hCond, Val.asBool]
                      cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte, envGetList_map_extEval, ← hMapT, ← hMapE]
                      · exact .ret (by simpa only [Bool.false_eq_true, ↓reduceIte, EncReach, encEval, refillBases] using hCont hVal' hAl' hWt')
                      · exact .ret (by simpa only [↓reduceIte, EncReach, encEval, refillBases] using hCont hVal' hAl' hWt')
      | br _ _ | ret _ | switch _ _ _ | tailCall _ _ | tailCallInd _ _ | unreachable =>
          rw [hTerm] at hStep; cases hStep

private theorem encaps1_bufReaches_runLogBrChainT
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack0 : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rd : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal}
    (n : Nat) {bid endBid : BlockId} {sargs endS : List MlKemV5SymEngine.ExtVal}
    {wlog wlog' : List MlKemV5SymEngine.WriteEntry}
    {wt wt' : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry} {al al' : Bool}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen0 : stack0.length = 16896)
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ 16896 ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval (refillBases (ab 0) rcPtr))
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev → False)
    (hEx0 : MlKemV5SymEngine.extEnvAllExact sargs = true)
    (hVal0 : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl0 : al = eWlogAllAligned8 wlog) (hWt0 : al = true → wt = eWlogToTrie wlog)
    (hChain : encRunLogBrChainT rd n bid sargs wlog wt al = some (endBid, endS, wlog', wt', al'))
    (hCont : MlKemV5SymEngine.wlogValid 16896 wlog' = true →
      al' = eWlogAllAligned8 wlog' → (al' = true → wt' = eWlogToTrie wlog') →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs endBid (encEval (ab 0) rcPtr endS)
        (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack0 wlog')) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs bid (encEval (ab 0) rcPtr sargs)
      (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack0 wlog) := by
  induction n generalizing bid sargs wlog wt al with
  | zero =>
      cases hChain
      exact hCont hVal0 hAl0 hWt0
  | succ k ih =>
      unfold encRunLogBrChainT at hChain
      cases hSt : encStepLogBrT rd bid sargs wlog wt al with
      | none => rw [hSt] at hChain; cases hChain
      | some p =>
          rcases p with ⟨nb, ns, nw, wt1, al1⟩
          rw [hSt] at hChain
          cases hEx1 : MlKemV5SymEngine.extEnvAllExact ns with
          | false => simp [hEx1] at hChain
          | true =>
              simp only [hEx1, ↓reduceIte] at hChain
              exact encaps1_bufReaches_br_of_stepLogBrT hAlign0 hLen0 hRd0 hRdTail hEx0 hVal0 hAl0 hWt0 hSt
                fun hVal1 hAl1 hWt1 => ih hEx1 hVal1 hAl1 hWt1 hChain

private def encSlotsToRdTrie : List EncSlot → MlKemV5SymEngine.NatTrie (MemW × MlKemV5SymEngine.ExtVal)
  | [] => .empty
  | (o, w, ev) :: rest => (encSlotsToRdTrie rest).set o (some (w, ev))

private theorem encSlotsToRdTrie_mem :
    ∀ {es : List EncSlot} {o : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal},
      (encSlotsToRdTrie es).get? o = some (w, ev) → (o, w, ev) ∈ es
  | [], _, _, _, h => by simp [encSlotsToRdTrie, MlKemV5SymEngine.NatTrie.get?] at h
  | (o0, w0, ev0) :: rest, o, w, ev, h => by
      simp only [encSlotsToRdTrie, MlKemV5SymEngine.NatTrie.get?_set] at h
      by_cases hEq : o = o0
      · subst hEq; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact List.mem_cons_self ..
      · simp only [hEq, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (encSlotsToRdTrie_mem h)

private def rdOfSlotsTrie (t : MlKemV5SymEngine.NatTrie (MemW × MlKemV5SymEngine.ExtVal))
    (bi : Nat) (w : MemW) (off : Nat) : Option MlKemV5SymEngine.ExtVal :=
  match bi with
  | 0 =>
      match t.get? off with
      | some (w', ev) => if eMemWEq w w' && MlKemV5SymEngine.extValIsExact ev then some ev else none
      | none => none
  | _ => none

private theorem rdOfSlotsTrie_sound {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {es : List EncSlot} (hLen : stack.length = 16896) (hIn : SlotsInv bases stack es) :
    ∀ w off ev, rdOfSlotsTrie (encSlotsToRdTrie es) 0 w off = some ev →
      off + w.bytes ≤ 16896 ∧ Val.decodeLE w ((stack.drop off).take w.bytes) = ev.eval bases := by
  intro w off ev h
  dsimp only [rdOfSlotsTrie] at h
  cases hG : (encSlotsToRdTrie es).get? off with
  | none => rw [hG] at h; cases h
  | some p =>
      rcases p with ⟨w', ev'⟩; rw [hG] at h; dsimp only at h
      cases hC : (eMemWEq w w' && MlKemV5SymEngine.extValIsExact ev') with
      | false => rw [hC] at h; cases h
      | true =>
          rw [hC] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, eMemWEq_iff] at hC; rcases hC with ⟨rfl, hEx⟩
          have ⟨hLe, hM⟩ := hIn off w ev' (encSlotsToRdTrie_mem hG)
          exact ⟨by omega, MlKemV5SymEngine.ExtVal.eq_eval_of_matches hEx hM⟩

private def eLookupFinal (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry)
    (wlog : List MlKemV5SymEngine.WriteEntry)
    (rdTrie : MlKemV5SymEngine.NatTrie (MemW × MlKemV5SymEngine.ExtVal))
    (off : Nat) (w : MemW) : Option MlKemV5SymEngine.ExtVal :=
  match eLookupWlogTrie off w wt with
  | some ev => some ev
  | none =>
      if MlKemV5SymEngine.wlogDisjoint off w.bytes wlog then
        match rdTrie.get? off with
        | some (w', ev) => if eMemWEq w w' && MlKemV5SymEngine.extValIsExact ev then some ev else none
        | none => none
      else none

private def SlotsMatchFinal (wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry)
    (wlog : List MlKemV5SymEngine.WriteEntry)
    (rdTrie : MlKemV5SymEngine.NatTrie (MemW × MlKemV5SymEngine.ExtVal)) : List EncSlot → Prop
  | [] => True
  | (o, w, ev) :: rest =>
      (o % 8 = 0 ∧ (w = .w64 ∨ w = .w128)) ∧
      eLookupFinal wt wlog rdTrie o w = some ev ∧ SlotsMatchFinal wt wlog rdTrie rest

private theorem eLookupFinal_sound {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {inSlots : List EncSlot} {wlog : List MlKemV5SymEngine.WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry}
    (hLen : stack.length = 16896) (hIn : SlotsInv bases stack inSlots)
    (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl : eWlogAllAligned8 wlog = true) (hWt : wt = eWlogToTrie wlog)
    {o : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal}
    (hO : o % 8 = 0) (hW : w = .w64 ∨ w = .w128)
    (hLk : eLookupFinal wt wlog (encSlotsToRdTrie inSlots) o w = some ev) :
    o + w.bytes ≤ (MlKemV5SymEngine.applyWritesRev bases stack wlog).length ∧
    ev.Matches bases (Val.decodeLE w (((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop o).take w.bytes)) := by
  have hValS : MlKemV5SymEngine.wlogValid stack.length wlog = true := hLen.symm ▸ hVal
  have hLen1 : (MlKemV5SymEngine.applyWritesRev bases stack wlog).length = stack.length :=
    MlKemV5SymEngine.applyWritesRev_length bases stack wlog hValS
  unfold eLookupFinal at hLk
  cases hT : eLookupWlogTrie o w wt with
  | some ev' =>
      rw [hT] at hLk; cases hLk
      rw [hWt, eLookupWlogTrie_eq o hO w hW wlog hAl] at hT
      have ⟨hLe, hEx, hDec⟩ := eLookupWlog_sound bases stack hValS hT
      refine ⟨by omega, ?_⟩
      rw [hDec]
      exact MlKemV5SymEngine.ExtVal.matches_of_exact hEx
  | none =>
      rw [hT] at hLk
      cases hD : MlKemV5SymEngine.wlogDisjoint o w.bytes wlog with
      | false => simp [hD] at hLk
      | true =>
          simp only [hD, ↓reduceIte] at hLk
          have ⟨hLe, hDec⟩ := rdOfSlotsTrie_sound hLen hIn w o ev (by simpa [rdOfSlotsTrie] using hLk)
          have hEx : MlKemV5SymEngine.extValIsExact ev = true := by
            cases hG : (encSlotsToRdTrie inSlots).get? o with
            | none => rw [hG] at hLk; cases hLk
            | some p =>
                rcases p with ⟨w', ev'⟩; rw [hG] at hLk; dsimp only at hLk
                cases hC : (eMemWEq w w' && MlKemV5SymEngine.extValIsExact ev') with
                | false => rw [hC] at hLk; cases hLk
                | true =>
                    rw [hC] at hLk; simp only [↓reduceIte, Option.some.injEq] at hLk; subst hLk
                    exact (Bool.and_eq_true _ _).mp hC |>.2
          refine ⟨by omega, ?_⟩
          rw [MlKemV5SymEngine.applyWritesRev_disjoint bases stack wlog hValS hD, hDec]
          exact MlKemV5SymEngine.ExtVal.matches_of_exact hEx

private theorem slotsInv_of_matchFinal {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {inSlots : List EncSlot} {wlog : List MlKemV5SymEngine.WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry}
    (hLen : stack.length = 16896) (hIn : SlotsInv bases stack inSlots)
    (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl : eWlogAllAligned8 wlog = true) (hWt : wt = eWlogToTrie wlog) :
    ∀ {es : List EncSlot},
      SlotsMatchFinal wt wlog (encSlotsToRdTrie inSlots) es →
      SlotsInv bases (MlKemV5SymEngine.applyWritesRev bases stack wlog) es
  | [], _ => slotsInv_nil
  | (_, _, _) :: _, ⟨⟨hO, hW⟩, hLk, hRest⟩ =>
      slotsInv_cons_iff.mpr ⟨eLookupFinal_sound hLen hIn hVal hAl hWt hO hW hLk,
        slotsInv_of_matchFinal hLen hIn hVal hAl hWt hRest⟩

private theorem slotsInv_of_lookupFinal_map {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {inSlots : List EncSlot} {wlog : List MlKemV5SymEngine.WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry}
    (hLen : stack.length = 16896) (hIn : SlotsInv bases stack inSlots)
    (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl : eWlogAllAligned8 wlog = true) (hWt : wt = eWlogToTrie wlog) :
    ∀ {es : List EncSlot},
      (es.all fun e => Nat.beq (Nat.land e.1 7) 0 && (eMemWEq e.2.1 .w64 || eMemWEq e.2.1 .w128)) = true →
      (es.map fun e => eLookupFinal wt wlog (encSlotsToRdTrie inSlots) e.1 e.2.1) =
        es.map (fun e => some e.2.2) →
      SlotsInv bases (MlKemV5SymEngine.applyWritesRev bases stack wlog) es
  | [], _, _ => slotsInv_nil
  | (o, w, ev) :: rest, hAlEs, hMap => by
      simp only [List.all_cons, Bool.and_eq_true] at hAlEs
      have hMod : o % 8 = 0 := by simpa only [Nat.beq_eq, e_land7_eq_mod8] using hAlEs.1.1
      have hWOr : w = .w64 ∨ w = .w128 := by
        have hW := hAlEs.1.2
        cases w <;> simp [eMemWEq] at hW ⊢
      simp only [List.map_cons, List.cons.injEq] at hMap
      exact slotsInv_cons_iff.mpr
        ⟨eLookupFinal_sound hLen hIn hVal hAl hWt hMod hWOr hMap.1,
         slotsInv_of_lookupFinal_map hLen hIn hVal hAl hWt hAlEs.2 hMap.2⟩

private theorem list_range_map_getElem {α : Type} {n : Nat} {f g : Nat → α}
    (h : (List.range n).map f = (List.range n).map g) (k : Nat) (hk : k < n) : f k = g k := by
  have h1 := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h1
  exact h1

private def wlogDisjointSlots (wlog : List MlKemV5SymEngine.WriteEntry) (es : List EncSlot) : Bool :=
  es.all fun e => MlKemV5SymEngine.wlogDisjoint e.1 e.2.1.bytes wlog

private theorem slotsInv_pres_of_wlog {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {wlog : List MlKemV5SymEngine.WriteEntry} {es : List EncSlot}
    (hLen : stack.length = 16896) (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hPrev : SlotsInv bases stack es) (hDisj : wlogDisjointSlots wlog es = true) :
    SlotsInv bases (MlKemV5SymEngine.applyWritesRev bases stack wlog) es := by
  have hValS : MlKemV5SymEngine.wlogValid stack.length wlog = true := hLen.symm ▸ hVal
  have hLen1 := MlKemV5SymEngine.applyWritesRev_length bases stack wlog hValS
  intro o w ev hm
  have h0 := hPrev o w ev hm
  have hD : MlKemV5SymEngine.wlogDisjoint o w.bytes wlog = true :=
    (List.all_eq_true.mp hDisj) (o, w, ev) hm
  exact ⟨by omega, by rw [MlKemV5SymEngine.applyWritesRev_disjoint bases stack wlog hValS hD]; exact h0.2⟩

private theorem slice168_of_wlog_trie {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {wlog : List MlKemV5SymEngine.WriteEntry}
    {wt : MlKemV5SymEngine.NatTrie MlKemV5SymEngine.WriteEntry}
    {base : Nat} {s : KeccakState}
    (hLen : stack.length = 16896) (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hAl : eWlogAllAligned8 wlog = true) (hWt : wt = eWlogToTrie wlog) (hBase8 : base % 8 = 0)
    (h16 : ∀ k < 10, ∃ v : BitVec 128, eLookupWlogTrie (base + 16 * k) .w128 wt = some (.val (.v128 v)) ∧
      leBytes128 v = leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64))
    (h20 : ∃ v : BitVec 64, eLookupWlogTrie (base + 160) .w64 wt = some (.val (.int .w64 v)) ∧
      v = s.getD 20 0#64) :
    ((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop base).take 168 = keccakExtractRate 21 s := by
  have hValS : MlKemV5SymEngine.wlogValid stack.length wlog = true := hLen.symm ▸ hVal
  have hLen1 : (MlKemV5SymEngine.applyWritesRev bases stack wlog).length = 16896 :=
    (MlKemV5SymEngine.applyWritesRev_length bases stack wlog hValS).trans hLen
  have hChunk16 : ∀ k < 10, ((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop (base + 16 * k)).take 16 =
      leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64) := by
    intro k hk
    obtain ⟨v, hLk, hEq⟩ := h16 k hk
    rw [hWt, eLookupWlogTrie_eq (base + 16 * k) (by omega) .w128 (Or.inr rfl) wlog hAl] at hLk
    have ⟨hLe, _, hDec⟩ := eLookupWlog_sound bases stack hValS hLk
    have hBs : ((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop (base + 16 * k)).take 16 = leBytes128 v := by
      have hSLen : (((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop (base + 16 * k)).take 16).length = 16 := by
        dsimp only [MemW.bytes] at hLe; simp [hLen1]; omega
      have hV := congrArg (Val.encodeLE .w128) hDec
      rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 hSLen] at hV
      exact hV
    exact hBs.trans hEq
  have hLane20 : ((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop (base + 160)).take 8 = leBytes64 (s.getD 20 0#64) := by
    obtain ⟨v, hLk, rfl⟩ := h20
    rw [hWt, eLookupWlogTrie_eq (base + 160) (by omega) .w64 (Or.inl rfl) wlog hAl] at hLk
    have ⟨hLe, _, hDec⟩ := eLookupWlog_sound bases stack hValS hLk
    have hSLen : (((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop (base + 160)).take 8).length = 8 := by
      dsimp only [MemW.bytes] at hLe; simp [hLen1]; omega
    have hV := congrArg (Val.encodeLE .w64) hDec
    rw [ProofLib.V4.Val.encodeLE_decodeLE .w64 hSLen] at hV
    exact hV
  have h160 : ∀ n ≤ 10, ((MlKemV5SymEngine.applyWritesRev bases stack wlog).drop base).take (16 * n) =
      keccakExtractRate (2 * n) s := by
    intro n; induction n with
    | zero => intro _; simp [keccakExtractRate]
    | succ m ih =>
      intro hm
      rw [show 16 * (m + 1) = 16 * m + 16 by omega, List.take_add, List.drop_drop, ih (by omega), hChunk16 m (by omega)]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      simp [keccakExtractRate, List.range_succ, List.append_assoc, leBytes64_eq_unpackLane64]
  rw [show (168 : Nat) = 16 * 10 + 8 from rfl, List.take_add, List.drop_drop, h160 10 (Nat.le_refl _), hLane20]
  simp [keccakExtractRate, List.range_succ, leBytes64_eq_unpackLane64]

private def encChunk16Rd (st : List (BitVec 8)) (bi : Nat) (w : MemW) (off : Nat) : Option MlKemV5SymEngine.ExtVal :=
  match bi, w with
  | 0, .w128 =>
      if Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 16896 then
        some (.val (.v128 (word128OfBytesLE st off)))
      else none
  | _, _ => none

private theorem encChunk16Rd_sound {bases : Nat → BitVec 64} {st : List (BitVec 8)} (hLen : st.length = 16896) :
    ∀ w off ev, encChunk16Rd st 0 w off = some ev →
      off + w.bytes ≤ 16896 ∧ Val.decodeLE w ((st.drop off).take w.bytes) = ev.eval bases := by
  intro w off ev h
  cases w with
  | w128 =>
      dsimp only [encChunk16Rd] at h
      cases hC : (Nat.beq (Nat.land off 15) 0 && Nat.ble (off + 16) 16896) with
      | false => rw [hC] at h; cases h
      | true =>
          simp only [hC, ↓reduceIte, Option.some.injEq] at h; subst h
          have hLe : off + 16 ≤ 16896 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hC).2
          refine ⟨hLe, ?_⟩
          have hEq : (st.drop off).take 16 = leBytes128 (word128OfBytesLE st off) :=
            (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := st) (off := off) (by omega)).symm
          dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.eval]
          rw [hEq]
          exact ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 (word128OfBytesLE st off)) rfl
  | w8 | w16 | w32 | w64 => cases h

/-! ### Section 4b: Outer 3-Polynomial Rejection Loops (`b45 → b83` and `b102 → b140`) -/

private def rejInitSArgs (a : Nat → Val) (j : Nat) : List MlKemV5SymEngine.ExtVal :=
  [ .val (a 0), .val (a 1), .ptr 0 4304, .ptr 0 12480, .val (a 4), .val (a 5),
    .val (.int .w64 544#64), .val (a 7), .val (a 8), .val (a 9), .val (a 10), .val (a 11),
    .val (a 12), .val (a 13), .val (a 14), .val (a 15), .val (a 16), .val (a 17),
    .val (a 18), .val (a 19), .val (a 20), .val (a 21), .val (a 22), .val (a 23),
    .val (a 24), .val (a 25), .val (a 26),
    .val (.int .w64 (BitVec.ofNat 64 j)),
    .val (a 27), .val (a 28), .val (a 29), .val (a 30), .val (a 31), .val (a 32),
    .ptr 0 (2235 + 504 * j) ]

private def rejInitPreSArgs (a : Nat → Val) (j : Nat) : List MlKemV5SymEngine.ExtVal :=
  [ .val (a 0), .val (a 1), .ptr 0 4304, .ptr 0 12480, .val (a 4), .val (a 5),
    .val (.int .w64 544#64), .val (a 7), .val (a 8), .val (a 9), .val (a 10), .val (a 11),
    .val (a 12), .val (a 13), .val (a 14), .val (a 15), .val (a 16), .val (a 17),
    .val (a 18), .val (a 19), .val (a 20), .val (a 21), .val (a 22), .val (a 23),
    .val (a 24), .val (a 25), .val (a 26),
    .val (.int .w64 (BitVec.ofNat 64 (j + 1))),
    .val (a 27), .val (a 28), .val (a 29), .val (a 30), .val (a 31), .val (a 32),
    .ptr 0 (2235 + 504 * j), .val (.int .w64 (BitVec.ofNat 64 j)) ]

private def rejInitExitSArgs (a : Nat → Val) : List MlKemV5SymEngine.ExtVal :=
  [ .val (a 0), .val (a 1), .ptr 0 4304, .ptr 0 12480, .val (a 4), .val (a 5),
    .val (.int .w64 544#64), .val (a 7), .val (a 8), .val (a 9), .val (a 10), .val (a 11),
    .val (a 12), .val (a 13), .val (a 14), .val (a 15), .val (a 16), .val (a 17),
    .val (a 18), .val (a 19), .val (a 20), .val (a 21), .val (a 22), .val (a 23),
    .val (a 24), .val (a 25), .val (a 26),
    .val (a 27), .val (a 28), .val (a 29), .val (a 30), .val (a 31), .val (a 32) ]

private theorem rejOuterStep_ext
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes st pj sj : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hdrBid innerBase tailBid exitBid nPre hwsOff bufOff nChunks cntOff cj : Nat) (isLast : Bool)
    {inSArgs preSArgs outSArgs : List MlKemV5SymEngine.ExtVal}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hL : st.length = 16896) (hRcLen : rcBytes.length = 192)
    (hDag : checkRejDag mlkemV5Encaps1_l1 innerBase nPre = true)
    (hLoop : checkRejLoopBlocks mlkemV5Encaps1_l1 innerBase tailBid nPre = true)
    (hPreLen : preSArgs.length = nPre)
    (hPos : 0 < nChunks) (hNLe : nChunks ≤ 21)
    (hHwsRange : hwsOff + 544 ≤ 16896) (hBufRange : bufOff + 24 * nChunks ≤ 16896)
    (hDisj : bufOff + 24 * nChunks ≤ hwsOff ∨ hwsOff + 544 ≤ bufOff)
    (hHwsSub : 4304 ≤ hwsOff ∧ hwsOff + 544 ≤ 5936) (hCntRange : cntOff + 8 ≤ 16896)
    (hPj : pj.length % 3 = 0) (hSj : sj.length = 24 * nChunks)
    (hInvJ : RawCntInv (parseRej12Candidates pj) cj)
    (hCnt : (st.drop cntOff).take 8 = leBytes64 (BitVec.ofNat 64 cj))
    (hSlice : (st.drop bufOff).take (24 * nChunks) = sj)
    (hBlkHdr : mlkemV5Encaps1_l1.blocks[hdrBid]? = some (mlkemV5Encaps1_l1.blocks.getD hdrBid ⟨[], [], .unreachable⟩))
    (hBlkTail : mlkemV5Encaps1_l1.blocks[tailBid]? = some (mlkemV5Encaps1_l1.blocks.getD tailBid ⟨[], [], .unreachable⟩))
    (hHdr : ∃ nextS eb1,
      encStepBr hdrBid inSArgs
        [{ base := ab 0, len := 16896, slots := [(cntOff, .w64, .val (.int .w64 (BitVec.ofNat 64 cj)))],
           constBytes := some st, readConst := false },
         encRcBuf rcPtr rcBytes] =
        some (innerBase + 2, nextS,
          [eb1, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact inSArgs = true ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb1.base = ab 0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some st ∧ eb1.clobbered = [] ∧
      nextS = preSArgs ++ [.val (.int .w64 (BitVec.ofNat 64 cj)), .ptr 0 hwsOff,
        .ptr 0 (bufOff + 11), .val (.int .w64 (BitVec.ofNat 64 nChunks))])
    (hTail : ∀ cj' (st2 : List (BitVec 8)),
      ∃ cv tS eS eb2,
        encStepCondBr tailBid
          (preSArgs ++ [.val (.int .w64 (BitVec.ofNat 64 cj'))])
          (encBufs (ab 0) rcPtr st2 rcBytes) =
          some (cv, exitBid, tS, hdrBid, eS,
            [eb2, encRcBuf rcPtr rcBytes]) ∧
        MlKemV5SymEngine.extEnvAllExact (preSArgs ++ [.val (.int .w64 (BitVec.ofNat 64 cj'))]) = true ∧
        MlKemV5SymEngine.extEnvAllExact tS = true ∧ MlKemV5SymEngine.extEnvAllExact eS = true ∧
        MlKemV5SymEngine.extValIsExact cv = true ∧
        cv.eval (refillBases (ab 0) rcPtr) = .bool isLast ∧
        eb2.base = ab 0 ∧ eb2.len = 16896 ∧ eb2.dq = .full ∧ eb2.constBytes = some st2 ∧
        eb2.clobbered = [(cntOff, 8)] ∧
        MlKemV5SymEngine.lookupSlot cntOff .w64 eb2.slots = some (.val (.int .w64 (BitVec.ofNat 64 cj'))) ∧
        (if isLast then tS else eS) = outSArgs)
    (hNext : ∀ (cj' : Nat) (st' : List (BitVec 8)),
      RawCntInv (parseRej12Candidates (pj ++ sj)) cj' → st'.length = 16896 →
      (st'.drop cntOff).take 8 = leBytes64 (BitVec.ofNat 64 cj') →
      (∀ off n, (off + n ≤ 4304 ∨ 5936 ≤ off) → (off + n ≤ cntOff ∨ cntOff + 8 ≤ off) →
        (st'.drop off).take n = (st.drop off).take n) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        (if isLast then exitBid else hdrBid)
        (encEval (ab 0) rcPtr outSArgs)
        rs [.init (ab 0) .full st', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs hdrBid ((encEval (ab 0) rcPtr inSArgs)) st := by
  have hIn : SlotsInv (refillBases (ab 0) rcPtr) st [(cntOff, .w64, .val (.int .w64 (BitVec.ofNat 64 cj)))] :=
    slotsInv_cons_iff.mpr ⟨⟨by rw [hL]; dsimp [MemW.bytes]; omega, by
      dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.Matches]; rw [hCnt]; exact val_decodeLE_w64_leBytes64 _⟩, slotsInv_nil⟩
  rcases hHdr with ⟨nextS, eb1, hStH, hExIn, hExH, hB1, hL1e, hD1, hCb1, hCl1, hEqS⟩
  refine encaps1_stepBr (allowAny := false) hAlign0 hL hRcLen hIn hBlkHdr hStH hExIn hExH hB1 hL1e hD1 fun st1 _ hM1 => ?_
  have hEq1 := extBuf_unchanged_eq hM1 hCb1 (by omega) hCl1
  rw [hB1, hD1] at hEq1; cases hEq1
  rw [hEqS]; simp only [List.map_append, List.map_cons, List.map_nil, MlKemV5SymEngine.ExtVal.eval_ptr]
  simp only [MlKemV5SymEngine.ExtVal.eval, refillBases]
  refine rejInnerLoop_buf_sound innerBase tailBid nPre hDag hLoop (by simp [hPreLen])
    hPos hNLe hHwsRange hBufRange hDisj (prevBytes := pj) (sliceBytes := sj) hPj hSj hInvJ hL hSlice
    fun cj' st2 hR2 hL2 hPres2 => ?_
  rw [show encEval (ab 0) rcPtr preSArgs ++ [.int .w64 (BitVec.ofNat 64 cj')] =
      (preSArgs ++ [MlKemV5SymEngine.ExtVal.val (.int .w64 (BitVec.ofNat 64 cj'))]).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)) by
    simp [MlKemV5SymEngine.ExtVal.eval]]
  rcases hTail cj' st2 with ⟨cv, tS, eS, eb2, hStT, hEx0, hExT, hExE, hCEx, hCond, hB2, hL2e, hD2, hCb2, hClEq, hLk2, hOutS⟩
  refine encaps1_stepCondBr (allowAny := false) hAlign0 hL2 hRcLen slotsInv_nil hBlkTail hStT hEx0 hExT hExE hCEx hCond
    hB2 hL2e hD2 fun st3 hL3 hM3 => ?_
  rw [hOutS]
  refine hNext cj' st3 hR2 hL3 (hM3.get_slot64 hLk2).2 fun off n hD1' hD2' => ?_
  rw [hM3.get_untouched hCb2 (by rw [hClEq]; simp [MlKemV5SymEngine.allDisjoint, MlKemV5SymEngine.disjointRange_iff]; omega)]
  exact hPres2 off n (by omega)

private theorem rejOuterInit_ext
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen : stack.length = 16896) (hRcLen : rcBytes.length = 192)
    (a : Nat → Val) {s0 s1 s2 : List (BitVec 8)}
    (hs0 : s0.length = 504) (hs1 : s1.length = 504) (hs2 : s2.length = 504)
    (hCnt0 : (stack.drop 12480).take 8 = leBytes64 0#64)
    (hCnt1 : (stack.drop 12488).take 8 = leBytes64 0#64)
    (hCnt2 : (stack.drop 12496).take 8 = leBytes64 0#64)
    (hS0 : (stack.drop 2224).take 504 = s0)
    (hS1 : (stack.drop 2728).take 504 = s1)
    (hS2 : (stack.drop 3232).take 504 = s2)
    (hCont : ∀ c0 c1 c2 stack',
      RawCntInv (parseRej12Candidates s0) c0 →
      RawCntInv (parseRej12Candidates s1) c1 →
      RawCntInv (parseRej12Candidates s2) c2 →
      stack'.length = 16896 →
      (stack'.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 c0) →
      (stack'.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 c1) →
      (stack'.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 c2) →
      (∀ off n, (off + n ≤ 4304 ∨ 5936 ≤ off) → (off + n ≤ 12480 ∨ 12504 ≤ off) →
        (stack'.drop off).take n = (stack.drop off).take n) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 83
        (encEval (ab 0) rcPtr (rejInitExitSArgs a))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 45 ((encEval (ab 0) rcPtr (rejInitSArgs a 0))) stack := by
  have hIter : ∀ (j : Nat) (st sj : List (BitVec 8)),
      (j = 0 ∨ j = 1 ∨ j = 2) → st.length = 16896 → sj.length = 504 →
      (st.drop (12480 + 8 * j)).take 8 = leBytes64 0#64 →
      (st.drop (2224 + 504 * j)).take 504 = sj →
      (∀ (cj : Nat) (st' : List (BitVec 8)),
        RawCntInv (parseRej12Candidates sj) cj → st'.length = 16896 →
        (st'.drop (12480 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 cj) →
        (∀ off n, (off + n ≤ 4304 ∨ 5936 ≤ off) →
          (off + n ≤ 12480 + 8 * j ∨ 12480 + 8 * j + 8 ≤ off) →
          (st'.drop off).take n = (st.drop off).take n) →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          (if (j == 2) then 83 else 45)
          ((if (j == 2) then rejInitExitSArgs a else rejInitSArgs a (j + 1)).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
          rs [.init (ab 0) .full st', .init rcPtr .discarded rcBytes] arm64BufRawSem) →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 45 ((encEval (ab 0) rcPtr (rejInitSArgs a j))) st := by
    intro j st sj hj hL hSj hCnt hSlice hNext
    rcases hj with rfl | rfl | rfl
    · exact rejOuterStep_ext 45 46 44 83 36 4304 2224 21 12480 0 false (preSArgs := rejInitPreSArgs a 0)
        hAlign0 hL hRcLen checkRejDag_init checkRejLoopBlocks_init (by simp [rejInitPreSArgs])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (pj := []) (by decide) (by omega) ⟨by omega, by simp [parseRej12Candidates]⟩ hCnt hSlice rfl rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun cj st' hR => hNext cj st' (by simpa using hR))
    · exact rejOuterStep_ext 45 46 44 83 36 4848 2728 21 12488 0 false (preSArgs := rejInitPreSArgs a 1)
        hAlign0 hL hRcLen checkRejDag_init checkRejLoopBlocks_init (by simp [rejInitPreSArgs])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (pj := []) (by decide) (by omega) ⟨by omega, by simp [parseRej12Candidates]⟩ hCnt hSlice rfl rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun cj st' hR => hNext cj st' (by simpa using hR))
    · exact rejOuterStep_ext 45 46 44 83 36 5392 3232 21 12496 0 true (preSArgs := rejInitPreSArgs a 2)
        hAlign0 hL hRcLen checkRejDag_init checkRejLoopBlocks_init (by simp [rejInitPreSArgs])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (pj := []) (by decide) (by omega) ⟨by omega, by simp [parseRej12Candidates]⟩ hCnt hSlice rfl rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun cj st' hR => hNext cj st' (by simpa using hR))
  refine hIter 0 stack s0 (Or.inl rfl) hLen hs0 hCnt0 hS0 fun c0 st1 hR0 hL1 hC0_1 hP1 => ?_
  refine hIter 1 st1 s1 (Or.inr (Or.inl rfl)) hL1 hs1
    (by rw [hP1 12488 8 (Or.inr (by omega)) (Or.inr (by omega))]; exact hCnt1)
    (by rw [hP1 2728 504 (Or.inl (by omega)) (Or.inl (by omega))]; exact hS1) fun c1 st2 hR1 hL2 hC1_2 hP2 => ?_
  refine hIter 2 st2 s2 (Or.inr (Or.inr rfl)) hL2 hs2
    (by rw [hP2 12496 8 (Or.inr (by omega)) (Or.inr (by omega)), hP1 12496 8 (Or.inr (by omega)) (Or.inr (by omega))]; exact hCnt2)
    (by rw [hP2 3232 504 (Or.inl (by omega)) (Or.inl (by omega)), hP1 3232 504 (Or.inl (by omega)) (Or.inl (by omega))]; exact hS2)
    fun c2 st3 hR2 hL3 hC2_3 hP3 =>
    hCont c0 c1 c2 st3 hR0 hR1 hR2 hL3
      (by rw [hP3 12480 8 (Or.inr (by omega)) (Or.inl (by omega)), hP2 12480 8 (Or.inr (by omega)) (Or.inl (by omega))]; exact hC0_1)
      (by rw [hP3 12488 8 (Or.inr (by omega)) (Or.inl (by omega))]; exact hC1_2)
      hC2_3 fun off n hD1 hD2 => by rw [hP3 off n hD1 (by omega), hP2 off n hD1 (by omega), hP1 off n hD1 (by omega)]

private def rejRefillSArgs (a : Nat → Val) (j : Nat) : List MlKemV5SymEngine.ExtVal :=
  [ .val (a 0), .val (a 1), .ptr 0 4304, .ptr 0 12480, .val (a 4), .val (a 5),
    .val (.int .w64 544#64), .val (a 7), .val (a 8), .val (a 9), .val (a 10), .val (a 11),
    .val (a 12), .val (a 13), .val (a 14), .val (a 15), .val (a 16), .val (a 17),
    .val (a 18), .val (a 19), .val (a 20), .val (a 21), .val (a 22), .val (a 23),
    .val (a 24), .val (a 25), .val (a 26), .val (a 27),
    .ptr 0 (14027 + 168 * j), .val (a 28), .val (a 29), .val (a 30), .val (a 31),
    .val (.int .w64 (BitVec.ofNat 64 j)) ]

private def rejRefillPreSArgs (a : Nat → Val) (j : Nat) : List MlKemV5SymEngine.ExtVal :=
  rejRefillSArgs a j ++ [.val (.int .w64 (BitVec.ofNat 64 (j + 1)))]

private def rejRefillExitSArgs (a : Nat → Val) : List MlKemV5SymEngine.ExtVal :=
  [ .val (a 0), .val (a 1), .ptr 0 4304, .ptr 0 12480, .val (a 4), .val (a 5),
    .val (.int .w64 544#64), .val (a 7), .val (a 8), .val (a 9), .val (a 10), .val (a 11),
    .val (a 12), .val (a 13), .val (a 14), .val (a 15), .val (a 16), .val (a 17),
    .val (a 18), .val (a 19), .val (a 20), .val (a 21), .val (a 22), .val (a 23),
    .val (a 24), .val (a 25), .val (a 26), .val (a 27),
    .val (a 28), .val (a 29), .val (a 30), .val (a 31) ]

private theorem rejOuterRefill_ext
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes stack : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen : stack.length = 16896) (hRcLen : rcBytes.length = 192)
    (a : Nat → Val) {p0 p1 p2 s0 s1 s2 : List (BitVec 8)} {c0 c1 c2 : Nat}
    (hp0 : p0.length % 3 = 0) (hp1 : p1.length % 3 = 0) (hp2 : p2.length % 3 = 0)
    (hs0 : s0.length = 168) (hs1 : s1.length = 168) (hs2 : s2.length = 168)
    (hInv0 : RawCntInv (parseRej12Candidates p0) c0)
    (hInv1 : RawCntInv (parseRej12Candidates p1) c1)
    (hInv2 : RawCntInv (parseRej12Candidates p2) c2)
    (hCnt0 : (stack.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 c0))
    (hCnt1 : (stack.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 c1))
    (hCnt2 : (stack.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 c2))
    (hS0 : (stack.drop 14016).take 168 = s0)
    (hS1 : (stack.drop 14184).take 168 = s1)
    (hS2 : (stack.drop 14352).take 168 = s2)
    (hCont : ∀ c0' c1' c2' stack',
      RawCntInv (parseRej12Candidates (p0 ++ s0)) c0' →
      RawCntInv (parseRej12Candidates (p1 ++ s1)) c1' →
      RawCntInv (parseRej12Candidates (p2 ++ s2)) c2' →
      stack'.length = 16896 →
      (stack'.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 c0') →
      (stack'.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 c1') →
      (stack'.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 c2') →
      (∀ off n, (off + n ≤ 4304 ∨ 5936 ≤ off) → (off + n ≤ 12480 ∨ 12504 ≤ off) →
        (stack'.drop off).take n = (stack.drop off).take n) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 140
        (encEval (ab 0) rcPtr (rejRefillExitSArgs a))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 102 ((encEval (ab 0) rcPtr (rejRefillSArgs a 0))) stack := by
  have hIter : ∀ (j : Nat) (st pj sj : List (BitVec 8)) (cj : Nat),
      (j = 0 ∨ j = 1 ∨ j = 2) → st.length = 16896 → pj.length % 3 = 0 → sj.length = 168 →
      RawCntInv (parseRej12Candidates pj) cj →
      (st.drop (12480 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 cj) →
      (st.drop (14016 + 168 * j)).take 168 = sj →
      (∀ (cj' : Nat) (st' : List (BitVec 8)),
        RawCntInv (parseRej12Candidates (pj ++ sj)) cj' → st'.length = 16896 →
        (st'.drop (12480 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 cj') →
        (∀ off n, (off + n ≤ 4304 ∨ 5936 ≤ off) →
          (off + n ≤ 12480 + 8 * j ∨ 12480 + 8 * j + 8 ≤ off) →
          (st'.drop off).take n = (st.drop off).take n) →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop
          (if (j == 2) then 140 else 102)
          ((if (j == 2) then rejRefillExitSArgs a else rejRefillSArgs a (j + 1)).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
          rs [.init (ab 0) .full st', .init rcPtr .discarded rcBytes] arm64BufRawSem) →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 102 ((encEval (ab 0) rcPtr (rejRefillSArgs a j))) st := by
    intro j st pj sj cj hj hL hPj hSj hInvJ hCnt hSlice hNext
    rcases hj with rfl | rfl | rfl
    · exact rejOuterStep_ext 102 103 101 140 35 4304 14016 7 12480 cj false (preSArgs := rejRefillPreSArgs a 0)
        hAlign0 hL hRcLen checkRejDag_refill checkRejLoopBlocks_refill (by simp [rejRefillPreSArgs, rejRefillSArgs])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hPj (by omega) hInvJ hCnt hSlice rfl rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hNext
    · exact rejOuterStep_ext 102 103 101 140 35 4848 14184 7 12488 cj false (preSArgs := rejRefillPreSArgs a 1)
        hAlign0 hL hRcLen checkRejDag_refill checkRejLoopBlocks_refill (by simp [rejRefillPreSArgs, rejRefillSArgs])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hPj (by omega) hInvJ hCnt hSlice rfl rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hNext
    · exact rejOuterStep_ext 102 103 101 140 35 5392 14352 7 12496 cj true (preSArgs := rejRefillPreSArgs a 2)
        hAlign0 hL hRcLen checkRejDag_refill checkRejLoopBlocks_refill (by simp [rejRefillPreSArgs, rejRefillSArgs])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hPj (by omega) hInvJ hCnt hSlice rfl rfl
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hNext
  refine hIter 0 stack p0 s0 c0 (Or.inl rfl) hLen hp0 hs0 hInv0 hCnt0 hS0 fun c0' st1 hR0 hL1 hC0_1 hP1 => ?_
  refine hIter 1 st1 p1 s1 c1 (Or.inr (Or.inl rfl)) hL1 hp1 hs1 hInv1
    (by rw [hP1 12488 8 (Or.inr (by omega)) (Or.inr (by omega))]; exact hCnt1)
    (by rw [hP1 14184 168 (Or.inr (by omega)) (Or.inr (by omega))]; exact hS1) fun c1' st2 hR1 hL2 hC1_2 hP2 => ?_
  refine hIter 2 st2 p2 s2 c2 (Or.inr (Or.inr rfl)) hL2 hp2 hs2 hInv2
    (by rw [hP2 12496 8 (Or.inr (by omega)) (Or.inr (by omega)), hP1 12496 8 (Or.inr (by omega)) (Or.inr (by omega))]; exact hCnt2)
    (by rw [hP2 14352 168 (Or.inr (by omega)) (Or.inr (by omega)), hP1 14352 168 (Or.inr (by omega)) (Or.inr (by omega))]; exact hS2)
    fun c2' st3 hR2 hL3 hC2_3 hP3 =>
    hCont c0' c1' c2' st3 hR0 hR1 hR2 hL3
      (by rw [hP3 12480 8 (Or.inr (by omega)) (Or.inl (by omega)), hP2 12480 8 (Or.inr (by omega)) (Or.inl (by omega))]; exact hC0_1)
      (by rw [hP3 12488 8 (Or.inr (by omega)) (Or.inl (by omega))]; exact hC1_2)
      hC2_3 fun off n hD1 hD2 => by rw [hP3 off n hD1 (by omega), hP2 off n hD1 (by omega), hP1 off n hD1 (by omega)]

private theorem leBytes128_pack2x64_le (a b : BitVec 64) :
    leBytes128 (pack2x64 fun l => if l.val = 0 then a else b) = leBytes64 a ++ leBytes64 b := by
  rw [KeccakNeonDefs.leBytes128_pack2x64, leBytes64_eq_unpackLane64, leBytes64_eq_unpackLane64]

private theorem slice168_eq_keccakExtractRate {stack : List (BitVec 8)} {base : Nat}
    {s : KeccakState}
    (hLane : ∀ i < 21, (stack.drop (base + 8 * i)).take 8 = leBytes64 (s.getD i 0#64)) :
    (stack.drop base).take 168 = keccakExtractRate 21 s := by
  have hStep : ∀ k ≤ 21, (stack.drop base).take (8 * k) =
      (List.range k).flatMap (fun i => unpackLane64 (s.getD i 0#64)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        show (stack.drop base).take (8 * (m + 1)) = (stack.drop base).take (8 * m) ++ (stack.drop (base + 8 * m)).take 8 by
          rw [Nat.mul_add, Nat.mul_one, List.take_add, List.drop_drop],
        ih (by omega), hLane m (by omega), leBytes64_eq_unpackLane64]
  simpa [keccakExtractRate, List.flatMap] using hStep 21 (Nat.le_refl 21)

/-! ### Section 6: Refill Loop (`b88 → b140 → b88/b5`) & Coinductive Divergence -/

private theorem lane64_dualLane_0 (s0 s1 : KeccakState) (k : Nat) :
    lane64 (dualLane s0 s1 k) ⟨0, by decide⟩ = s0.getD k 0#64 := by
  simp [dualLane, lane64_pack2x64]

private theorem lane64_dualLane_1 (s0 s1 : KeccakState) (k : Nat) :
    lane64 (dualLane s0 s1 k) ⟨1, by decide⟩ = s1.getD k 0#64 := by
  simp [dualLane, lane64_pack2x64]

private theorem truncate64_dualLane (s0 s1 : KeccakState) (k : Nat) :
    BitVec.truncate 64 (dualLane s0 s1 k) = s0.getD k 0#64 := by
  have h := lane64_dualLane_0 s0 s1 k
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane64, BitVec.truncate, hi]

private theorem leBytes128_simdZip1_2d_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b)) =
      leBytes64 (s0.getD a 0#64) ++ leBytes64 (s0.getD b 0#64) := by
  have hEq : Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b) =
      pack2x64 (fun l => if l.val = 0 then s0.getD a 0#64 else s0.getD b 0#64) := by
    apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
    have h1 := Ntt768SimdBase.pure_lane64_eq (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b)) ⟨i, hi⟩
    have h2 := Ntt768SimdBase.pure_lane64_eq (pack2x64 (fun l => if l.val = 0 then s0.getD a 0#64 else s0.getD b 0#64)) ⟨i, hi⟩
    dsimp only at h1 h2; rw [h1, h2]
    simp [Ntt768SimdBase.lane64_simdZip1_2d, lane64_pack2x64]
  rw [hEq, leBytes128_pack2x64_le]

private theorem leBytes128_simdZip2_2d_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    leBytes128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b)) =
      leBytes64 (s1.getD a 0#64) ++ leBytes64 (s1.getD b 0#64) := by
  have hEq : Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b) =
      pack2x64 (fun l => if l.val = 0 then s1.getD a 0#64 else s1.getD b 0#64) := by
    apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
    have h1 := Ntt768SimdBase.pure_lane64_eq (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b)) ⟨i, hi⟩
    have h2 := Ntt768SimdBase.pure_lane64_eq (pack2x64 (fun l => if l.val = 0 then s1.getD a 0#64 else s1.getD b 0#64)) ⟨i, hi⟩
    dsimp only at h1 h2; rw [h1, h2]
    simp [Ntt768SimdBase.lane64_simdZip2_2d, lane64_pack2x64]
  rw [hEq, leBytes128_pack2x64_le]

private theorem evalCmpPred_gt255 (c : Nat) (hc : c < 2 ^ 63) :
    (evalCmpPred .uge .w64 (BitVec.ofNat 64 c) 0xff#64 &&
      !(evalCmpPred .eq .w64 (evalBinOp .sub .w64 (BitVec.ofNat 64 c) 0xff#64) 0#64)) = decide (256 ≤ c) := by
  have hx : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hff : (0xff#64).toNat = 255 := rfl
  have hSub : ((BitVec.ofNat 64 c - 0xff#64) == 0#64) = decide (c = 255) := by
    by_cases h255 : c = 255
    · subst h255; decide
    · simp only [h255, decide_false, beq_eq_false_iff_ne]
      intro h; have hEq := (bv64_sub_eq_zero _ _).mp h
      have hN := congrArg BitVec.toNat hEq; rw [hx, hff] at hN; omega
  simp only [evalCmpPred, evalBinOp, BitVec.ule, hx, hff, hSub]
  by_cases h256 : 256 ≤ c
  · have h255 : 255 ≤ c := by omega
    have hne : c ≠ 255 := by omega
    simp [h256, h255, hne]
  · by_cases h255 : c = 255
    · subst h255; decide
    · have hlt : ¬ (255 ≤ c) := by omega
      simp [h256, hlt]

private theorem evalCorePureOp_clamp256 (c : Nat) (hc : c < 2 ^ 63) :
    let x := BitVec.ofNat 64 c
    let cond : Bool := evalCmpPred .uge .w64 x 0xff#64 && !(evalCmpPred .eq .w64 (evalBinOp .sub .w64 x 0xff#64) 0#64)
    (if cond then 256#64 else x) = BitVec.ofNat 64 (min 256 c) := by
  dsimp only
  rw [evalCmpPred_gt255 c hc]
  by_cases h256 : 256 ≤ c
  · simp [h256]
  · simp [h256, Nat.min_eq_right (by omega : c ≤ 256)]

private theorem eval_select_clamp (c : Nat) (hc : c < 2 ^ 63) :
    evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.select (.int .w64))
      [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .boolAnd
        [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .uge .w64)
          [.int .w64 (BitVec.ofNat 64 c), evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 255#64) []],
         evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 .boolNot
          [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .eq .w64)
            [evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .sub .w64)
              [.int .w64 (BitVec.ofNat 64 c), evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 255#64) []],
             evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.const .w64 0#64) []]]],
       .int .w64 256#64, .int .w64 (BitVec.ofNat 64 c)] =
    .int .w64 (BitVec.ofNat 64 (min 256 c)) := by
  have h := evalCorePureOp_clamp256 c hc; dsimp only at h
  simp only [evalCorePureOp, Val.asBool, Val.asInt]
  cases hC : (evalCmpPred .uge .w64 (BitVec.ofNat 64 c) 255#64 &&
      !(evalCmpPred .eq .w64 (evalBinOp .sub .w64 (BitVec.ofNat 64 c) 255#64) 0#64)) <;>
    simp [hC] at h ⊢ <;> exact h

private theorem evalCmpPred_lt256 (c : Nat) (hc : c < 2 ^ 63) :
    (!evalCmpPred .uge .w64 (BitVec.ofNat 64 c) 256#64) = decide (c < 256) := by
  have hx : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h256n : (256#64).toNat = 256 := rfl
  simp only [evalCmpPred, BitVec.ule, hx, h256n]
  by_cases h : c < 256
  · have hng : ¬ (256 ≤ c) := by omega
    simp [h, hng]
  · have hge : 256 ≤ c := by omega
    simp [h, hge]

private theorem evalCmpPred_ge256 (c : Nat) (hc : c < 2 ^ 63) :
    evalCmpPred .uge .w64 (BitVec.ofNat 64 c) 256#64 = decide (256 ≤ c) := by
  have hx : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h256n : (256#64).toNat = 256 := rfl
  simp only [evalCmpPred, BitVec.ule, hx, h256n]

/-- Persistent Phase-1 stack constants in `[40..416)`, never modified by `b5..b142`. -/
private def phase1ConstEntries (rho : List (BitVec 8)) : List EncSlot :=
  [ (40, .w64, .ptr 0 3528),
    (88, .w64, .ptr 0 2235),
    (48, .w128, .val (.v128 (word128OfBytesLE encaps1SampleRo20Bytes 0))),
    (64, .w128, .val (.v128 (word128OfBytesLE encaps1SampleRo10Bytes 0))),
    (336, .w128, .val (.v128 (word128OfBytesLE encaps1SampleRo0Bytes 0))),
    (352, .w128, .val (.v128 (Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 24)))),
    (368, .w128, .val (.v128 (Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 16)))),
    (384, .w128, .val (.v128 (Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 8)))),
    (400, .w128, .val (.v128 (Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 0)))) ]

private def Phase1ConstsInv (ab0 : BitVec 64) (rho : List (BitVec 8)) (stack : List (BitVec 8)) : Prop :=
  SlotsInv (fun i => if i = 0 then ab0 else 0#64) stack (phase1ConstEntries rho)

private theorem phase1ConstsInv_to_refillBases {ab0 rcPtr : BitVec 64} {rho stack : List (BitVec 8)}
    (h : Phase1ConstsInv ab0 rho stack) :
    SlotsInv (refillBases ab0 rcPtr) stack (phase1ConstEntries rho) := by
  intro o w ev hm
  have h0 := h o w ev hm
  refine ⟨h0.1, ?_⟩
  simp only [phase1ConstEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simpa [MlKemV5SymEngine.ExtVal.Matches, refillBases] using h0.2

private theorem phase1ConstsInv_mono {ab0 : BitVec 64} {rho stack stack' : List (BitVec 8)}
    (hLen : stack.length = stack'.length) (h : Phase1ConstsInv ab0 rho stack)
    (hPres : ∀ off n, off + n ≤ 416 → (stack'.drop off).take n = (stack.drop off).take n) :
    Phase1ConstsInv ab0 rho stack' :=
  slotsInv_of_pres_le hLen hPres h rfl

private theorem phase1ConstsInv_of_clob {ab0 rcPtr : BitVec 64} {rho st0 st1 : List (BitVec 8)}
    {eb : MlKemV5SymEngine.ExtBuf}
    (hLen : st0.length = st1.length) (hM : eb.Matches (refillBases ab0 rcPtr) (.init ab0 .full st1))
    (hCb : eb.constBytes = some st0) (hP1 : Phase1ConstsInv ab0 rho st0)
    (hDisj : slotsDisjointClob eb.clobbered (phase1ConstEntries rho) = true) :
    Phase1ConstsInv ab0 rho st1 := by
  intro o w ev hm
  have h0 := hP1 o w ev hm
  have hD : MlKemV5SymEngine.allDisjoint eb.clobbered o w.bytes = true :=
    (List.all_eq_true.mp hDisj) (o, w, ev) hm
  exact ⟨by omega, by rw [hM.get_untouched hCb hD]; exact h0.2⟩

private theorem phase1ConstsInv_of_keccak {ab0 : BitVec 64} {rho st0 st1 : List (BitVec 8)}
    {kslots : List (BitVec 64 × Option Nat)}
    (hLen : st0.length = st1.length)
    (hPres : ∀ off n, (∀ p ∈ kslots, off + n ≤ p.1.toNat ∨ p.1.toNat + 16 ≤ off) →
      (st1.drop off).take n = (st0.drop off).take n)
    (hP1 : Phase1ConstsInv ab0 rho st0)
    (hDisj : slotsDisjointKeccak kslots (phase1ConstEntries rho) = true) :
    Phase1ConstsInv ab0 rho st1 :=
  slotsInv_of_keccak_pres hLen hPres hP1 hDisj

private abbrev encPfx (r : Nat) : List MlKemV5SymEngine.ExtVal :=
  [ .ptr 0 16960, .ptr 1 0, .ptr 0 4304, .ptr 0 12480, .val (.int .w64 (BitVec.ofNat 64 r)),
    .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016 ]

private abbrev mkDualSlots (s0 s1 : KeccakState) (ps : List (Nat × Nat)) : List EncSlot :=
  ps.map fun p => (p.1, .w128, .val (.v128 (dualLane s0 s1 p.2)))

private def refillSpongeEntries (s0 s1 s2 : KeccakState) : List EncSlot :=
  mkDualSlots s0 s1 [(2016, 2), (1824, 15), (1008, 20), (1120, 17), (1136, 6)] ++
  mkDualSlots s2 s2 [(1456, 0), (2000, 1), (1632, 2), (1584, 5), (1600, 6), (1616, 7), (1920, 8),
    (2080, 9), (1568, 10), (1728, 11), (1744, 12), (2064, 14), (1488, 15), (1712, 16), (1872, 17),
    (1312, 20), (2208, 23)]

private def refillKnown (s0 s1 s2 : KeccakState) (c0 c1 c2 : Nat) : List EncSlot :=
  refillSpongeEntries s0 s1 s2 ++
    [ (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0))),
      (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1))),
      (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2))), (88, .w64, .ptr 0 2235) ]

private def mkA88Sym (r : Nat) (s0 s1 s2 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  let v01 := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane s0 s1 k))
  let v22 := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane s2 s2 k))
  encPfx r ++ [ v22 3, .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    v01 14, v22 21, v22 19, v01 3, v01 9, v01 5, v22 4, v01 1, v01 21, v01 0,
    v22 24, v01 16, v01 13, v01 11, v01 4, v01 19, v01 8, v22 22, v01 22, v01 23,
    v01 24, v22 18, v01 12, v01 7, v22 13, v01 18, v01 10 ]

private def mkA5Sym (r : Nat) : List MlKemV5SymEngine.ExtVal :=
  encPfx r ++ [.val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64)]

private def RefillStackInv (ab0 rcPtr : BitVec 64) (rho : List (BitVec 8))
    (s0 s1 s2 : KeccakState) (c0 c1 c2 : Nat) (stack : List (BitVec 8)) : Prop :=
  stack.length = 16896 ∧
  Phase1ConstsInv ab0 rho stack ∧
  SlotsInv (refillBases ab0 rcPtr) stack (refillKnown s0 s1 s2 c0 c1 c2)

private theorem slice168_of_10x16_1x8 {stack : List (BitVec 8)} {base : Nat} {s : KeccakState}
    (h16 : ∀ k < 10, (stack.drop (base + 16 * k)).take 16 =
      leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64))
    (h20 : (stack.drop (base + 160)).take 8 = leBytes64 (s.getD 20 0#64)) :
    (stack.drop base).take 168 = keccakExtractRate 21 s := by
  refine slice168_eq_keccakExtractRate fun i hi => ?_
  by_cases h20i : i = 20
  · subst h20i; simpa using h20
  · have hpair := h16 (i / 2) (by omega)
    have hL8 : (leBytes64 (s.getD (2 * (i / 2)) 0#64)).length = 8 := by simp [leBytes64]
    by_cases hEven : i % 2 = 0
    · have hOff : base + 8 * i = base + 16 * (i / 2) := by omega
      have hI : 2 * (i / 2) = i := by omega
      have hT : (stack.drop (base + 16 * (i / 2))).take 8 =
          ((stack.drop (base + 16 * (i / 2))).take 16).take 8 := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [hOff, hT, hpair, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hI]
    · have hOff : base + 8 * i = (base + 16 * (i / 2)) + 8 := by omega
      have hI : 2 * (i / 2) + 1 = i := by omega
      have hD : (stack.drop (base + 16 * (i / 2) + 8)).take 8 =
          ((stack.drop (base + 16 * (i / 2))).take 16).drop 8 := by
        rw [List.drop_take, List.drop_drop]
      rw [hOff, hD, hpair, List.drop_append, hL8, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append, hI]

private theorem slice168_of_eb {bases : Nat → BitVec 64} {eb : MlKemV5SymEngine.ExtBuf}
    {ab0 : BitVec 64} {st : List (BitVec 8)} {base : Nat} {s : KeccakState}
    (hM : eb.Matches bases (.init ab0 .full st))
    (h16 : ∀ k < 10, ∃ v : BitVec 128,
      MlKemV5SymEngine.lookupSlot (base + 16 * k) .w128 eb.slots = some (.val (.v128 v)) ∧
      leBytes128 v = leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64))
    (h20 : ∃ v : BitVec 64,
      MlKemV5SymEngine.lookupSlot (base + 160) .w64 eb.slots = some (.val (.int .w64 v)) ∧
      v = s.getD 20 0#64) :
    (st.drop base).take 168 = keccakExtractRate 21 s := by
  refine slice168_of_10x16_1x8 (fun k hk => ?_) ?_
  · rcases h16 k hk with ⟨v, hLk, hEq⟩
    exact (hM.get_slot128 hLk).2.trans hEq
  · rcases h20 with ⟨v, hLk, rfl⟩
    exact (hM.get_slot64 hLk).2

private theorem bufReaches_args_eq {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs₁ vs₂ : List Val} {rs : RegEnv} {m : BufMem} {raw : BufRawSem}
    (hEq : vs₁ = vs₂) (h : BufReaches pfn symAddr ab tls Stop b vs₂ rs m raw) :
    BufReaches pfn symAddr ab tls Stop b vs₁ rs m raw := hEq ▸ h

private def mkB93Sym (r : Nat) (s0' s1' : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  mkA5Sym r ++ ([22, 10, 17, 9, 20, 15, 1, 0, 23, 16, 13, 11, 19, 24, 7, 21, 12, 6, 5, 14, 18, 8].map
    fun k => .val (.v128 (dualLane s0' s1' k)))

private def mkB99Sym (r : Nat) (s0' s1' s2' : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  let v := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane s2' s2' k))
  mkA5Sym r ++ ([19, 21, 5, 2, 10, 14, 4, 8, 0, 24, 17, 11, 16, 6, 1, 20, 7, 22, 15].map v) ++
    [.val (.int .w64 (s1'.getD 20 0#64)), v 18, v 3, v 12, v 13, v 9, .val (.int .w64 (s0'.getD 20 0#64))]

private def mkB140Sym (r : Nat) (s2' : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  let v := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane s2' s2' k))
  encPfx r ++ [v 3, .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64)] ++
    ([19, 21, 10, 14, 4, 8, 0, 24, 17, 11, 16, 20, 7, 22, 15, 18, 12, 13, 9].map v)

private def refillB93Known (s0' s1' s2 : KeccakState) (c0 c1 c2 : Nat) : List EncSlot :=
  mkDualSlots s0' s1' [(2016, 2), (2128, 3), (2192, 4)] ++
  mkDualSlots s2 s2 [(1184, 22), (1664, 3), (1856, 4), (1984, 24), (1152, 21), (1648, 13), (2032, 19), (2048, 18),
    (1456, 0), (2000, 1), (1632, 2), (1584, 5), (1600, 6), (1616, 7), (1920, 8), (2080, 9), (1568, 10),
    (1728, 11), (1744, 12), (2064, 14), (1488, 15), (1712, 16), (1872, 17), (1312, 20), (2208, 23)] ++
  [ (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0))), (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1))),
    (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2))), (88, .w64, .ptr 0 2235) ]

private def packPair64 (s : KeccakState) (k : Nat) : BitVec 128 :=
  pack2x64 fun l => if l.val = 0 then s.getD (2 * k) 0#64 else s.getD (2 * k + 1) 0#64

private theorem leBytes128_packPair64 (s : KeccakState) (k : Nat) :
    leBytes128 (packPair64 s k) = leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64) :=
  leBytes128_pack2x64_le _ _

private theorem simdZip1_2d_dualLane_eq_packPair64 (s0 s1 : KeccakState) (k : Nat) :
    Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)) = packPair64 s0 k := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro l hl
  have hA := Ntt768SimdBase.pure_lane64_eq (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1))) ⟨l, hl⟩
  have hB := Ntt768SimdBase.pure_lane64_eq (packPair64 s0 k) ⟨l, hl⟩
  dsimp only at hA hB; rw [hA, hB]
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;>
    simp [Ntt768SimdBase.lane64_simdZip1_2d, packPair64, lane64_pack2x64]

private theorem simdZip2_2d_dualLane_eq_packPair64 (s0 s1 : KeccakState) (k : Nat) :
    Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)) = packPair64 s1 k := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro l hl
  have hA := Ntt768SimdBase.pure_lane64_eq (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1))) ⟨l, hl⟩
  have hB := Ntt768SimdBase.pure_lane64_eq (packPair64 s1 k) ⟨l, hl⟩
  dsimp only at hA hB; rw [hA, hB]
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;>
    simp [Ntt768SimdBase.lane64_simdZip2_2d, packPair64, lane64_pack2x64]

private def refillB99S01Entries (s0' s1' : KeccakState) : List EncSlot :=
  mkDualSlots s0' s1' [(1024, 0), (1680, 1), (2016, 2), (2128, 3), (2192, 4), (1056, 5), (1136, 6),
    (1888, 7), (1952, 8), (1968, 9), (1040, 10), (1088, 11), (1104, 12), (1696, 13), (2144, 14),
    (1824, 15), (1072, 16), (1120, 17), (1936, 18), (2096, 19), (1008, 20), (1168, 21), (2112, 22),
    (1904, 23), (2160, 24)]

private abbrev refillB99ZipOffs : List (Nat × Bool × Nat) :=
  [(1408, false, 0), (1392, false, 1), (1376, false, 2), (1360, false, 3), (1344, false, 4),
   (1328, false, 5), (1296, false, 6), (1280, false, 7), (1264, false, 8), (1248, false, 9),
   (1840, true, 0), (1808, true, 1), (1776, true, 2), (1552, true, 3), (1536, true, 4),
   (1520, true, 5), (1504, true, 6), (1472, true, 7), (1440, true, 8), (1424, true, 9)]

private def refillB99ZipRaw (s0' s1' : KeccakState) : List EncSlot :=
  refillB99ZipOffs.map fun (o, hi, k) =>
    (o, .w128, .val (.v128 (if hi then Ntt768SimdBase.simdZip2_2d (dualLane s0' s1' (2 * k)) (dualLane s0' s1' (2 * k + 1))
      else Ntt768SimdBase.simdZip1_2d (dualLane s0' s1' (2 * k)) (dualLane s0' s1' (2 * k + 1)))))

private def refillB99ZipEntries (s0' s1' : KeccakState) : List EncSlot :=
  refillB99ZipOffs.map fun (o, hi, k) => (o, .w128, .val (.v128 (packPair64 (if hi then s1' else s0') k)))

private theorem refillB99ZipRaw_eq (s0' s1' : KeccakState) :
    refillB99ZipRaw s0' s1' = refillB99ZipEntries s0' s1' := by
  simp only [refillB99ZipRaw, refillB99ZipEntries, List.map, Bool.false_eq_true, ↓reduceIte,
    simdZip1_2d_dualLane_eq_packPair64, simdZip2_2d_dualLane_eq_packPair64]

private def refillB99Known (s0' s1' s2' : KeccakState) (c0 c1 c2 : Nat) : List EncSlot :=
  [ (2000, .w128, .val (.v128 (dualLane s2' s2' 1))),
    (2208, .w128, .val (.v128 (dualLane s2' s2' 23))),
    (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0))),
    (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1))),
    (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2))),
    (88, .w64, .ptr 0 2235) ] ++
  refillB99S01Entries s0' s1' ++ refillB99ZipEntries s0' s1'

private def refillB140Known (s0' s1' s2' : KeccakState) (c0r c1r c2r : Nat) : List EncSlot :=
  [ (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0r))),
    (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1r))),
    (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2r))),
    (1600, .w128, .val (.v128 (dualLane s2' s2' 6))),
    (1584, .w128, .val (.v128 (dualLane s2' s2' 5))),
    (1632, .w128, .val (.v128 (dualLane s2' s2' 2))),
    (2000, .w128, .val (.v128 (dualLane s2' s2' 1))),
    (2208, .w128, .val (.v128 (dualLane s2' s2' 23))),
    (88, .w64, .ptr 0 2235) ] ++
  refillB99S01Entries s0' s1'

section
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
private theorem refill_b88_to_b93
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    {rho : List (BitVec 8)} {r : Nat} {s0 s1 s2 : KeccakState} {c0 c1 c2 : Nat} {stack : List (BitVec 8)}
    (hStInv : RefillStackInv (ab 0) rcPtr rho s0 s1 s2 c0 c1 c2 stack)
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st2, st2.length = 16896 →
      Phase1ConstsInv (ab 0) rho st2 →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (refillB93Known (keccakF1600 s0) (keccakF1600 s1) s2 c0 c1 c2) →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 93 (((mkB93Sym r (keccakF1600 s0) (keccakF1600 s1)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st2) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 88 ((encEval (ab 0) rcPtr (mkA88Sym r s0 s1 s2))) stack := by
  rcases hStInv with ⟨hLen0, hP1_0, hK0⟩
  rcases (⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [LoopSlotsMatchExtBuf, cfgB89, specB89, KeccakLoopCfg.ofKeccakLoopSpec, KeccakLoopCfg.inSlots, List.map]
         repeat (first | exact trivial | refine ⟨by decide, rfl, ?_⟩ | refine ⟨by decide, ?_⟩),
      by dsimp only [SlotsMatchExtBuf, refillB93Known, List.drop_succ_cons, List.drop_zero]
         repeat refine ⟨rfl, ?_⟩; trivial,
      by simp [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB89, specB89, KeccakLoopCfg.ofKeccakLoopSpec, BitVec.or_self, evalCorePureOp]⟩ :
    ∃ nextS eb1,
      encStepBr 88 (mkA88Sym r s0 s1 s2) (encBufs (ab 0) rcPtr stack rcBytes (refillKnown s0 s1 s2 c0 c1 c2)) =
        some (89, nextS, [eb1, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb1.base = ab 0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some stack ∧
      slotsDisjointClob eb1.clobbered (phase1ConstEntries rho) = true ∧
      LoopSlotsMatchExtBuf s0 s1 eb1 cfgB89.inSlots ∧
      SlotsMatchExtBuf eb1 ((refillB93Known (keccakF1600 s0) (keccakF1600 s1) s2 c0 c1 c2).drop 3) ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) s0 s1 rcPtr 0#64
          [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 256#64] cfgB89.params) with
    ⟨nextS, eb1, hSt, hEx1, hB1, hL1e, hD1, hCb1, hDisP1, hLoop89, hDrop3, hArgs89⟩
  refine encaps1_stepBr (allowAny := false) hAlign0 hLen0 hRcLen hK0 rfl hSt rfl hEx1 hB1 hL1e hD1 fun st1 hL1 hM1 => ?_
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1 hCb1 hP1_0 hDisP1
  have hSlots89 := loopSlots_of_extBuf hL1 hM1 hLoop89
  have hK1_drop3 := slotsInv_of_matchExtBuf hM1 hDrop3
  refine bufReaches_args_eq hArgs89 (bufReaches_keccak24_flat hRcLen hRcAll cfgB89 check_cfgB89 s0 s1
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 (BitVec.ofNat 64 (r + 1)), .int .w64 256#64]
    hSlots89 fun st2 hSlots89' hPres89 => ?_)
  have hL2 := hSlots89'.1
  have hP1_2 := phase1ConstsInv_of_keccak (by omega) hPres89 hP1_1 rfl
  have hK2 : SlotsInv (refillBases (ab 0) rcPtr) st2
      (refillB93Known (keccakF1600 s0) (keccakF1600 s1) s2 c0 c1 c2) :=
    slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hSlots89' (by decide) (by decide),
      slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hSlots89' (by decide) (by decide),
      slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hSlots89' (by decide) (by decide),
        slotsInv_of_keccak_pres (by omega) hPres89 hK1_drop3 rfl⟩⟩⟩
  exact hCont st2 hSlots89'.1 hP1_2 hK2

private theorem refill_b93_to_b99
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    {rho : List (BitVec 8)} {r : Nat} {s0' s1' s2 : KeccakState} {c0 c1 c2 : Nat} {st2 : List (BitVec 8)}
    (hLen2 : st2.length = 16896) (hP1_2 : Phase1ConstsInv (ab 0) rho st2)
    (hK2 : SlotsInv (refillBases (ab 0) rcPtr) st2 (refillB93Known s0' s1' s2 c0 c1 c2))
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st5, st5.length = 16896 →
      Phase1ConstsInv (ab 0) rho st5 →
      SlotsInv (refillBases (ab 0) rcPtr) st5 (refillB99Known s0' s1' (keccakF1600 s2) c0 c1 c2) →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 99 (((mkB99Sym r s0' s1' (keccakF1600 s2)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st5) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 93 ((encEval (ab 0) rcPtr (mkB93Sym r s0' s1'))) st2 := by
  let rest94 : List EncSlot :=
    [ (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0))),
      (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1))),
      (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2))),
      (88, .w64, .ptr 0 2235) ]
  rcases (⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [LoopSlotsMatchExtBuf, cfgB95, specB95, KeccakLoopCfg.ofKeccakLoopSpec, KeccakLoopCfg.inSlots, List.map]
         repeat (first | exact trivial | refine ⟨by decide, rfl, ?_⟩ | refine ⟨by decide, ?_⟩),
      by dsimp only [SlotsMatchExtBuf, refillB99S01Entries]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [SlotsMatchExtBuf, refillB99ZipRaw]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [SlotsMatchExtBuf, rest94]; repeat refine ⟨rfl, ?_⟩; trivial,
      by simp [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB95, specB95,
           KeccakLoopCfg.ofKeccakLoopSpec, truncate64_dualLane, evalCorePureOp]⟩ :
    ∃ nextS eb4,
      encRunBrChain 2 93 (mkB93Sym r s0' s1') (encBufs (ab 0) rcPtr st2 rcBytes (refillB93Known s0' s1' s2 c0 c1 c2)) =
        some (95, nextS, [eb4, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb4.base = ab 0 ∧ eb4.len = 16896 ∧ eb4.dq = .full ∧ eb4.constBytes = some st2 ∧
      slotsDisjointClob eb4.clobbered (phase1ConstEntries rho) = true ∧
      LoopSlotsMatchExtBuf s2 s2 eb4 cfgB95.inSlots ∧
      SlotsMatchExtBuf eb4 (refillB99S01Entries s0' s1') ∧
      SlotsMatchExtBuf eb4 (refillB99ZipRaw s0' s1') ∧
      SlotsMatchExtBuf eb4 rest94 ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) s2 s2 rcPtr 0#64
          [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 (BitVec.ofNat 64 (r + 1)),
           .int .w64 256#64, .int .w64 (s1'.getD 20 0#64), .int .w64 (s0'.getD 20 0#64)] cfgB95.params) with
    ⟨nextS, eb4, hCh, hEx4, hB4, hL4e, hD4, hCb4, hDisP1, hLoop95, hS01, hZip, hRest, hArgs95⟩
  refine encaps1_runBrChain (allowAny := false) 2 hAlign0 hLen2 hRcLen hK2 hCh rfl hEx4 hB4 hL4e hD4 fun st4 hL4 hM4 => ?_
  have hP1_4 := phase1ConstsInv_of_clob (by omega) hM4 hCb4 hP1_2 hDisP1
  have hSlots95 := loopSlots_of_extBuf hL4 hM4 hLoop95
  have hK4_s01 := slotsInv_of_matchExtBuf hM4 hS01
  have hK4_zip : SlotsInv (refillBases (ab 0) rcPtr) st4 (refillB99ZipEntries s0' s1') :=
    refillB99ZipRaw_eq s0' s1' ▸ slotsInv_of_matchExtBuf hM4 hZip
  have hK4_rest := slotsInv_of_matchExtBuf hM4 hRest
  refine bufReaches_args_eq hArgs95 (bufReaches_keccak24_flat hRcLen hRcAll cfgB95 check_cfgB95 s2 s2
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 (BitVec.ofNat 64 (r + 1)),
     .int .w64 256#64, .int .w64 (s1'.getD 20 0#64), .int .w64 (s0'.getD 20 0#64)]
    hSlots95 fun st5 hSlots95' hPres95 => ?_)
  have hL5 := hSlots95'.1
  have hP1_5 := phase1ConstsInv_of_keccak (by omega) hPres95 hP1_4 rfl
  have hK5 : SlotsInv (refillBases (ab 0) rcPtr) st5 (refillB99Known s0' s1' (keccakF1600 s2) c0 c1 c2) := by
    refine slotsInv_append_iff.mpr ⟨slotsInv_append_iff.mpr ⟨?_,
      slotsInv_of_keccak_pres (by omega) hPres95 hK4_s01 rfl⟩,
      slotsInv_of_keccak_pres (by omega) hPres95 hK4_zip rfl⟩
    exact slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hSlots95' (by decide) (by decide),
      slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hSlots95' (by decide) (by decide),
        slotsInv_of_keccak_pres (by omega) hPres95 hK4_rest rfl⟩⟩
  exact bufReaches_args_eq (by dsimp only [evalLoopExitArgs, cfgB95, specB95, KeccakLoopCfg.ofKeccakLoopSpec, mkB99Sym, List.map, MlKemV5SymEngine.ExtVal.eval, refillBases]; rfl) (hCont st5 hL5 hP1_5 hK5)

private theorem refill_b99_to_b140
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {st5 : List (BitVec 8)}
    (hInv0 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + extra))) c0)
    (hInv1 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + extra))) c1)
    (hInv2 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + extra))) c2)
    (hLen5 : st5.length = 16896) (hP1_5 : Phase1ConstsInv (ab 0) rho st5)
    (hK5 : SlotsInv (refillBases (ab 0) rcPtr) st5
      (refillB99Known
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0 c1 c2))
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ c0r c1r c2r st8,
      RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + (extra + 1)))) c0r →
      RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + (extra + 1)))) c1r →
      RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + (extra + 1)))) c2r →
      st8.length = 16896 →
      Phase1ConstsInv (ab 0) rho st8 →
      SlotsInv (refillBases (ab 0) rcPtr) st8
        (refillB140Known
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0r c1r c2r) →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 140 (encEval (ab 0) rcPtr (mkB140Sym r (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))))) st8) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 99
      ((mkB99Sym r
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
          (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
      rs [.init (ab 0) .full st5, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  let s0' := keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0))
  let s1' := keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1))
  let s2' := keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))
  let s2Keep : List EncSlot :=
    [ (1600, .w128, .val (.v128 (dualLane s2' s2' 6))), (1584, .w128, .val (.v128 (dualLane s2' s2' 5))),
      (1632, .w128, .val (.v128 (dualLane s2' s2' 2))), (2000, .w128, .val (.v128 (dualLane s2' s2' 1))),
      (2208, .w128, .val (.v128 (dualLane s2' s2' 23))), (88, .w64, .ptr 0 2235) ]
  let a140 := fun k => (encEval (ab 0) rcPtr (mkB140Sym r s2')).getD k (.int .w64 0#64)
  rcases (⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [SlotsMatchExtBuf, refillB99S01Entries]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [SlotsMatchExtBuf, s2Keep]; repeat refine ⟨rfl, ?_⟩; trivial,
      rfl, rfl, rfl,
      fun k hk => match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => ⟨_, rfl, leBytes128_packPair64 s0' _⟩ | _ + 10 => by omega,
      ⟨_, rfl, rfl⟩,
      fun k hk => match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => ⟨_, rfl, leBytes128_packPair64 s1' _⟩ | _ + 10 => by omega,
      ⟨_, rfl, rfl⟩,
      fun k hk => match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => ⟨_, rfl, leBytes128_simdZip1_2d_dualLane s2' s2' _ _⟩ | _ + 10 => by omega,
      ⟨_, rfl, truncate64_dualLane s2' s2' 20⟩,
      by simp [a140, rejRefillSArgs, mkB140Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, List.getD_eq_getElem?_getD, BitVec.or_self, evalCorePureOp]⟩ :
    ∃ nextS eb7,
      encRunBrChain 2 99 (mkB99Sym r s0' s1' s2') (encBufs (ab 0) rcPtr st5 rcBytes (refillB99Known s0' s1' s2' c0 c1 c2)) =
        some (102, nextS, [eb7, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb7.base = ab 0 ∧ eb7.len = 16896 ∧ eb7.dq = .full ∧ eb7.constBytes = some st5 ∧
      slotsDisjointClob eb7.clobbered (phase1ConstEntries rho) = true ∧
      SlotsMatchExtBuf eb7 (refillB99S01Entries s0' s1') ∧ SlotsMatchExtBuf eb7 s2Keep ∧
      MlKemV5SymEngine.lookupSlot 12480 .w64 eb7.slots = some (.val (.int .w64 (BitVec.ofNat 64 c0))) ∧
      MlKemV5SymEngine.lookupSlot 12488 .w64 eb7.slots = some (.val (.int .w64 (BitVec.ofNat 64 c1))) ∧
      MlKemV5SymEngine.lookupSlot 12496 .w64 eb7.slots = some (.val (.int .w64 (BitVec.ofNat 64 c2))) ∧
      (∀ k < 10, ∃ v : BitVec 128, MlKemV5SymEngine.lookupSlot (14016 + 16 * k) .w128 eb7.slots = some (.val (.v128 v)) ∧
        leBytes128 v = leBytes64 (s0'.getD (2 * k) 0#64) ++ leBytes64 (s0'.getD (2 * k + 1) 0#64)) ∧
      (∃ v : BitVec 64, MlKemV5SymEngine.lookupSlot 14176 .w64 eb7.slots = some (.val (.int .w64 v)) ∧ v = s0'.getD 20 0#64) ∧
      (∀ k < 10, ∃ v : BitVec 128, MlKemV5SymEngine.lookupSlot (14184 + 16 * k) .w128 eb7.slots = some (.val (.v128 v)) ∧
        leBytes128 v = leBytes64 (s1'.getD (2 * k) 0#64) ++ leBytes64 (s1'.getD (2 * k + 1) 0#64)) ∧
      (∃ v : BitVec 64, MlKemV5SymEngine.lookupSlot 14344 .w64 eb7.slots = some (.val (.int .w64 v)) ∧ v = s1'.getD 20 0#64) ∧
      (∀ k < 10, ∃ v : BitVec 128, MlKemV5SymEngine.lookupSlot (14352 + 16 * k) .w128 eb7.slots = some (.val (.v128 v)) ∧
        leBytes128 v = leBytes64 (s2'.getD (2 * k) 0#64) ++ leBytes64 (s2'.getD (2 * k + 1) 0#64)) ∧
      (∃ v : BitVec 64, MlKemV5SymEngine.lookupSlot 14512 .w64 eb7.slots = some (.val (.int .w64 v)) ∧ v = s2'.getD 20 0#64) ∧
      encEval (ab 0) rcPtr nextS = encEval (ab 0) rcPtr (rejRefillSArgs a140 0)) with
    ⟨nextS, eb7, hCh, hEx7, hB7, hL7e, hD7, hCb7, hDisP1, hS01, hS2K, hC0, hC1, hC2,
     hB0_16, hB0_20, hB1_16, hB1_20, hB2_16, hB2_20, hArgs102⟩
  refine encaps1_runBrChain (allowAny := false) 2 hAlign0 hLen5 hRcLen hK5 hCh rfl hEx7 hB7 hL7e hD7 fun st7 hL7 hM7 => ?_
  have hP1_7 := phase1ConstsInv_of_clob (by omega) hM7 hCb7 hP1_5 hDisP1
  have hK7_s01 := slotsInv_of_matchExtBuf hM7 hS01
  have hK7_s2 := slotsInv_of_matchExtBuf hM7 hS2K
  have hBlkEq : ∀ j off, (st7.drop off).take 168 = keccakExtractRate 21 (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r j))) →
      (st7.drop off).take 168 = shake128BlockAt (rowSeed rho r j) (3 + extra) := fun j off h => by
    rw [show 3 + extra = (2 + extra) + 1 by omega, ← shake128BlockAt_eq_extract_succ]
    simpa [show 2 + (extra + 1) = (2 + extra) + 1 by omega, keccakPermuteN_succ_right] using h
  refine bufReaches_args_eq hArgs102 (rejOuterRefill_ext hAlign0 hL7 hRcLen a140
    (p0 := shake128FirstBlocks (rowSeed rho r 0) (3 + extra))
    (p1 := shake128FirstBlocks (rowSeed rho r 1) (3 + extra))
    (p2 := shake128FirstBlocks (rowSeed rho r 2) (3 + extra))
    (by rw [shake128FirstBlocks_length]; omega) (by rw [shake128FirstBlocks_length]; omega) (by rw [shake128FirstBlocks_length]; omega)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (clampedCntInv_to_raw hInv0) (clampedCntInv_to_raw hInv1) (clampedCntInv_to_raw hInv2)
    (hM7.get_slot64 hC0).2 (hM7.get_slot64 hC1).2 (hM7.get_slot64 hC2).2
    (hBlkEq 0 14016 (slice168_of_eb hM7 hB0_16 hB0_20))
    (hBlkEq 1 14184 (slice168_of_eb hM7 hB1_16 hB1_20))
    (hBlkEq 2 14352 (slice168_of_eb hM7 hB2_16 hB2_20))
    fun c0r c1r c2r st8 hR0 hR1 hR2 hL8 hC0_8 hC1_8 hC2_8 hPres8 => ?_)
  have hP1_8 := phase1ConstsInv_mono (by omega) hP1_7 fun off n hLe => hPres8 off n (Or.inl (by omega)) (Or.inl (by omega))
  have hPres4304 : ∀ off n, off + n ≤ 4304 → (st8.drop off).take n = (st7.drop off).take n :=
    fun off n hLe => hPres8 off n (Or.inl hLe) (Or.inl (by omega))
  have hK8 : SlotsInv (refillBases (ab 0) rcPtr) st8 (refillB140Known s0' s1' s2' c0r c1r c2r) :=
    slotsInv_append_iff.mpr ⟨slotsInv_cons_iff.mpr ⟨slotsInv_w64_of_bytes (by omega) hC0_8,
      slotsInv_cons_iff.mpr ⟨slotsInv_w64_of_bytes (by omega) hC1_8,
      slotsInv_cons_iff.mpr ⟨slotsInv_w64_of_bytes (by omega) hC2_8, slotsInv_of_pres_le (by omega) hPres4304 hK7_s2 rfl⟩⟩⟩,
      slotsInv_of_pres_le (by omega) hPres4304 hK7_s01 rfl⟩
  have hRSucc : ∀ {j cr}, RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r j) (3 + extra) ++ shake128BlockAt (rowSeed rho r j) (3 + extra))) cr →
      RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r j) (3 + (extra + 1)))) cr := fun h => by
    rw [show 3 + (extra + 1) = (3 + extra) + 1 by omega, shake128FirstBlocks_succ]; exact h
  exact bufReaches_args_eq (by simp [a140, s2', rejRefillExitSArgs, mkB140Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, List.getD_eq_getElem?_getD])
    (hCont c0r c1r c2r st8 (hRSucc hR0) (hRSucc hR1) (hRSucc hR2) hL8 hP1_8 hK8)


private def EncExitTail (ab0 rcPtr : BitVec 64) (rcBytes st : List (BitVec 8))
    (bid1 bidFail r c0r c1r : Nat) (s0' s1' s2' : KeccakState)
    (eS : List MlKemV5SymEngine.ExtVal) (inSlots : List EncSlot) : Prop :=
  ∃ cv1 tS1 eS1 eb1 cv2 tS2 eS2 eb2 nextS eb3,
    encStepCondBr bid1 eS (encBufs ab0 rcPtr st rcBytes inSlots) = some (cv1, 87, tS1, bidFail, eS1, [eb1, encRcBuf rcPtr rcBytes]) ∧
    MlKemV5SymEngine.extEnvAllExact tS1 = true ∧ MlKemV5SymEngine.extEnvAllExact eS1 = true ∧ MlKemV5SymEngine.extValIsExact cv1 = true ∧
    eb1.base = ab0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some st ∧ eb1.clobbered = [] ∧
    cv1.eval (refillBases ab0 rcPtr) = .bool (decide (256 ≤ c1r)) ∧
    encStepCondBr 87 tS1 (encBufs ab0 rcPtr st rcBytes) = some (cv2, 5, tS2, 88, eS2, [eb2, encRcBuf rcPtr rcBytes]) ∧
    MlKemV5SymEngine.extEnvAllExact tS2 = true ∧ MlKemV5SymEngine.extEnvAllExact eS2 = true ∧ MlKemV5SymEngine.extValIsExact cv2 = true ∧
    eb2.base = ab0 ∧ eb2.len = 16896 ∧ eb2.dq = .full ∧ eb2.constBytes = some st ∧ eb2.clobbered = [] ∧
    tS2 = mkA5Sym r ∧ encEval ab0 rcPtr eS2 = encEval ab0 rcPtr (mkA88Sym r s0' s1' s2') ∧
    cv2.eval (refillBases ab0 rcPtr) = .bool (decide (256 ≤ c0r)) ∧
    encStepBr bidFail eS1 (encBufs ab0 rcPtr st rcBytes) = some (88, nextS, [eb3, encRcBuf rcPtr rcBytes]) ∧
    MlKemV5SymEngine.extEnvAllExact nextS = true ∧
    eb3.base = ab0 ∧ eb3.len = 16896 ∧ eb3.dq = .full ∧ eb3.constBytes = some st ∧ eb3.clobbered = [] ∧
    encEval ab0 rcPtr nextS = encEval ab0 rcPtr (mkA88Sym r s0' s1' s2')

private theorem encaps1_exit_c1_c0
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes st : List (BitVec 8)} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bid1 bidFail r c0r c1r : Nat} {s0' s1' s2' : KeccakState}
    {eS : List MlKemV5SymEngine.ExtVal} {inSlots : List EncSlot}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hLen : st.length = 16896) (hRcLen : rcBytes.length = 192)
    (hIn : SlotsInv (refillBases (ab 0) rcPtr) st inSlots) (hExE : MlKemV5SymEngine.extEnvAllExact eS = true)
    (hBlk1 : mlkemV5Encaps1_l1.blocks[bid1]? = some (mlkemV5Encaps1_l1.blocks.getD bid1 ⟨[], [], .unreachable⟩))
    (hBlkFail : mlkemV5Encaps1_l1.blocks[bidFail]? = some (mlkemV5Encaps1_l1.blocks.getD bidFail ⟨[], [], .unreachable⟩))
    (hChain : EncExitTail (ab 0) rcPtr rcBytes st bid1 bidFail r c0r c1r s0' s1' s2' eS inSlots)
    (hLoop : (c0r < 256 ∨ c1r < 256) → EncReach symAddr ab tls rcPtr rcBytes Stop rs 88 (encEval (ab 0) rcPtr (mkA88Sym r s0' s1' s2')) st)
    (hDone : 256 ≤ c0r → 256 ≤ c1r → EncReach symAddr ab tls rcPtr rcBytes Stop rs 5 (encEval (ab 0) rcPtr (mkA5Sym r)) st) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs bid1 (encEval (ab 0) rcPtr eS) st := by
  rcases hChain with ⟨cv1, tS1, eS1, eb1, cv2, tS2, eS2, eb2, nextS, eb3,
    hSt1, hExT1, hExE1, hCEx1, hB1, hL1e, hD1, hCb1, hCl1, hCond1,
    hSt87, hExT2, hExE2, hCEx2, hB2, hL2e, hD2, hCb2, hCl2, hTS2, hES2, hCond87,
    hStF, hEx3, hB3, hL3e, hD3, hCb3, hCl3, hNS⟩
  refine encaps1_stepCondBr (allowAny := false) (cond := decide (256 ≤ c1r)) hAlign0 hLen hRcLen hIn hBlk1
    hSt1 hExE hExT1 hExE1 hCEx1 hCond1 hB1 hL1e hD1 fun st1 _ hM1 => ?_
  have hEq1 := extBuf_unchanged_eq hM1 hCb1 (by omega) hCl1; rw [hB1, hD1] at hEq1; cases hEq1
  by_cases hc1 : 256 ≤ c1r
  · simp only [hc1, decide_true, ↓reduceIte]
    refine encaps1_stepCondBr (allowAny := false) (cond := decide (256 ≤ c0r)) hAlign0 hLen hRcLen slotsInv_nil rfl
      hSt87 hExT1 hExT2 hExE2 hCEx2 hCond87 hB2 hL2e hD2 fun st2 _ hM2 => ?_
    have hEq2 := extBuf_unchanged_eq hM2 hCb2 (by omega) hCl2; rw [hB2, hD2] at hEq2; cases hEq2
    by_cases hc0 : 256 ≤ c0r
    · simp only [hc0, decide_true, ↓reduceIte, hTS2]; exact hDone hc0 hc1
    · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [encEval] at hES2; rw [hES2]; exact hLoop (Or.inl (by omega))
  · simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine encaps1_stepBr (allowAny := false) hAlign0 hLen hRcLen slotsInv_nil hBlkFail hStF hExE1 hEx3 hB3 hL3e hD3 fun st2 _ hM2 => ?_
    have hEq2 := extBuf_unchanged_eq hM2 hCb3 (by omega) hCl3; rw [hB3, hD3] at hEq2; cases hEq2
    dsimp only [encEval] at hNS; rw [hNS]; exact hLoop (Or.inr (by omega))

private theorem refill_b140_to_exit
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    {rho : List (BitVec 8)} {r extra c0r c1r c2r : Nat} {st8 : List (BitVec 8)}
    (hR0 : RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + (extra + 1)))) c0r)
    (hR1 : RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + (extra + 1)))) c1r)
    (hR2 : RawCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + (extra + 1)))) c2r)
    (hLen8 : st8.length = 16896) (hP1_8 : Phase1ConstsInv (ab 0) rho st8)
    (hK8 : SlotsInv (refillBases (ab 0) rcPtr) st8
      (refillB140Known
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0r c1r c2r))
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hLoop : ∀ c0' c1' c2' stack',
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + (extra + 1)))) c0' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + (extra + 1)))) c1' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + (extra + 1)))) c2' →
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))
        c0' c1' c2' stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((mkA88Sym r
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem)
    (hDone : ∀ stack',
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + (extra + 1)))).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + (extra + 1)))).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + (extra + 1)))).length →
      stack'.length = 16896 →
      Phase1ConstsInv (ab 0) rho stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        (encEval (ab 0) rcPtr (mkA5Sym r))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 140 (encEval (ab 0) rcPtr (mkB140Sym r (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))))) st8 := by
  let s0' := keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0))
  let s1' := keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1))
  let s2' := keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))
  have hc0Bound : c0r < 2 ^ 63 := by have := hR0.1; omega
  have hc1Bound : c1r < 2 ^ 63 := by have := hR1.1; omega
  have hc2Bound : c2r < 2 ^ 63 := by have := hR2.1; omega
  have hCl0 := rawCntInv_clamp hR0; have hCl1 := rawCntInv_clamp hR1; have hCl2 := rawCntInv_clamp hR2
  have ⟨cv, tS, eS, eb9, hSt140, hExT, hExE, hCEx, hB9, hL9e, hD9, hCb9, hDisP1, hSp9,
      hLk0, hLk1, hLk2, hTS, hCond140, hAfter⟩ :
    ∃ cv tS eS eb9,
      encStepCondBr 140 (mkB140Sym r s2') (encBufs (ab 0) rcPtr st8 rcBytes (refillB140Known s0' s1' s2' c0r c1r c2r)) =
        some (cv, 88, tS, 141, eS,
          [eb9, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact tS = true ∧ MlKemV5SymEngine.extEnvAllExact eS = true ∧
      MlKemV5SymEngine.extValIsExact cv = true ∧
      eb9.base = ab 0 ∧ eb9.len = 16896 ∧ eb9.dq = .full ∧ eb9.constBytes = some st8 ∧
      slotsDisjointClob eb9.clobbered (phase1ConstEntries rho) = true ∧
      SlotsMatchExtBuf eb9 (refillSpongeEntries s0' s1' s2') ∧
      MlKemV5SymEngine.lookupSlot 12480 .w64 eb9.slots = some (.val (.int .w64 (BitVec.ofNat 64 (min 256 c0r)))) ∧
      MlKemV5SymEngine.lookupSlot 12488 .w64 eb9.slots = some (.val (.int .w64 (BitVec.ofNat 64 (min 256 c1r)))) ∧
      MlKemV5SymEngine.lookupSlot 12496 .w64 eb9.slots = some (.val (.int .w64 (BitVec.ofNat 64 (min 256 c2r)))) ∧
      encEval (ab 0) rcPtr tS = encEval (ab 0) rcPtr (mkA88Sym r s0' s1' s2') ∧
      cv.eval (refillBases (ab 0) rcPtr) = .bool (decide (c2r < 256)) ∧
      (∀ st9 : List (BitVec 8), EncExitTail (ab 0) rcPtr rcBytes st9 141 142 r c0r c1r s0' s1' s2' eS []) := by
    let b140 := mlkemV5Encaps1_l1.blocks.getD 140 ⟨[], [], .unreachable⟩
    let ebs0 : List MlKemV5SymEngine.ExtBuf :=
      encBufs (ab 0) rcPtr st8 rcBytes (refillB140Known s0' s1' s2' c0r c1r c2r)
    have hOps := stepExtOpsFast_clamp3
      (ecfg := { align0 := true, allowAny := false }) (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
      (ops := b140.ops) (ops1 := b140.ops.take 95) (ops2 := (b140.ops.drop 95).take 16)
      (ops3 := (b140.ops.drop 111).take 2) (ops4 := b140.ops.drop 113)
      (s0 := (mkB140Sym r s2').reverse) (eb0 := ebs0)
      (i0 := 62) (v0 := .val (.int .w64 (BitVec.ofNat 64 (min 256 c0r))))
      (i1 := 63) (v1 := .val (.int .w64 (BitVec.ofNat 64 (min 256 c1r))))
      (i2 := 11) (v2 := .val (.int .w64 (BitVec.ofNat 64 (min 256 c2r))))
      rfl rfl (by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; rw [eval_select_clamp c0r hc0Bound])
      rfl (by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.set]; rw [eval_select_clamp c1r hc1Bound])
      rfl (by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.set]; rw [eval_select_clamp c2r hc2Bound]) rfl
    have hSt := stepExtCondBr_of_ops (blk := b140) (sargs := mkB140Sym r s2') (ebufs := ebs0) rfl hOps rfl
    refine ⟨_, _, _, _, hSt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_, fun st9 => ?_⟩
    · exact slotsMatchExtBuf_of_list rfl (by dsimp only [SlotsMatchList, refillSpongeEntries]; repeat refine ⟨rfl, ?_⟩; trivial)
    · simp [mkA88Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, BitVec.or_self]
    · change Val.bool (!evalCmpPred .uge .w64 (BitVec.ofNat 64 c2r) 256#64) = .bool (decide (c2r < 256))
      rw [evalCmpPred_lt256 c2r hc2Bound]
    · refine ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · change Val.bool (evalCmpPred .uge .w64 (BitVec.ofNat 64 c1r) 256#64) = .bool (decide (256 ≤ c1r))
        rw [evalCmpPred_ge256 c1r hc1Bound]
      · simp [mkA88Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, BitVec.or_self]
      · change Val.bool (evalCmpPred .uge .w64 (BitVec.ofNat 64 c0r) 0xff#64 &&
          !(evalCmpPred .eq .w64 (evalBinOp .sub .w64 (BitVec.ofNat 64 c0r) 0xff#64) 0#64)) = .bool (decide (256 ≤ c0r))
        rw [evalCmpPred_gt255 c0r hc0Bound]
      · simp [mkA88Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, BitVec.or_self]
  refine encaps1_stepCondBr (allowAny := false) (cond := decide (c2r < 256)) hAlign0 hLen8 hRcLen hK8 rfl hSt140
    rfl hExT hExE hCEx hCond140 hB9 hL9e hD9 fun st9 hL9 hM9 => ?_
  have hP1_9 := phase1ConstsInv_of_clob (by omega) hM9 hCb9 hP1_8 hDisP1
  have hRefillInv9 : RefillStackInv (ab 0) rcPtr rho s0' s1' s2' (min 256 c0r) (min 256 c1r) (min 256 c2r) st9 :=
    ⟨hL9, hP1_9, slotsInv_append_iff.mpr ⟨slotsInv_of_matchExtBuf hM9 hSp9,
      slotsInv_cons_iff.mpr ⟨hM9.get_slot hLk0,
      slotsInv_cons_iff.mpr ⟨hM9.get_slot hLk1,
      slotsInv_cons_iff.mpr ⟨hM9.get_slot hLk2,
      slotsInv_cons_iff.mpr ⟨phase1ConstsInv_to_refillBases hP1_9 88 .w64 (.ptr 0 2235) (by simp [phase1ConstEntries]), slotsInv_nil⟩⟩⟩⟩⟩⟩
  by_cases hc2 : c2r < 256
  · simp only [hc2, decide_true, ↓reduceIte, hTS]
    exact hLoop (min 256 c0r) (min 256 c1r) (min 256 c2r) st9 hCl0 hCl1 hCl2 (Or.inr (Or.inr (by omega))) hRefillInv9
  · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact encaps1_exit_c1_c0 hAlign0 hL9 hRcLen slotsInv_nil hExE rfl rfl (hAfter st9)
      (fun hLt => hLoop (min 256 c0r) (min 256 c1r) (min 256 c2r) st9 hCl0 hCl1 hCl2 (by rcases hLt with h | h <;> omega) hRefillInv9)
      (fun hc0 hc1 => hDone st9 (by unfold ClampedCntInv at hCl0; omega) (by unfold ClampedCntInv at hCl1; omega)
        (by unfold ClampedCntInv at hCl2; omega) hL9 hP1_9)
end

/-- One full iteration of the SampleNTT refill loop (`b88 → b89 → b93 → b94 → b95 → b99 → b100 →
    b102 → b140 → (b88 | b5)`). -/
private theorem refill_iter_buf_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    {rho : List (BitVec 8)} {r extra : Nat} (_hr : r < 3) {c0 c1 c2 : Nat} {stack : List (BitVec 8)}
    (hInv0 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + extra))) c0)
    (hInv1 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + extra))) c1)
    (hInv2 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + extra))) c2)
    (hStInv : RefillStackInv (ab 0) rcPtr rho
      (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
      (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
      (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))
      c0 c1 c2 stack)
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hLoop : ∀ c0' c1' c2' stack',
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + (extra + 1)))) c0' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + (extra + 1)))) c1' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + (extra + 1)))) c2' →
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))
        c0' c1' c2' stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((mkA88Sym r
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem)
    (hDone : ∀ stack',
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + (extra + 1)))).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + (extra + 1)))).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + (extra + 1)))).length →
      stack'.length = 16896 →
      Phase1ConstsInv (ab 0) rho stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        (encEval (ab 0) rcPtr (mkA5Sym r))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
      ((mkA88Sym r
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
          (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  have hS0' : keccakF1600 (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0))) =
      keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)) :=
    (keccakPermuteN_succ_right _ _).symm
  have hS1' : keccakF1600 (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1))) =
      keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)) :=
    (keccakPermuteN_succ_right _ _).symm
  have hS2' : keccakF1600 (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) =
      keccakPermuteN (2 + (extra + 1)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) :=
    (keccakPermuteN_succ_right _ _).symm
  refine refill_b88_to_b93 hAlign0 hRcLen hRcAll hStInv fun st2 hLen2 hP1_2 hK2 => ?_
  refine refill_b93_to_b99 hAlign0 hRcLen hRcAll hLen2 hP1_2 hK2 fun st5 hLen5 hP1_5 hK5 => ?_
  rw [hS0', hS1', hS2'] at hK5 ⊢
  refine refill_b99_to_b140 hAlign0 hRcLen hInv0 hInv1 hInv2 hLen5 hP1_5 hK5
    fun c0r c1r c2r st8 hR0 hR1 hR2 hLen8 hP1_8 hK8 => ?_
  exact refill_b140_to_exit hAlign0 hRcLen hR0 hR1 hR2 hLen8 hP1_8 hK8 hLoop hDone

private theorem bufReaches_peel_ne {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem} {raw : BufRawSem}
    (hNoStop : ¬ Stop (.jump b vs rs) m)
    (hNoRet : ∀ vals nrs m', ¬ Stop (.ret vals nrs) m')
    (h : BufReaches pfn symAddr ab tls Stop b vs rs m raw) :
    BufFuncMReaches m (evalPromotedBlockStep pfn symAddr ab tls b vs rs)
      (fun out m₁ => match out with
        | .ret _ _ => False
        | .jump nb nvs nrs => BufReaches pfn symAddr ab tls Stop nb nvs nrs m₁ raw) raw := by
  cases h with
  | done _ _ _ _ hS => exact absurd hS hNoStop
  | stepMid _ _ _ _ Mid hStep hR hJ =>
    exact ProofLib.Core.V5.BufFuncMReaches.mono hStep fun out m₁ hM => by
      cases out with
      | ret vals nrs => exact hNoRet vals nrs m₁ (hR vals nrs m₁ hM)
      | jump nb nvs nrs => exact hJ nb nvs nrs m₁ hM

/-- Coinductive divergence of the SampleNTT refill loop at `b88` when `¬ RowTerm3 rho r`. -/
private theorem refill_diverge_wpBlockPartial
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rcPtr : BitVec 64} {rcBytes : List (BitVec 8)} {F : SepProp}
    (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    {rho : List (BitVec 8)} {r : Nat} (_hr : r < 3) (hDiv : ¬ RowTerm3 rho r)
    {extra c0 c1 c2 : Nat} {stack : List (BitVec 8)}
    (hInv0 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + extra))) c0)
    (hInv1 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + extra))) c1)
    (hInv2 : ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + extra))) c2)
    (hStInv : RefillStackInv (ab 0) rcPtr rho
      (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
      (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
      (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))
      c0 c1 c2 stack) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 88
        ((mkA88Sym r
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr))) := by
  let s (j ex : Nat) := keccakPermuteN (2 + ex) (keccakAbsorb 21 0x1f#8 (rowSeed rho r j))
  let Inv : List Val → BufMem → Prop := fun vs m =>
    ∃ (ex c0' c1' c2' : Nat) (st : List (BitVec 8)),
      m = [.init (ab 0) .full st, .init rcPtr .discarded rcBytes] ∧
      vs = encEval (ab 0) rcPtr (mkA88Sym r (s 0 ex) (s 1 ex) (s 2 ex)) ∧
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + ex))) c0' ∧
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + ex))) c1' ∧
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + ex))) c2' ∧
      RefillStackInv (ab 0) rcPtr rho (s 0 ex) (s 1 ex) (s 2 ex) c0' c1' c2' st
  rw [encBufMem_eq]
  refine wpBlockPartial_coind_bufLoop (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (fn := mlkemV5Encaps1_l1) (post := post) (tailPost := tailPost) (hdrBid := 88) (F := F) Inv
    (fun vs m hI => by
      rcases hI with ⟨ex, c0', c1', c2', st, rfl, rfl, hI0, hI1, hI2, hSI⟩
      have hSucc : ∀ j, keccakF1600 (s j ex) = s j (ex + 1) := fun j => (keccakPermuteN_succ_right _ _).symm
      let Stop93 : StepOutcome → BufMem → Prop := fun out m' =>
        ∃ st2, m' = [.init (ab 0) .full st2, .init rcPtr .discarded rcBytes] ∧ st2.length = 16896 ∧
          Phase1ConstsInv (ab 0) rho st2 ∧ SlotsInv (refillBases (ab 0) rcPtr) st2 (refillB93Known (s 0 (ex + 1)) (s 1 (ex + 1)) (s 2 ex) c0' c1' c2') ∧
          out = .jump 93 (encEval (ab 0) rcPtr (mkB93Sym r (s 0 (ex + 1)) (s 1 (ex + 1)))) []
      have hPeel := bufReaches_peel_ne (by rintro ⟨_, _, _, _, _, hO⟩; cases hO) (by intro _ _ _ ⟨_, _, _, _, _, hO⟩; cases hO)
        (refill_b88_to_b93 (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase) (rcPtr := rcPtr) (rcBytes := rcBytes)
          (Stop := Stop93) (rs := []) hAlign0 hRcLen hRcAll hSI fun st2 hLen2 hP1_2 hK2 =>
            ProofLib.Core.V5.BufReachesAux.done _ _ _ _ ⟨st2, rfl, hLen2, hP1_2, by rw [← hSucc 0, ← hSucc 1]; exact hK2, by rw [← hSucc 0, ← hSucc 1]⟩)
      refine ProofLib.Core.V5.BufFuncMReaches.mono hPeel fun out m₁ hOut => ?_
      cases out with
      | ret _ _ => exact hOut
      | jump nb nvs nrs =>
        refine bufReaches_bind hOut (fun _ _ _ ⟨_, _, _, _, _, hO⟩ => by cases hO) fun nb' nvs' nrs' m₂ ⟨st2, hM2, hLen2, hP1_2, hK2, hO⟩ => ?_
        cases hO; subst hM2
        refine refill_b93_to_b99 hAlign0 hRcLen hRcAll hLen2 hP1_2 hK2 fun st5 hLen5 hP1_5 hK5 => ?_
        rw [hSucc 2] at hK5 ⊢
        refine refill_b99_to_b140 hAlign0 hRcLen hI0 hI1 hI2 hLen5 hP1_5 hK5 fun c0r c1r c2r st8 hR0 hR1 hR2 hLen8 hP1_8 hK8 =>
          refill_b140_to_exit hAlign0 hRcLen hR0 hR1 hR2 hLen8 hP1_8 hK8
            (fun c0'' c1'' c2'' st' hI0' hI1' hI2' _ hSI' =>
              ProofLib.Core.V5.BufReachesAux.done _ _ _ _ ⟨rfl, ⟨ex + 1, c0'', c1'', c2'', st', rfl, rfl, hI0', hI1', hI2', hSI'⟩⟩)
            (fun _ hGe0 hGe1 hGe2 _ _ => by
              exfalso; have hLt := not_rowTerm3_some_lt256 hDiv (ex + 1)
              rw [show ex + 1 + 3 = 3 + (ex + 1) by omega] at hLt; rcases hLt with hL0 | hL1 | hL2 <;> omega))
    ⟨extra, c0, c1, c2, stack, rfl, rfl, hInv0, hInv1, hInv2, hStInv⟩

/-- Finite termination of the SampleNTT refill loop at `b88` when `RowTerm3 rho r` (reaches `b5`). -/
private theorem refill_term_buf_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    {rho : List (BitVec 8)} {r : Nat} (hr : r < 3) (hTerm : RowTerm3 rho r)
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hDone : ∀ stack', stack'.length = 16896 → Phase1ConstsInv (ab 0) rho stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        (encEval (ab 0) rcPtr (mkA5Sym r))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    ∀ {extra c0 c1 c2 : Nat} {stack : List (BitVec 8)},
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + extra))) c0 →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + extra))) c1 →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + extra))) c2 →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))
        c0 c1 c2 stack →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((mkA88Sym r
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  rcases rowTerm3_maxExtra hTerm with ⟨W, hW⟩
  have hW0 := hW 0 (by omega); have hW1 := hW 1 (by omega); have hW2 := hW 2 (by omega)
  have hExhaust : ∀ (extra : Nat) {c0 c1 c2 : Nat} {stack : List (BitVec 8)}, W ≤ extra →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + extra))) c0 →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + extra))) c1 →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + extra))) c2 →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0 c1 c2 stack →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((mkA88Sym r
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem :=
    fun extra {_ _ _ _} hGe hI0 hI1 hI2 hSI =>
      refill_iter_buf_sound hAlign0 hRcLen hRcAll hr hI0 hI1 hI2 hSI
        (fun _ _ _ _ hI0' hI1' hI2' hAny _ => by
          have hM0 := parseRej12Candidates_shake128_mono (seed34 := rowSeed rho r 0) (show W + 3 ≤ 3 + (extra + 1) by omega)
          have hM1 := parseRej12Candidates_shake128_mono (seed34 := rowSeed rho r 1) (show W + 3 ≤ 3 + (extra + 1) by omega)
          have hM2 := parseRej12Candidates_shake128_mono (seed34 := rowSeed rho r 2) (show W + 3 ≤ 3 + (extra + 1) by omega)
          unfold ClampedCntInv at hI0' hI1' hI2'; omega)
        (fun st' _ _ _ hL' hP1' => hDone st' hL' hP1')
  suffices hInd : ∀ rem extra c0 c1 c2 stack, extra + rem = W →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) (3 + extra))) c0 →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) (3 + extra))) c1 →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) (3 + extra))) c2 →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0 c1 c2 stack →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((mkA88Sym r
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN (2 + extra) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem by
    intro extra c0 c1 c2 stack hI0 hI1 hI2 hSI
    by_cases hLe : extra ≤ W
    · exact hInd (W - extra) extra c0 c1 c2 stack (by omega) hI0 hI1 hI2 hSI
    · exact hExhaust extra (by omega) hI0 hI1 hI2 hSI
  intro rem; induction rem with
  | zero => intro extra _ _ _ _ hSum hI0 hI1 hI2 hSI; exact hExhaust extra (by omega) hI0 hI1 hI2 hSI
  | succ rem' ih =>
    intro extra _ _ _ _ hSum hI0 hI1 hI2 hSI
    exact refill_iter_buf_sound hAlign0 hRcLen hRcAll hr hI0 hI1 hI2 hSI
      (fun c0' c1' c2' st' hI0' hI1' hI2' _ hSI' => ih (extra + 1) c0' c1' c2' st' (by omega) hI0' hI1' hI2' hSI')
      (fun st' _ _ _ hL' hP1' => hDone st' hL' hP1')

/-! ## Section 7: Row Initialization (`b8 → b83 → b88/b5`), Row Epilogue (`b5 → b8`), & Row Driver -/

private def rowSeedInitState (rho : List (BitVec 8)) (r j : Nat) : KeccakState :=
  #[ word64OfBytesLE rho 0, word64OfBytesLE rho 8, word64OfBytesLE rho 16, word64OfBytesLE rho 24,
     BitVec.ofNat 64 r ||| (BitVec.ofNat 64 j <<< 8) ||| (0x1f#64 <<< 16),
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0x8000000000000000#64, 0#64, 0#64, 0#64, 0#64 ]

private theorem keccakF1600_rowSeedInitState {rho : List (BitVec 8)} (hRho : 32 ≤ rho.length)
    {r j : Nat} (hr : r < 3) (hj : j < 3) :
    keccakF1600 (rowSeedInitState rho r j) = keccakAbsorb 21 0x1f#8 (rowSeed rho r j) := by
  have hLen : (rowSeed rho r j).length = 34 := by simp [rowSeed, hRho]
  let blk : List (BitVec 8) := (List.range 168).map fun k =>
    let b : BitVec 8 := if k < 34 then (rowSeed rho r j).getD k 0#8 else if k == 34 then 0x1f#8 else 0#8
    if k == 167 then b ^^^ 0x80#8 else b
  have hPad : CryptoGames.SHA3.keccakPadBlocks (8 * 21) 0x1f#8 (rowSeed rho r j) = [blk] := by
    unfold CryptoGames.SHA3.keccakPadBlocks
    simp only [show (8 * 21 : Nat) = 168 from rfl, show (168 == 0) = false from rfl, hLen, show 34 / 168 = 0 from rfl,
      show 34 % 168 = 34 from rfl, Nat.zero_mul, List.drop_zero, List.range_zero, List.map_nil, List.nil_append, show 168 - 1 = 167 from rfl]; rfl
  rw [keccakAbsorb, hPad, List.foldl_cons, List.foldl_nil, CryptoGames.SHA3.keccakAbsorbBlock]
  refine congrArg keccakF1600 (Array.ext (by simp [rowSeedInitState]) fun i hi1 _ => ?_)
  have hi25 : i < 25 := by simpa [rowSeedInitState] using hi1
  simp only [Array.getElem_ofFn, keccakZeroState, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hi25, ↓reduceIte, Option.getD_some, BitVec.zero_xor]
  have hBlkGet : ∀ k < 168, blk.getD k 0#8 =
      if k < 32 then rho.getD k 0#8 else if k = 32 then BitVec.ofNat 8 r else if k = 33 then BitVec.ofNat 8 j
      else if k = 34 then 0x1f#8 else if k = 167 then 0x80#8 else 0#8 := fun k hk => by
    simp only [blk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    by_cases h32 : k < 32
    · simp only [h32, show k < 34 by omega, show (k == 167) = false by simp; omega, Bool.false_eq_true, ↓reduceIte, rowSeed]
      rw [List.getElem?_append_left (by simp [hRho]; omega), List.getElem?_take_of_lt h32]
    · by_cases e32 : k = 32
      · subst e32; simp [rowSeed, hRho]
      · by_cases e33 : k = 33
        · subst e33; simp [rowSeed, hRho]
        · by_cases e34 : k = 34
          · subst e34; simp
          · by_cases e167 : k = 167
            · subst e167; simp
            · simp [h32, e32, e33, e34, e167, show ¬ k < 34 by omega, show (k == 34) = false by simp; omega, show (k == 167) = false by simp; omega]
  have hBlkZ : ∀ k, 35 ≤ k → k < 167 → blk.getD k 0#8 = 0#8 := fun k hlo hhi => by
    rw [hBlkGet k (by omega)]; simp [show ¬ k < 32 by omega, show k ≠ 32 by omega, show k ≠ 33 by omega, show k ≠ 34 by omega, show k ≠ 167 by omega]
  have hPackHead : ∀ k < 4, packLane64 blk (8 * k) = word64OfBytesLE rho (8 * k) := fun k hk => by
    rw [LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.word64OfBytesLE_eq_packLane64]; unfold packLane64
    have hB : ∀ d < 8, blk.getD (8 * k + d) 0#8 = rho.getD (8 * k + d) 0#8 := fun d hd => by rw [hBlkGet (8 * k + d) (by omega)]; simp [show 8 * k + d < 32 by omega]
    simp only [show blk.getD (8 * k) 0#8 = rho.getD (8 * k) 0#8 by simpa using hB 0 (by omega),
      hB 1 (by omega), hB 2 (by omega), hB 3 (by omega), hB 4 (by omega), hB 5 (by omega), hB 6 (by omega), hB 7 (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ (5 ≤ i ∧ i ≤ 19) ∨ i = 20 ∨ 21 ≤ i by omega) with
    rfl | rfl | rfl | rfl | rfl | ⟨h5, h19⟩ | rfl | h21
  · simpa [rowSeedInitState] using (hPackHead 0 (by omega)).symm
  · simpa [rowSeedInitState] using (hPackHead 1 (by omega)).symm
  · simpa [rowSeedInitState] using (hPackHead 2 (by omega)).symm
  · simpa [rowSeedInitState] using (hPackHead 3 (by omega)).symm
  · simp only [show (4 : Nat) < 21 by omega, ↓reduceIte]; unfold packLane64
    simp only [show blk.getD 32 0#8 = BitVec.ofNat 8 r by rw [hBlkGet 32 (by omega)]; simp,
      show blk.getD 33 0#8 = BitVec.ofNat 8 j by rw [hBlkGet 33 (by omega)]; simp,
      show blk.getD 34 0#8 = 0x1f#8 by rw [hBlkGet 34 (by omega)]; simp,
      hBlkZ 35 (by omega) (by omega), hBlkZ 36 (by omega) (by omega), hBlkZ 37 (by omega) (by omega), hBlkZ 38 (by omega) (by omega), hBlkZ 39 (by omega) (by omega)]
    change (BitVec.ofNat 64 r ||| (BitVec.ofNat 64 j <<< 8) ||| (0x1f#64 <<< 16)) = _
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  · simp only [show i < 21 by omega, ↓reduceIte]
    rw [show packLane64 blk (8 * i) = 0#64 by
      unfold packLane64; simp only [show blk.getD (8 * i) 0#8 = 0#8 by simpa using hBlkZ (8 * i) (by omega) (by omega),
        hBlkZ (8 * i + 1) (by omega) (by omega), hBlkZ (8 * i + 2) (by omega) (by omega), hBlkZ (8 * i + 3) (by omega) (by omega),
        hBlkZ (8 * i + 4) (by omega) (by omega), hBlkZ (8 * i + 5) (by omega) (by omega), hBlkZ (8 * i + 6) (by omega) (by omega), hBlkZ (8 * i + 7) (by omega) (by omega)]; decide]
    rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [show (20 : Nat) < 21 by omega, ↓reduceIte]; unfold packLane64
    simp only [hBlkZ 160 (by omega) (by omega), hBlkZ 161 (by omega) (by omega), hBlkZ 162 (by omega) (by omega), hBlkZ 163 (by omega) (by omega),
      hBlkZ 164 (by omega) (by omega), hBlkZ 165 (by omega) (by omega), hBlkZ 166 (by omega) (by omega), show blk.getD 167 0#8 = 0x80#8 by rw [hBlkGet 167 (by omega)]; simp]
    change 0x8000000000000000#64 = _; decide
  · simp only [show ¬ (i < 21) by omega, ↓reduceIte]
    rcases (show i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega) with rfl | rfl | rfl | rfl <;> rfl

private theorem dup2x64_eq_dualLane (s0 s1 : KeccakState) (k : Nat) (x : BitVec 64)
    (h0 : s0.getD k 0#64 = x) (h1 : s1.getD k 0#64 = x) :
    Ntt768SimdBase.dup2x64 x = dualLane s0 s1 k := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hA := Ntt768SimdBase.pure_lane64_eq (Ntt768SimdBase.dup2x64 x) ⟨i, hi⟩
  have hB := Ntt768SimdBase.pure_lane64_eq (dualLane s0 s1 k) ⟨i, hi⟩
  dsimp only at hA hB; rw [hA, hB]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [Ntt768SimdBase.lane64_dup2x64, lane64_dualLane_0, h0]
  · rw [Ntt768SimdBase.lane64_dup2x64, lane64_dualLane_1, h1]

private def mkB8Sym (r : Nat) : List MlKemV5SymEngine.ExtVal :=
  [ .ptr 0 16960, .ptr 1 0, .ptr 0 4304, .ptr 0 12480, .ptr 0 2488, .val (.int .w64 544#64),
    .ptr 0 14280, .ptr 0 14016, .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 14027,
    .val (.int .w64 256#64) ]

private def mkB13Sym (r : Nat) (a0 a1 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  let v := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane a0 a1 k))
  encPfx r ++ [v 0, .ptr 0 14027, .val (.int .w64 256#64)] ++
    ([17, 19, 3, 18, 11, 13, 14, 10, 23, 24, 5, 22, 6, 21, 20, 12, 16, 1, 2, 15].map v)

private abbrev mkRowSym (r : Nat) (s0 s1 : KeccakState) (lanes : List Nat) : List MlKemV5SymEngine.ExtVal :=
  encPfx r ++ [.ptr 0 14027, .val (.int .w64 256#64)] ++ lanes.map fun k => .val (.v128 (dualLane s0 s1 k))

private def mkB18Sym (r : Nat) (a2 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  mkRowSym r a2 a2 [15, 3, 14, 12, 16, 7, 9, 0, 5, 23, 24, 20, 17, 11, 21, 8, 13, 18, 19, 22, 10]

private def mkB23Sym (r : Nat) (p1_0 p1_1 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  mkRowSym r p1_0 p1_1 [10, 13, 6, 14, 11, 9, 20, 5, 22, 21, 16, 19, 7, 17, 12, 1, 2, 0, 18, 23, 24, 15]

private def mkB28Sym (r : Nat) (p2_0 p2_1 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  mkRowSym r p2_0 p2_1 [8, 2, 6, 10, 5, 22, 21, 4, 16, 18, 20, 17, 12, 3, 19, 0, 23, 24, 9, 13, 11]

private def mkB33Sym (r : Nat) (p1_2 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  mkRowSym r p1_2 p1_2 [6, 24, 21, 1, 13, 9, 20, 0, 5, 17, 19, 14, 16, 11, 2, 15, 18, 10, 12, 22, 4]

private def mkB38Sym (r : Nat) (p2_2 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  mkRowSym r p2_2 p2_2 [20, 4, 24, 21, 17, 15, 16, 14, 11, 18, 19, 12, 0, 2, 22, 9]

private def mkB45Sym (r : Nat) (p2_0 p2_1 p2_2 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  let dp201 := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane p2_0 p2_1 k))
  let dp222 := fun k => MlKemV5SymEngine.ExtVal.val (.v128 (dualLane p2_2 p2_2 k))
  encPfx r ++ [ dp222 3, .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    dp201 14, dp222 19, dp201 3, dp201 9, dp201 5, dp222 4, dp201 1, dp201 0, dp201 16,
    dp201 13, dp201 11, dp201 4, dp201 19, dp201 8, .val (.int .w64 0#64), dp222 18,
    dp201 12, dp222 13, dp201 7, dp201 18, dp201 10, .ptr 0 2235 ]

private def mkA83Sym (r : Nat) (p2_0 p2_1 p2_2 : KeccakState) : List MlKemV5SymEngine.ExtVal :=
  (mkB45Sym r p2_0 p2_1 p2_2).take 27 ++ ((mkB45Sym r p2_0 p2_1 p2_2).drop 28).take 6

private def rowA01CoreEntries (a0 a1 : KeccakState) : List EncSlot :=
  mkDualSlots a0 a1 [(768, 0), (864, 1), (928, 2), (960, 3), (1872, 4), (880, 5), (912, 6), (1536, 7),
    (1776, 8), (1808, 9), (816, 10), (896, 11), (848, 12), (976, 13), (992, 14), (784, 15), (832, 16),
    (1504, 17), (944, 18), (1552, 19), (800, 20)]

private def rowA01TmpEntries (a0 a1 : KeccakState) : List EncSlot :=
  mkDualSlots a0 a1 [(1168, 21), (2112, 22), (1904, 23), (2160, 24)]

private def rowA22CoreEntries (a2 : KeccakState) : List EncSlot :=
  mkDualSlots a2 a2 [(592, 0), (1296, 1), (2176, 2), (752, 3), (1744, 4), (624, 5), (1312, 6), (736, 7),
    (1456, 8), (1488, 9), (640, 10), (688, 11), (704, 12), (1440, 13), (1472, 14), (608, 15), (656, 16),
    (672, 17), (720, 18), (1424, 19), (576, 20)]

private def rowA22TmpEntries (a2 : KeccakState) : List EncSlot :=
  mkDualSlots a2 a2 [(1152, 21), (1184, 22), (2208, 23), (1984, 24)]

private def rowP1_01Entries (p1_0 p1_1 : KeccakState) : List EncSlot :=
  mkDualSlots p1_0 p1_1 [(416, 0), (1264, 1), (1280, 2), (1520, 3), (1856, 4), (448, 5), (480, 6), (544, 7),
    (1840, 8), (1392, 9), (432, 10), (512, 11), (528, 12), (1376, 13), (1408, 14), (464, 15), (496, 16),
    (1344, 17), (560, 18), (1360, 19), (320, 20)]

private def rowP1_22Entries (p1_2 : KeccakState) : List EncSlot :=
  mkDualSlots p1_2 p1_2 [(112, 0), (240, 1), (288, 2), (1328, 3), (1248, 4), (176, 5), (224, 6), (1712, 7),
    (1728, 8), (1232, 9), (144, 10), (208, 11), (256, 12), (1200, 13), (304, 14), (128, 15), (160, 16),
    (192, 17), (272, 18), (1216, 19), (96, 20)]

private def rowP2_22SlotEntries (p2_2 : KeccakState) : List EncSlot :=
  mkDualSlots p2_2 p2_2 [(1568, 10), (1584, 5), (1600, 6), (1616, 7), (1648, 13), (1664, 3), (1920, 8), (2000, 1), (2208, 23)]

private def rowP2_22AllEntries (p2_2 : KeccakState) : List EncSlot :=
  rowP2_22SlotEntries p2_2 ++
    mkDualSlots p2_2 p2_2 [(1312, 20), (1456, 0), (1744, 12), (2048, 18), (1152, 21), (1488, 15), (1984, 24),
      (2064, 14), (2080, 9), (1632, 2), (1184, 22), (1712, 16), (1728, 11), (1872, 17)]

private theorem dualLane_zero (s0 s1 : KeccakState) (k : Nat)
    (h0 : s0.getD k 0#64 = 0#64) (h1 : s1.getD k 0#64 = 0#64) :
    dualLane s0 s1 k = 0#128 := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi
  have hA := Ntt768SimdBase.pure_lane64_eq (dualLane s0 s1 k) ⟨i, hi⟩
  dsimp only at hA; rw [hA]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [lane64_dualLane_0, h0]; rfl
  · rw [lane64_dualLane_1, h1]; rfl

private theorem dualLane_rowSeedInitState_4 (rho : List (BitVec 8)) (r j0 j1 : Nat) :
    dualLane (rowSeedInitState rho r j0) (rowSeedInitState rho r j1) 4 =
      dualLane (rowSeedInitState [] r j0) (rowSeedInitState [] r j1) 4 := by
  simp [dualLane, rowSeedInitState]

private theorem dualLane_rowSeedInitState_20 (rho : List (BitVec 8)) (r j0 j1 : Nat) :
    dualLane (rowSeedInitState rho r j0) (rowSeedInitState rho r j1) 20 =
      dualLane (rowSeedInitState [] 0 0) (rowSeedInitState [] 0 1) 20 := by
  simp [dualLane, rowSeedInitState]

private def ZeroCntInv (stack : List (BitVec 8)) : Prop :=
  (stack.drop 12480).take 24 = List.replicate 24 0#8

private theorem zeroCntInv_of_w128_w64 {stack : List (BitVec 8)}
    (h0 : (stack.drop 12480).take 16 = leBytes128 0#128)
    (h1 : (stack.drop 12496).take 8 = leBytes64 0#64) : ZeroCntInv stack := by
  unfold ZeroCntInv
  rw [show (24 : Nat) = 16 + 8 from rfl, List.take_add, List.drop_drop, h0, h1]; decide

private theorem zeroCntInv_of_clob {bases : Nat → BitVec 64} {eb : MlKemV5SymEngine.ExtBuf}
    {ab0 : BitVec 64} {st0 st1 : List (BitVec 8)}
    (hZ : ZeroCntInv st0) (hM : eb.Matches bases (.init ab0 .full st1)) (hCb : eb.constBytes = some st0)
    (hDisj : MlKemV5SymEngine.allDisjoint eb.clobbered 12480 24 = true) : ZeroCntInv st1 := by
  unfold ZeroCntInv at hZ ⊢; rw [hM.get_untouched hCb hDisj]; exact hZ

private theorem phase1ConstsInv_of_wlog {ab0 rcPtr : BitVec 64} {rho stack : List (BitVec 8)}
    {wlog : List MlKemV5SymEngine.WriteEntry}
    (hLen : stack.length = 16896) (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hP1 : Phase1ConstsInv ab0 rho stack) (hDisj : wlogDisjointSlots wlog (phase1ConstEntries rho) = true) :
    Phase1ConstsInv ab0 rho (MlKemV5SymEngine.applyWritesRev (refillBases ab0 rcPtr) stack wlog) := by
  have hValS : MlKemV5SymEngine.wlogValid stack.length wlog = true := hLen.symm ▸ hVal
  have hLen1 := MlKemV5SymEngine.applyWritesRev_length (refillBases ab0 rcPtr) stack wlog hValS
  intro o w ev hm
  have h0 := hP1 o w ev hm
  have hD : MlKemV5SymEngine.wlogDisjoint o w.bytes wlog = true :=
    (List.all_eq_true.mp hDisj) (o, w, ev) hm
  exact ⟨by omega, by rw [MlKemV5SymEngine.applyWritesRev_disjoint (refillBases ab0 rcPtr) stack wlog hValS hD]; exact h0.2⟩

private theorem zeroCntInv_of_wlog {ab0 rcPtr : BitVec 64} {stack : List (BitVec 8)}
    {wlog : List MlKemV5SymEngine.WriteEntry}
    (hLen : stack.length = 16896) (hVal : MlKemV5SymEngine.wlogValid 16896 wlog = true)
    (hZ : ZeroCntInv stack) (hDisj : MlKemV5SymEngine.wlogDisjoint 12480 24 wlog = true) :
    ZeroCntInv (MlKemV5SymEngine.applyWritesRev (refillBases ab0 rcPtr) stack wlog) := by
  have hValS : MlKemV5SymEngine.wlogValid stack.length wlog = true := hLen.symm ▸ hVal
  unfold ZeroCntInv at hZ ⊢
  rwa [MlKemV5SymEngine.applyWritesRev_disjoint (refillBases ab0 rcPtr) stack wlog hValS hDisj]

private theorem zeroCntInv_of_keccak {kslots : List (BitVec 64 × Option Nat)}
    {st0 st1 : List (BitVec 8)} (hZ : ZeroCntInv st0)
    (hPres : ∀ off n, (∀ p ∈ kslots, off + n ≤ p.1.toNat ∨ p.1.toNat + 16 ≤ off) →
      (st1.drop off).take n = (st0.drop off).take n)
    (hDisj : kslots.all (fun p => rangeDisj 12480 24 p.1.toNat 16) = true) :
    ZeroCntInv st1 := by
  unfold ZeroCntInv at hZ ⊢
  rw [hPres 12480 24 fun p hp => (rangeDisj_iff ..).mp (List.all_eq_true.mp hDisj p hp)]
  exact hZ

private theorem zeroCntInv_elim {stack : List (BitVec 8)} (hZ : ZeroCntInv stack) :
    (stack.drop 12480).take 8 = leBytes64 0#64 ∧
    (stack.drop 12488).take 8 = leBytes64 0#64 ∧
    (stack.drop 12496).take 8 = leBytes64 0#64 := by
  unfold ZeroCntInv at hZ
  have hS : ∀ k < 3, (stack.drop (12480 + 8 * k)).take 8 = leBytes64 0#64 := fun k hk => by
    have h := congrArg (fun l => (l.drop (8 * k)).take 8) hZ
    rw [MlKemV5SymEngine.slice_of_slice (by omega)] at h
    rw [h]; match k with | 0 => decide | 1 => decide | 2 => decide | _ + 3 => omega
  exact ⟨hS 0 (by decide), hS 1 (by decide), hS 2 (by decide)⟩

section
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
/-- Stage 7a: `b8` (with `memset(4304, 0, 1632)`) → `cfgB9` → `b13`. -/
private theorem row_b8_to_b13
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rcPtr : BitVec 64} {rcBytes : List (BitVec 8)} {F : SepProp}
    (hMemset : ∀ bs : List (BitVec 8), envCtx.calls 1 1 (MlKemV5SymEngine.memsetFullV4Spec 1 bs))
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hAlign0 : (ab 0).toNat % 16 = 0)
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} (hRho : 32 ≤ rho.length) {r : Nat} (hr : r < 3)
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack)
    (hCont : ∀ st4 : List (BitVec 8),
      st4.length = 16896 → Phase1ConstsInv (ab 0) rho st4 → ZeroCntInv st4 →
      SlotsInv (refillBases (ab 0) rcPtr) st4
        [ (1536, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)) 7))),
          (1776, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)) 8))),
          (1808, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)) 9))),
          (1872, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)) 4))),
          (2176, .w128, .val (.v128 (BitVec.ofNat 128 r))) ] →
      (ptsTo (ab 0) .full st4 ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
        EncWp envCtx cfg ab onExit post tailPost 13
          ((mkB13Sym r (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0))
            (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1))).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 8
        (encEval (ab 0) rcPtr (mkB8Sym r)) := by
  let blk8 : V4Block := mlkemV5Encaps1_l1.blocks.getD 8 ⟨[], [], .unreachable⟩
  have hB8Blk : (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty).blocks[8]? =
      some (promoteBlock Mem2RegPlan.empty 8 blk8) := by
    have h0 : mlkemV5Encaps1_l1.blocks[8]? = some blk8 := rfl; simp [promoteFn, h0]
  have hOpsSplit : (promoteBlock Mem2RegPlan.empty 8 blk8).ops =
      (blk8.ops.take 17).map .orig ++ (.orig (.call 1 1 [7, 9, 5]) :: (blk8.ops.drop 18).map .orig) := by
    rw [promoteBlock_empty_ops]
    have hSp : blk8.ops = blk8.ops.take 17 ++ (.call 1 1 [7, 9, 5] :: blk8.ops.drop 18) := rfl
    conv_lhs => rw [hSp]; simp only [List.map_append, List.map_cons]
  rw [encBufMem_eq]
  refine Entails.trans ?_ (wpBlockPartial_step_funcM (blkId := 8))
  unfold evalPromotedBlockStep; rw [hB8Blk]; dsimp only; rw [hOpsSplit, ← List.map_reverse]
  rcases (⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
    ∃ e1 eb1,
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } (fun _ _ => none) encAllocaMap
        (blk8.ops.take 17) (mkB8Sym r).reverse (encBufs (ab 0) rcPtr stack rcBytes (phase1ConstEntries rho)) =
        some (e1, [eb1, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact e1 = true ∧
      eb1.base = ab 0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some stack ∧
      slotsDisjointClob eb1.clobbered (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.lookupSlot 12480 .w128 eb1.slots = some (.val (.v128 0#128)) ∧
      MlKemV5SymEngine.lookupSlot 12496 .w64 eb1.slots = some (.val (.int .w64 0#64)) ∧
      [7, 9, 5].map (MlKemV5SymEngine.extEnvGet e1) = [.ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1632#64)]) with
    ⟨e1, eb1, hSt1, hEx1, hB1, hL1e, hD1, hCb1, hDisP1_1, hZ0, hZ1w, hCallArgs⟩
  refine MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := { align0 := true }) (bases := refillBases (ab 0) rcPtr)
    (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
    (fun _ => hAlign0) (encaps1_ebufs_agree (ab 0) rcPtr _ rfl rcBytes) (fun _ _ _ h => by cases h) encAllocaMap_ok
    rfl hEx1 hSt1 (encaps1_ebufs_match hLen hRcLen (phase1ConstsInv_to_refillBases hP1)) fun m1 hM1 => ?_
  obtain ⟨c0, r1, rfl, hM1_0, hMR1⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM1
  obtain ⟨c1, r2, rfl, hM1_1, hMN1⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hMR1
  have hNil1 := MlKemV5SymEngine.extBufsMatch_nil_elim hMN1; subst hNil1
  have hC1 := extBuf_unchanged_eq hM1_1 rfl (by omega) rfl; subst hC1
  have ⟨st1, hC0, hL1, _⟩ := hM1_0; rw [hB1, hD1] at hC0; rw [hL1e] at hL1; subst hC0
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1_0 hCb1 hP1 hDisP1_1
  have hZ1 : ZeroCntInv st1 := zeroCntInv_of_w128_w64 (hM1_0.get_slot128 hZ0).2 (hM1_0.get_slot64 hZ1w).2
  simp only [evalPromotedOps]; rw [envGetList_map_extEval, hCallArgs]; simp only [List.map, MlKemV5SymEngine.ExtVal.eval, refillBases]
  rw [← encBufMem_eq]
  refine MlKemV5SymEngine.arm64WpFuncM_call_memset_stack (n := 1632) (dstOff := 4304) (ch := 0#64) (hMemset _) (by omega) (by omega) (by omega) ?_
  let st2 := updateBytes st1 4304 (List.replicate 1632 0#8)
  have hL2 : st2.length = 16896 := by rw [updateBytes_length (by rw [List.length_replicate, hL1]; decide), hL1]
  have hP1_2 : Phase1ConstsInv (ab 0) rho st2 := phase1ConstsInv_mono (by omega) hP1_1 fun off n hLe =>
    updateBytes_slice_disjoint (by rw [List.length_replicate, hL1]; decide) (Or.inl (by omega))
  have hZ2 : ZeroCntInv st2 := by
    unfold ZeroCntInv at hZ1 ⊢
    rwa [updateBytes_slice_disjoint (by rw [List.length_replicate, hL1]; decide) (Or.inr (by rw [List.length_replicate]; decide))]
  rw [encBufMem_eq, show [Val.int .w64 (ab 0 + 4304#64)].reverse ++ encEval (ab 0) rcPtr e1 =
      encEval (ab 0) rcPtr (MlKemV5SymEngine.ExtVal.ptr 0 4304 :: e1) from rfl, ← List.append_nil ((blk8.ops.drop 18).map PromotedOp.orig)]
  let z0 := rowSeedInitState rho r 0; let z1 := rowSeedInitState rho r 1
  let b9Idxs := [73, 72, 71, 70, 49, 69, 68, 67, 66, 2, 38, 64, 63, 18, 16, 32, 17, 35, 24, 23, 36, 12, 11, 42, 13, 41, 14, 27, 34, 19, 5, 29, 20]
  have ⟨e2, eb2, v1872, v2176, hSt2, hEx2, hB2, hL2e, hD2, hCb2, hDisP1_2, hDisZ2, hS1536, hS1776, hS1808, hS1872, hEq1872, hS2176, hEq2176, hArgs9⟩ :
    ∃ e2 eb2 v1872 v2176,
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } (fun _ _ => none) encAllocaMap
        (blk8.ops.drop 18) (.ptr 0 4304 :: e1) (encBufs (ab 0) rcPtr st2 rcBytes (phase1ConstEntries rho)) =
        some (e2, [eb2, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact e2 = true ∧
      eb2.base = ab 0 ∧ eb2.len = 16896 ∧ eb2.dq = .full ∧ eb2.constBytes = some st2 ∧
      slotsDisjointClob eb2.clobbered (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.allDisjoint eb2.clobbered 12480 24 = true ∧
      MlKemV5SymEngine.lookupSlot 1536 .w128 eb2.slots = some (.val (.v128 0#128)) ∧
      MlKemV5SymEngine.lookupSlot 1776 .w128 eb2.slots = some (.val (.v128 0#128)) ∧
      MlKemV5SymEngine.lookupSlot 1808 .w128 eb2.slots = some (.val (.v128 0#128)) ∧
      MlKemV5SymEngine.lookupSlot 1872 .w128 eb2.slots = some (.val (.v128 v1872)) ∧ v1872 = dualLane z0 z1 4 ∧
      MlKemV5SymEngine.lookupSlot 2176 .w128 eb2.slots = some (.val (.v128 v2176)) ∧ v2176 = BitVec.ofNat 128 r ∧
      encEval (ab 0) rcPtr (b9Idxs.map (MlKemV5SymEngine.extEnvGet e2)) =
        evalLoopParams (ab 0) z0 z1 rcPtr 0#64 [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] cfgB9.params := by
    cases hSt1
    refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> (rw [dualLane_rowSeedInitState_4]; decide)
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide
    · have hL0 := dup2x64_eq_dualLane z0 z1 0 (word64OfBytesLE rho 0) rfl rfl
      have hL1 := dup2x64_eq_dualLane z0 z1 1 (word64OfBytesLE rho 8) rfl rfl
      have hL2 := dup2x64_eq_dualLane z0 z1 2 (word64OfBytesLE rho 16) rfl rfl
      have hL3 := dup2x64_eq_dualLane z0 z1 3 (word64OfBytesLE rho 24) rfl rfl
      have hL20 : Ntt768SimdBase.simdFneg2d 0#128 = dualLane z0 z1 20 := by rw [dualLane_rowSeedInitState_20]; decide
      have hZ : ∀ k, z0.getD k 0#64 = 0#64 → z1.getD k 0#64 = 0#64 → (0#128 : BitVec 128) = dualLane z0 z1 k :=
        fun k h0 h1 => (dualLane_zero z0 z1 k h0 h1).symm
      simp only [b9Idxs, MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB9, specB9,
        KeccakLoopCfg.ofKeccakLoopSpec, kPfx, List.cons_append, List.nil_append, List.map,
        hL0, hL1, hL2, hL3, hL20, evalCorePureOp,
        ← hZ 5 rfl rfl, ← hZ 6 rfl rfl, ← hZ 10 rfl rfl, ← hZ 11 rfl rfl, ← hZ 12 rfl rfl,
        ← hZ 13 rfl rfl, ← hZ 14 rfl rfl, ← hZ 15 rfl rfl, ← hZ 16 rfl rfl, ← hZ 17 rfl rfl,
        ← hZ 18 rfl rfl, ← hZ 19 rfl rfl, ← hZ 21 rfl rfl, ← hZ 22 rfl rfl, ← hZ 23 rfl rfl, ← hZ 24 rfl rfl]; rfl
  refine MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := { align0 := true }) (bases := refillBases (ab 0) rcPtr)
    (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
    (fun _ => hAlign0) (encaps1_ebufs_agree (ab 0) rcPtr _ rfl rcBytes) (fun _ _ _ h => by cases h) encAllocaMap_ok
    (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]) hEx2 hSt2
    (encaps1_ebufs_match hL2 hRcLen (phase1ConstsInv_to_refillBases hP1_2)) fun m3 hM3 => ?_
  obtain ⟨c0, r1, rfl, hM3_0, hMR3⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM3
  obtain ⟨c1, r2, rfl, hM3_1, hMN3⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hMR3
  have hNil3 := MlKemV5SymEngine.extBufsMatch_nil_elim hMN3; subst hNil3
  have hC1 := extBuf_unchanged_eq hM3_1 rfl (by omega) rfl; subst hC1
  have ⟨st3, hC0, hL3, _⟩ := hM3_0; rw [hB2, hD2] at hC0; rw [hL2e] at hL3; subst hC0
  have hP1_3 := phase1ConstsInv_of_clob (by omega) hM3_0 hCb2 hP1_2 hDisP1_2
  have hZ3 := zeroCntInv_of_clob hZ2 hM3_0 hCb2 hDisZ2
  rw [show (promoteBlock Mem2RegPlan.empty 8 blk8).term = .br 9 b9Idxs from rfl]
  simp only [evalPromotedOps, evalPromotedTerm, ProofLib.Arm64.V5.arm64WpFuncM_ret]
  refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun _ => ?_))
  dsimp only [encEval] at hArgs9; rw [envGetList_map_extEval, hArgs9]
  have hSlots9 : LoopSlotsMatchBuf z0 z1 cfgB9.inSlots st3 := loopSlots_of_extBuf hL3 hM3_0 (by
    dsimp only [LoopSlotsMatchExtBuf, cfgB9, specB9, KeccakLoopCfg.ofKeccakLoopSpec, KeccakLoopCfg.inSlots, List.map]
    exact ⟨by decide, by decide, by rw [dualLane_zero z0 z1 7 rfl rfl]; exact hS1536, by decide,
      by decide, by rw [dualLane_zero z0 z1 8 rfl rfl]; exact hS1776, by decide, by rw [dualLane_zero z0 z1 9 rfl rfl]; exact hS1808,
      by decide, by rw [← hEq1872]; exact hS1872, by decide, by decide, by decide, by decide, trivial⟩)
  have h2176 : SlotsInv (refillBases (ab 0) rcPtr) st3 [(2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))] :=
    slotsInv_cons_iff.mpr ⟨by rw [← hEq2176]; exact hM3_0.get_slot hS2176, slotsInv_nil⟩
  have hStep9 := bufReaches_keccak24_flat (fn := mlkemV5Encaps1_l1) (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
    (rcPtr := rcPtr) (rcBytes := rcBytes) hRcLen hRcAll cfgB9 check_cfgB9 z0 z1
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64]
    (Stop := fun out m' => ∃ st4, m' = [.init (ab 0) .full st4, .init rcPtr .discarded rcBytes] ∧
      st4.length = 16896 ∧ Phase1ConstsInv (ab 0) rho st4 ∧ ZeroCntInv st4 ∧
      SlotsInv (refillBases (ab 0) rcPtr) st4
        (([(1536, 7), (1776, 8), (1808, 9), (1872, 4)].map fun p => (p.1, .w128, .val (.v128 (dualLane (keccakF1600 z0) (keccakF1600 z1) p.2)))) ++
          [(2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))]) ∧
      out = .jump 13 (encEval (ab 0) rcPtr (mkB13Sym r (keccakF1600 z0) (keccakF1600 z1))) [])
    (rs := []) hSlots9 fun st4 hSlots9' hPres9 =>
      ProofLib.Core.V5.BufReachesAux.done _ _ _ _
        ⟨st4, rfl, hSlots9'.1, phase1ConstsInv_of_keccak (hL3.trans hSlots9'.1.symm) hPres9 hP1_3 rfl, zeroCntInv_of_keccak hZ3 hPres9 rfl,
          slotsInv_append_iff.mpr ⟨slotsInv_of_loopSlots hSlots9' (by decide), slotsInv_of_keccak_pres (hL3.trans hSlots9'.1.symm) hPres9 h2176 rfl⟩, rfl⟩
  refine wpBlockPartial_of_bufReaches hStep9 (fun nb nvs nrs m' ⟨st4, hM4, hL4, hP1_4, hZ4, hK4, hOut⟩ => ?_)
    (fun _ _ _ ⟨_, _, _, _, _, _, hOut⟩ => by cases hOut)
  cases hOut; subst hM4
  rw [keccakF1600_rowSeedInitState hRho (by omega) (by omega), keccakF1600_rowSeedInitState hRho (by omega) (by omega)] at hK4 ⊢
  rw [← encBufMem_eq]; exact hCont st4 hL4 hP1_4 hZ4 hK4

/-- Stage 7b: `b13` → `cfgB14` → `b18`. -/
private theorem row_b13_to_b18
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} (hRho : 32 ≤ rho.length) {r : Nat} (hr : r < 3) {a0 a1 : KeccakState}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hK13 : SlotsInv (refillBases (ab 0) rcPtr) stack
      [ (1536, .w128, .val (.v128 (dualLane a0 a1 7))), (1776, .w128, .val (.v128 (dualLane a0 a1 8))),
        (1808, .w128, .val (.v128 (dualLane a0 a1 9))), (1872, .w128, .val (.v128 (dualLane a0 a1 4))),
        (2176, .w128, .val (.v128 (BitVec.ofNat 128 r))) ])
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st2 : List (BitVec 8),
      st2.length = 16896 → Phase1ConstsInv (ab 0) rho st2 → ZeroCntInv st2 →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA01CoreEntries a0 a1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA01TmpEntries a0 a1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2
        [ (1296, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) 1))),
          (1312, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) 6))),
          (1744, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) 4))),
          (2176, .w128, .val (.v128 (dualLane (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)) 2))) ] →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 18 (((mkB18Sym r (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st2) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 13 ((encEval (ab 0) rcPtr (mkB13Sym r a0 a1))) stack := by
  have hIn := slotsInv_append_iff.mpr ⟨phase1ConstsInv_to_refillBases hP1, hK13⟩
  let z2 := rowSeedInitState rho r 2
  rcases (⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [SlotsMatchExtBuf, rowA01CoreEntries]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [SlotsMatchExtBuf, rowA01TmpEntries]; repeat refine ⟨rfl, ?_⟩; trivial,
      rfl,
      by rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> (rw [dualLane_rowSeedInitState_4]; decide),
      by have hL0 : Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 0) = dualLane z2 z2 0 := dup2x64_eq_dualLane z2 z2 0 _ rfl rfl
         have hL1 : Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 8) = dualLane z2 z2 1 := dup2x64_eq_dualLane z2 z2 1 _ rfl rfl
         have hL2 : Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 16) = dualLane z2 z2 2 := dup2x64_eq_dualLane z2 z2 2 _ rfl rfl
         have hL3 : Ntt768SimdBase.dup2x64 (word64OfBytesLE rho 24) = dualLane z2 z2 3 := dup2x64_eq_dualLane z2 z2 3 _ rfl rfl
         have hL20 : Ntt768SimdBase.simdFneg2d 0#128 = dualLane z2 z2 20 := by rw [dualLane_rowSeedInitState_20]; decide
         have hZLane : Ntt768SimdBase.dup2x64 (lane64 ((BitVec.ofNat 128 r ^^^ word128OfBytesLE encaps1SampleRo20Bytes 0) &&&
             word128OfBytesLE encaps1SampleRo0Bytes 0 ^^^ word128OfBytesLE encaps1SampleRo20Bytes 0) 1) = 0#128 := by
           rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide
         have hZ : ∀ k, z2.getD k 0#64 = 0#64 → (0#128 : BitVec 128) = dualLane z2 z2 k := fun k hk => (dualLane_zero z2 z2 k hk hk).symm
         simp only [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB14, specB14,
           KeccakLoopCfg.ofInOut, kPfx, List.cons_append, List.nil_append, List.map, hL0, hL1, hL2, hL3, hL20, hZLane,
           ← hZ 5 rfl, ← hZ 6 rfl, ← hZ 7 rfl, ← hZ 8 rfl, ← hZ 9 rfl, ← hZ 10 rfl, ← hZ 11 rfl,
           ← hZ 12 rfl, ← hZ 13 rfl, ← hZ 14 rfl, ← hZ 15 rfl, ← hZ 16 rfl, ← hZ 17 rfl,
           ← hZ 18 rfl, ← hZ 19 rfl, ← hZ 21 rfl, ← hZ 22 rfl, ← hZ 23 rfl, ← hZ 24 rfl]; rfl⟩ :
    ∃ nextS eb1 v1744,
      encStepBr 13 (mkB13Sym r a0 a1)
        [{ base := ab 0, len := 16896,
           slots := phase1ConstEntries rho ++
             [(1536, .w128, .val (.v128 (dualLane a0 a1 7))), (1776, .w128, .val (.v128 (dualLane a0 a1 8))),
              (1808, .w128, .val (.v128 (dualLane a0 a1 9))), (1872, .w128, .val (.v128 (dualLane a0 a1 4))),
              (2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))],
           constBytes := some stack, readConst := false },
         encRcBuf rcPtr rcBytes] =
        some (14, nextS, [eb1, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb1.base = ab 0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some stack ∧
      slotsDisjointClob eb1.clobbered (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.allDisjoint eb1.clobbered 12480 24 = true ∧
      SlotsMatchExtBuf eb1 (rowA01CoreEntries a0 a1) ∧
      SlotsMatchExtBuf eb1 (rowA01TmpEntries a0 a1) ∧
      MlKemV5SymEngine.lookupSlot 1744 .w128 eb1.slots = some (.val (.v128 v1744)) ∧
      v1744 = dualLane z2 z2 4 ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) z2 z2 rcPtr 0#64 [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] cfgB14.params) with
    ⟨nextS, eb1, v1744, hSt, hEx1, hB1, hL1e, hD1, hCb1, hDisP1, hDisZ, hCore, hTmp, hS1744, hEq1744, hArgs14⟩
  refine encaps1_stepBr (allowAny := false) hAlign0 hLen hRcLen hIn rfl hSt rfl hEx1 hB1 hL1e hD1 fun st1 hL1 hM1 => ?_
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1 hCb1 hP1 hDisP1
  have hZ1 := zeroCntInv_of_clob hZ hM1 hCb1 hDisZ
  have hCore1 := slotsInv_of_matchExtBuf hM1 hCore
  have hTmp1 := slotsInv_of_matchExtBuf hM1 hTmp
  have hSlots14 : LoopSlotsMatchBuf z2 z2 cfgB14.inSlots st1 := by
    refine loopSlots_of_extBuf hL1 hM1 ?_
    dsimp only [LoopSlotsMatchExtBuf, cfgB14, KeccakLoopCfg.ofInOut, KeccakLoopCfg.inSlots, List.map]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨by decide, by rw [← hEq1744]; exact hS1744, by decide, by decide, trivial⟩⟩
  refine bufReaches_args_eq hArgs14 (bufReaches_keccak24_flat hRcLen hRcAll cfgB14 check_cfgB14 z2 z2
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] hSlots14 fun st2 hSlots14' hPres14 => ?_)
  have hA2Sl : SlotsInv (refillBases (ab 0) rcPtr) st2
      ([(1296, 1), (1312, 6), (1744, 4), (2176, 2)].map fun p => (p.1, .w128, .val (.v128 (dualLane (keccakF1600 z2) (keccakF1600 z2) p.2)))) :=
    slotsInv_of_loopSlots hSlots14' (by decide)
  have hL2 := hSlots14'.1
  rw [keccakF1600_rowSeedInitState hRho (by omega) (by omega)] at hA2Sl ⊢
  exact bufReaches_args_eq rfl (hCont st2 hL2 (phase1ConstsInv_of_keccak (by omega) hPres14 hP1_1 rfl)
    (zeroCntInv_of_keccak hZ1 hPres14 rfl) (slotsInv_of_keccak_pres (by omega) hPres14 hCore1 rfl)
    (slotsInv_of_keccak_pres (by omega) hPres14 hTmp1 rfl) hA2Sl)

/-- Stage 7c: `b18` → `cfgB19` → `b23`. -/
private theorem row_b18_to_b23
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} {r : Nat} {a0 a1 a2 : KeccakState}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hA01Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA01CoreEntries a0 a1))
    (hA01Tmp : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA01TmpEntries a0 a1))
    (hA2Slots : SlotsInv (refillBases (ab 0) rcPtr) stack
      [ (1296, .w128, .val (.v128 (dualLane a2 a2 1))), (1312, .w128, .val (.v128 (dualLane a2 a2 6))),
        (1744, .w128, .val (.v128 (dualLane a2 a2 4))), (2176, .w128, .val (.v128 (dualLane a2 a2 2))) ])
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st2 : List (BitVec 8),
      st2.length = 16896 → Phase1ConstsInv (ab 0) rho st2 → ZeroCntInv st2 →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA01CoreEntries a0 a1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA22CoreEntries a2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA22TmpEntries a2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2
        [ (1264, .w128, .val (.v128 (dualLane (keccakF1600 a0) (keccakF1600 a1) 1))),
          (1280, .w128, .val (.v128 (dualLane (keccakF1600 a0) (keccakF1600 a1) 2))),
          (1520, .w128, .val (.v128 (dualLane (keccakF1600 a0) (keccakF1600 a1) 3))),
          (1840, .w128, .val (.v128 (dualLane (keccakF1600 a0) (keccakF1600 a1) 8))),
          (1856, .w128, .val (.v128 (dualLane (keccakF1600 a0) (keccakF1600 a1) 4))) ] →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 23 (((mkB23Sym r (keccakF1600 a0) (keccakF1600 a1)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st2) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 18 ((encEval (ab 0) rcPtr (mkB18Sym r a2))) stack := by
  let in18 := (40, .w64, .ptr 0 3528) :: rowA01CoreEntries a0 a1 ++ rowA01TmpEntries a0 a1 ++
    [(1296, .w128, .val (.v128 (dualLane a2 a2 1))), (1312, .w128, .val (.v128 (dualLane a2 a2 6))),
     (1744, .w128, .val (.v128 (dualLane a2 a2 4))), (2176, .w128, .val (.v128 (dualLane a2 a2 2)))]
  have hIn : SlotsInv (refillBases (ab 0) rcPtr) stack in18 := by
    dsimp only [in18]; rw [List.cons_append, List.cons_append]
    exact slotsInv_cons_iff.mpr ⟨phase1ConstsInv_to_refillBases hP1 40 .w64 (.ptr 0 3528) (by simp [phase1ConstEntries]),
      slotsInv_append_iff.mpr ⟨slotsInv_append_iff.mpr ⟨hA01Core, hA01Tmp⟩, hA2Slots⟩⟩
  rcases (⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [SlotsMatchExtBuf, rowA22CoreEntries]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [SlotsMatchExtBuf, rowA22TmpEntries]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [LoopSlotsMatchExtBuf, cfgB19, KeccakLoopCfg.ofInOut, KeccakLoopCfg.inSlots, List.map]
         repeat (first | exact trivial | refine ⟨by decide, rfl, ?_⟩ | refine ⟨by decide, ?_⟩),
      by simp [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB19, specB19, KeccakLoopCfg.ofInOut, evalCorePureOp]⟩ :
    ∃ nextS eb1,
      encStepBr 18 (mkB18Sym r a2) (encBufs (ab 0) rcPtr stack rcBytes in18) =
        some (19, nextS, [eb1, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb1.base = ab 0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some stack ∧
      slotsDisjointClob eb1.clobbered (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.allDisjoint eb1.clobbered 12480 24 = true ∧
      slotsDisjointClob eb1.clobbered (rowA01CoreEntries a0 a1) = true ∧
      SlotsMatchExtBuf eb1 (rowA22CoreEntries a2) ∧
      SlotsMatchExtBuf eb1 (rowA22TmpEntries a2) ∧
      LoopSlotsMatchExtBuf a0 a1 eb1 cfgB19.inSlots ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) a0 a1 rcPtr 0#64 [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] cfgB19.params) with
    ⟨nextS, eb1, hSt, hEx1, hB1, hL1e, hD1, hCb1, hDisP1, hDisZ, hDis01, hA22C, hA22T, hLoop19, hArgs19⟩
  refine encaps1_stepBr (allowAny := false) hAlign0 hLen hRcLen hIn rfl hSt rfl hEx1 hB1 hL1e hD1 fun st1 hL1 hM1 => ?_
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1 hCb1 hP1 hDisP1
  have hZ1 := zeroCntInv_of_clob hZ hM1 hCb1 hDisZ
  have hA01_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA01Core hDis01
  have hA22C_1 := slotsInv_of_matchExtBuf hM1 hA22C
  have hA22T_1 := slotsInv_of_matchExtBuf hM1 hA22T
  refine bufReaches_args_eq hArgs19 (bufReaches_keccak24_flat hRcLen hRcAll cfgB19 check_cfgB19 a0 a1
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64]
    (loopSlots_of_extBuf hL1 hM1 hLoop19) fun st2 hSlots19' hPres19 =>
      have hL2 := hSlots19'.1
      bufReaches_args_eq rfl (hCont st2 hL2 (phase1ConstsInv_of_keccak (by omega) hPres19 hP1_1 rfl)
        (zeroCntInv_of_keccak hZ1 hPres19 rfl) (slotsInv_of_keccak_pres (by omega) hPres19 hA01_1 rfl)
        (slotsInv_of_keccak_pres (by omega) hPres19 hA22C_1 rfl) (slotsInv_of_keccak_pres (by omega) hPres19 hA22T_1 rfl)
        (slotsInv_of_loopSlots (want := [(1264, 1), (1280, 2), (1520, 3), (1840, 8), (1856, 4)]) hSlots19' (by decide))))

/-- Stage 7d: `b23` → `cfgB24` → `b28`. -/
private theorem row_b23_to_b28
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} {r : Nat} {a0 a1 a2 p1_0 p1_1 : KeccakState}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hA01Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA01CoreEntries a0 a1))
    (hA22Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA22CoreEntries a2))
    (hA22Tmp : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA22TmpEntries a2))
    (hP1Slots : SlotsInv (refillBases (ab 0) rcPtr) stack
      [ (1264, .w128, .val (.v128 (dualLane p1_0 p1_1 1))), (1280, .w128, .val (.v128 (dualLane p1_0 p1_1 2))),
        (1520, .w128, .val (.v128 (dualLane p1_0 p1_1 3))), (1840, .w128, .val (.v128 (dualLane p1_0 p1_1 8))),
        (1856, .w128, .val (.v128 (dualLane p1_0 p1_1 4))) ])
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st2 : List (BitVec 8),
      st2.length = 16896 → Phase1ConstsInv (ab 0) rho st2 → ZeroCntInv st2 →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA01CoreEntries a0 a1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA22CoreEntries a2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA22TmpEntries a2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowP1_01Entries p1_0 p1_1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2
        [ (1680, .w128, .val (.v128 (dualLane (keccakF1600 p1_0) (keccakF1600 p1_1) 1))),
          (1824, .w128, .val (.v128 (dualLane (keccakF1600 p1_0) (keccakF1600 p1_1) 15))),
          (1888, .w128, .val (.v128 (dualLane (keccakF1600 p1_0) (keccakF1600 p1_1) 7))),
          (2144, .w128, .val (.v128 (dualLane (keccakF1600 p1_0) (keccakF1600 p1_1) 14))) ] →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 28 (((mkB28Sym r (keccakF1600 p1_0) (keccakF1600 p1_1)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st2) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 23 ((encEval (ab 0) rcPtr (mkB23Sym r p1_0 p1_1))) stack := by
  let in23 : List EncSlot :=
    [ (1264, .w128, .val (.v128 (dualLane p1_0 p1_1 1))), (1280, .w128, .val (.v128 (dualLane p1_0 p1_1 2))),
      (1520, .w128, .val (.v128 (dualLane p1_0 p1_1 3))), (1840, .w128, .val (.v128 (dualLane p1_0 p1_1 8))),
      (1856, .w128, .val (.v128 (dualLane p1_0 p1_1 4))) ]
  have hStep23 : ∃ nextS sl2 cl2,
      encStepBr 23 (mkB23Sym r p1_0 p1_1) (encBufs (ab 0) rcPtr stack rcBytes in23) =
        some (24, nextS,
          [{ base := ab 0, len := 16896, dq := .full, constBytes := some stack, readConst := false,
             chunk16 := none, slots := sl2, clobbered := cl2 },
           encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      slotsDisjointClob cl2 (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.allDisjoint cl2 12480 24 = true ∧
      slotsDisjointClob cl2 (rowA01CoreEntries a0 a1) = true ∧
      slotsDisjointClob cl2 (rowA22CoreEntries a2) = true ∧
      slotsDisjointClob cl2 (rowA22TmpEntries a2) = true ∧
      SlotsMatchList sl2 (rowP1_01Entries p1_0 p1_1) ∧
      LoopSlotsMatchExtBuf p1_0 p1_1 ({ base := ab 0, len := 16896, dq := .full, constBytes := some stack, readConst := false, chunk16 := none, slots := sl2, clobbered := cl2 }) cfgB24.inSlots ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) p1_0 p1_1 rcPtr 0#64 [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] cfgB24.params := by
    refine ⟨_, _, _, rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only [SlotsMatchList, rowP1_01Entries]
      repeat refine ⟨lookupSlot_v128_eq rfl (by first | with_reducible rfl | (repeat rw [BitVec.or_self])), ?_⟩
      trivial
    · dsimp only [LoopSlotsMatchExtBuf, cfgB24, specB24, KeccakLoopCfg.ofKeccakLoopSpec, KeccakLoopCfg.inSlots, List.map]
      repeat (first | exact trivial | refine ⟨by decide, rfl, ?_⟩ | refine ⟨by decide, ?_⟩)
    · simp [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB24, specB24, KeccakLoopCfg.ofKeccakLoopSpec, evalCorePureOp]
  rcases hStep23 with ⟨nextS, sl2, cl2, hSt, hEx1, hDisP1, hDisZ, hDis01, hDis22, hDis22T, hP101L, hLoop24, hArgs24⟩
  let eb1 : MlKemV5SymEngine.ExtBuf := { base := ab 0, len := 16896, dq := .full, constBytes := some stack, readConst := false, chunk16 := none, slots := sl2, clobbered := cl2 }
  have hP101 : SlotsMatchExtBuf eb1 (rowP1_01Entries p1_0 p1_1) := slotsMatchExtBuf_of_list rfl hP101L
  have hB1 : eb1.base = ab 0 := rfl; have hL1e : eb1.len = 16896 := rfl
  have hD1 : eb1.dq = .full := rfl; have hCb1 : eb1.constBytes = some stack := rfl
  refine encaps1_stepBr (allowAny := false) hAlign0 hLen hRcLen hP1Slots rfl hSt rfl hEx1 hB1 hL1e hD1 fun st1 hL1 hM1 => ?_
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1 hCb1 hP1 hDisP1
  have hZ1 := zeroCntInv_of_clob hZ hM1 hCb1 hDisZ
  have hA01_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA01Core hDis01
  have hA22_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA22Core hDis22
  have hA22T_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA22Tmp hDis22T
  have hP101_1 := slotsInv_of_matchExtBuf hM1 hP101
  refine bufReaches_args_eq hArgs24 (bufReaches_keccak24_flat hRcLen hRcAll cfgB24 check_cfgB24 p1_0 p1_1
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64]
    (loopSlots_of_extBuf hL1 hM1 hLoop24) fun st2 hSlots24' hPres24 =>
      have hL2 := hSlots24'.1
      bufReaches_args_eq rfl (hCont st2 hL2 (phase1ConstsInv_of_keccak (by omega) hPres24 hP1_1 rfl)
        (zeroCntInv_of_keccak hZ1 hPres24 rfl) (slotsInv_of_keccak_pres (by omega) hPres24 hA01_1 rfl)
        (slotsInv_of_keccak_pres (by omega) hPres24 hA22_1 rfl) (slotsInv_of_keccak_pres (by omega) hPres24 hA22T_1 rfl)
        (slotsInv_of_keccak_pres (by omega) hPres24 hP101_1 rfl)
        (slotsInv_of_loopSlots (want := [(1680, 1), (1824, 15), (1888, 7), (2144, 14)]) hSlots24' (by decide))))

/-- Stage 7e: `b28` → `cfgB29` → `b33`. -/
private theorem row_b28_to_b33
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} {r : Nat} {a0 a1 a2 p1_0 p1_1 p2_0 p2_1 : KeccakState}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hA01Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA01CoreEntries a0 a1))
    (hA22Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA22CoreEntries a2))
    (hA22Tmp : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA22TmpEntries a2))
    (hP1_01 : SlotsInv (refillBases (ab 0) rcPtr) stack (rowP1_01Entries p1_0 p1_1))
    (hP2Slots : SlotsInv (refillBases (ab 0) rcPtr) stack
      [ (1680, .w128, .val (.v128 (dualLane p2_0 p2_1 1))), (1824, .w128, .val (.v128 (dualLane p2_0 p2_1 15))),
        (1888, .w128, .val (.v128 (dualLane p2_0 p2_1 7))), (2144, .w128, .val (.v128 (dualLane p2_0 p2_1 14))) ])
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st2 : List (BitVec 8),
      st2.length = 16896 → Phase1ConstsInv (ab 0) rho st2 → ZeroCntInv st2 →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA01CoreEntries a0 a1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA22CoreEntries a2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowP1_01Entries p1_0 p1_1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (refillB99S01Entries p2_0 p2_1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2
        [ (1328, .w128, .val (.v128 (dualLane (keccakF1600 a2) (keccakF1600 a2) 3))),
          (1712, .w128, .val (.v128 (dualLane (keccakF1600 a2) (keccakF1600 a2) 7))),
          (1728, .w128, .val (.v128 (dualLane (keccakF1600 a2) (keccakF1600 a2) 8))),
          (2208, .w128, .val (.v128 (dualLane (keccakF1600 a2) (keccakF1600 a2) 23))) ] →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 33 (((mkB33Sym r (keccakF1600 a2)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st2) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 28 ((encEval (ab 0) rcPtr (mkB28Sym r p2_0 p2_1))) stack := by
  let in28 := [ (1680, .w128, .val (.v128 (dualLane p2_0 p2_1 1))), (1824, .w128, .val (.v128 (dualLane p2_0 p2_1 15))),
    (1888, .w128, .val (.v128 (dualLane p2_0 p2_1 7))), (2144, .w128, .val (.v128 (dualLane p2_0 p2_1 14))) ] ++
    rowA22CoreEntries a2 ++ rowA22TmpEntries a2
  have hIn : SlotsInv (refillBases (ab 0) rcPtr) stack in28 := by
    dsimp only [in28]; rw [List.append_assoc]
    exact slotsInv_append_iff.mpr ⟨hP2Slots, slotsInv_append_iff.mpr ⟨hA22Core, hA22Tmp⟩⟩
  rcases (⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [SlotsMatchExtBuf, refillB99S01Entries]; repeat refine ⟨rfl, ?_⟩; trivial,
      by dsimp only [LoopSlotsMatchExtBuf, cfgB29, specB29, KeccakLoopCfg.ofKeccakLoopSpec, KeccakLoopCfg.inSlots, List.map]
         repeat (first | exact trivial | refine ⟨by decide, rfl, ?_⟩ | refine ⟨by decide, ?_⟩),
      by simp [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB29, specB29, KeccakLoopCfg.ofKeccakLoopSpec, evalCorePureOp]⟩ :
    ∃ nextS eb1,
      encStepBr 28 (mkB28Sym r p2_0 p2_1) (encBufs (ab 0) rcPtr stack rcBytes in28) =
        some (29, nextS, [eb1, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      eb1.base = ab 0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ eb1.constBytes = some stack ∧
      slotsDisjointClob eb1.clobbered (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.allDisjoint eb1.clobbered 12480 24 = true ∧
      slotsDisjointClob eb1.clobbered (rowA01CoreEntries a0 a1) = true ∧
      slotsDisjointClob eb1.clobbered (rowA22CoreEntries a2) = true ∧
      slotsDisjointClob eb1.clobbered (rowP1_01Entries p1_0 p1_1) = true ∧
      SlotsMatchExtBuf eb1 (refillB99S01Entries p2_0 p2_1) ∧
      LoopSlotsMatchExtBuf a2 a2 eb1 cfgB29.inSlots ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) a2 a2 rcPtr 0#64 [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] cfgB29.params) with
    ⟨nextS, eb1, hSt, hEx1, hB1, hL1e, hD1, hCb1, hDisP1, hDisZ, hDis01, hDis22, hDisP101, hP201, hLoop29, hArgs29⟩
  refine encaps1_stepBr (allowAny := false) hAlign0 hLen hRcLen hIn rfl hSt rfl hEx1 hB1 hL1e hD1 fun st1 hL1 hM1 => ?_
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1 hCb1 hP1 hDisP1
  have hZ1 := zeroCntInv_of_clob hZ hM1 hCb1 hDisZ
  have hA01_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA01Core hDis01
  have hA22_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA22Core hDis22
  have hP101_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hP1_01 hDisP101
  have hP201_1 := slotsInv_of_matchExtBuf hM1 hP201
  refine bufReaches_args_eq hArgs29 (bufReaches_keccak24_flat hRcLen hRcAll cfgB29 check_cfgB29 a2 a2
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64]
    (loopSlots_of_extBuf hL1 hM1 hLoop29) fun st2 hSlots29' hPres29 =>
      have hL2 := hSlots29'.1
      bufReaches_args_eq rfl (hCont st2 hL2 (phase1ConstsInv_of_keccak (by omega) hPres29 hP1_1 rfl)
        (zeroCntInv_of_keccak hZ1 hPres29 rfl) (slotsInv_of_keccak_pres (by omega) hPres29 hA01_1 rfl)
        (slotsInv_of_keccak_pres (by omega) hPres29 hA22_1 rfl) (slotsInv_of_keccak_pres (by omega) hPres29 hP101_1 rfl)
        (slotsInv_of_keccak_pres (by omega) hPres29 hP201_1 rfl)
        (slotsInv_of_loopSlots (want := [(1328, 3), (1712, 7), (1728, 8), (2208, 23)]) hSlots29' (by decide))))

/-- Stage 7f: `b33` → `cfgB34` → `b38`. -/
private theorem row_b33_to_b38
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} {r : Nat} {a0 a1 a2 p1_0 p1_1 p2_0 p2_1 p1_2 : KeccakState}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hA01Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA01CoreEntries a0 a1))
    (hA22Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA22CoreEntries a2))
    (hP1_01 : SlotsInv (refillBases (ab 0) rcPtr) stack (rowP1_01Entries p1_0 p1_1))
    (hP2_01 : SlotsInv (refillBases (ab 0) rcPtr) stack (refillB99S01Entries p2_0 p2_1))
    (hP1_2Slots : SlotsInv (refillBases (ab 0) rcPtr) stack
      [ (1328, .w128, .val (.v128 (dualLane p1_2 p1_2 3))), (1712, .w128, .val (.v128 (dualLane p1_2 p1_2 7))),
        (1728, .w128, .val (.v128 (dualLane p1_2 p1_2 8))), (2208, .w128, .val (.v128 (dualLane p1_2 p1_2 23))) ])
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st2 : List (BitVec 8),
      st2.length = 16896 → Phase1ConstsInv (ab 0) rho st2 → ZeroCntInv st2 →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA01CoreEntries a0 a1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowA22CoreEntries a2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowP1_01Entries p1_0 p1_1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (refillB99S01Entries p2_0 p2_1) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowP1_22Entries p1_2) →
      SlotsInv (refillBases (ab 0) rcPtr) st2 (rowP2_22SlotEntries (keccakF1600 p1_2)) →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 38 (((mkB38Sym r (keccakF1600 p1_2)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))) st2) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 33 ((encEval (ab 0) rcPtr (mkB33Sym r p1_2))) stack := by
  let in33 : List EncSlot :=
    [ (1328, .w128, .val (.v128 (dualLane p1_2 p1_2 3))), (1712, .w128, .val (.v128 (dualLane p1_2 p1_2 7))),
      (1728, .w128, .val (.v128 (dualLane p1_2 p1_2 8))), (2208, .w128, .val (.v128 (dualLane p1_2 p1_2 23))) ]
  have hStep33 : ∃ nextS sl2 cl2,
      encStepBr 33 (mkB33Sym r p1_2) (encBufs (ab 0) rcPtr stack rcBytes in33) =
        some (34, nextS,
          [{ base := ab 0, len := 16896, dq := .full, constBytes := some stack, readConst := false,
             chunk16 := none, slots := sl2, clobbered := cl2 },
           encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact nextS = true ∧
      slotsDisjointClob cl2 (phase1ConstEntries rho) = true ∧
      MlKemV5SymEngine.allDisjoint cl2 12480 24 = true ∧
      slotsDisjointClob cl2 (rowA01CoreEntries a0 a1) = true ∧
      slotsDisjointClob cl2 (rowA22CoreEntries a2) = true ∧
      slotsDisjointClob cl2 (rowP1_01Entries p1_0 p1_1) = true ∧
      slotsDisjointClob cl2 (refillB99S01Entries p2_0 p2_1) = true ∧
      SlotsMatchList sl2 (rowP1_22Entries p1_2) ∧
      LoopSlotsMatchExtBuf p1_2 p1_2 ({ base := ab 0, len := 16896, dq := .full, constBytes := some stack, readConst := false, chunk16 := none, slots := sl2, clobbered := cl2 }) cfgB34.inSlots ∧
      encEval (ab 0) rcPtr nextS =
        evalLoopParams (ab 0) p1_2 p1_2 rcPtr 0#64 [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64] cfgB34.params := by
    refine ⟨_, _, _, rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only [SlotsMatchList, rowP1_22Entries]
      repeat refine ⟨lookupSlot_v128_eq rfl (by first | with_reducible rfl | (repeat rw [BitVec.or_self])), ?_⟩
      trivial
    · dsimp only [LoopSlotsMatchExtBuf, cfgB34, specB34, KeccakLoopCfg.ofKeccakLoopSpec, KeccakLoopCfg.inSlots, List.map]
      repeat (first | exact trivial | refine ⟨by decide, lookupSlot_v128_eq rfl (by first | with_reducible rfl | (repeat rw [BitVec.or_self])), ?_⟩ | refine ⟨by decide, ?_⟩)
    · simp [MlKemV5SymEngine.ExtVal.eval, refillBases, evalLoopParams, cfgB34, specB34, KeccakLoopCfg.ofKeccakLoopSpec, BitVec.or_self, evalCorePureOp]
  rcases hStep33 with ⟨nextS, sl2, cl2, hSt, hEx1, hDisP1, hDisZ, hDis01, hDis22, hDisP101, hDisP201, hP122L, hLoop34, hArgs34⟩
  let eb1 : MlKemV5SymEngine.ExtBuf := { base := ab 0, len := 16896, dq := .full, constBytes := some stack, readConst := false, chunk16 := none, slots := sl2, clobbered := cl2 }
  have hP122 : SlotsMatchExtBuf eb1 (rowP1_22Entries p1_2) := slotsMatchExtBuf_of_list rfl hP122L
  have hB1 : eb1.base = ab 0 := rfl; have hL1e : eb1.len = 16896 := rfl
  have hD1 : eb1.dq = .full := rfl; have hCb1 : eb1.constBytes = some stack := rfl
  refine encaps1_stepBr (allowAny := false) hAlign0 hLen hRcLen hP1_2Slots rfl hSt rfl hEx1 hB1 hL1e hD1 fun st1 hL1 hM1 => ?_
  have hP1_1 := phase1ConstsInv_of_clob (by omega) hM1 hCb1 hP1 hDisP1
  have hZ1 := zeroCntInv_of_clob hZ hM1 hCb1 hDisZ
  have hA01_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA01Core hDis01
  have hA22_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hA22Core hDis22
  have hP101_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hP1_01 hDisP101
  have hP201_1 := slotsInv_pres_of_clob (by omega) hM1 hCb1 hP2_01 hDisP201
  have hP122_1 := slotsInv_of_matchExtBuf hM1 hP122
  refine bufReaches_args_eq hArgs34 (bufReaches_keccak24_flat hRcLen hRcAll cfgB34 check_cfgB34 p1_2 p1_2
    [.int .w64 (BitVec.ofNat 64 r), .int .w64 544#64, .int .w64 256#64]
    (loopSlots_of_extBuf hL1 hM1 hLoop34) fun st2 hSlots34' hPres34 => ?_)
  have hP22Sl : SlotsInv (refillBases (ab 0) rcPtr) st2 (rowP2_22SlotEntries (keccakF1600 p1_2)) := by
    dsimp only [rowP2_22SlotEntries]
    repeat (refine slotsInv_cons_iff.mpr ⟨slotsInv_of_loopSlot hSlots34' (by decide) (by decide), ?_⟩)
    exact slotsInv_nil
  have hL2 := hSlots34'.1
  exact bufReaches_args_eq rfl (hCont st2 hL2 (phase1ConstsInv_of_keccak (by omega) hPres34 hP1_1 rfl)
    (zeroCntInv_of_keccak hZ1 hPres34 rfl)
    (slotsInv_of_keccak_pres (by omega) hPres34 hA01_1 rfl)
    (slotsInv_of_keccak_pres (by omega) hPres34 hA22_1 rfl)
    (slotsInv_of_keccak_pres (by omega) hPres34 hP101_1 rfl)
    (slotsInv_of_keccak_pres (by omega) hPres34 hP201_1 rfl)
    (slotsInv_of_keccak_pres (by omega) hPres34 hP122_1 rfl) hP22Sl)

section
set_option maxRecDepth 12000
/-- Stage 7g–7l (collapsed 6-block chain): `b38 → b39 → b40 → b41 → b42 → b43 → b45`. -/
private theorem row_b38_to_b45
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (_hRcLen : rcBytes.length = 192)
    {rho stack : List (BitVec 8)} {r : Nat} {a0 a1 a2 p1_0 p1_1 p2_0 p2_1 p1_2 p2_2 : KeccakState}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hA01Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA01CoreEntries a0 a1))
    (hA22Core : SlotsInv (refillBases (ab 0) rcPtr) stack (rowA22CoreEntries a2))
    (hP1_01 : SlotsInv (refillBases (ab 0) rcPtr) stack (rowP1_01Entries p1_0 p1_1))
    (hP2_01 : SlotsInv (refillBases (ab 0) rcPtr) stack (refillB99S01Entries p2_0 p2_1))
    (hP1_22 : SlotsInv (refillBases (ab 0) rcPtr) stack (rowP1_22Entries p1_2))
    (hP2_22Slots : SlotsInv (refillBases (ab 0) rcPtr) stack (rowP2_22SlotEntries p2_2))
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ st1 : List (BitVec 8),
      st1.length = 16896 → Phase1ConstsInv (ab 0) rho st1 → ZeroCntInv st1 →
      SlotsInv (refillBases (ab 0) rcPtr) st1 (refillB99S01Entries p2_0 p2_1) →
      SlotsInv (refillBases (ab 0) rcPtr) st1 (rowP2_22AllEntries p2_2) →
      (st1.drop 2224).take 504 = keccakExtractRate 21 a0 ++ keccakExtractRate 21 p1_0 ++ keccakExtractRate 21 p2_0 →
      (st1.drop 2728).take 504 = keccakExtractRate 21 a1 ++ keccakExtractRate 21 p1_1 ++ keccakExtractRate 21 p2_1 →
      (st1.drop 3232).take 504 = keccakExtractRate 21 a2 ++ keccakExtractRate 21 p1_2 ++ keccakExtractRate 21 p2_2 →
      EncReach symAddr ab tls rcPtr rcBytes Stop rs 45 ((encEval (ab 0) rcPtr (mkB45Sym r p2_0 p2_1 p2_2))) st1) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 38 ((encEval (ab 0) rcPtr (mkB38Sym r p2_2))) stack := by
  let in38 : List EncSlot :=
    (88, .w64, .ptr 0 2235) ::
      (rowA01CoreEntries a0 a1 ++ rowA22CoreEntries a2 ++ rowP1_01Entries p1_0 p1_1 ++
       refillB99S01Entries p2_0 p2_1 ++ rowP1_22Entries p1_2 ++ rowP2_22SlotEntries p2_2)
  have hIn : SlotsInv (refillBases (ab 0) rcPtr) stack in38 := by
    refine slotsInv_cons_iff.mpr ⟨phase1ConstsInv_to_refillBases hP1 88 .w64 (.ptr 0 2235) (by simp [phase1ConstEntries]), ?_⟩
    repeat rw [List.append_assoc]
    exact slotsInv_append_iff.mpr ⟨hA01Core, slotsInv_append_iff.mpr ⟨hA22Core,
      slotsInv_append_iff.mpr ⟨hP1_01, slotsInv_append_iff.mpr ⟨hP2_01,
        slotsInv_append_iff.mpr ⟨hP1_22, hP2_22Slots⟩⟩⟩⟩⟩
  let rd38 := encSlotsToRdTrie in38
  have hEval :
      (MlKemV5RejKeccak.forceTrie rd38 fun tr38 =>
        match encRunLogBrChainT (rdOfSlotsTrie tr38) 6 38 (mkB38Sym r p2_2) [] .empty true with
        | some (b', nextS, wlog6, wt6, al6) =>
            if Nat.beq b' 45 && al6 then
              some (nextS,
                (wlogDisjointSlots wlog6 (phase1ConstEntries rho) &&
                 MlKemV5SymEngine.wlogDisjoint 12480 24 wlog6),
                (refillB99S01Entries p2_0 p2_1).map (fun e => eLookupFinal wt6 wlog6 tr38 e.1 e.2.1),
                (rowP2_22AllEntries p2_2).map (fun e => eLookupFinal wt6 wlog6 tr38 e.1 e.2.1),
                (List.range 10).map (fun k => eLookupWlogTrie (2224 + 16 * k) .w128 wt6),
                eLookupWlogTrie 2384 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (2392 + 16 * k) .w128 wt6),
                eLookupWlogTrie 2552 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (2560 + 16 * k) .w128 wt6),
                eLookupWlogTrie 2720 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (2728 + 16 * k) .w128 wt6),
                eLookupWlogTrie 2888 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (2896 + 16 * k) .w128 wt6),
                eLookupWlogTrie 3056 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (3064 + 16 * k) .w128 wt6),
                eLookupWlogTrie 3224 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (3232 + 16 * k) .w128 wt6),
                eLookupWlogTrie 3392 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (3400 + 16 * k) .w128 wt6),
                eLookupWlogTrie 3560 .w64 wt6,
                (List.range 10).map (fun k => eLookupWlogTrie (3568 + 16 * k) .w128 wt6),
                eLookupWlogTrie 3728 .w64 wt6)
            else none
        | none => none) =
      some (mkB45Sym r p2_0 p2_1 p2_2, true,
        (refillB99S01Entries p2_0 p2_1).map (fun e => some e.2.2),
        (rowP2_22AllEntries p2_2).map (fun e => some e.2.2),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane a0 a1 (2 * k)) (dualLane a0 a1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane a0 a1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane p1_0 p1_1 (2 * k)) (dualLane p1_0 p1_1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane p1_0 p1_1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane p2_0 p2_1 (2 * k)) (dualLane p2_0 p2_1 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane p2_0 p2_1 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane a0 a1 (2 * k)) (dualLane a0 a1 (2 * k + 1)))))),
        some (.val (.int .w64 (((lane64 (dualLane a0 a1 20) ⟨1, by decide⟩).zeroExtend 128).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane p1_0 p1_1 (2 * k)) (dualLane p1_0 p1_1 (2 * k + 1)))))),
        some (.val (.int .w64 (((lane64 (dualLane p1_0 p1_1 20) ⟨1, by decide⟩).zeroExtend 128).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane p2_0 p2_1 (2 * k)) (dualLane p2_0 p2_1 (2 * k + 1)))))),
        some (.val (.int .w64 (((lane64 (dualLane p2_0 p2_1 20) ⟨1, by decide⟩).zeroExtend 128).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane a2 a2 (2 * k)) (dualLane a2 a2 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane a2 a2 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane p1_2 p1_2 (2 * k)) (dualLane p1_2 p1_2 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane p1_2 p1_2 20).truncate 64))),
        (List.range 10).map (fun k => some (.val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane p2_2 p2_2 (2 * k)) (dualLane p2_2 p2_2 (2 * k + 1)))))),
        some (.val (.int .w64 ((dualLane p2_2 p2_2 20).truncate 64)))) := by
    conv_rhs => simp only [mkB45Sym, BitVec.ofNat_add]
    rfl_kernel
  rw [eForceTrie_eq] at hEval
  cases hCh : encRunLogBrChainT (rdOfSlotsTrie rd38) 6 38 (mkB38Sym r p2_2) [] .empty true with
  | none => rw [hCh] at hEval; cases hEval
  | some p =>
  rcases p with ⟨b', nextS, wlog6, wt6, al6⟩
  rw [hCh] at hEval; dsimp only at hEval
  split at hEval
  · rename_i hBAl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hBAl
    rcases hBAl with ⟨rfl, rfl⟩
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hEval
    rcases hEval with ⟨rfl, ⟨hDisP1, hDisZ⟩, hP201M, hP222M,
      h0a, h0a20, h0b, h0b20, h0c, h0c20, h1a, h1a20, h1b, h1b20, h1c, h1c20, h2a, h2a20, h2b, h2b20, h2c, h2c20⟩
    refine encaps1_bufReaches_runLogBrChainT 6 hAlign0 hLen (rdOfSlotsTrie_sound hLen hIn)
      (fun _ _ _ _ h => by cases h) rfl rfl rfl (fun _ => rfl) hCh fun hVal6 hAl6 hWt6 => ?_
    have hWt6' : wt6 = eWlogToTrie wlog6 := hWt6 rfl
    have hAl6' : eWlogAllAligned8 wlog6 = true := hAl6.symm
    have hL1 : (MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack wlog6).length = 16896 :=
      (MlKemV5SymEngine.applyWritesRev_length _ _ _ (hLen.symm ▸ hVal6)).trans hLen
    have hJoin504 : ∀ (base : Nat) (x y z : KeccakState),
        ((MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack wlog6).drop base).take 168 = keccakExtractRate 21 x →
        ((MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack wlog6).drop (base + 168)).take 168 = keccakExtractRate 21 y →
        ((MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack wlog6).drop (base + 336)).take 168 = keccakExtractRate 21 z →
        ((MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack wlog6).drop base).take 504 = keccakExtractRate 21 x ++ keccakExtractRate 21 y ++ keccakExtractRate 21 z := by
      intro base x y z hx hy hz
      rw [show (504 : Nat) = 168 + 336 from rfl, List.take_add, List.drop_drop,
        show (336 : Nat) = 168 + 168 from rfl, List.take_add, List.drop_drop, Nat.add_assoc, hx, hy, hz, List.append_assoc]
    have hZ1 : ∀ (x y : KeccakState),
        (((lane64 (dualLane x y 20) ⟨1, by decide⟩).zeroExtend 128).truncate 64) = y.getD 20 0#64 := fun x y => by
      rw [lane64_dualLane_1]; simp
    exact hCont _ hL1 (phase1ConstsInv_of_wlog hLen hVal6 hP1 hDisP1) (zeroCntInv_of_wlog hLen hVal6 hZ hDisZ)
      (slotsInv_of_lookupFinal_map hLen hIn hVal6 hAl6' hWt6' (by rfl_kernel) hP201M)
      (slotsInv_of_lookupFinal_map hLen hIn hVal6 hAl6' hWt6' (by rfl_kernel) hP222M)
      (hJoin504 2224 a0 p1_0 p2_0
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h0a k hk, leBytes128_simdZip1_2d_dualLane a0 a1 _ _⟩)
          ⟨_, h0a20, truncate64_dualLane a0 a1 20⟩)
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h0b k hk, leBytes128_simdZip1_2d_dualLane p1_0 p1_1 _ _⟩)
          ⟨_, h0b20, truncate64_dualLane p1_0 p1_1 20⟩)
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h0c k hk, leBytes128_simdZip1_2d_dualLane p2_0 p2_1 _ _⟩)
          ⟨_, h0c20, truncate64_dualLane p2_0 p2_1 20⟩))
      (hJoin504 2728 a1 p1_1 p2_1
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h1a k hk, leBytes128_simdZip2_2d_dualLane a0 a1 _ _⟩)
          ⟨_, h1a20, hZ1 a0 a1⟩)
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h1b k hk, leBytes128_simdZip2_2d_dualLane p1_0 p1_1 _ _⟩)
          ⟨_, h1b20, hZ1 p1_0 p1_1⟩)
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h1c k hk, leBytes128_simdZip2_2d_dualLane p2_0 p2_1 _ _⟩)
          ⟨_, h1c20, hZ1 p2_0 p2_1⟩))
      (hJoin504 3232 a2 p1_2 p2_2
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h2a k hk, leBytes128_simdZip1_2d_dualLane a2 a2 _ _⟩)
          ⟨_, h2a20, truncate64_dualLane a2 a2 20⟩)
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h2b k hk, leBytes128_simdZip1_2d_dualLane p1_2 p1_2 _ _⟩)
          ⟨_, h2b20, truncate64_dualLane p1_2 p1_2 20⟩)
        (slice168_of_wlog_trie hLen hVal6 hAl6' hWt6' rfl
          (fun k hk => ⟨_, list_range_map_getElem h2c k hk, leBytes128_simdZip1_2d_dualLane p2_2 p2_2 _ _⟩)
          ⟨_, h2c20, truncate64_dualLane p2_2 p2_2 20⟩))
  · cases hEval

end

/-- Stage 7m: `b45 → b83 → (b86 → b88 | b84 → (b85 → b88 | b87 → (b5 | b88)))`. -/
private theorem row_b45_to_exit
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (hRcLen : rcBytes.length = 192)
    {rho stack : List (BitVec 8)} {r : Nat}
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) (hZ : ZeroCntInv stack)
    (hP2_01 : SlotsInv (refillBases (ab 0) rcPtr) stack
      (refillB99S01Entries (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))))
    (hP2_22All : SlotsInv (refillBases (ab 0) rcPtr) stack
      (rowP2_22AllEntries (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))))
    (hBuf0 : (stack.drop 2224).take 504 = shake128FirstBlocks (rowSeed rho r 0) 3)
    (hBuf1 : (stack.drop 2728).take 504 = shake128FirstBlocks (rowSeed rho r 1) 3)
    (hBuf2 : (stack.drop 3232).take 504 = shake128FirstBlocks (rowSeed rho r 2) 3)
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hLoop : ∀ c0' c1' c2' stack',
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) 3)) c0' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) 3)) c1' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) 3)) c2' →
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0' c1' c2' stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((mkA88Sym r (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
          (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
          (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
            (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem)
    (hDone : ∀ stack',
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) 3)).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) 3)).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) 3)).length →
      stack'.length = 16896 → Phase1ConstsInv (ab 0) rho stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        (encEval (ab 0) rcPtr (mkA5Sym r))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
      ((mkB45Sym r (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
          (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  let p2_0 := keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0))
  let p2_1 := keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1))
  let p2_2 := keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))
  rcases zeroCntInv_elim hZ with ⟨hZ0, hZ1, hZ2⟩
  let a83 := fun k => (encEval (ab 0) rcPtr (mkA83Sym r p2_0 p2_1 p2_2)).getD k (.int .w64 0#64)
  refine bufReaches_args_eq (by simp [a83, p2_0, p2_1, p2_2, rejInitSArgs, mkA83Sym, mkB45Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, List.getD_eq_getElem?_getD])
    (rejOuterInit_ext hAlign0 hLen hRcLen a83
      (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length])
      hZ0 hZ1 hZ2 hBuf0 hBuf1 hBuf2 fun c0r c1r c2r st1 hR0 hR1 hR2 hL1 hC0_1 hC1_1 hC2_1 hPres1 => ?_)
  have hP1_1 := phase1ConstsInv_mono (by omega) hP1 fun off n hLe => hPres1 off n (Or.inl (by omega)) (Or.inl (by omega))
  have hPres4304 : ∀ off n, off + n ≤ 4304 → (st1.drop off).take n = (stack.drop off).take n :=
    fun off n hLe => hPres1 off n (Or.inl hLe) (Or.inl (by omega))
  have hP2_01_1 := slotsInv_of_pres_le (by omega) hPres4304 hP2_01 rfl
  have hP2_22_1 := slotsInv_of_pres_le (by omega) hPres4304 hP2_22All rfl
  have hc0Bound : c0r < 2 ^ 63 := by have := hR0.1; omega
  have hc1Bound : c1r < 2 ^ 63 := by have := hR1.1; omega
  have hc2Bound : c2r < 2 ^ 63 := by have := hR2.1; omega
  have hCl0 := rawCntInv_clamp hR0; have hCl1 := rawCntInv_clamp hR1; have hCl2 := rawCntInv_clamp hR2
  let k83 : List EncSlot :=
    [ (1168, .w128, .val (.v128 (dualLane p2_0 p2_1 21))), (2112, .w128, .val (.v128 (dualLane p2_0 p2_1 22))),
      (2160, .w128, .val (.v128 (dualLane p2_0 p2_1 24))), (1904, .w128, .val (.v128 (dualLane p2_0 p2_1 23))),
      (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0r))), (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1r))),
      (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2r))) ]
  have hK83 : SlotsInv (refillBases (ab 0) rcPtr) st1 k83 :=
    slotsInv_cons_iff.mpr ⟨hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1]),
    slotsInv_cons_iff.mpr ⟨hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1]),
    slotsInv_cons_iff.mpr ⟨hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1]),
    slotsInv_cons_iff.mpr ⟨hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1]),
    slotsInv_cons_iff.mpr ⟨slotsInv_w64_of_bytes (by omega) hC0_1,
    slotsInv_cons_iff.mpr ⟨slotsInv_w64_of_bytes (by omega) hC1_1,
    slotsInv_cons_iff.mpr ⟨slotsInv_w64_of_bytes (by omega) hC2_1, slotsInv_nil⟩⟩⟩⟩⟩⟩⟩
  have hSponge1 : SlotsInv (refillBases (ab 0) rcPtr) st1 (refillSpongeEntries p2_0 p2_1 p2_2) := fun o w ev hm => by
    simp only [refillSpongeEntries, mkDualSlots, List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | hRest
    · exact hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1])
    · exact hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1])
    · exact hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1])
    · exact hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1])
    · exact hP2_01_1 _ _ _ (by simp [refillB99S01Entries, p2_0, p2_1])
    · rcases hRest with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact hP2_22_1 _ _ _ (by simp [rowP2_22AllEntries, rowP2_22SlotEntries, mkDualSlots, p2_2])
  let k84 : List EncSlot :=
    [ (1152, .w128, .val (.v128 (dualLane p2_2 p2_2 21))), (1184, .w128, .val (.v128 (dualLane p2_2 p2_2 22))),
      (1984, .w128, .val (.v128 (dualLane p2_2 p2_2 24))) ]
  have hK84In1 : SlotsInv (refillBases (ab 0) rcPtr) st1 k84 :=
    slotsInv_cons_iff.mpr ⟨hP2_22_1 _ _ _ (by simp [rowP2_22AllEntries, p2_2]),
      slotsInv_cons_iff.mpr ⟨hP2_22_1 _ _ _ (by simp [rowP2_22AllEntries, p2_2]),
      slotsInv_cons_iff.mpr ⟨hP2_22_1 _ _ _ (by simp [rowP2_22AllEntries, p2_2]), slotsInv_nil⟩⟩⟩
  have ⟨cv, tS, eS, eb2, hSt83, hExT, hExE, hCEx, hB2, hL2e, hD2, hCb2, hDisP1, hDisSp, hDisK84,
      hLk0, hLk1, hLk2, hCond83, hAfter⟩ :
    ∃ cv tS eS eb2,
      encStepCondBr 83 (mkA83Sym r p2_0 p2_1 p2_2) (encBufs (ab 0) rcPtr st1 rcBytes k83) =
        some (cv, 86, tS, 84, eS,
          [eb2, encRcBuf rcPtr rcBytes]) ∧
      MlKemV5SymEngine.extEnvAllExact tS = true ∧ MlKemV5SymEngine.extEnvAllExact eS = true ∧
      MlKemV5SymEngine.extValIsExact cv = true ∧
      eb2.base = ab 0 ∧ eb2.len = 16896 ∧ eb2.dq = .full ∧ eb2.constBytes = some st1 ∧
      slotsDisjointClob eb2.clobbered (phase1ConstEntries rho) = true ∧
      slotsDisjointClob eb2.clobbered (refillSpongeEntries p2_0 p2_1 p2_2) = true ∧
      slotsDisjointClob eb2.clobbered k84 = true ∧
      MlKemV5SymEngine.lookupSlot 12480 .w64 eb2.slots = some (.val (.int .w64 (BitVec.ofNat 64 (min 256 c0r)))) ∧
      MlKemV5SymEngine.lookupSlot 12488 .w64 eb2.slots = some (.val (.int .w64 (BitVec.ofNat 64 (min 256 c1r)))) ∧
      MlKemV5SymEngine.lookupSlot 12496 .w64 eb2.slots = some (.val (.int .w64 (BitVec.ofNat 64 (min 256 c2r)))) ∧
      cv.eval (refillBases (ab 0) rcPtr) = .bool (decide (c2r < 256)) ∧
      (∀ st2 : List (BitVec 8),
        ∃ nextS86 eb3a,
          encStepBr 86 tS (encBufs (ab 0) rcPtr st2 rcBytes k84) = some (88, nextS86, [eb3a, encRcBuf rcPtr rcBytes]) ∧
          MlKemV5SymEngine.extEnvAllExact nextS86 = true ∧
          eb3a.base = ab 0 ∧ eb3a.len = 16896 ∧ eb3a.dq = .full ∧ eb3a.constBytes = some st2 ∧ eb3a.clobbered = [] ∧
          encEval (ab 0) rcPtr nextS86 = encEval (ab 0) rcPtr (mkA88Sym r p2_0 p2_1 p2_2) ∧
          EncExitTail (ab 0) rcPtr rcBytes st2 84 85 r c0r c1r p2_0 p2_1 p2_2 eS k84) := by
    let b83 := mlkemV5Encaps1_l1.blocks.getD 83 ⟨[], [], .unreachable⟩
    let ebs0 : List MlKemV5SymEngine.ExtBuf :=
      encBufs (ab 0) rcPtr st1 rcBytes k83
    have hOps := stepExtOpsFast_clamp3
      (ecfg := { align0 := true, allowAny := false }) (symMap := fun _ _ => none) (allocaMap := encAllocaMap)
      (ops := b83.ops) (ops1 := b83.ops.take 42) (ops2 := (b83.ops.drop 42).take 12)
      (ops3 := (b83.ops.drop 54).take 2) (ops4 := b83.ops.drop 56)
      (s0 := (mkA83Sym r p2_0 p2_1 p2_2).reverse) (eb0 := ebs0)
      (i0 := 18) (v0 := .val (.int .w64 (BitVec.ofNat 64 (min 256 c0r))))
      (i1 := 19) (v1 := .val (.int .w64 (BitVec.ofNat 64 (min 256 c1r))))
      (i2 := 9) (v2 := .val (.int .w64 (BitVec.ofNat 64 (min 256 c2r))))
      rfl rfl (by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; rw [eval_select_clamp c0r hc0Bound])
      rfl (by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.set]; rw [eval_select_clamp c1r hc1Bound])
      rfl (by dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.set]; rw [eval_select_clamp c2r hc2Bound]) rfl
    have hSt := stepExtCondBr_of_ops (blk := b83) (sargs := mkA83Sym r p2_0 p2_1 p2_2) (ebufs := ebs0) rfl hOps rfl
    refine ⟨_, _, _, _, hSt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun st2 => ?_⟩
    · change Val.bool (!evalCmpPred .uge .w64 (BitVec.ofNat 64 c2r) 256#64) = .bool (decide (c2r < 256))
      rw [evalCmpPred_lt256 c2r hc2Bound]
    · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
        _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simp [mkA88Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, BitVec.or_self]
      · change Val.bool (evalCmpPred .uge .w64 (BitVec.ofNat 64 c1r) 256#64) = .bool (decide (256 ≤ c1r))
        rw [evalCmpPred_ge256 c1r hc1Bound]
      · simp [mkA88Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, BitVec.or_self]
      · change Val.bool (evalCmpPred .uge .w64 (BitVec.ofNat 64 c0r) 0xff#64 &&
          !(evalCmpPred .eq .w64 (evalBinOp .sub .w64 (BitVec.ofNat 64 c0r) 0xff#64) 0#64)) = .bool (decide (256 ≤ c0r))
        rw [evalCmpPred_gt255 c0r hc0Bound]
      · simp [mkA88Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, BitVec.or_self]
  refine bufReaches_args_eq (by simp [a83, p2_0, p2_1, p2_2, rejInitExitSArgs, mkA83Sym, mkB45Sym, MlKemV5SymEngine.ExtVal.eval, refillBases, List.getD_eq_getElem?_getD])
    (encaps1_stepCondBr (allowAny := false) (cond := decide (c2r < 256)) hAlign0 hL1 hRcLen hK83 rfl hSt83
      rfl hExT hExE hCEx hCond83 hB2 hL2e hD2 fun st2 hL2 hM2 => ?_)
  have hP1_2 := phase1ConstsInv_of_clob (by omega) hM2 hCb2 hP1_1 hDisP1
  have hSponge2 := slotsInv_pres_of_clob (by omega) hM2 hCb2 hSponge1 hDisSp
  have hK84In2 := slotsInv_pres_of_clob (by omega) hM2 hCb2 hK84In1 hDisK84
  have hRefillInv2 : RefillStackInv (ab 0) rcPtr rho p2_0 p2_1 p2_2 (min 256 c0r) (min 256 c1r) (min 256 c2r) st2 :=
    ⟨hL2, hP1_2, slotsInv_append_iff.mpr ⟨hSponge2,
      slotsInv_cons_iff.mpr ⟨hM2.get_slot hLk0,
      slotsInv_cons_iff.mpr ⟨hM2.get_slot hLk1,
      slotsInv_cons_iff.mpr ⟨hM2.get_slot hLk2,
      slotsInv_cons_iff.mpr ⟨phase1ConstsInv_to_refillBases hP1_2 88 .w64 (.ptr 0 2235) (by simp [phase1ConstEntries]), slotsInv_nil⟩⟩⟩⟩⟩⟩
  rcases hAfter st2 with ⟨nextS86, eb3a, hSt86, hEx3a, hB3a, hL3ea, hD3a, hCb3a, hCl3a, hNS86, hTail⟩
  by_cases hc2 : c2r < 256
  · simp only [hc2, decide_true, ↓reduceIte]
    refine encaps1_stepBr (allowAny := false) hAlign0 hL2 hRcLen hK84In2 rfl hSt86 hExT hEx3a hB3a hL3ea hD3a fun st3 _ hM3 => ?_
    have hEq3 := extBuf_unchanged_eq hM3 hCb3a (by omega) hCl3a; rw [hB3a, hD3a] at hEq3; cases hEq3; dsimp only [encEval] at hNS86; rw [hNS86]
    exact hLoop (min 256 c0r) (min 256 c1r) (min 256 c2r) st2 hCl0 hCl1 hCl2 (Or.inr (Or.inr (by omega))) hRefillInv2
  · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact encaps1_exit_c1_c0 hAlign0 hL2 hRcLen hK84In2 hExE rfl rfl hTail
      (fun hLt => hLoop (min 256 c0r) (min 256 c1r) (min 256 c2r) st2 hCl0 hCl1 hCl2 (by rcases hLt with h | h <;> omega) hRefillInv2)
      (fun hc0 hc1 => hDone st2 (by unfold ClampedCntInv at hCl0; omega) (by unfold ClampedCntInv at hCl1; omega)
        (by unfold ClampedCntInv at hCl2; omega) hL2 hP1_2)

/-- Full row initialization from `b8` to either refill entry `b88` or row epilogue `b5`. -/
private theorem row_init_wpBlockPartial
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rcPtr : BitVec 64} {rcBytes : List (BitVec 8)} {F : SepProp}
    (hMemset : ∀ bs : List (BitVec 8), envCtx.calls 1 1 (MlKemV5SymEngine.memsetFullV4Spec 1 bs))
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hAlign0 : (ab 0).toNat % 16 = 0)
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} (hRho : 32 ≤ rho.length) {r : Nat} (hr : r < 3)
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack)
    (hLoop : ∀ c0' c1' c2' st',
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) 3)) c0' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) 3)) c1' →
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) 3)) c2' →
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) →
      RefillStackInv (ab 0) rcPtr rho
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
        (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2))) c0' c1' c2' st' →
      (ptsTo (ab 0) .full st' ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
        EncWp envCtx cfg ab onExit post tailPost 88
          ((mkA88Sym r (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)))
            (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)))
            (keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)))).map
              (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr))))
    (hDone : ∀ st',
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) 3)).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) 3)).length →
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) 3)).length →
      st'.length = 16896 → Phase1ConstsInv (ab 0) rho st' →
      (ptsTo (ab 0) .full st' ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
        EncWp envCtx cfg ab onExit post tailPost 5
          (encEval (ab 0) rcPtr (mkA5Sym r))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 8
        (encEval (ab 0) rcPtr (mkB8Sym r)) := by
  refine row_b8_to_b13 hMemset hab hAlign0 hRcLen hRcAll hRho hr hLen hP1 fun st4 hL4 hP1_4 hZ4 hK13 => ?_
  have hPreEq : (ptsTo (ab 0) .full st4 ∗ ptsTo rcPtr .discarded rcBytes ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st4, .init rcPtr .discarded rcBytes] ∗ F) := by
    simp [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp, sepConj_assoc]
  rw [hPreEq]
  let a0 := keccakAbsorb 21 0x1f#8 (rowSeed rho r 0)
  let a1 := keccakAbsorb 21 0x1f#8 (rowSeed rho r 1)
  let a2 := keccakAbsorb 21 0x1f#8 (rowSeed rho r 2)
  let p2_0 := keccakPermuteN 2 a0; let p2_1 := keccakPermuteN 2 a1; let p2_2 := keccakPermuteN 2 a2
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ c0' c1' c2' st', m' = [.init (ab 0) .full st', .init rcPtr .discarded rcBytes] ∧
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) 3)) c0' ∧
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) 3)) c1' ∧
      ClampedCntInv (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) 3)) c2' ∧
      (c0' < 256 ∨ c1' < 256 ∨ c2' < 256) ∧ RefillStackInv (ab 0) rcPtr rho p2_0 p2_1 p2_2 c0' c1' c2' st' ∧
      out = .jump 88 (encEval (ab 0) rcPtr (mkA88Sym r p2_0 p2_1 p2_2)) []) ∨
    (∃ st', m' = [.init (ab 0) .full st', .init rcPtr .discarded rcBytes] ∧
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 0) 3)).length ∧
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 1) 3)).length ∧
      256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed rho r 2) 3)).length ∧
      st'.length = 16896 ∧ Phase1ConstsInv (ab 0) rho st' ∧
      out = .jump 5 (encEval (ab 0) rcPtr (mkA5Sym r)) [])
  have hReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop 13 (encEval (ab 0) rcPtr (mkB13Sym r a0 a1)) []
      [.init (ab 0) .full st4, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
    refine row_b13_to_b18 hAlign0 hRcLen hRcAll hRho hr hL4 hP1_4 hZ4 hK13 fun st5 hL5 hP1_5 hZ5 hA01C hA01T hA2Sl => ?_
    refine row_b18_to_b23 hAlign0 hRcLen hRcAll hL5 hP1_5 hZ5 hA01C hA01T hA2Sl fun st6 hL6 hP1_6 hZ6 hA01C6 hA22C6 hA22T6 hP1Sl => ?_
    refine row_b23_to_b28 hAlign0 hRcLen hRcAll hL6 hP1_6 hZ6 hA01C6 hA22C6 hA22T6 hP1Sl fun st7 hL7 hP1_7 hZ7 hA01C7 hA22C7 hA22T7 hP1_01 hP2Sl => ?_
    refine row_b28_to_b33 hAlign0 hRcLen hRcAll hL7 hP1_7 hZ7 hA01C7 hA22C7 hA22T7 hP1_01 hP2Sl fun st8 hL8 hP1_8 hZ8 hA01C8 hA22C8 hP1_01_8 hP2_01_8 hP1_2Sl => ?_
    refine row_b33_to_b38 hAlign0 hRcLen hRcAll hL8 hP1_8 hZ8 hA01C8 hA22C8 hP1_01_8 hP2_01_8 hP1_2Sl fun st9 hL9 hP1_9 hZ9 hA01C9 hA22C9 hP1_01_9 hP2_01_9 hP1_22 hP2_22Sl => ?_
    refine row_b38_to_b45 hAlign0 hRcLen hL9 hP1_9 hZ9 hA01C9 hA22C9 hP1_01_9 hP2_01_9 hP1_22 hP2_22Sl fun st15 hL15 hP1_15 hZ15 hP2_01_15 hP2_22All_15 hBuf0 hBuf1 hBuf2 => ?_
    rw [shake128FirstBlocks_three_eq_extract] at hBuf0 hBuf1 hBuf2
    have hEq0 : keccakF1600 (keccakF1600 a0) = p2_0 := by simp [p2_0, keccakPermuteN]
    have hEq1 : keccakF1600 (keccakF1600 a1) = p2_1 := by simp [p2_1, keccakPermuteN]
    have hEq2 : keccakF1600 (keccakF1600 a2) = p2_2 := by simp [p2_2, keccakPermuteN]
    rw [hEq0, hEq1] at hP2_01_15 ⊢; rw [hEq2] at hP2_22All_15 ⊢
    exact row_b45_to_exit hAlign0 hRcLen hL15 hP1_15 hZ15 hP2_01_15 hP2_22All_15 hBuf0 hBuf1 hBuf2
      (fun c0' c1' c2' st' hC0 hC1 hC2 hOr hSI => ProofLib.Core.V5.BufReachesAux.done _ _ _ _ (Or.inl ⟨c0', c1', c2', st', rfl, hC0, hC1, hC2, hOr, hSI, rfl⟩))
      (fun st' hG0 hG1 hG2 hL' hP' => ProofLib.Core.V5.BufReachesAux.done _ _ _ _ (Or.inr ⟨st', rfl, hG0, hG1, hG2, hL', hP', rfl⟩))
  refine wpBlockPartial_of_bufReaches hReach
    (fun nb nvs nrs m' hStop => ?_)
    (fun _ _ _ hStop => by rcases hStop with ⟨_, _, _, _, _, _, _, _, _, _, hO⟩ | ⟨_, _, _, _, _, _, _, hO⟩ <;> cases hO)
  rcases hStop with ⟨c0', c1', c2', st', hM, hC0, hC1, hC2, hOr, hSI, hO⟩ | ⟨st', hM, hG0, hG1, hG2, hL', hP', hO⟩
  · cases hO; subst hM
    simpa [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp, sepConj_assoc] using hLoop c0' c1' c2' st' hC0 hC1 hC2 hOr hSI
  · cases hO; subst hM
    simpa [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp, sepConj_assoc] using hDone st' hG0 hG1 hG2 hL' hP'

/-- Stage 7n: Row epilogue `b5 → b6 → b7 → b8` for `r = 0 ∨ r = 1` using `chunk16` stack reads. -/
private theorem row_epilogue_buf_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcPtr : BitVec 64}
    {rcBytes : List (BitVec 8)} (hAlign0 : (ab 0).toNat % 16 = 0) (_hRcLen : rcBytes.length = 192)
    {rho stack : List (BitVec 8)} {r : Nat} (hr : r = 0 ∨ r = 1)
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack)
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 → Phase1ConstsInv (ab 0) rho stack' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 8
        ((mkB8Sym (r + 1)).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) rcPtr)))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    EncReach symAddr ab tls rcPtr rcBytes Stop rs 5 ((encEval (ab 0) rcPtr (mkA5Sym r))) stack := by
  have hEval : ∀ (st1 st2 : List (BitVec 8)),
      (match encStepLogBrT (encChunk16Rd stack) 5 (mkA5Sym r) [] .empty true with
       | some (b6, s6, wl1, _, al1) =>
           if Nat.beq b6 6 && al1 && MlKemV5SymEngine.extEnvAllExact s6 && wlogDisjointSlots wl1 (phase1ConstEntries rho) then
             match encStepLogBrT (encChunk16Rd st1) 6 s6 [] .empty true with
             | some (b7, s7, wl2, _, al2) =>
                 if Nat.beq b7 7 && al2 && MlKemV5SymEngine.extEnvAllExact s7 && wlogDisjointSlots wl2 (phase1ConstEntries rho) then
                   match encStepLogCondBrT (encChunk16Rd st2) 7 s7 [] .empty true with
                   | some (cv, _, _, eb, eS, wl3, _, al3) =>
                       if Nat.beq eb 8 && al3 && wlogDisjointSlots wl3 (phase1ConstEntries rho) then
                         some (cv, eS)
                       else none
                   | none => none
                 else none
             | none => none
           else none
       | none => none) = some (.val (.bool false), mkB8Sym (r + 1)) := by
    intro st1 st2; rcases hr with rfl | rfl <;> rfl_kernel
  have h50 := hEval [] []
  cases hSt5 : encStepLogBrT (encChunk16Rd stack) 5 (mkA5Sym r) [] .empty true with
  | none => rw [hSt5] at h50; cases h50
  | some p5 =>
  rcases p5 with ⟨b6, s6, wl1, wt1, al1⟩
  rw [hSt5] at h50; dsimp only at h50
  split at h50
  · rename_i hC5
    have hC5' := hC5
    simp only [Bool.and_eq_true, Nat.beq_eq] at hC5'
    rcases hC5' with ⟨⟨⟨rfl, rfl⟩, hEx6⟩, hDis1⟩
    refine encaps1_bufReaches_br_of_stepLogBrT (stack0 := stack) (wlog := []) hAlign0 hLen (encChunk16Rd_sound hLen)
      (fun _ _ _ _ h => by cases h) (by rcases hr with rfl | rfl <;> rfl) rfl rfl (fun _ => rfl) hSt5 fun hVal1 _ _ => ?_
    set st1 := MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) stack wl1
    have hL1 : st1.length = 16896 :=
      (MlKemV5SymEngine.applyWritesRev_length _ _ _ (hLen.symm ▸ hVal1)).trans hLen
    have hP1_1 := phase1ConstsInv_of_wlog (rcPtr := rcPtr) hLen hVal1 hP1 hDis1
    have h60 := hEval st1 []
    rw [hSt5] at h60; dsimp only at h60
    simp only [hC5, ↓reduceIte] at h60
    cases hSt6 : encStepLogBrT (encChunk16Rd st1) 6 s6 [] .empty true with
    | none => rw [hSt6] at h60; cases h60
    | some p6 =>
    rcases p6 with ⟨b7, s7, wl2, wt2, al2⟩
    rw [hSt6] at h60; dsimp only at h60
    split at h60
    · rename_i hC6
      have hC6' := hC6
      simp only [Bool.and_eq_true, Nat.beq_eq] at hC6'
      rcases hC6' with ⟨⟨⟨rfl, rfl⟩, hEx7⟩, hDis2⟩
      refine encaps1_bufReaches_br_of_stepLogBrT (stack0 := st1) (wlog := []) hAlign0 hL1 (encChunk16Rd_sound hL1)
        (fun _ _ _ _ h => by cases h) hEx6 rfl rfl (fun _ => rfl) hSt6 fun hVal2 _ _ => ?_
      set st2 := MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) st1 wl2
      have hL2 : st2.length = 16896 :=
        (MlKemV5SymEngine.applyWritesRev_length _ _ _ (hL1.symm ▸ hVal2)).trans hL1
      have hP1_2 := phase1ConstsInv_of_wlog (rcPtr := rcPtr) hL1 hVal2 hP1_1 hDis2
      have h70 := hEval st1 st2
      rw [hSt5] at h70; dsimp only at h70
      simp only [hC5, ↓reduceIte, hSt6, hC6] at h70
      cases hSt7 : encStepLogCondBrT (encChunk16Rd st2) 7 s7 [] .empty true with
      | none => rw [hSt7] at h70; cases h70
      | some p7 =>
      rcases p7 with ⟨cv, tb, tS, eb, eS, wl3, wt3, al3⟩
      rw [hSt7] at h70; dsimp only at h70
      split at h70
      · rename_i hC7
        simp only [Bool.and_eq_true, Nat.beq_eq] at hC7
        rcases hC7 with ⟨⟨rfl, rfl⟩, hDis3⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h70
        rcases h70 with ⟨rfl, rfl⟩
        refine encaps1_bufReaches_condBr_of_stepLogCondBrT (stack0 := st2) (wlog := []) hAlign0 hL2 (encChunk16Rd_sound hL2)
          (fun _ _ _ _ h => by cases h) hEx7 rfl rfl (fun _ => rfl) hSt7 rfl fun hVal3 _ _ => ?_
        set st3 := MlKemV5SymEngine.applyWritesRev (refillBases (ab 0) rcPtr) st2 wl3
        have hL3 : st3.length = 16896 :=
          (MlKemV5SymEngine.applyWritesRev_length _ _ _ (hL2.symm ▸ hVal3)).trans hL2
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hCont st3 hL3 (phase1ConstsInv_of_wlog (rcPtr := rcPtr) hL2 hVal3 hP1_2 hDis3)
      · cases h70
    · cases h60
  · cases h50
end

/-- Row driver from `b8` (`r = 0`): runs terminating rows `0 .. r₀ - 1` and diverges inside row `r₀`. -/
private theorem encaps1_rows_diverge_wpBlockPartial
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {rcPtr : BitVec 64} {rcBytes : List (BitVec 8)} {F : SepProp}
    (hMemset : ∀ bs : List (BitVec 8), envCtx.calls 1 1 (MlKemV5SymEngine.memsetFullV4Spec 1 bs))
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hAlign0 : (ab 0).toNat % 16 = 0)
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    {rho stack : List (BitVec 8)} (hRho : 32 ≤ rho.length)
    (hDiv : ¬ Shake128MatrixTerminates (rho.take 32) 3)
    (hLen : stack.length = 16896) (hP1 : Phase1ConstsInv (ab 0) rho stack) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 8
        (encEval (ab 0) rcPtr (mkB8Sym 0)) := by
  have hRunDivRow : ∀ (r : Nat), r < 3 → ∀ (st : List (BitVec 8)), ¬ RowTerm3 rho r →
      st.length = 16896 → Phase1ConstsInv (ab 0) rho st →
      (ptsTo (ab 0) .full st ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢ EncWp envCtx cfg ab onExit post tailPost 8 (encEval (ab 0) rcPtr (mkB8Sym r)) :=
    fun r hr st hNotTerm hL hP => row_init_wpBlockPartial hMemset hab hAlign0 hRcLen hRcAll hRho hr hL hP
      (fun _ _ _ _ hI0 hI1 hI2 _ hSI => refill_diverge_wpBlockPartial hAlign0 hRcLen hRcAll hr hNotTerm (extra := 0) hI0 hI1 hI2 hSI)
      (fun _ hG0 hG1 hG2 _ _ => by exfalso; have hLt := not_rowTerm3_some_lt256 hNotTerm 0; simp only [Nat.zero_add] at hLt; rcases hLt with h | h | h <;> omega)
  have hStepBuf : ∀ {bid1 bid2 : BlockId} {a1 a2 : List Val} {st : List (BitVec 8)},
      (∀ Stop, (∀ st'', st''.length = 16896 → Phase1ConstsInv (ab 0) rho st'' → Stop (.jump bid2 a2 []) [.init (ab 0) .full st'', .init rcPtr .discarded rcBytes]) →
        EncReach envCtx.symAddr ab cfg.tlsBase rcPtr rcBytes Stop [] bid1 a1 st) →
      (∀ st'', st''.length = 16896 → Phase1ConstsInv (ab 0) rho st'' →
        (ptsTo (ab 0) .full st'' ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢ EncWp envCtx cfg ab onExit post tailPost bid2 a2) →
      (ptsTo (ab 0) .full st ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢ EncWp envCtx cfg ab onExit post tailPost bid1 a1 :=
    fun {bid1 bid2 a1 a2 st} hR hNext => by
      rw [encBufMem_eq]
      refine wpBlockPartial_of_bufReaches (hR (fun out m' => ∃ st'', m' = [.init (ab 0) .full st'', .init rcPtr .discarded rcBytes] ∧
            st''.length = 16896 ∧ Phase1ConstsInv (ab 0) rho st'' ∧ out = .jump bid2 a2 []) fun st'' hL'' hP'' => ⟨st'', rfl, hL'', hP'', rfl⟩)
        (fun _ _ _ _ ⟨st'', hM, hL'', hP'', hO⟩ => by cases hO; subst hM; rw [← encBufMem_eq]; exact hNext st'' hL'' hP'')
        (fun _ _ _ ⟨_, _, _, _, hO⟩ => by cases hO)
  have hRunTermRow : ∀ (r : Nat), (r = 0 ∨ r = 1) → ∀ (st : List (BitVec 8)), RowTerm3 rho r →
      st.length = 16896 → Phase1ConstsInv (ab 0) rho st →
      (∀ st', st'.length = 16896 → Phase1ConstsInv (ab 0) rho st' →
        (ptsTo (ab 0) .full st' ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢ EncWp envCtx cfg ab onExit post tailPost 8 (encEval (ab 0) rcPtr (mkB8Sym (r + 1)))) →
      (ptsTo (ab 0) .full st ∗ ptsTo rcPtr .discarded rcBytes ∗ F) ⊢ EncWp envCtx cfg ab onExit post tailPost 8 (encEval (ab 0) rcPtr (mkB8Sym r)) :=
    fun r hr st hTermR hL hP hNext =>
      let hEpi := fun st' hL' hP' => hStepBuf (fun _ hDone => row_epilogue_buf_sound hAlign0 hRcLen hr hL' hP' fun s h1 h2 => ProofLib.Core.V5.BufReachesAux.done _ _ _ _ (hDone s h1 h2)) hNext
      row_init_wpBlockPartial hMemset hab hAlign0 hRcLen hRcAll hRho (by omega) hL hP
        (fun _ _ _ st' hI0 hI1 hI2 _ hSI => hStepBuf (fun _ hDone => refill_term_buf_sound hAlign0 hRcLen hRcAll (by omega) hTermR (fun s h1 h2 => ProofLib.Core.V5.BufReachesAux.done _ _ _ _ (hDone s h1 h2)) (extra := 0) hI0 hI1 hI2 hSI) hEpi)
        (fun st' _ _ _ hL' hP' => hEpi st' hL' hP')
  have hDiv' : ¬ Shake128MatrixTerminates rho 3 := fun hT => hDiv fun i j hi hj =>
    let ⟨n, hn⟩ := hT i j hi hj; ⟨n, by simpa [List.take_take] using hn⟩
  rcases exists_first_div_row3 hDiv' with ⟨r₀, hr₀, hPrev, hNot⟩
  rcases (show r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 by omega) with rfl | rfl | rfl
  · exact hRunDivRow 0 (by omega) stack hNot hLen hP1
  · exact hRunTermRow 0 (Or.inl rfl) stack (hPrev 0 (by omega)) hLen hP1 fun st1 hL1 hP1_1 => hRunDivRow 1 (by omega) st1 hNot hL1 hP1_1
  · exact hRunTermRow 0 (Or.inl rfl) stack (hPrev 0 (by omega)) hLen hP1 fun st1 hL1 hP1_1 =>
      hRunTermRow 1 (Or.inr rfl) st1 (hPrev 1 (by omega)) hL1 hP1_1 fun st2 hL2 hP1_2 => hRunDivRow 2 (by omega) st2 hNot hL2 hP1_2

/-! ### Section 8: Phase 1 (`b0 → b2 → b3 → b4 → b8`), ABI Lowering, and Top Wrapper -/

private def p1SymMapExt : SymId → Int → Option MlKemV5SymEngine.ExtVal :=
  MlKemV5SymEngine.symMapOfBase fun
    | 3 => some (.ptr 3 0) | 4 => some (.ptr 4 0) | 5 => some (.ptr 5 0) | 6 => some (.ptr 6 0)
    | _ => none

private def p1AllocaMapExt : AllocaId → Int → Option MlKemV5SymEngine.ExtVal :=
  MlKemV5SymEngine.allocaMapOfBase fun | 0 => some (.ptr 0 0) | _ => none

private def p1Bases (ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => hdrPtr | 2 => randPtr | 3 => ro0Ptr | 4 => ro10Ptr | 5 => rcPtr | 6 => ro20Ptr | _ => 0#64

private theorem p1SymMapExt_ok {envCtx : Arm64EnvCtx} {ab0 hdrPtr randPtr : BitVec 64} :
    ∀ s addend ev, p1SymMapExt s addend = some ev →
      ev.Matches (p1Bases ab0 hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
        (envCtx.symAddr 5) (envCtx.symAddr 6)) (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) :=
  MlKemV5SymEngine.symMapOfBase_sound fun s ev hs => by
    match s with
    | 3 | 4 | 5 | 6 => simp at hs; subst hs; simp [MlKemV5SymEngine.ExtVal.Matches, p1Bases]
    | 0 | 1 | 2 | _ + 7 => simp at hs

private theorem p1AllocaMapExt_ok {ab : AllocaId → BitVec 64}
    {hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64} :
    ∀ slot off ev, p1AllocaMapExt slot off = some ev →
      ev.Matches (p1Bases (ab 0) hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr)
        (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  MlKemV5SymEngine.allocaMapOfBase_sound fun slot ev hs => by
    cases slot with
    | zero => simp at hs; subst hs; simp [MlKemV5SymEngine.ExtVal.Matches, p1Bases]
    | succ _ => simp at hs

private def p1RoBufs (hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8))
    (vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 : BitVec 128) : List MlKemV5SymEngine.ExtBuf :=
  [ { base := hdrPtr, len := 64, dq := dqHdr, constBytes := some hdr64, readConst := false,
      slots := [(0, .w128, .val (.v128 vH0)), (16, .w128, .val (.v128 vH1)),
                (32, .w128, .val (.v128 vH2)), (48, .w128, .val (.v128 vH3))] },
    { base := randPtr, len := 32, dq := dqRand, constBytes := some randBytes, readConst := false,
      slots := [(0, .w128, .val (.v128 vR0)), (16, .w128, .val (.v128 vR1))] },
    { base := ro0Ptr, len := 16, dq := .discarded, constBytes := some encaps1SampleRo0Bytes,
      readConst := false, slots := [(0, .w128, .val (.v128 vRo0))] },
    { base := ro10Ptr, len := 16, dq := .discarded, constBytes := some encaps1SampleRo10Bytes,
      readConst := false, slots := [(0, .w128, .val (.v128 vRo10))] },
    { base := rcPtr, len := 0, dq := .discarded, constBytes := some [], readConst := false },
    { base := ro20Ptr, len := 16, dq := .discarded, constBytes := some encaps1SampleRo20Bytes,
      readConst := false, slots := [(0, .w128, .val (.v128 vRo20))] } ]

private def p1RoCells (hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) : BufMem :=
  [ .init hdrPtr dqHdr hdr64, .init randPtr dqRand randBytes,
    .init ro0Ptr .discarded encaps1SampleRo0Bytes,
    .init ro10Ptr .discarded encaps1SampleRo10Bytes,
    .init rcPtr .discarded [],
    .init ro20Ptr .discarded encaps1SampleRo20Bytes ]

private theorem p1RoBufs_match (ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) {hdr64 randBytes : List (BitVec 8)}
    {vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 : BitVec 128}
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hVH0 : vH0 = word128OfBytesLE hdr64 0) (hVH1 : vH1 = word128OfBytesLE hdr64 16)
    (hVH2 : vH2 = word128OfBytesLE hdr64 32) (hVH3 : vH3 = word128OfBytesLE hdr64 48)
    (hVR0 : vR0 = word128OfBytesLE randBytes 0) (hVR1 : vR1 = word128OfBytesLE randBytes 16)
    (hVRo0 : vRo0 = word128OfBytesLE encaps1SampleRo0Bytes 0)
    (hVRo10 : vRo10 = word128OfBytesLE encaps1SampleRo10Bytes 0)
    (hVRo20 : vRo20 = word128OfBytesLE encaps1SampleRo20Bytes 0) :
    MlKemV5SymEngine.ExtBufsMatch (p1Bases ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr)
      (p1RoBufs hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes
        vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20)
      (p1RoCells hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes) := by
  have hDec : ∀ {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128},
      off + 16 ≤ bs.length → v = word128OfBytesLE bs off →
      off + MemW.w128.bytes ≤ bs.length ∧ Val.decodeLE .w128 ((bs.drop off).take MemW.w128.bytes) = .v128 v :=
    fun hB hV => ⟨hB, by rw [hV, ← AtomSep.Pure.leBytes128_word128OfBytesLE hB]; exact ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 _) rfl⟩
  have hOne : ∀ {base : BitVec 64} {bs : List (BitVec 8)} {v : BitVec 128},
      bs.length = 16 → v = word128OfBytesLE bs 0 →
      ({ base := base, len := 16, dq := .discarded, constBytes := some bs, readConst := false,
         slots := [(0, .w128, .val (.v128 v))] } : MlKemV5SymEngine.ExtBuf).Matches
        (p1Bases ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr) (.init base .discarded bs) := fun {base bs v} hL hV => by
    simpa [hL] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (dq := .discarded) (bs := bs) (by omega)
      (fun _ _ _ hm => by rcases List.mem_singleton.mp hm with ⟨rfl, rfl, rfl⟩; exact hDec (by omega) hV) true false
  refine MlKemV5SymEngine.extBufsMatch_cons (by
      have hH := hHdr; simpa [hHdr] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (dq := dqHdr) (bs := hdr64) (by omega)
        (fun _ _ _ hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                            rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                            · exact hDec (by omega) hVH0
                            · exact hDec (by omega) hVH1
                            · exact hDec (by omega) hVH2
                            · exact hDec (by omega) hVH3) true false)
    (MlKemV5SymEngine.extBufsMatch_cons (by
      have hR := hRand; simpa [hRand] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (dq := dqRand) (bs := randBytes) (by omega)
        (fun _ _ _ hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                            rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                            · exact hDec (by omega) hVR0
                            · exact hDec (by omega) hVR1) true false)
    (MlKemV5SymEngine.extBufsMatch_cons (hOne (by decide) hVRo0)
    (MlKemV5SymEngine.extBufsMatch_cons (hOne (by decide) hVRo10)
    (MlKemV5SymEngine.extBufsMatch_cons (MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (dq := .discarded) (bs := []) (by decide) false)
    (MlKemV5SymEngine.extBufsMatch_cons (hOne (by decide) hVRo20) (MlKemV5SymEngine.extBufsMatch_nil _))))))

private theorem p1RoCells_eq {ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64}
    {dqHdr dqRand : Dfrac} {hdr64 randBytes : List (BitVec 8)}
    {vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 : BitVec 128} {rest : BufMem}
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hM : MlKemV5SymEngine.ExtBufsMatch (p1Bases ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr)
      (p1RoBufs hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes
        vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20) rest) :
    rest = p1RoCells hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes := by
  obtain ⟨c1, r1, rfl, h1, hM1⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM
  obtain ⟨c2, r2, rfl, h2, hM2⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM1
  obtain ⟨c3, r3, rfl, h3, hM3⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM2
  obtain ⟨c4, r4, rfl, h4, hM4⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM3
  obtain ⟨c5, r5, rfl, h5, hM5⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM4
  obtain ⟨c6, r6, rfl, h6, hM6⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM5
  cases MlKemV5SymEngine.extBufsMatch_nil_elim hM6
  rw [extBuf_unchanged_eq h1 rfl hHdr rfl, extBuf_unchanged_eq h2 rfl hRand rfl,
    extBuf_unchanged_eq h3 rfl rfl rfl, extBuf_unchanged_eq h4 rfl rfl rfl,
    extBuf_unchanged_eq h5 rfl rfl rfl, extBuf_unchanged_eq h6 rfl rfl rfl]
  rfl

private theorem p1_interpBufMem_eq {ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64}
    {dqHdr dqRand : Dfrac} {st hdr64 randBytes : List (BitVec 8)} {F : SepProp} :
    (ptsTo ab0 .full st ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
      ptsTo ro0Ptr .discarded encaps1SampleRo0Bytes ∗
      ptsTo ro10Ptr .discarded encaps1SampleRo10Bytes ∗
      ptsTo ro20Ptr .discarded encaps1SampleRo20Bytes ∗ F) =
    (interpBufMem arm64V4Arch.logic
      (.init ab0 .full st :: p1RoCells hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes) ∗ F) := by
  simp only [p1RoCells, interpBufMem, ProofLib.Core.V5.interpBufCell,
    ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj, ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo,
    ProofLib.Arm64.V4.arm64V4Arch_logic_emp, AtomSep.ptsTo_nil, emp_sepConj, sepConj_emp, sepConj_assoc]

private theorem p1_bases_agree {ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64}
    {dqHdr dqRand : Dfrac} {hdr64 randBytes : List (BitVec 8)}
    {vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 : BitVec 128} {eb0 : MlKemV5SymEngine.ExtBuf}
    (hB0 : eb0.base = ab0) :
    ∀ i eb, (eb0 :: p1RoBufs hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes
      vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20)[i]? = some eb →
      eb.base = p1Bases ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr i := by
  intro i eb hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [p1RoBufs, p1Bases] at hi ⊢ <;> (subst hi; first | exact hB0 | rfl)

private theorem lane64_word128OfBytesLE_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨0, by decide⟩ = word64OfBytesLE bs off := by
  rw [← Ntt768SimdBase.pure_lane64_eq (word128OfBytesLE bs off) ⟨0, by decide⟩]
  exact AtomSep.Pure.lane64_word128OfBytesLE bs off (i := 0) (by decide)

private theorem lane64_word128OfBytesLE_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨1, by decide⟩ = word64OfBytesLE bs (off + 8) := by
  rw [← Ntt768SimdBase.pure_lane64_eq (word128OfBytesLE bs off) ⟨1, by decide⟩]
  exact AtomSep.Pure.lane64_word128OfBytesLE bs off (i := 1) (by decide)

private theorem extBuf_slot64_bytes {bases : Nat → BitVec 64} {eb : MlKemV5SymEngine.ExtBuf}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {ev : MlKemV5SymEngine.ExtVal}
    {v : BitVec 64}
    (hM : eb.Matches bases (.init base dq bs))
    (hLk : MlKemV5SymEngine.lookupSlot off .w64 eb.slots = some ev)
    (hEv : ev.Matches bases (.int .w64 v)) (hEx : MlKemV5SymEngine.extValIsExact ev = true) :
    (bs.drop off).take 8 = leBytes64 v := by
  have ⟨hLe, hDec⟩ := hM.get_slot hLk
  have hEq : Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 v := by
    rw [MlKemV5SymEngine.ExtVal.eq_eval_of_matches hEx hDec,
      ← MlKemV5SymEngine.ExtVal.eq_eval_of_matches hEx hEv]
  have hSl : ((bs.drop off).take 8).length = 8 := by simp [MemW.bytes] at hLe ⊢; omega
  exact (Val.encodeLE_decodeLE .w64 hSl).symm.trans (by simpa [Val.encodeLE] using congrArg (Val.encodeLE .w64) hEq)

private theorem step_p1_b0_to_b2
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64} {F : SepProp}
    (hss : 32 ≤ ssLen.toNat)
    (hCont : ∀ st0 : List (BitVec 8), st0.length = 16896 →
      (ptsTo (ab 0) .full st0 ∗ F) ⊢
        EncWp envCtx cfg ab onExit post tailPost 2
          [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
           .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr,
           .int .w64 (ab 0 + 16960#64)]) :
    (ptsToUninit (ab 0) 16896 ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 0
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] := by
  let blk0 := mlkemV5Encaps1_l1.blocks.getD 0 ⟨[], [], .unreachable⟩
  let blk2 := mlkemV5Encaps1_l1.blocks.getD 2 ⟨[], [], .unreachable⟩
  let bases : Nat → BitVec 64 := fun _ => ab 0
  let sargs0 : List MlKemV5SymEngine.ExtVal :=
    [.val (.int .w64 sretPtr), .val (.int .w64 hdrPtr), .val (.int .w64 randPtr),
     .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.int .w64 ssPtr), .val (.int .w64 ssLen)]
  rcases (⟨_, _, rfl, rfl, rfl, by simp [MlKemV5SymEngine.segsContig, Val.encodeLE, leBytes64, MemW.bytes]⟩ :
    ∃ e1 segs1,
      MlKemV5SymEngine.stepUninitOpsFast { align0 := false } bases (fun _ _ => none) p1AllocaMapExt
        blk0.ops sargs0.reverse [.uninit 0 16896] = some (e1, segs1) ∧
      MlKemV5SymEngine.extEnvGet e1 1 = .val (.bool (evalCmpPred .uge .w64 ssLen 32#64)) ∧
      [22, 21, 20, 19, 18, 17, 15].map (MlKemV5SymEngine.extEnvGet e1) =
        [.val (.int .w64 sretPtr), .val (.int .w64 hdrPtr), .val (.int .w64 randPtr),
         .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.int .w64 ssPtr), .ptr 0 16960] ∧
      MlKemV5SymEngine.segsContig 0 segs1 16896) with ⟨e1, segs1, hStep, hC1, hTArgs, hContig⟩
  refine Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab post tailPost (fun o _ => onExit o) 0 _)
  refine MlKemV5SymEngine.wpBlockStep_enter_arm64 (show mlkemV5Encaps1_l1.blocks[0]? = some blk0 from rfl) ?_
  rw [show (ptsToUninit (ab 0) 16896 ∗ F) = (MlKemV5SymEngine.interpStackSegs (bases 0) [.uninit 0 16896] ∗ F) by
      simp [MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, bases, sepConj_emp],
    show blk0.ops = blk0.ops ++ [] from (List.append_nil _).symm,
    show [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
      .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen].reverse =
      sargs0.reverse.map (MlKemV5SymEngine.ExtVal.eval bases) from rfl]
  refine MlKemV5SymEngine.wpOps_of_stepUninitOpsFast (ecfg := { align0 := false }) (bases := bases)
    (symMap := fun _ _ => none) (allocaMap := p1AllocaMapExt) (fun h => by cases h) (fun _ _ _ h => by cases h)
    (MlKemV5SymEngine.allocaMapOfBase_sound fun slot ev hs => by cases slot with | zero => simp at hs; subst hs; simp [MlKemV5SymEngine.ExtVal.Matches, bases] | succ _ => simp at hs)
    rfl (by simp [MlKemV5SymEngine.StackSeg.wf]) hStep ?_
  simp only [ProofLib.V4.wpOps, show blk0.term = .condBr 1 2 [22, 21, 20, 19, 18, 17, 15] 1 [22] from rfl,
    ProofLib.V4.wpTerm, ProofLib.Arm64.V4.arm64V4Arch_emitLeak_erased, ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj, emp_sepConj]
  have hCond : (envGet (e1.map (MlKemV5SymEngine.ExtVal.eval bases)) 1).asBool = true := by
    rw [show envGet (e1.map (MlKemV5SymEngine.ExtVal.eval bases)) 1 = (MlKemV5SymEngine.extEnvGet e1 1).eval bases by
      simp only [envGet, MlKemV5SymEngine.extEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]; cases e1[1]? <;> rfl, hC1]
    simp [MlKemV5SymEngine.ExtVal.eval, evalCmpPred, Val.asBool, BitVec.ule]; exact hss
  rw [hCond, envGetList_map_extEval, hTArgs]; simp only [List.map, MlKemV5SymEngine.ExtVal.eval, bases, ↓reduceIte]
  have hMat : ∀ (fn : V4Fn) (blk : V4Block) (tl : List Op), fn.blocks[2]? = some blk → blk.ops = .load .w128 4 :: tl →
      (∀ bs : List (BitVec 8), bs.length = 16896 → (ptsTo (ab 0) .full bs ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) 2
          [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)]) →
      (MlKemV5SymEngine.interpStackSegs (bases 0) segs1 ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) 2
          [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)] :=
    fun fn blk tl hB2' hOps2' hC =>
      Entails.trans (MlKemV5SymEngine.wpBlockStep_enter_arm64 hB2' (by
        rw [hOps2']
        refine MlKemV5SymEngine.materializeStackSegs (bases 0) (lo := 0) (hi := 16896) hContig (by decide) fun bs hLen _ => ?_
        have hBack := Entails.trans (by simpa [bases] using hC bs hLen)
          (ProofLib.V4.wpBlockPartial_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) 2 _)
        simpa only [wpBlockStep, hB2', hOps2', bases, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
          ProofLib.Arm64.V4.arm64V4Arch_emitLeak_erased, ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj,
          ProofLib.Arm64.V4.arm64V4Arch_logic_emp, emp_sepConj] using hBack))
        (wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) 2 _)
  exact hMat mlkemV5Encaps1_l1 blk2 blk2.ops.tail rfl rfl hCont

section
set_option maxRecDepth 2000
private theorem step_p1_b2_eval
    (ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr sretPtr esPtr esLen ssPtr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8))
    (vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 : BitVec 128) :
    let roBufs := p1RoBufs hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes
      vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20
    let blk2 := mlkemV5Encaps1_l1.blocks.getD 2 ⟨[], [], .unreachable⟩
    let sargs2 : List MlKemV5SymEngine.ExtVal :=
      [.val (.int .w64 sretPtr), .ptr 1 0, .ptr 2 0, .val (.int .w64 esPtr),
       .val (.int .w64 esLen), .val (.int .w64 ssPtr), .ptr 0 16960]
    ∃ e1 eb1,
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        (blk2.ops.take 77) sargs2.reverse ({ base := ab0, len := 16896 } :: roBufs) =
        some (e1, eb1 :: roBufs) ∧
      eb1.base = ab0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧
      MlKemV5SymEngine.extEnvAllExact e1 = true ∧
      [31, 29, 27].map (MlKemV5SymEngine.extEnvGet e1) = [.ptr 0 14016, .ptr 0 4304, .ptr 0 6864] ∧
      MlKemV5SymEngine.lookupSlot 14016 .w64 eb1.slots = some (.ptr 0 2224) ∧
      MlKemV5SymEngine.lookupSlot 14024 .w64 eb1.slots = some (.val (.int .w64 64#64)) ∧
      MlKemV5SymEngine.lookupSlot 14032 .w64 eb1.slots = some (.ptr 0 2224) ∧
      MlKemV5SymEngine.lookupSlot 14040 .w64 eb1.slots = some (.val (.int .w64 64#64)) ∧
      ∀ (r0 : BitVec 64) (st2 : List (BitVec 8)) (w0 w1 w2 w3 : BitVec 128),
        let eb2 : MlKemV5SymEngine.ExtBuf :=
          { base := ab0, len := 16896, constBytes := some st2, readConst := false,
            slots := [(4304, .w128, .val (.v128 w0)), (4320, .w128, .val (.v128 w1)),
                      (4336, .w128, .val (.v128 w2)), (4352, .w128, .val (.v128 w3))] }
        ∃ e2 eb2',
          MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
            (blk2.ops.drop 78) (.val (.int .w64 r0) :: e1) (eb2 :: roBufs) =
            some (e2, eb2' :: roBufs) ∧
          eb2'.base = ab0 ∧ eb2'.len = 16896 ∧ eb2'.dq = .full ∧
          MlKemV5SymEngine.extEnvAllExact e2 = true ∧
          [26, 22, 17, 96, 50, 47, 83, 45, 52, 73, 55, 69, 14].map (MlKemV5SymEngine.extEnvGet e2) =
            [ .ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1024#64), .ptr 0 16960,
              .ptr 0 14016, .ptr 0 4304, .ptr 1 0, .ptr 0 6864, .ptr 0 2488, .ptr 0 2224,
              .ptr 0 14280, .ptr 0 14016, .val (.v128 0#128) ] :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ _ _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
end

private theorem step_p1_b2_to_b3
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr : BitVec 64}
    {dqHdr dqRand : Dfrac} {stack0 hdr64 randBytes : List (BitVec 8)} {F : SepProp}
    (hKeccak : Encaps1V5Prologue.Encaps1Keccak72Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hAlign0 : (ab 0).toNat % 16 = 0)
    (hLen : stack0.length = 16896) (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (ptsTo (ab 0) .full stack' ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
        ptsTo (envCtx.symAddr 3) .discarded encaps1SampleRo0Bytes ∗
        ptsTo (envCtx.symAddr 4) .discarded encaps1SampleRo10Bytes ∗
        ptsTo (envCtx.symAddr 6) .discarded encaps1SampleRo20Bytes ∗ F) ⊢
        EncWp envCtx cfg ab onExit post tailPost 3
          [ .int .w64 (ab 0 + 4304#64), .int .w64 0#64, .int .w64 1024#64, .int .w64 (ab 0 + 16960#64),
            .int .w64 (ab 0 + 14016#64), .int .w64 (ab 0 + 4304#64), .int .w64 hdrPtr,
            .int .w64 (ab 0 + 6864#64), .int .w64 (ab 0 + 2488#64), .int .w64 (ab 0 + 2224#64),
            .int .w64 (ab 0 + 14280#64), .int .w64 (ab 0 + 14016#64), .v128 0#128 ]) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
      ptsTo (envCtx.symAddr 3) .discarded encaps1SampleRo0Bytes ∗
      ptsTo (envCtx.symAddr 4) .discarded encaps1SampleRo10Bytes ∗
      ptsTo (envCtx.symAddr 6) .discarded encaps1SampleRo20Bytes ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 2
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)] := by
  let bases := p1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6)
  generalize hVH0 : word128OfBytesLE hdr64 0 = vH0
  generalize hVH1 : word128OfBytesLE hdr64 16 = vH1
  generalize hVH2 : word128OfBytesLE hdr64 32 = vH2
  generalize hVH3 : word128OfBytesLE hdr64 48 = vH3
  generalize hVR0 : word128OfBytesLE randBytes 0 = vR0
  generalize hVR1 : word128OfBytesLE randBytes 16 = vR1
  generalize hVRo0 : word128OfBytesLE encaps1SampleRo0Bytes 0 = vRo0
  generalize hVRo10 : word128OfBytesLE encaps1SampleRo10Bytes 0 = vRo10
  generalize hVRo20 : word128OfBytesLE encaps1SampleRo20Bytes 0 = vRo20
  let roBufs := p1RoBufs hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hdr64 randBytes
    vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20
  have hRoMatch := p1RoBufs_match (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hHdr hRand
    hVH0.symm hVH1.symm hVH2.symm hVH3.symm hVR0.symm hVR1.symm hVRo0.symm hVRo10.symm hVRo20.symm
  let roCells := p1RoCells hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hdr64 randBytes
  let blk2 := mlkemV5Encaps1_l1.blocks.getD 2 ⟨[], [], .unreachable⟩
  rcases step_p1_b2_eval (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6) sretPtr esPtr esLen ssPtr dqHdr dqRand hdr64 randBytes
    vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 with
    ⟨e1, eb1, hStep1, hEb1Base, hEb1Len, hEb1Dq, hEx1, hCall1, hLk0, hLk1, hLk2, hLk3, hPart2⟩
  have hB2 : (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty).blocks[2]? =
      some (promoteBlock Mem2RegPlan.empty 2 blk2) := by
    have h0 : mlkemV5Encaps1_l1.blocks[2]? = some blk2 := rfl; simp [promoteFn, h0]
  have hOpsSplit : (promoteBlock Mem2RegPlan.empty 2 blk2).ops =
      (blk2.ops.take 77).map .orig ++ (.orig (.call 0 1 [31, 29, 27]) :: (blk2.ops.drop 78).map .orig) := by
    rw [promoteBlock_empty_ops]
    have hSp : blk2.ops = blk2.ops.take 77 ++ (.call 0 1 [31, 29, 27] :: blk2.ops.drop 78) := rfl
    conv_lhs => rw [hSp]; simp only [List.map_append, List.map_cons]
  have hTerm2 : (promoteBlock Mem2RegPlan.empty 2 blk2).term =
      .br 3 [26, 22, 17, 96, 50, 47, 83, 45, 52, 73, 55, 69, 14] := rfl
  let sargs2 : List MlKemV5SymEngine.ExtVal :=
    [.val (.int .w64 sretPtr), .ptr 1 0, .ptr 2 0, .val (.int .w64 esPtr),
     .val (.int .w64 esLen), .val (.int .w64 ssPtr), .ptr 0 16960]
  rw [p1_interpBufMem_eq (rcPtr := envCtx.symAddr 5),
    show [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
      .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 (ab 0 + 16960#64)] =
      sargs2.map (MlKemV5SymEngine.ExtVal.eval bases) by simp [sargs2, bases, p1Bases, MlKemV5SymEngine.ExtVal.eval]]
  refine Entails.trans ?_ wpBlockPartial_step_funcM
  unfold evalPromotedBlockStep; rw [hB2]; dsimp only; rw [hOpsSplit, hTerm2, ← List.map_reverse]
  refine MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := { align0 := true }) (bases := bases)
    (symMap := p1SymMapExt) (allocaMap := p1AllocaMapExt)
    (ebufs := { base := ab 0, len := 16896 } :: roBufs) (fun _ => hAlign0) (p1_bases_agree rfl)
    p1SymMapExt_ok p1AllocaMapExt_ok rfl hEx1 hStep1
    (MlKemV5SymEngine.extBufsMatch_cons
      (by simpa [hLen] using MlKemV5SymEngine.ExtBuf.Matches.init_scratch (bases := bases) (base := ab 0) (bs := stack0) (by omega))
      hRoMatch)
    fun m1 hM1 => ?_
  obtain ⟨c0, rest1, rfl, hEb1, hRo1⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM1
  rw [p1RoCells_eq hHdr hRand hRo1]
  have ⟨stack1, hC0, hL1, _⟩ := hEb1
  rw [hEb1Base, hEb1Dq] at hC0; rw [hEb1Len] at hL1; subst hC0
  have hD0 : (stack1.drop 14016).take 8 = leBytes64 (ab 0 + 2224#64) :=
    extBuf_slot64_bytes hEb1 hLk0 (by simp [MlKemV5SymEngine.ExtVal.Matches, bases, p1Bases]) rfl
  have hD1 : (stack1.drop 14024).take 8 = leBytes64 64#64 :=
    extBuf_slot64_bytes hEb1 hLk1 rfl rfl
  have hD2 : (stack1.drop 14032).take 8 = leBytes64 (ab 0 + 2224#64) :=
    extBuf_slot64_bytes hEb1 hLk2 (by simp [MlKemV5SymEngine.ExtVal.Matches, bases, p1Bases]) rfl
  have hD3 : (stack1.drop 14040).take 8 = leBytes64 64#64 :=
    extBuf_slot64_bytes hEb1 hLk3 rfl rfl
  let desc32 := leBytes64 (ab 0 + 2224#64) ++ leBytes64 64#64 ++ leBytes64 (ab 0 + 2224#64) ++ leBytes64 64#64
  have hDescEq : (stack1.drop 14016).take 32 = desc32 := by
    have h1 := MlKemV5SymEngine.slice_append_eq (bs := stack1) (off := 14016) (l1 := 8) (l2 := 8) (by omega)
    have h2 := MlKemV5SymEngine.slice_append_eq (bs := stack1) (off := 14016) (l1 := 16) (l2 := 8) (by omega)
    have h3 := MlKemV5SymEngine.slice_append_eq (bs := stack1) (off := 14016) (l1 := 24) (l2 := 8) (by omega)
    rw [← h3, ← h2, ← h1, hD0, hD1, hD2, hD3]
  set msg := (stack1.drop 2224).take 64
  set out0 := (stack1.drop 4304).take 64
  set out1 := (stack1.drop 6864).take 64
  have hMsgLen : msg.length = 64 := by simp [msg, hL1]
  have hOut0Len : out0.length = 64 := by simp [out0, hL1]
  have hOut1Len : out1.length = 64 := by simp [out1, hL1]
  rcases hKeccak (ab 0 + 2224#64) msg out0 out1 hMsgLen hOut0Len hOut1Len
    (MlKemV5SymEngine.bv64_add_toNat_le hab (by omega)) with ⟨spec, hCallsSpec, hSpecPre, hSpecPost⟩
  simp only [evalPromotedOps]
  rw [envGetList_map_extEval, hCall1]
  simp only [List.map, MlKemV5SymEngine.ExtVal.eval, bases, p1Bases]
  have hSpA := MlKemV5SymEngine.ptsTo_split_two_ordered (base := ab 0) (dq := .full) (bs := stack1)
    (o1 := 2224) (l1 := 64) (o2 := 14016) (l2 := 32) (by omega) (by omega) (by omega)
  let midBs := (stack1.drop 2288).take 11728
  have hMidLen : midBs.length = 11728 := by simp [midBs, hL1]
  have hSpB := MlKemV5SymEngine.ptsTo_split_two_ordered (base := ab 0 + 2288#64) (dq := .full) (bs := midBs)
    (o1 := 2016) (l1 := 64) (o2 := 4576) (l2 := 64) (by omega) (by omega) (by omega)
  have hOut0Mid : (midBs.drop 2016).take 64 = out0 := by
    simpa [midBs, out0] using MlKemV5SymEngine.slice_of_slice (bs := stack1) (o1 := 2288) (l1 := 11728) (o2 := 2016) (l2 := 64) (by omega)
  have hOut1Mid : (midBs.drop 4576).take 64 = out1 := by
    simpa [midBs, out1] using MlKemV5SymEngine.slice_of_slice (bs := stack1) (o1 := 2288) (l1 := 11728) (o2 := 4576) (l2 := 64) (by omega)
  let remF : SepProp :=
    ptsTo (ab 0) .full (stack1.take 2224) ∗
    ptsTo (ab 0 + 2288#64) .full (midBs.take 2016) ∗
    ptsTo (ab 0 + 4368#64) .full ((midBs.drop 2080).take 2496) ∗
    ptsTo (ab 0 + 6928#64) .full (midBs.drop 4640) ∗
    ptsTo (ab 0 + 14048#64) .full (stack1.drop 14048) ∗
    (interpBufMem arm64V4Arch.logic roCells ∗ F)
  refine arm64WpFuncM_call spec hCallsSpec (F := remF) ?_ fun rets => ?_
  · refine Entails.trans ?_ (sepConj_mono (hSpecPre _ _ _
      (MlKemV5SymEngine.bv64_add_toNat_le hab (by omega))
      (MlKemV5SymEngine.bv64_add_toNat_le hab (by omega))
      (MlKemV5SymEngine.bv64_add_toNat_le hab (by omega))) (Entails.refl _))
    dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell]
    simp only [ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj, ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo]
    rw [hSpA, hDescEq]; change ((_ ∗ _ ∗ ptsTo (ab 0 + 2288#64) .full midBs ∗ _ ∗ _) ∗ _) ∗ _ ⊢ _
    rw [hSpB, hOut0Mid, hOut1Mid]
    simp only [MlKemV5SymEngine.bv64_add_ofNat_add]; dsimp only [remF]
    sep_perm
  · refine Entails.trans (sepConj_mono (Entails.refl _) (hSpecPost _ _ _ rets)) ?_
    have hPull : ∀ (X A B C D : SepProp) (P : Prop),
        (X ∗ (A ∗ B ∗ C ∗ D ∗ ⌜P⌝)) ⊢ (⌜P⌝ ∗ (X ∗ A ∗ B ∗ C ∗ D)) :=
      fun _ _ _ _ _ _ => by sep_perm
    refine Entails.trans (hPull ..) (pure_sepConj_elim_left fun ⟨r0, hr0⟩ => ?_)
    subst hr0
    have h512Len : (sha3_512List msg).length = 64 := by
      rw [LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase.sha3_512List_eq_extract8]
      simp [unpackLane64, List.range_succ]
    generalize sha3_512List msg = h512 at h512Len ⊢
    let midBs1 := updateBytes midBs 2016 h512
    let midBs2 := updateBytes midBs1 4576 h512
    have hMid1Len : midBs1.length = 11728 := by rw [updateBytes_length (by omega), hMidLen]
    have hMid2Len : midBs2.length = 11728 := by rw [updateBytes_length (by omega), hMid1Len]
    have hDisj2 : ∀ o l, (o + l ≤ 2016 ∨ (2080 ≤ o ∧ o + l ≤ 4576) ∨ 4640 ≤ o) → o + l ≤ 11728 →
        (midBs2.drop o).take l = (midBs.drop o).take l := fun o l hD _ =>
      (updateBytes_slice_disjoint (bs := midBs1) (patch := h512) (off := 4576) (off' := o) (len' := l) (by omega) (by omega)).trans
        (updateBytes_slice_disjoint (bs := midBs) (patch := h512) (off := 2016) (off' := o) (len' := l) (by omega) (by omega))
    have hMidB : (midBs2.drop 2016).take 64 = h512 := by
      rw [updateBytes_slice_disjoint (bs := midBs1) (patch := h512) (off := 4576) (off' := 2016) (len' := 64) (by omega) (by omega)]
      simpa [h512Len] using updateBytes_slice_eq (bs := midBs) (patch := h512) (off := 2016) (by omega)
    have hMidMerge : (ptsTo (ab 0 + 2288#64) .full (midBs.take 2016) ∗ ptsTo (ab 0 + 4304#64) .full h512 ∗
        ptsTo (ab 0 + 4368#64) .full ((midBs.drop 2080).take 2496) ∗ ptsTo (ab 0 + 6864#64) .full h512 ∗
        ptsTo (ab 0 + 6928#64) .full (midBs.drop 4640)) = ptsTo (ab 0 + 2288#64) .full midBs2 := by
      rw [MlKemV5SymEngine.ptsTo_split_two_ordered (base := ab 0 + 2288#64) (dq := .full)
          (bs := midBs2) (o1 := 2016) (l1 := 64) (o2 := 4576) (l2 := 64) (by omega) (by omega) (by omega),
        show midBs2.take 2016 = midBs.take 2016 by simpa using hDisj2 0 2016 (Or.inl (by decide)) (by decide),
        hMidB, hDisj2 2080 2496 (Or.inr (Or.inl (by decide))) (by decide),
        show (midBs2.drop 4576).take 64 = h512 by simpa [h512Len] using updateBytes_slice_eq (bs := midBs1) (patch := h512) (off := 4576) (by omega),
        show midBs2.drop 4640 = midBs.drop 4640 by
          have h := hDisj2 4640 (11728 - 4640) (Or.inr (Or.inr (by decide))) (by decide)
          rwa [List.take_of_length_le (by rw [List.length_drop, hMid2Len]), List.take_of_length_le (by rw [List.length_drop, hMidLen])] at h]
      simp only [MlKemV5SymEngine.bv64_add_ofNat_add]
    let stack2 := updateBytes stack1 2288 midBs2
    have hL2 : stack2.length = 16896 := by rw [updateBytes_length (by omega), hL1]
    have h4304 : (stack2.drop 4304).take 64 = h512 := by
      have hSl := updateBytes_slice_eq (bs := stack1) (patch := midBs2) (off := 2288) (by omega)
      rw [hMid2Len] at hSl
      rw [← MlKemV5SymEngine.slice_of_slice (bs := stack2) (o1 := 2288) (l1 := 11728) (o2 := 2016) (l2 := 64) (by omega), hSl, hMidB]
    have hRejoin : (remF ∗ ptsTo (ab 0 + 14016#64) .full desc32 ∗ ptsTo (ab 0 + 2224#64) .full msg ∗
        ptsTo (ab 0 + 4304#64) .full h512 ∗ ptsTo (ab 0 + 6864#64) .full h512) ⊢
        (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack2 :: roCells) ∗ F) := by
      dsimp only [remF, interpBufMem, ProofLib.Core.V5.interpBufCell]
      simp only [ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj, ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo]
      rw [← MlKemV5SymEngine.ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack1) (patch := midBs2) (off := 2288) (len := 11728) (by omega) (by omega) hMid2Len,
        MlKemV5SymEngine.ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack1.take 2288) (off := 2224) (len := 64) (by simp [hL1]) (by simp [hL1]),
        MlKemV5SymEngine.ptsTo_split_slice (base := ab 0 + 14016#64) (dq := .full) (bs := stack1.drop 14016) (off := 0) (len := 32) (by simp [hL1]) (by simp [hL1]),
        show (stack1.take 2288).take 2224 = stack1.take 2224 by rw [List.take_take]; rfl,
        show ((stack1.take 2288).drop 2224).take 64 = msg by rw [List.drop_take, show 2288 - 2224 = 64 by rfl, List.take_take, Nat.min_eq_left (by decide)],
        show (stack1.take 2288).drop 2288 = [] from List.drop_eq_nil_of_le (by simp [hL1]),
        AtomSep.ptsTo_nil, List.take_zero, AtomSep.ptsTo_nil,
        List.drop_zero, List.drop_drop, show (0 + 32) + 14016 = 14048 from rfl, hDescEq, ← hMidMerge]
      simp only [show (ab 0 + 14016#64) + BitVec.ofNat 64 0 = ab 0 + 14016#64 by bv_omega,
        show (ab 0 + 14016#64) + BitVec.ofNat 64 (0 + 32) = ab 0 + 14048#64 by bv_omega, emp_sepConj, sepConj_emp]
      sep_perm
    refine Entails.trans hRejoin ?_
    generalize hW0 : word128OfBytesLE h512 0 = w0
    generalize hW1 : word128OfBytesLE h512 16 = w1
    generalize hW2 : word128OfBytesLE h512 32 = w2
    generalize hW3 : word128OfBytesLE h512 48 = w3
    rcases hPart2 r0 stack2 w0 w1 w2 w3 with ⟨e2, eb2', hStep2, hEb2Base, hEb2Len, hEb2Dq, hEx2, hArgs3⟩
    have hKPost : ∀ (o : Nat) (w : MemW) (ev : MlKemV5SymEngine.ExtVal), (o, w, ev) ∈
        [(4304, .w128, .val (.v128 w0)), (4320, .w128, .val (.v128 w1)),
         (4336, .w128, .val (.v128 w2)), (4352, .w128, .val (.v128 w3))] →
        o + w.bytes ≤ stack2.length ∧ ev.Matches bases (Val.decodeLE w ((stack2.drop o).take w.bytes)) := by
      have hLane : ∀ (off : Nat) (w : BitVec 128), off + 16 ≤ 64 → word128OfBytesLE h512 off = w →
          4304 + off + MemW.w128.bytes ≤ stack2.length ∧
          (MlKemV5SymEngine.ExtVal.val (.v128 w)).Matches bases (Val.decodeLE .w128 ((stack2.drop (4304 + off)).take 16)) :=
        fun off w hO hW => ⟨by rw [hL2]; dsimp [MemW.bytes]; omega, by
          rw [← MlKemV5SymEngine.slice_of_slice (bs := stack2) (o1 := 4304) (l1 := 64) (o2 := off) (l2 := 16) hO,
            h4304, ← hW, ← AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
          exact ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 _) rfl⟩
      intro o w ev he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hLane 0 w0 (by decide) hW0
      · exact hLane 16 w1 (by decide) hW1
      · exact hLane 32 w2 (by decide) hW2
      · exact hLane 48 w3 (by decide) hW3
    rw [show [Val.int .w64 r0].reverse ++ e1.map (MlKemV5SymEngine.ExtVal.eval bases) =
        (MlKemV5SymEngine.ExtVal.val (.int .w64 r0) :: e1).map (MlKemV5SymEngine.ExtVal.eval bases) from rfl,
      ← List.append_nil (List.map PromotedOp.orig (blk2.ops.drop 78))]
    refine MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := { align0 := true }) (bases := bases)
      (symMap := p1SymMapExt) (allocaMap := p1AllocaMapExt)
      (fun _ => hAlign0) (p1_bases_agree rfl) p1SymMapExt_ok p1AllocaMapExt_ok
      (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]) hEx2 hStep2
      (MlKemV5SymEngine.extBufsMatch_cons
        (by simpa [hL2] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := stack2) (by omega) hKPost true false)
        hRoMatch)
      fun m2 hM2 => ?_
    obtain ⟨c0', rest2, rfl, hEb2, hRo2⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM2
    rw [p1RoCells_eq hHdr hRand hRo2]
    obtain ⟨stack3, hC0', hL3, _⟩ := hEb2
    rw [hEb2Base, hEb2Dq] at hC0'; rw [hEb2Len] at hL3; subst hC0'
    simp only [evalPromotedOps, evalPromotedTerm, ProofLib.Arm64.V5.arm64WpFuncM_ret]
    rw [envGetList_map_extEval, hArgs3]
    simp only [List.map, MlKemV5SymEngine.ExtVal.eval, bases, p1Bases]
    refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun _ => ?_))
    rw [← p1_interpBufMem_eq (rcPtr := envCtx.symAddr 5)]
    exact hCont stack3 hL3

section
set_option maxRecDepth 2000
private theorem step_p1_b3_b4_eval
    (ab0 hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8))
    (vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 : BitVec 128) :
    let roBufs := p1RoBufs hdrPtr randPtr ro0Ptr ro10Ptr rcPtr ro20Ptr dqHdr dqRand hdr64 randBytes
      vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20
    let blk3 := mlkemV5Encaps1_l1.blocks.getD 3 ⟨[], [], .unreachable⟩
    let blk4 := mlkemV5Encaps1_l1.blocks.getD 4 ⟨[], [], .unreachable⟩
    let sargs3 : List MlKemV5SymEngine.ExtVal :=
      [ .ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1024#64), .ptr 0 16960,
        .ptr 0 14016, .ptr 0 4304, .ptr 1 0, .ptr 0 6864, .ptr 0 2488, .ptr 0 2224,
        .ptr 0 14280, .ptr 0 14016, .val (.v128 0#128) ]
    let eb0 : MlKemV5SymEngine.ExtBuf := { base := ab0, len := 16896 }
    ∃ e1 eb1 e2 eb2 e3 eb3 e4 eb4 e5 eb5,
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        (blk3.ops.take 38) sargs3.reverse (eb0 :: roBufs) = some (e1, eb1 :: roBufs) ∧
      eb1.base = ab0 ∧ eb1.len = 16896 ∧ eb1.dq = .full ∧ MlKemV5SymEngine.extEnvAllExact e1 = true ∧
      [31, 30, 29].map (MlKemV5SymEngine.extEnvGet e1) = [.ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1024#64)] ∧
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        ((blk3.ops.drop 39).take 8) (.ptr 0 4304 :: e1) (eb0 :: roBufs) = some (e2, eb2 :: roBufs) ∧
      eb2.base = ab0 ∧ eb2.len = 16896 ∧ eb2.dq = .full ∧ MlKemV5SymEngine.extEnvAllExact e2 = true ∧
      [2, 0, 4].map (MlKemV5SymEngine.extEnvGet e2) = [.ptr 0 6864, .ptr 0 4304, .val (.int .w64 1536#64)] ∧
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        ((blk3.ops.drop 48).take 7) (.ptr 0 6864 :: e2) (eb0 :: roBufs) = some (e3, eb3 :: roBufs) ∧
      eb3.base = ab0 ∧ eb3.len = 16896 ∧ eb3.dq = .full ∧ MlKemV5SymEngine.extEnvAllExact e3 = true ∧
      [4, 0, 2].map (MlKemV5SymEngine.extEnvGet e3) = [.ptr 0 8400, .ptr 0 4304, .val (.int .w64 1536#64)] ∧
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        ((blk3.ops.drop 56).take 7) (.ptr 0 8400 :: e3) (eb0 :: roBufs) = some (e4, eb4 :: roBufs) ∧
      eb4.base = ab0 ∧ eb4.len = 16896 ∧ eb4.dq = .full ∧ MlKemV5SymEngine.extEnvAllExact e4 = true ∧
      [4, 0, 2].map (MlKemV5SymEngine.extEnvGet e4) = [.ptr 0 9936, .ptr 0 4304, .val (.int .w64 1536#64)] ∧
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        (blk3.ops.drop 64) (.ptr 0 9936 :: e4) (eb0 :: roBufs) = some (e5, eb5 :: roBufs) ∧
      eb5.base = ab0 ∧ eb5.len = 16896 ∧ eb5.dq = .full ∧ MlKemV5SymEngine.extEnvAllExact e5 = true ∧
      MlKemV5SymEngine.lookupSlot 40 .w64 eb5.slots = some (.ptr 0 3528) ∧
      MlKemV5SymEngine.lookupSlot 88 .w64 eb5.slots = some (.ptr 0 2235) ∧
      MlKemV5SymEngine.lookupSlot 64 .w128 eb5.slots = some (.val (.v128 vRo10)) ∧
      MlKemV5SymEngine.lookupSlot 336 .w128 eb5.slots = some (.val (.v128 vRo0)) ∧
      MlKemV5SymEngine.lookupSlot 352 .w128 eb5.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (lane64 vH1 ⟨1, by decide⟩)))) ∧
      MlKemV5SymEngine.lookupSlot 368 .w128 eb5.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (lane64 vH1 ⟨0, by decide⟩)))) ∧
      MlKemV5SymEngine.lookupSlot 384 .w128 eb5.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (lane64 vH0 ⟨1, by decide⟩)))) ∧
      MlKemV5SymEngine.lookupSlot 400 .w128 eb5.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (lane64 vH0 ⟨0, by decide⟩)))) ∧
      ∀ (st9 : List (BitVec 8)),
        let sargs4 := [113, 34, 111, 32, 108, 30, 106, 105, 0, 35, 47, 23].map (MlKemV5SymEngine.extEnvGet e5)
        let eb9 : MlKemV5SymEngine.ExtBuf := { base := ab0, len := 16896, constBytes := some st9, readConst := false }
        ∃ e6 eb6,
          MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
            blk4.ops sargs4.reverse (eb9 :: roBufs) = some (e6, eb6 :: roBufs) ∧
          eb6.base = ab0 ∧ eb6.len = 16896 ∧ eb6.dq = .full ∧ eb6.constBytes = some st9 ∧
          MlKemV5SymEngine.extEnvAllExact sargs4.reverse = true ∧
          MlKemV5SymEngine.extEnvAllExact e6 = true ∧
          [12, 11, 10, 9, 8, 7, 6, 5, 3, 2, 1].map (MlKemV5SymEngine.extEnvGet e6) =
            [ .ptr 0 16960, .ptr 5 0, .ptr 0 4304, .ptr 0 12480, .ptr 0 2488,
              .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
              .val (.int .w64 0#64), .ptr 0 14027, .val (.int .w64 256#64) ] ∧
          MlKemV5SymEngine.lookupSlot 48 .w128 eb6.slots = some (.val (.v128 vRo20)) ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 40 8 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 88 8 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 64 16 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 336 16 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 352 16 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 368 16 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 384 16 = true ∧
          MlKemV5SymEngine.allDisjoint eb6.clobbered 400 16 = true :=
  ⟨_, _, _, _, _, _, _, _, _, _,
    rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
end

private theorem step_p1_b3_b4_to_b8
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {hdrPtr randPtr : BitVec 64} {dqHdr dqRand : Dfrac}
    {stack0 hdr64 randBytes : List (BitVec 8)} {F : SepProp}
    (hMemset : ∀ bs : List (BitVec 8), envCtx.calls 1 1 (MlKemV5SymEngine.memsetFullV4Spec 1 bs))
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8), envCtx.calls 2 1 (MlKemV5SymEngine.memcpyFullV4Spec 1 .full dstBs srcBs))
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64) (hAlign0 : (ab 0).toNat % 16 = 0)
    (hLen : stack0.length = 16896) (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      Phase1ConstsInv (ab 0) hdr64 stack' →
      (ptsTo (ab 0) .full stack' ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
        ptsTo (envCtx.symAddr 3) .discarded encaps1SampleRo0Bytes ∗
        ptsTo (envCtx.symAddr 4) .discarded encaps1SampleRo10Bytes ∗
        ptsTo (envCtx.symAddr 6) .discarded encaps1SampleRo20Bytes ∗ F) ⊢
        EncWp envCtx cfg ab onExit post tailPost 8
          ((mkB8Sym 0).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) (envCtx.symAddr 5))))) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
      ptsTo (envCtx.symAddr 3) .discarded encaps1SampleRo0Bytes ∗
      ptsTo (envCtx.symAddr 4) .discarded encaps1SampleRo10Bytes ∗
      ptsTo (envCtx.symAddr 6) .discarded encaps1SampleRo20Bytes ∗ F) ⊢
      EncWp envCtx cfg ab onExit post tailPost 3
        [ .int .w64 (ab 0 + 4304#64), .int .w64 0#64, .int .w64 1024#64, .int .w64 (ab 0 + 16960#64),
          .int .w64 (ab 0 + 14016#64), .int .w64 (ab 0 + 4304#64), .int .w64 hdrPtr,
          .int .w64 (ab 0 + 6864#64), .int .w64 (ab 0 + 2488#64), .int .w64 (ab 0 + 2224#64),
          .int .w64 (ab 0 + 14280#64), .int .w64 (ab 0 + 14016#64), .v128 0#128 ] := by
  let bases := p1Bases (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6)
  generalize hVH0 : word128OfBytesLE hdr64 0 = vH0
  generalize hVH1 : word128OfBytesLE hdr64 16 = vH1
  generalize hVH2 : word128OfBytesLE hdr64 32 = vH2
  generalize hVH3 : word128OfBytesLE hdr64 48 = vH3
  generalize hVR0 : word128OfBytesLE randBytes 0 = vR0
  generalize hVR1 : word128OfBytesLE randBytes 16 = vR1
  generalize hVRo0 : word128OfBytesLE encaps1SampleRo0Bytes 0 = vRo0
  generalize hVRo10 : word128OfBytesLE encaps1SampleRo10Bytes 0 = vRo10
  generalize hVRo20 : word128OfBytesLE encaps1SampleRo20Bytes 0 = vRo20
  let roBufs := p1RoBufs hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hdr64 randBytes
    vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20
  have hRoMatch := p1RoBufs_match (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4) (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hHdr hRand
    hVH0.symm hVH1.symm hVH2.symm hVH3.symm hVR0.symm hVR1.symm hVRo0.symm hVRo10.symm hVRo20.symm
  let roCells := p1RoCells hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hdr64 randBytes
  let blk3 := mlkemV5Encaps1_l1.blocks.getD 3 ⟨[], [], .unreachable⟩
  let blk4 := mlkemV5Encaps1_l1.blocks.getD 4 ⟨[], [], .unreachable⟩
  rcases step_p1_b3_b4_eval (ab 0) hdrPtr randPtr (envCtx.symAddr 3) (envCtx.symAddr 4)
    (envCtx.symAddr 5) (envCtx.symAddr 6) dqHdr dqRand hdr64 randBytes
    vH0 vH1 vH2 vH3 vR0 vR1 vRo0 vRo10 vRo20 with
    ⟨e1, eb1, e2, eb2, e3, eb3, e4, eb4, e5, eb5,
     hSt1, hB1, hL1e, hD1, hEx1, hC1,
     hSt2, hB2, hL2e, hD2, hEx2, hC2,
     hSt3, hB3, hL3e, hD3, hEx3, hC3,
     hSt4, hB4, hL4e, hD4, hEx4, hC4,
     hSt5, hB5, hL5e, hD5, hEx5,
     hLk40, hLk88, hLk64, hLk336, hLk352, hLk368, hLk384, hLk400, hB4Eval⟩
  have hBlk3 : (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty).blocks[3]? =
      some (promoteBlock Mem2RegPlan.empty 3 blk3) := by
    have h0 : mlkemV5Encaps1_l1.blocks[3]? = some blk3 := rfl; simp [promoteFn, h0]
  have hBlk4 : (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty).blocks[4]? =
      some (promoteBlock Mem2RegPlan.empty 4 blk4) := by
    have h0 : mlkemV5Encaps1_l1.blocks[4]? = some blk4 := rfl; simp [promoteFn, h0]
  have hOps3 : (promoteBlock Mem2RegPlan.empty 3 blk3).ops =
      (blk3.ops.take 38).map .orig ++
      (.orig (.call 1 1 [31, 30, 29]) ::
       (((blk3.ops.drop 39).take 8).map .orig ++
        (.orig (.call 2 1 [2, 0, 4]) ::
         (((blk3.ops.drop 48).take 7).map .orig ++
          (.orig (.call 2 1 [4, 0, 2]) ::
           (((blk3.ops.drop 56).take 7).map .orig ++
            (.orig (.call 2 1 [4, 0, 2]) :: (blk3.ops.drop 64).map .orig))))))) := by
    rw [promoteBlock_empty_ops]
    have hSp : blk3.ops = blk3.ops.take 38 ++
      (.call 1 1 [31, 30, 29] :: ((blk3.ops.drop 39).take 8 ++
      (.call 2 1 [2, 0, 4] :: ((blk3.ops.drop 48).take 7 ++
      (.call 2 1 [4, 0, 2] :: ((blk3.ops.drop 56).take 7 ++
      (.call 2 1 [4, 0, 2] :: blk3.ops.drop 64))))))) := rfl
    conv_lhs => rw [hSp]; simp only [List.map_append, List.map_cons]
  have hTerm3 : (promoteBlock Mem2RegPlan.empty 3 blk3).term =
      .br 4 [113, 34, 111, 32, 108, 30, 106, 105, 0, 35, 47, 23] := rfl
  have hTerm4 : (promoteBlock Mem2RegPlan.empty 4 blk4).term =
      .br 8 [12, 11, 10, 9, 8, 7, 6, 5, 3, 2, 1] := rfl
  let sargs3 : List MlKemV5SymEngine.ExtVal :=
    [ .ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 1024#64), .ptr 0 16960,
      .ptr 0 14016, .ptr 0 4304, .ptr 1 0, .ptr 0 6864, .ptr 0 2488, .ptr 0 2224,
      .ptr 0 14280, .ptr 0 14016, .val (.v128 0#128) ]
  let ebScratch : MlKemV5SymEngine.ExtBuf := { base := ab 0, len := 16896 }
  have hStepOp : ∀ {α : Type} {Q : α → SepProp} {ops : List Op} {restOps : List PromotedOp}
      {eIn eOut : List MlKemV5SymEngine.ExtVal} {ebIn ebOut : MlKemV5SymEngine.ExtBuf}
      {stIn : List (BitVec 8)} {k : List Val → RegEnv → FuncM α},
      ebIn.base = ab 0 → MlKemV5SymEngine.extEnvAllExact eIn = true →
      MlKemV5SymEngine.extEnvAllExact eOut = true →
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        ops eIn (ebIn :: roBufs) = some (eOut, ebOut :: roBufs) →
      ebOut.base = ab 0 → ebOut.len = 16896 → ebOut.dq = .full →
      ebIn.Matches bases (.init (ab 0) .full stIn) →
      (∀ stOut : List (BitVec 8), stOut.length = 16896 →
        ebOut.Matches bases (.init (ab 0) .full stOut) →
        (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stOut :: roCells) ∗ F) ⊢
          arm64WpFuncM envCtx cfg onExit Q tailPost
            (evalPromotedOps envCtx.symAddr ab cfg.tlsBase restOps (eOut.map (MlKemV5SymEngine.ExtVal.eval bases)) [] k)) →
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stIn :: roCells) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q tailPost
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ restOps) (eIn.map (MlKemV5SymEngine.ExtVal.eval bases)) [] k) :=
    fun hBIn hExI hExO hSt hBO hLO hDO hMI hC =>
      MlKemV5SymEngine.arm64WpFuncM_of_stepExtOpsFast (ecfg := { align0 := true }) (bases := bases)
        (symMap := p1SymMapExt) (allocaMap := p1AllocaMapExt)
        (fun _ => hAlign0) (p1_bases_agree hBIn) p1SymMapExt_ok p1AllocaMapExt_ok hExI hExO hSt
        (MlKemV5SymEngine.extBufsMatch_cons hMI hRoMatch) fun m hM => by
          obtain ⟨c0, rest, rfl, hEb, hRo⟩ := MlKemV5SymEngine.extBufsMatch_cons_elim hM
          rw [p1RoCells_eq hHdr hRand hRo]; have ⟨st, hC0, hL, _⟩ := hEb
          rw [hBO, hDO] at hC0; rw [hLO] at hL; subst hC0; exact hC st hL hEb
  have hScratchM : ∀ st : List (BitVec 8), st.length = 16896 →
      ebScratch.Matches bases (.init (ab 0) .full st) := fun st hL => by
    simpa [ebScratch, hL] using MlKemV5SymEngine.ExtBuf.Matches.init_scratch (bases := bases) (base := ab 0) (bs := st) (by omega)
  have hUnwrap : ∀ {st : List (BitVec 8)} {P : SepProp},
      (ptsTo (ab 0) .full st ∗ (interpBufMem arm64V4Arch.logic roCells ∗ F) ⊢ P) →
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full st :: roCells) ∗ F) ⊢ P := fun h => by
    simpa [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_assoc] using h
  have hWrap : ∀ {st : List (BitVec 8)} {P : SepProp},
      ((interpBufMem arm64V4Arch.logic (.init (ab 0) .full st :: roCells) ∗ F) ⊢ P) →
      (ptsTo (ab 0) .full st ∗ (interpBufMem arm64V4Arch.logic roCells ∗ F)) ⊢ P := fun h => by
    simpa [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_assoc] using h
  have hMemcpyStep : ∀ {α : Type} {Q : α → SepProp} {ops : List Op} {restOps : List PromotedOp}
      {ePrev eOut : List MlKemV5SymEngine.ExtVal} {ebOut : MlKemV5SymEngine.ExtBuf}
      {stIn : List (BitVec 8)} {retOff dstOff : Nat} {k : List Val → RegEnv → FuncM α},
      dstOff + 1536 ≤ 16896 → (dstOff + 1536 ≤ 4304 ∨ 4304 + 1536 ≤ dstOff) →
      stIn.length = 16896 → MlKemV5SymEngine.extEnvAllExact ePrev = true → MlKemV5SymEngine.extEnvAllExact eOut = true →
      MlKemV5SymEngine.stepExtOpsFast { align0 := true } p1SymMapExt p1AllocaMapExt
        ops (.ptr 0 retOff :: ePrev) (ebScratch :: roBufs) = some (eOut, ebOut :: roBufs) →
      ebOut.base = ab 0 → ebOut.len = 16896 → ebOut.dq = .full →
      [4, 0, 2].map (MlKemV5SymEngine.extEnvGet eOut) = [.ptr 0 dstOff, .ptr 0 4304, .val (.int .w64 1536#64)] →
      (∀ stNext : List (BitVec 8), stNext.length = 16896 →
        (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stNext :: roCells) ∗ F) ⊢
          arm64WpFuncM envCtx cfg onExit Q tailPost
            (evalPromotedOps envCtx.symAddr ab cfg.tlsBase restOps
              ([Val.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)].reverse ++ eOut.map (MlKemV5SymEngine.ExtVal.eval bases)) [] k)) →
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stIn :: roCells) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q tailPost
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ (.orig (.call 2 1 [4, 0, 2]) :: restOps))
            ([Val.int .w64 (ab 0 + BitVec.ofNat 64 retOff)].reverse ++ ePrev.map (MlKemV5SymEngine.ExtVal.eval bases)) [] k) := by
    intro α Q ops restOps ePrev eOut ebOut stIn retOff dstOff k hDst hDisj hL hExP hExO hSt hBO hLO hDO hCall hNext
    rw [show [Val.int .w64 (ab 0 + BitVec.ofNat 64 retOff)].reverse ++ ePrev.map (MlKemV5SymEngine.ExtVal.eval bases) =
        (MlKemV5SymEngine.ExtVal.ptr 0 retOff :: ePrev).map (MlKemV5SymEngine.ExtVal.eval bases) by
      simp [MlKemV5SymEngine.ExtVal.eval_ptr, bases, p1Bases]]
    refine hStepOp rfl (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hExP]) hExO hSt hBO hLO hDO (hScratchM _ hL) fun stM hLM _ => ?_
    simp only [evalPromotedOps]; rw [envGetList_map_extEval, hCall]
    simp only [List.map, MlKemV5SymEngine.ExtVal.eval_ptr, bases, p1Bases]; dsimp only [MlKemV5SymEngine.ExtVal.eval]
    refine hUnwrap (MlKemV5SymEngine.arm64WpFuncM_call_memcpy_stack (stack := stM) (n := 1536) (dstOff := dstOff) (srcOff := 4304)
      (hMemcpy _ _) (by rw [hLM]; exact hab) (by omega) (by omega) (by omega) hDisj (hWrap ?_))
    exact hNext _ (by rw [updateBytes_length (by simp [hLM]; omega), hLM])
  rw [p1_interpBufMem_eq (rcPtr := envCtx.symAddr 5),
    show [ .int .w64 (ab 0 + 4304#64), .int .w64 0#64, .int .w64 1024#64, .int .w64 (ab 0 + 16960#64),
      .int .w64 (ab 0 + 14016#64), .int .w64 (ab 0 + 4304#64), .int .w64 hdrPtr,
      .int .w64 (ab 0 + 6864#64), .int .w64 (ab 0 + 2488#64), .int .w64 (ab 0 + 2224#64),
      .int .w64 (ab 0 + 14280#64), .int .w64 (ab 0 + 14016#64), .v128 0#128 ] =
      sargs3.map (MlKemV5SymEngine.ExtVal.eval bases) by simp [sargs3, bases, p1Bases, MlKemV5SymEngine.ExtVal.eval]]
  refine Entails.trans ?_ wpBlockPartial_step_funcM
  unfold evalPromotedBlockStep; rw [hBlk3]; dsimp only; rw [hOps3, hTerm3, ← List.map_reverse]
  -- Segment 1 + memset 1024
  refine hStepOp rfl rfl hEx1 hSt1 hB1 hL1e hD1 (hScratchM stack0 hLen) fun st1 hL1 _ => ?_
  simp only [evalPromotedOps]; rw [envGetList_map_extEval, hC1]; simp only [List.map, MlKemV5SymEngine.ExtVal.eval, bases, p1Bases]
  refine hUnwrap (MlKemV5SymEngine.arm64WpFuncM_call_memset_stack (n := 1024) (dstOff := 4304) (ch := 0#64)
    (hMemset _) (by omega) (by omega) (by omega) (hWrap ?_))
  have hL2 : (updateBytes st1 4304 (List.replicate 1024 (BitVec.truncate 8 0#64))).length = 16896 := by
    rw [updateBytes_length (by rw [List.length_replicate, hL1]; decide), hL1]
  -- Segment 2 + memcpy 1536 (6864)
  rw [show [Val.int .w64 (ab 0 + 4304#64)].reverse ++ e1.map (MlKemV5SymEngine.ExtVal.eval bases) =
      (MlKemV5SymEngine.ExtVal.ptr 0 4304 :: e1).map (MlKemV5SymEngine.ExtVal.eval bases) by simp [MlKemV5SymEngine.ExtVal.eval, bases, p1Bases]]
  refine hStepOp rfl (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]) hEx2 hSt2 hB2 hL2e hD2 (hScratchM _ hL2) fun st3 hL3 _ => ?_
  simp only [evalPromotedOps]; rw [envGetList_map_extEval, hC2]; simp only [List.map, MlKemV5SymEngine.ExtVal.eval, bases, p1Bases]
  refine hUnwrap (MlKemV5SymEngine.arm64WpFuncM_call_memcpy_stack (n := 1536) (dstOff := 6864) (srcOff := 4304)
    (hMemcpy _ _) (by omega) (by omega) (by omega) (by omega) (by decide) (hWrap ?_))
  have hL4 : (updateBytes st3 6864 ((st3.drop 4304).take 1536)).length = 16896 := by rw [updateBytes_length (by simp [hL3]), hL3]
  -- Segments 3 & 4 + memcpy 1536 (8400, 9936)
  refine hMemcpyStep (by decide) (by decide) hL4 hEx2 hEx3 hSt3 hB3 hL3e hD3 hC3 fun st6 hL6 => ?_
  refine hMemcpyStep (by decide) (by decide) hL6 hEx3 hEx4 hSt4 hB4 hL4e hD4 hC4 fun st8 hL8 => ?_
  -- Segment 5 -> b4
  rw [show [Val.int .w64 (ab 0 + 9936#64)].reverse ++ e4.map (MlKemV5SymEngine.ExtVal.eval bases) =
      (MlKemV5SymEngine.ExtVal.ptr 0 9936 :: e4).map (MlKemV5SymEngine.ExtVal.eval bases) by simp [MlKemV5SymEngine.ExtVal.eval, bases, p1Bases],
    ← List.append_nil (List.map PromotedOp.orig (blk3.ops.drop 64))]
  refine hStepOp rfl (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx4]) hEx5 hSt5 hB5 hL5e hD5 (hScratchM _ hL8) fun st9 hL9 hEb9 => ?_
  simp only [evalPromotedOps, evalPromotedTerm, ProofLib.Arm64.V5.arm64WpFuncM_ret]
  refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun _ => ?_))
  -- Block b4 -> b8
  rcases hB4Eval st9 with ⟨e6, eb6, hSt6, hB6, hL6e, hD6, hCb6, hEx4In, hEx6, hArgs8,
    hLk48, hDis40, hDis88, hDis64, hDis336, hDis352, hDis368, hDis384, hDis400⟩
  refine Entails.trans ?_ wpBlockPartial_step_funcM
  unfold evalPromotedBlockStep; rw [hBlk4]; dsimp only
  rw [promoteBlock_empty_ops, hTerm4, envGetList_map_extEval, ← List.map_reverse,
    ← List.append_nil (List.map PromotedOp.orig blk4.ops)]
  refine hStepOp rfl hEx4In hEx6 hSt6 hB6 hL6e hD6
    (by simpa [hL9] using MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (bases := bases) (base := ab 0) (dq := .full) (bs := st9) (by omega) false)
    fun st10 hL10 hEb10 => ?_
  simp only [evalPromotedOps, evalPromotedTerm, ProofLib.Arm64.V5.arm64WpFuncM_ret]
  rw [envGetList_map_extEval, hArgs8]
  refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun _ => ?_))
  have hP1 : Phase1ConstsInv (ab 0) hdr64 st10 := by
    have hV128 : ∀ {off : Nat} {v : BitVec 128}, (st10.drop off).take 16 = leBytes128 v → off + 16 ≤ 16896 →
        off + MemW.w128.bytes ≤ st10.length ∧
        (MlKemV5SymEngine.ExtVal.val (.v128 v)).Matches (fun i => if i = 0 then ab 0 else 0#64)
          (Val.decodeLE .w128 ((st10.drop off).take MemW.w128.bytes)) :=
      fun hEq hO => ⟨by rw [hL10]; exact hO, by dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.Matches]; rw [hEq]; exact ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 _) rfl⟩
    intro o w ev he; simp only [phase1ConstEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨by rw [hL10]; decide, ?_⟩; dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.Matches]
      rw [hEb10.get_untouched hCb6 hDis40, extBuf_slot64_bytes hEb9 hLk40 (v := ab 0 + 3528#64) (by simp [MlKemV5SymEngine.ExtVal.Matches, bases, p1Bases]) rfl]
      exact val_decodeLE_w64_leBytes64 _
    · refine ⟨by rw [hL10]; decide, ?_⟩; dsimp only [MemW.bytes, MlKemV5SymEngine.ExtVal.Matches]
      rw [hEb10.get_untouched hCb6 hDis88, extBuf_slot64_bytes hEb9 hLk88 (v := ab 0 + 2235#64) (by simp [MlKemV5SymEngine.ExtVal.Matches, bases, p1Bases]) rfl]
      exact val_decodeLE_w64_leBytes64 _
    · exact hV128 (by rw [hVRo20]; exact (hEb10.get_slot128 hLk48).2) (by decide)
    · exact hV128 (by rw [hEb10.get_untouched hCb6 hDis64, hVRo10]; exact (hEb9.get_slot128 hLk64).2) (by decide)
    · exact hV128 (by rw [hEb10.get_untouched hCb6 hDis336, hVRo0]; exact (hEb9.get_slot128 hLk336).2) (by decide)
    · exact hV128 (by rw [hEb10.get_untouched hCb6 hDis352, ← lane64_word128OfBytesLE_1, hVH1]; exact (hEb9.get_slot128 hLk352).2) (by decide)
    · exact hV128 (by rw [hEb10.get_untouched hCb6 hDis368, ← lane64_word128OfBytesLE_0, hVH1]; exact (hEb9.get_slot128 hLk368).2) (by decide)
    · exact hV128 (by rw [hEb10.get_untouched hCb6 hDis384, ← lane64_word128OfBytesLE_1, hVH0]; exact (hEb9.get_slot128 hLk384).2) (by decide)
    · exact hV128 (by rw [hEb10.get_untouched hCb6 hDis400, ← lane64_word128OfBytesLE_0, hVH0]; exact (hEb9.get_slot128 hLk400).2) (by decide)
  rw [← p1_interpBufMem_eq (rcPtr := envCtx.symAddr 5)]
  have hB8Eq :
      ([ .ptr 0 16960, .ptr 5 0, .ptr 0 4304, .ptr 0 12480, .ptr 0 2488,
         .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
         .val (.int .w64 0#64), .ptr 0 14027, .val (.int .w64 256#64) ] : List MlKemV5SymEngine.ExtVal).map
        (MlKemV5SymEngine.ExtVal.eval bases) =
      (mkB8Sym 0).map (MlKemV5SymEngine.ExtVal.eval (refillBases (ab 0) (envCtx.symAddr 5))) := by
    simp [mkB8Sym, MlKemV5SymEngine.ExtVal.eval, bases, p1Bases, refillBases]
  rw [hB8Eq]
  exact hCont st10 hL10 hP1

private theorem mlkemV5Encaps1_diverge_wpFnPartial
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64}
    {dqHdr dqRand : Dfrac} {hdr64 randBytes rcBytes : List (BitVec 8)} {F : SepProp}
    (hKeccak : Encaps1V5Prologue.Encaps1Keccak72Ok envCtx)
    (hMemset : ∀ bs : List (BitVec 8), envCtx.calls 1 1 (MlKemV5SymEngine.memsetFullV4Spec 1 bs))
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8), envCtx.calls 2 1 (MlKemV5SymEngine.memcpyFullV4Spec 1 .full dstBs srcBs))
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hAlign0 : (ab 0).toNat % 16 = 0)
    (hss : 32 ≤ ssLen.toNat)
    (hHdr : hdr64.length = 64) (hRand : randBytes.length = 32)
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hDiv : ¬ Shake128MatrixTerminates (hdr64.take 32) 3) :
    (ptsToUninit (ab 0) 16896 ∗ ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
      ptsTo (envCtx.symAddr 3) .discarded encaps1SampleRo0Bytes ∗
      ptsTo (envCtx.symAddr 4) .discarded encaps1SampleRo10Bytes ∗
      ptsTo (envCtx.symAddr 6) .discarded encaps1SampleRo20Bytes ∗
      ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
      wpFnPartial arm64V4Arch .erased envCtx cfg mlkemV5Encaps1_l1 ab post tailPost
        (fun o _ => onExit o)
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] := by
  change _ ⊢ EncWp envCtx cfg ab onExit post tailPost 0
    [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
     .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen]
  refine step_p1_b0_to_b2 hss fun stack0 hLen0 => ?_
  refine step_p1_b2_to_b3 hKeccak hab hAlign0 hLen0 hHdr hRand fun stack1 hLen1 => ?_
  refine step_p1_b3_b4_to_b8 hMemset hMemcpy hab hAlign0 hLen1 hHdr hRand fun stack2 hLen2 hP1 => ?_
  refine Entails.trans (by sep_perm)
    (encaps1_rows_diverge_wpBlockPartial hMemset hab hAlign0 hRcLen hRcAll (by omega) hDiv hLen2 hP1)

/-! #### ABI Lowering of `mlkemV5Encaps1_l1` (`encapsulate1SerializedAtom`) -/

private def encaps1Keccak72V4Spec (msgPtr : BitVec 64)
    (msg oldOut0 oldOut1 : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr] =>
      ⌜msg.length = 64 ∧ oldOut0.length = 64 ∧ oldOut1.length = 64 ∧
        msgPtr.toNat + 64 ≤ 2 ^ 64 ∧ descPtr.toNat + 32 ≤ 2 ^ 64 ∧
        out0Ptr.toNat + 64 ≤ 2 ^ 64 ∧ out1Ptr.toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
      ptsTo msgPtr .full msg ∗ ptsTo out0Ptr .full oldOut0 ∗ ptsTo out1Ptr .full oldOut1
    | _ => ⌜False⌝
  post args rets :=
    match args with
    | [.int .w64 descPtr, .int .w64 out0Ptr, .int .w64 out1Ptr] =>
      ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
      ptsTo msgPtr .full msg ∗ ptsTo out0Ptr .full (sha3_512List msg) ∗
      ptsTo out1Ptr .full (sha3_512List msg) ∗ ⌜∃ r0, rets = [.int .w64 r0]⌝
    | _ => ⌜False⌝

private def encaps1DivSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match mlkemV5Encaps1_hints.dataRefs.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match mlkemV5Encaps1_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private def encaps1DivCalls (s : SymId) (ccId : CallConvId) (spec : ProofLib.V4.V4CallSpec SepProp) : Prop :=
  (s = 0 ∧ ccId = 1 ∧ ∃ (msgPtr : BitVec 64) (msg oldOut0 oldOut1 : List (BitVec 8)),
    msg.length = 64 ∧ oldOut0.length = 64 ∧ oldOut1.length = 64 ∧ msgPtr.toNat + 64 ≤ 2 ^ 64 ∧
    spec = encaps1Keccak72V4Spec msgPtr msg oldOut0 oldOut1) ∨
  (s = 1 ∧ ccId = 1 ∧ ∃ (oldBs : List (BitVec 8)), spec = MlKemV5SymEngine.memsetFullV4Spec 1 oldBs) ∨
  (s = 2 ∧ ccId = 1 ∧ ∃ (dstBs srcBs : List (BitVec 8)), spec = MlKemV5SymEngine.memcpyFullV4Spec 1 .full dstBs srcBs)

private def encaps1DivEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := encaps1DivSymAddr pl
  calls := encaps1DivCalls
  callsInd := fun _ _ _ => False
  callConvs := mlkemV5Encaps1_ccTable

private theorem encaps1DivEnvCtx_keccak72_ok (pl : LinkPlacement) :
    Encaps1V5Prologue.Encaps1Keccak72Ok (encaps1DivEnvCtx pl) := fun msgPtr msg oldOut0 oldOut1 hM h0 h1 hB =>
  ⟨encaps1Keccak72V4Spec msgPtr msg oldOut0 oldOut1,
    Or.inl ⟨rfl, rfl, msgPtr, msg, oldOut0, oldOut1, hM, h0, h1, hB, rfl⟩,
    fun _ _ _ hD hO0 hO1 => pure_sepConj_intro_left ⟨hM, h0, h1, hB, hD, hO0, hO1⟩ (Entails.refl _),
    fun _ _ _ _ => Entails.refl _⟩

private def encaps1DivLiveRelocOffsets : List Nat :=
  [248, 432, 456, 476, 496, 1316, 12944, 13004, 13244, 13292, 19476, 19720, 19768,
   21792, 23624, 30560, 30668, 30688, 30704, 31108, 31128, 31164, 31204, 31244, 31260,
   31528, 31596]

private def isLiveAtomOffsetB (hints : ProofLib.Arm64.V4.Arm64AtomHints) (off : Nat) : Bool :=
  hints.blocks.any (fun b => !b.dead && Nat.ble b.off off && Nat.blt off (b.off + b.insnsLen * 4))

section
set_option maxRecDepth 2000
set_option maxHeartbeats 400000

private def encForceBlocks {β : Type} : List ProofLib.Arm64.V4.Arm64AtomBlockHint →
    (List ProofLib.Arm64.V4.Arm64AtomBlockHint → β) → β
  | [], k => k []
  | b :: bs, k => encForceBlocks bs fun bs' => k (b :: bs')

private theorem encForceBlocks_eq {β : Type} :
    ∀ (bs : List ProofLib.Arm64.V4.Arm64AtomBlockHint) (k : List ProofLib.Arm64.V4.Arm64AtomBlockHint → β),
      encForceBlocks bs k = k bs
  | [], _ => rfl
  | _ :: _, _ => by simp only [encForceBlocks, encForceBlocks_eq]

private theorem isLiveAtomOffsetB_eq_live (hints : ProofLib.Arm64.V4.Arm64AtomHints) (off : Nat) :
    isLiveAtomOffsetB hints off =
      (hints.blocks.filter fun b => !b.dead).any
        (fun b => Nat.ble b.off off && Nat.blt off (b.off + b.insnsLen * 4)) := by
  unfold isLiveAtomOffsetB
  induction hints.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.filter_cons, List.any_cons]
      cases b.dead <;> simp [ih]

private theorem encaps1Div_liveRelocs_subset :
    encapsulate1SerializedAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if isLiveAtomOffsetB mlkemV5Encaps1_hints r.offset then
          encaps1DivLiveRelocOffsets.contains r.offset
        else true
      else true) = true := by
  have h : encForceBlocks (mlkemV5Encaps1_hints.blocks.filter fun b => !b.dead) (fun liveBlks =>
      encapsulate1SerializedAtom.relocs.all (fun r =>
        if r.kind == .call26 || r.kind == .jump26 then
          if liveBlks.any (fun b => Nat.ble b.off r.offset && Nat.blt r.offset (b.off + b.insnsLen * 4)) then
            encaps1DivLiveRelocOffsets.contains r.offset
          else true
        else true)) = true := by
    rfl_kernel
  rw [encForceBlocks_eq] at h
  simpa only [← isLiveAtomOffsetB_eq_live] using h

private theorem encaps1Div_liveVeneers_ok {pl : LinkPlacement} (hpl : Encaps1Placement pl) :
    Encaps1LoadedCtx pl ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded encapsulate1SerializedAtom mlkemV5Encaps1_hints pl := by
  refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (AtomSep.sepConj_elim_right _ _))
    (ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_relocs ?_)
  intro r hr hkind hlive
  have hAll := List.all_eq_true.mp encaps1Div_liveRelocs_subset r hr
  have hK : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hLiveB : isLiveAtomOffsetB mlkemV5Encaps1_hints r.offset = true := by
    rcases hlive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
    refine List.any_eq_true.mpr ⟨b, hbMem, ?_⟩
    simp [hbDead, Nat.ble_eq, Nat.blt_eq, hbLo, hbHi]
  simp only [hK, hLiveB, ↓reduceIte] at hAll
  have hMem : r.offset ∈ encaps1DivLiveRelocOffsets := by simpa using hAll
  simp only [encaps1DivLiveRelocOffsets, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h ▸ hpl.ven_00f8
  · exact h ▸ hpl.ven_01b0
  · exact h ▸ hpl.ven_01c8
  · exact h ▸ hpl.ven_01dc
  · exact h ▸ hpl.ven_01f0
  · exact h ▸ hpl.ven_0524
  · exact h ▸ hpl.ven_3290
  · exact h ▸ hpl.ven_32cc
  · exact h ▸ hpl.ven_33bc
  · exact h ▸ hpl.ven_33ec
  · exact h ▸ hpl.ven_4c14
  · exact h ▸ hpl.ven_4d08
  · exact h ▸ hpl.ven_4d38
  · exact h ▸ hpl.ven_5520
  · exact h ▸ hpl.ven_5c48
  · exact h ▸ hpl.ven_7760
  · exact h ▸ hpl.ven_77cc
  · exact h ▸ hpl.ven_77e0
  · exact h ▸ hpl.ven_77f0
  · exact h ▸ hpl.ven_7984
  · exact h ▸ hpl.ven_7998
  · exact h ▸ hpl.ven_79bc
  · exact h ▸ hpl.ven_79e4
  · exact h ▸ hpl.ven_7a0c
  · exact h ▸ hpl.ven_7a1c
  · exact h ▸ hpl.ven_7b28
  · exact h ▸ hpl.ven_7b6c

private theorem encaps1Div_dataRefs_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5Encaps1_hints.dataRefs,
      (encaps1DivEnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hd
  simp only [mlkemV5Encaps1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [encaps1DivEnvCtx, encaps1DivSymAddr, mlkemV5Encaps1_hints]

private theorem encaps1Div_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5Encaps1_hints.syms,
      (encaps1DivEnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hd
  simp only [mlkemV5Encaps1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp [encaps1DivEnvCtx, encaps1DivSymAddr, mlkemV5Encaps1_hints]

private theorem encaps1Div_lowerSoundPartial (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : Encaps1Placement pl) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundPartialMonNoTpidrWith onExit
      (pl.atomAddr encapsulate1SerializedAtom.id) (Encaps1LoadedCtx pl)
      (encaps1DivEnvCtx pl) mlkemV5Encaps1_cc (17056 + 1136) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout 17056 mlkemV5Encaps1_hints.chunks)
      mlkemV5Encaps1_l1 := by
  have hk := LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon.keccak_neon_holds hpl.toKeccak
  refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
    onExit encapsulate1SerializedAtom pl (Encaps1LoadedCtx pl)
    mlkemV5Encaps1_ccTable mlkemV5Encaps1_cc mlkemV5Encaps1_hints mlkemV5Encaps1_l1
    (encaps1DivEnvCtx pl) 1136 (fun d => if d.sym == 0 then 720 else 0)
    (by decide) (fun _ h => h)
    (Encaps1Defs.ctx_ser pl) (encaps1Div_liveVeneers_ok hpl)
    mlkemV5Encaps1_atom_ok mlkemV5Encaps1_no_tpidr
    (by intro d hd; simp only [mlkemV5Encaps1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
    ?_
    (hDataRefs := encaps1Div_dataRefs_ok pl)
    (hSyms := encaps1Div_syms_ok pl)
    (hTailTop := Or.inr (Or.inl (by decide)))
    (hProg := by decide)
  intro desc calleeCc sig spec hDesc hCc hSig hCalls
  have hCcSig : ∀ (stk : Nat), mlkemV5Encaps1_ccTable.lookup 1 = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc stk .sysv = some sig →
      sig = AtomSep.ABI.V2.CallSig.c 3 1 stk .sysv := fun stk h1 hS => by
    have h2 : calleeCc = (mlkemV5Encaps1_ccTable.lookup 1).get! := by rw [h1]; rfl
    rw [h2] at hS
    have hEv : ProofLib.Arm64.V4.callConvToCallSig? ((mlkemV5Encaps1_ccTable.lookup 1).get!) stk .sysv =
        some (AtomSep.ABI.V2.CallSig.c 3 1 stk .sysv) := rfl
    exact (Option.some.inj (hEv.symm.trans hS)).symm
  simp only [mlkemV5Encaps1_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
  rcases hDesc with rfl | rfl | rfl | rfl | rfl
  · -- sym 0: keccak2_72_06Atom
    rcases hCalls with ⟨_, _, msgPtr, msg, oldOut0, oldOut1, hMsg, hO0, hO1, hMsgBnd, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · refine ⟨rfl, Entails.trans (AtomSep.sepConj_elim_right _ _) ?_⟩
      have hSigEq := hCcSig 720 hCc hSig; subst hSigEq
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (le_refl 720) (fun rb => ?_) (fun rb rb' _ => ?_)
        (ProofLib.Arm64.V5.abiCallOk_bupd_pre ((hk.keccak2_72_06_single_ok onExit .full .full msgPtr msg).mono_ctx (Encaps1Defs.ctx_keccak pl)))
      · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs,
          encaps1Keccak72V4Spec, LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec.keccak2_72_06SingleSpec,
          LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec.keccakSlicePairBytes]
        refine pure_sepConj_elim_left fun ⟨hM, h0, h1, hMB, _, _, _⟩ => ?_
        rw [show BitVec.ofNat 64 msg.length = 64#64 by rw [hM]]
        refine Entails.trans (Entails.trans (sepConj_mono (AtomSep.bupd_intro _)
            (Entails.trans (sepConj_mono (AtomSep.bupd_intro _)
              (Entails.trans (sepConj_mono (AtomSep.stackFrame_ptsTo_to_uninit_len h0) (AtomSep.stackFrame_ptsTo_to_uninit_len h1))
                (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _))
          (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨by omega, by omega⟩ (by simp only [List.append_assoc]; exact Entails.refl _)))
      · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs,
          AtomSep.ABI.V2.CallSig.readRets, encaps1Keccak72V4Spec,
          LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec.keccak2_72_06SingleSpec,
          LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec.keccakSlicePairBytes]
        rw [show BitVec.ofNat 64 msg.length = 64#64 by rw [hMsg]]; simp only [List.append_assoc]
        refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (Entails.trans (by sep_perm)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (AtomSep.pure_intro ⟨rb'.x0, rfl⟩))))))
    · cases h0
    · cases h0
  · -- sym 1: memset
    rcases hCalls with ⟨h0, _⟩ | ⟨_, _, oldBs, rfl⟩ | ⟨h0, _⟩
    · cases h0
    · refine ⟨rfl, Entails.trans (AtomSep.sepConj_elim_right _ _) ?_⟩
      have hSigEq := hCcSig 0 hCc hSig; subst hSigEq
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (le_refl 0) (fun _ => Entails.refl _) (fun rb rb' _ => ?_)
        ((VerifiedLibraries.MuslRust.memset_sym_ok (onExit := onExit) oldBs hpl.sym_memset).mono_ctx (Encaps1Defs.ctx_memset pl))
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs,
        AtomSep.ABI.V2.CallSig.readRets, MlKemV5SymEngine.memsetFullV4Spec, VerifiedLibraries.MuslRust.memsetSpec]
      exact sepConj_mono (Entails.refl _) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (pure_sepConj_elim_left fun h => AtomSep.pure_intro (by change [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]; rw [h])))
    · cases h0
  · -- sym 2: memcpy
    rcases hCalls with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, dstBs, srcBs, rfl⟩
    · cases h0
    · cases h0
    · refine ⟨rfl, Entails.trans (AtomSep.sepConj_elim_right _ _) ?_⟩
      have hSigEq := hCcSig 0 hCc hSig; subst hSigEq
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (le_refl 0) (fun _ => Entails.refl _) (fun rb rb' _ => ?_)
        ((VerifiedLibraries.MuslRust.memcpy_sym_ok (onExit := onExit) .full dstBs srcBs hpl.sym_memcpy).mono_ctx (Encaps1Defs.ctx_memcpy pl))
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.readArgs,
        AtomSep.ABI.V2.CallSig.readRets, MlKemV5SymEngine.memcpyFullV4Spec, VerifiedLibraries.MuslRust.memcpySpec]
      exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (pure_sepConj_elim_left fun h => AtomSep.pure_intro (by change [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]; rw [h]))))
  · rcases hCalls with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · rcases hCalls with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0

private abbrev encaps1RoPts (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off0Atom.id) .discarded encaps1SampleRo0Bytes ∗
  ptsTo (pl.atomAddr LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off10Atom.id) .discarded encaps1SampleRo10Bytes ∗
  ptsTo (pl.atomAddr LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off20Atom.id) .discarded encaps1SampleRo20Bytes ∗
  ptsTo (pl.atomAddr LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom.id) .discarded
    LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom.bytes

private def encaps1DivSerV4Spec (pl : LinkPlacement) (dqHdr dqRand : Dfrac)
    (hdr64 randBytes : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp where
  cc := 1
  pre args :=
    ∃ₛ sretPtr : BitVec 64, ∃ₛ hdrPtr : BitVec 64, ∃ₛ randPtr : BitVec 64,
    ∃ₛ esPtr : BitVec 64, ∃ₛ esLen : BitVec 64, ∃ₛ ssPtr : BitVec 64, ∃ₛ ssLen : BitVec 64,
      ⌜args = [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr, .int .w64 esPtr,
          .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] ∧
        32 ≤ ssLen.toNat ∧ hdr64.length = 64 ∧ randBytes.length = 32 ∧
        ¬ Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
      ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl
  post _ _ := ⌜False⌝

private theorem encaps1Div_fnSpecAt (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) :
    (stopAllowedMon (partialStopMon onExit) ∗ Encaps1LoadedCtx pl) ⊢
      AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr encapsulate1SerializedAtom.id)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
          (AtomSep.ABI.V2.CallSig.c 7 1 18192 .sysv)
          (encaps1DivSerV4Spec pl dqHdr dqRand hdr64 randBytes)) := by
  have hSig : ProofLib.Arm64.V4.callConvToCallSig? mlkemV5Encaps1_cc 18192 .sysv =
      some (AtomSep.ABI.V2.CallSig.c 7 1 18192 .sysv) := rfl
  refine ProofLib.Arm64.V4.fnSpecAt_of_abiLowerSoundPartialMonNoTpidrWith hSig
    (encaps1Div_lowerSoundPartial onExit hpl) fun args ab hLay => ?_
  have hAlign0 : (ab 0).toNat % 16 = 0 := by
    rcases hLay with ⟨sp0, hsp0, rfl⟩
    rw [show ProofLib.Arm64.V4.frameChunksAb sp0 17056 mlkemV5Encaps1_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-17056) from rfl,
      BitVec.toNat_add, show (BitVec.ofInt 64 (-17056)).toNat = 2 ^ 64 - 17056 by decide]; omega
  rw [show ProofLib.Arm64.V4.allocaRes mlkemV5Encaps1_l1.allocas ab = (⌜(ab 0).toNat + 16896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16896 ∗ emp) from rfl,
    sepConj_emp]; dsimp only [encaps1DivSerV4Spec]
  refine Entails.trans (Entails.of_eq (by rw [sepConj_comm (stopAllowedMon _), sepConj_assoc])) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sretPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun hdrPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun randPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esLen => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ssPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ssLen => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hArgs, hss, hHdr, hRand, hDiv⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜(ab 0).toNat + 16896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16896 ∗
     ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl ∗ stopAllowedMon (partialStopMon onExit))) ?_
  refine pure_sepConj_elim_left fun hab => ?_
  subst hArgs
  have hS3 : (encaps1DivEnvCtx pl).symAddr 3 = pl.atomAddr LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off0Atom.id := by
    simp [encaps1DivEnvCtx, encaps1DivSymAddr, mlkemV5Encaps1_hints, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
  have hS4 : (encaps1DivEnvCtx pl).symAddr 4 = pl.atomAddr LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off10Atom.id := by
    simp [encaps1DivEnvCtx, encaps1DivSymAddr, mlkemV5Encaps1_hints, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
  have hS6 : (encaps1DivEnvCtx pl).symAddr 6 = pl.atomAddr LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off20Atom.id := by
    simp [encaps1DivEnvCtx, encaps1DivSymAddr, mlkemV5Encaps1_hints, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
  have hS5 : (encaps1DivEnvCtx pl).symAddr 5 = pl.atomAddr LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom.id := by
    simp [encaps1DivEnvCtx, encaps1DivSymAddr, mlkemV5Encaps1_hints, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl
  dsimp only [encaps1RoPts]
  simp only [sepConj_assoc]
  rw [← hS3, ← hS4, ← hS6, ← hS5]
  have hRcL : LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom.bytes.length = 192 := by decide
  exact mlkemV5Encaps1_diverge_wpFnPartial (rcBytes := LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom.bytes)
    (encaps1DivEnvCtx_keccak72_ok pl)
    (fun bs => Or.inr (Or.inl ⟨rfl, rfl, bs, rfl⟩)) (fun d s => Or.inr (Or.inr ⟨rfl, rfl, d, s, rfl⟩))
    hab hAlign0 hss hHdr hRand hRcL
    (fun i hi => by rw [← LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom_word64 hi]; exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [hRcL]; omega)).symm)
    hDiv

/-! #### Top Wrapper (`cryptoMlKemEncaps1Top_l1` / `encapsulate1Atom`) and Public Theorem -/

private def topDivEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun s ccId spec =>
    s = 0 ∧ ccId = 1 ∧ ∃ dqHdr dqRand hdr64 randBytes,
      spec = encaps1DivSerV4Spec pl dqHdr dqRand hdr64 randBytes
  callsInd := fun _ _ _ => False
  callConvs := cryptoMlKemEncaps1Top_ccTable

private theorem topDiv_veneers_ok {pl : LinkPlacement} (hpl : Encaps1Placement pl) :
    Encaps1LoadedCtx pl ⊢ AtomSep.ABI.V2.AtomVeneersLoaded encapsulate1Atom pl := by
  refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (AtomSep.sepConj_elim_right _ _))
    (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs ?_)
  intro r hr hkind
  have hOff : r.offset = 96 := by
    have hAll : encapsulate1Atom.relocs.all (fun r =>
        if r.kind == .call26 || r.kind == .jump26 then r.offset == 96 else true) = true := by
      decide
    have h1 := List.all_eq_true.mp hAll r hr
    have hK : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    simp only [hK, ↓reduceIte, beq_iff_eq] at h1
    exact h1
  rw [hOff]; exact hpl.ven_wrap_ser

private theorem topDiv_lowerSoundPartial (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : Encaps1Placement pl) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundPartialMonNoTpidrWith onExit
      (pl.atomAddr encapsulate1Atom.id) (Encaps1LoadedCtx pl)
      (topDivEnvCtx pl) cryptoMlKemEncaps1Top_cc (144 + 18192) .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout 144 cryptoMlKemEncaps1Top_hints.chunks)
      cryptoMlKemEncaps1Top_l1 := by
  refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith
    onExit encapsulate1Atom pl (Encaps1LoadedCtx pl)
    cryptoMlKemEncaps1Top_ccTable cryptoMlKemEncaps1Top_cc cryptoMlKemEncaps1Top_hints
    cryptoMlKemEncaps1Top_l1 (topDivEnvCtx pl) 18192 (fun _ => 18192)
    (by decide) (fun _ h => h)
    (Encaps1Defs.ctx_encaps1 pl) (topDiv_veneers_ok hpl)
    cryptoMlKemEncaps1Top_atom_ok cryptoMlKemEncaps1Top_no_tpidr
    (by intro _ _; exact le_refl 18192)
    ?_
    (hTailTop := Or.inr (Or.inl (by decide)))
    (hProg := by decide)
  intro desc calleeCc sig spec hDesc hCc hSig hCalls
  simp only [cryptoMlKemEncaps1Top_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
  subst hDesc
  rcases hCalls with ⟨_, _, dqHdr, dqRand, hdr64, randBytes, rfl⟩
  refine ⟨rfl, ?_⟩
  have hSigEq : sig = AtomSep.ABI.V2.CallSig.c 7 1 18192 .sysv := by
    have h1 : cryptoMlKemEncaps1Top_ccTable.lookup 1 = some calleeCc := hCc
    have h2 : calleeCc = (cryptoMlKemEncaps1Top_ccTable.lookup 1).get! := by rw [h1]; rfl
    rw [h2] at hSig
    have hEval : ProofLib.Arm64.V4.callConvToCallSig?
        ((cryptoMlKemEncaps1Top_ccTable.lookup 1).get!) 18192 .sysv =
        some (AtomSep.ABI.V2.CallSig.c 7 1 18192 .sysv) := rfl
    exact (Option.some.inj (hEval.symm.trans hSig)).symm
  subst hSigEq
  simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
  exact encaps1Div_fnSpecAt onExit hpl dqHdr dqRand hdr64 randBytes

private theorem leBytes128_word128OfBytesLE_getElem? {bs : List (BitVec 8)} {off j : Nat}
    (hBnd : off + 16 ≤ bs.length) (hj : j < 16) :
    (leBytes128 (word128OfBytesLE bs off))[j]? = bs[off + j]? := by
  simp [AtomSep.Pure.leBytes128_word128OfBytesLE hBnd, hj]

private theorem topCopyBytes_take64 {buf0 hdr : List (BitVec 8)}
    (hBuf0 : buf0.length = 128) (hHdr : 64 ≤ hdr.length) :
    let buf1 := updateBytes buf0 79 (leBytes128 (word128OfBytesLE hdr 16))
    let buf2 := updateBytes buf1 95 (leBytes128 (word128OfBytesLE hdr 32))
    let buf3 := updateBytes buf2 111 (leBytes128 (word128OfBytesLE hdr 48))
    let buf4 := updateBytes buf3 48 (leBytes128 (word128OfBytesLE hdr 48))
    let buf5 := updateBytes buf4 64 (leBytes128 (word128OfBytesLE hdr 1))
    let buf6 := updateBytes buf5 0 [hdr.getD 0 0#8]
    let buf7 := updateBytes buf6 33 (leBytes128 (word128OfBytesLE buf5 96))
    let buf8 := updateBytes buf7 17 (leBytes128 (word128OfBytesLE buf5 80))
    let buf9 := updateBytes buf8 1 (leBytes128 (word128OfBytesLE buf5 64))
    buf9.length = 128 ∧ buf9.take 64 = hdr.take 64 := by
  have hG : ∀ {bs : List (BitVec 8)} {off j : Nat}, off + 16 ≤ bs.length → j < 16 →
      (leBytes128 (word128OfBytesLE bs off))[j]? = bs[off + j]? :=
    fun hB hj => leBytes128_word128OfBytesLE_getElem? hB hj
  have h16 : ∀ w : BitVec 128, (leBytes128 w).length = 16 := fun _ => rfl
  intro buf1 buf2 buf3 buf4 buf5 buf6 buf7 buf8 buf9
  have hL1 : buf1.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hBuf0]
  have hL2 : buf2.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL1]
  have hL3 : buf3.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL2]
  have hL4 : buf4.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL3]
  have hL5 : buf5.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL4]
  have hL6 : buf6.length = 128 := by rw [updateBytes_length (by simp [hL5]), hL5]
  have hL7 : buf7.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL6]
  have hL8 : buf8.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL7]
  have hL9 : buf9.length = 128 := by rw [updateBytes_length (by rw [h16]; omega), hL8]
  refine ⟨hL9, ?_⟩
  have hStep : ∀ {b p : List (BitVec 8)} {o i : Nat}, b.length = 128 → p.length = 16 → o + 16 ≤ 128 →
      (updateBytes b o p)[i]? = if o ≤ i ∧ i < o + 16 then p[i - o]? else b[i]? := fun hLb hLp hO => by
    split_ifs with h
    · exact MlKemV5SymEngine.updateBytes_getElem?_inside (by omega) h.1 (by omega)
    · exact MlKemV5SymEngine.updateBytes_getElem?_outside (by omega) (by omega)
  have h5 : ∀ i, 48 ≤ i → i < 127 → buf5[i]? = hdr[if i < 64 then i else i - 63]? := fun i hLo hHi => by
    dsimp only [buf5, buf4, buf3, buf2, buf1]
    rw [hStep hL4 (h16 _) (by decide)]; split
    · rename_i c5; rw [hG (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
    · rename_i c5; rw [hStep hL3 (h16 _) (by decide)]; split
      · rename_i c4; rw [hG (by omega) (by omega), ite_eq_left (by omega)]; exact congrArg (hdr[·]?) (by omega)
      · rename_i c4; rw [hStep hL2 (h16 _) (by decide)]; split
        · rename_i c3; rw [hG (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
        · rename_i c3; rw [hStep hL1 (h16 _) (by decide)]; split
          · rename_i c2; rw [hG (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
          · rename_i c2; rw [hStep hBuf0 (h16 _) (by decide), ite_eq_left (by omega), hG (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
  simpa using list_slice_eq_of_getElem? (xs := buf9) (ys := hdr) (off := 0) (len := 64) fun i _ hHi => by
    dsimp only [buf9, buf8, buf7, buf6]
    rw [hStep hL8 (h16 _) (by decide)]; split
    · rename_i c9; rw [hG (by omega) (by omega), h5 _ (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
    · rename_i c9; rw [hStep hL7 (h16 _) (by decide)]; split
      · rename_i c8; rw [hG (by omega) (by omega), h5 _ (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
      · rename_i c8; rw [hStep hL6 (h16 _) (by decide)]; split
        · rename_i c7; rw [hG (by omega) (by omega), h5 _ (by omega) (by omega), ite_eq_right (by omega)]; exact congrArg (hdr[·]?) (by omega)
        · rename_i c7
          by_cases c6 : i = 0
          · subst c6
            rw [MlKemV5SymEngine.updateBytes_getElem?_inside (by simp [hL5]) (by omega) (by simp)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < hdr.length)]
          · rw [MlKemV5SymEngine.updateBytes_getElem?_outside (by simp [hL5]) (by simp; omega),
              h5 i (by omega) (by omega), ite_eq_left (by omega)]

private theorem top_b0_to_b2
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr hdrLen randPtr esPtr esLen ssPtr ssLen : BitVec 64} {P : SepProp}
    (hLen64 : 64 ≤ hdrLen.toNat)
    (hCont : P ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg cryptoMlKemEncaps1Top_l1 ab post tailPost
      (fun o _ => onExit o) 2
      [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
       .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen]) :
    P ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg cryptoMlKemEncaps1Top_l1 ab post tailPost
      (fun o _ => onExit o) 0
      [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 hdrLen, .int .w64 randPtr,
       .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] := by
  let sargs0 : List MlKemV5SymEngine.ExtVal :=
    [.val (.int .w64 sretPtr), .val (.int .w64 hdrPtr), .val (.int .w64 hdrLen),
     .val (.int .w64 randPtr), .val (.int .w64 esPtr), .val (.int .w64 esLen),
     .val (.int .w64 ssPtr), .val (.int .w64 ssLen)]
  have hReach : BufReaches (promoteFn cryptoMlKemEncaps1Top_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => out = .jump 2 [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
        .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] [] ∧ m' = [])
      0 (sargs0.map (MlKemV5SymEngine.ExtVal.eval (fun _ => 0#64))) [] [] arm64BufRawSem := by
    refine MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast
      (ecfg := { align0 := false }) (bases := fun _ => 0#64)
      (symMap := fun _ _ => none) (allocaMap := fun _ _ => none)
      (ebufs := []) (b := 0) (blk := cryptoMlKemEncaps1Top_l1.blocks.getD 0 ⟨[], [], .unreachable⟩)
      (cond := true) rfl (fun h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (hEx0 := rfl) (hStep := rfl) (hExT := rfl) (hExE := rfl) (hCondEx := rfl)
      (by
        have hNotEq : evalCmpPred .eq .w64 (hdrLen - 63#64) 0#64 = false := by
          simp only [evalCmpPred, beq_eq_false_iff_ne]; intro hEq
          have h1 : (hdrLen - 63#64).toNat = 0 := by rw [hEq]; rfl
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1; omega
        have hUge : evalCmpPred .uge .w64 hdrLen 63#64 = true := by
          simp only [evalCmpPred, BitVec.ule, decide_eq_true_eq]
          change (63#64 : BitVec 64).toNat ≤ hdrLen.toNat; rw [show (63#64 : BitVec 64).toNat = 63 by decide]; omega
        simp [MlKemV5SymEngine.ExtVal.eval, evalCorePureOp, evalBinOp, Val.asInt, Val.asBool, hNotEq, hUge])
      (MlKemV5SymEngine.extBufsMatch_nil _) fun m' hM' =>
        ProofLib.Core.V5.BufReachesAux.done _ _ _ _ ⟨rfl, MlKemV5SymEngine.extBufsMatch_nil_elim hM'⟩
  rw [show P = interpBufMem arm64V4Arch.logic [] ∗ P by simp [interpBufMem, emp_sepConj]]
  exact wpBlockPartial_of_bufReaches hReach
    (fun nb nvs nrs m' ⟨hOut, hM'⟩ => by cases hOut; subst hM'; simpa [interpBufMem, emp_sepConj] using hCont)
    (fun _ _ _ ⟨hOut, _⟩ => by cases hOut)

private theorem top_b2_eval
    (sretPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (b0 : BitVec 8) (v1 v16 v32 v48 w64 w80 w96 : BitVec 128) :
    let blk2 := cryptoMlKemEncaps1Top_l1.blocks.getD 2 ⟨[], [], .unreachable⟩
    let sargs2 : List MlKemV5SymEngine.ExtVal :=
      [.val (.int .w64 sretPtr), .ptr 1 0, .val (.int .w64 randPtr),
       .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.int .w64 ssPtr), .val (.int .w64 ssLen)]
    let rd1 : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal
      | 1, .w8, 0 => some (.val (.int .w8 b0))
      | 1, .w128, 1 => some (.val (.v128 v1))
      | 1, .w128, 16 => some (.val (.v128 v16))
      | 1, .w128, 32 => some (.val (.v128 v32))
      | 1, .w128, 48 => some (.val (.v128 v48))
      | _, _, _ => none
    let rd2 : Nat → MemW → Nat → Option MlKemV5SymEngine.ExtVal
      | 0, .w128, 64 => some (.val (.v128 w64))
      | 0, .w128, 80 => some (.val (.v128 w80))
      | 0, .w128, 96 => some (.val (.v128 w96))
      | _, _, _ => none
    ∃ e1 wlog1 e2 wlog2,
      MlKemV5SymEngine.stepLogOpsFast { align0 := false } 128 (fun _ _ => none) p1AllocaMapExt rd1
        (blk2.ops.take 29) sargs2.reverse [] = some (e1, wlog1) ∧
      wlog1 = [⟨64, .w128, .val (.v128 v1)⟩, ⟨48, .w128, .val (.v128 v48)⟩,
               ⟨111, .w128, .val (.v128 v48)⟩, ⟨95, .w128, .val (.v128 v32)⟩,
               ⟨79, .w128, .val (.v128 v16)⟩] ∧
      MlKemV5SymEngine.extEnvAllExact e1 = true ∧
      MlKemV5SymEngine.stepLogOpsFast { align0 := false } 128 (fun _ _ => none) p1AllocaMapExt rd2
        ((blk2.ops.drop 29).take 16) e1 [] = some (e2, wlog2) ∧
      wlog2 = [⟨1, .w128, .val (.v128 w64)⟩, ⟨17, .w128, .val (.v128 w80)⟩,
               ⟨33, .w128, .val (.v128 w96)⟩, ⟨0, .w8, .val (.int .w8 ((b0.zeroExtend 64).truncate 8))⟩] ∧
      [17, 28, 40, 39, 38, 37, 36].map (MlKemV5SymEngine.extEnvGet e2) =
        [.val (.int .w64 sretPtr), .ptr 0 0, .val (.int .w64 randPtr),
         .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.int .w64 ssPtr), .val (.int .w64 ssLen)] :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem top_b2_diverge
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64}
    {dqHdr dqRand : Dfrac} {hdr randBytes : List (BitVec 8)} {F : SepProp}
    (hss : 32 ≤ ssLen.toNat) (hHdr : 64 ≤ hdr.length) (hHdrMax : hdr.length < 2 ^ 64)
    (hRand : randBytes.length = 32)
    (hDiv : ¬ Shake128MatrixTerminates (hdr.take 32) 3) :
    (ptsToUninit (ab 0) 128 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased (topDivEnvCtx pl) cfg cryptoMlKemEncaps1Top_l1 ab post tailPost
        (fun o _ => onExit o) 2
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] := by
  let blk2 := cryptoMlKemEncaps1Top_l1.blocks.getD 2 ⟨[], [], .unreachable⟩
  have hB2Raw : cryptoMlKemEncaps1Top_l1.blocks[2]? = some blk2 := rfl
  have hB2Head : blk2.ops =
      .pure (.allocaAddr 0 128) [] :: .pure (.const .w64 16#64) [] ::
      .pure (.bin .add .w64) [7, 0] :: .load .w128 0 :: blk2.ops.drop 4 := rfl
  have hMat3 : ∀ (fn : V4Fn) (blk : V4Block) (tl : List Op) (uAddr : BitVec 64) (R : SepProp),
      fn.blocks[2]? = some blk →
      blk.ops = .pure (.allocaAddr 0 128) [] :: .pure (.const .w64 16#64) [] ::
        .pure (.bin .add .w64) [7, 0] :: .load .w128 0 :: tl →
      (∀ bs : List (BitVec 8), bs.length = 128 →
        (ptsTo uAddr .full bs ∗ R) ⊢ wpBlockPartial arm64V4Arch .erased (topDivEnvCtx pl) cfg fn ab post tailPost
          (fun o _ => onExit o) 2 [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
            .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen]) →
      (ptsToUninit uAddr 128 ∗ R) ⊢ wpBlockPartial arm64V4Arch .erased (topDivEnvCtx pl) cfg fn ab post tailPost
        (fun o _ => onExit o) 2 [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
          .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] := by
    intro fn blk tl uAddr R hB hO hC
    refine Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased (topDivEnvCtx pl) cfg fn ab post tailPost (fun o _ => onExit o) 2 _)
    refine MlKemV5SymEngine.wpBlockStep_enter_arm64 hB ?_
    rw [hO]; simp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp]
    rw [show (ptsToUninit uAddr 128 ∗ R) = (MlKemV5SymEngine.interpStackSegs uAddr [.uninit 0 128] ∗ R) by
      simp [MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, sepConj_emp]]
    refine MlKemV5SymEngine.materializeStackSegs uAddr (lo := 0) (hi := 128)
      (by simp [MlKemV5SymEngine.segsContig]) (by decide) fun bs hL _ => ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have h := Entails.trans (hC bs hL)
      (ProofLib.V4.wpBlockPartial_unfold arm64V4Arch .erased (topDivEnvCtx pl) cfg fn ab post tailPost (fun o _ => onExit o) 2 _)
    simp only [wpBlockStep, hB, ProofLib.Arm64.V4.arm64V4Arch_emitLeak_erased,
      ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj, emp_sepConj] at h
    rw [hO] at h; simp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp] at h; exact h
  refine hMat3 cryptoMlKemEncaps1Top_l1 blk2 (blk2.ops.drop 4) (ab 0) _ hB2Raw hB2Head fun buf0 hBuf0 => ?_
  let roF : SepProp := ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl ∗ F
  have hB2 : (promoteFn cryptoMlKemEncaps1Top_l1 Mem2RegPlan.empty).blocks[2]? =
      some (promoteBlock Mem2RegPlan.empty 2 blk2) := by
    simp only [promoteFn, List.getElem?_map, List.getElem?_zipIdx, hB2Raw, Option.map_some, Nat.zero_add]
  have hOpsSplit : (promoteBlock Mem2RegPlan.empty 2 blk2).ops =
      (blk2.ops.take 29).map .orig ++
      (((blk2.ops.drop 29).take 16).map .orig ++
        [.orig (.call 0 1 [17, 28, 40, 39, 38, 37, 36])]) := by
    rw [promoteBlock_empty_ops]
    have hSp : blk2.ops = blk2.ops.take 29 ++ ((blk2.ops.drop 29).take 16 ++ [.call 0 1 [17, 28, 40, 39, 38, 37, 36]]) := rfl
    conv_lhs => rw [hSp]; simp only [List.map_append, List.map_cons, List.map_nil]
  have hTerm2 : (promoteBlock Mem2RegPlan.empty 2 blk2).term = .ret [] := rfl
  let bases : Nat → BitVec 64 | 0 => ab 0 | 1 => hdrPtr | _ => 0#64
  let sargs2 : List MlKemV5SymEngine.ExtVal :=
    [.val (.int .w64 sretPtr), .ptr 1 0, .val (.int .w64 randPtr),
     .val (.int .w64 esPtr), .val (.int .w64 esLen), .val (.int .w64 ssPtr), .val (.int .w64 ssLen)]
  let b1 := updateBytes buf0 79 (leBytes128 (word128OfBytesLE hdr 16))
  let b2 := updateBytes b1 95 (leBytes128 (word128OfBytesLE hdr 32))
  let b3 := updateBytes b2 111 (leBytes128 (word128OfBytesLE hdr 48))
  let b4 := updateBytes b3 48 (leBytes128 (word128OfBytesLE hdr 48))
  let buf5 := updateBytes b4 64 (leBytes128 (word128OfBytesLE hdr 1))
  rcases top_b2_eval sretPtr randPtr esPtr esLen ssPtr ssLen
    (hdr.getD 0 0#8) (word128OfBytesLE hdr 1) (word128OfBytesLE hdr 16)
    (word128OfBytesLE hdr 32) (word128OfBytesLE hdr 48)
    (word128OfBytesLE buf5 64) (word128OfBytesLE buf5 80) (word128OfBytesLE buf5 96) with
    ⟨e1, wlog1, e2, wlog2, hSt1, hW1, hEx1, hSt2, hW2, hCallArgs⟩
  have hAlloca : ∀ slot off ev, p1AllocaMapExt slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
    MlKemV5SymEngine.allocaMapOfBase_sound fun slot ev hs => by
      cases slot with
      | zero => simp at hs; subst hs; simp [MlKemV5SymEngine.ExtVal.Matches, bases]
      | succ _ => simp at hs
  refine Entails.trans ?_ wpBlockPartial_step_funcM
  unfold evalPromotedBlockStep; rw [hB2]; dsimp only; rw [hOpsSplit, hTerm2]
  have hPreEq : (ptsTo (ab 0) .full buf0 ∗ ptsTo hdrPtr dqHdr hdr ∗ roF) =
      (ptsTo (bases 0) .full buf0 ∗ interpBufMem arm64V4Arch.logic [.init hdrPtr dqHdr hdr] ∗ roF) := by
    simp [bases, interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp]
  rw [hPreEq, show ([.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
      .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen]).reverse =
      sargs2.reverse.map (MlKemV5SymEngine.ExtVal.eval bases) by simp [sargs2, bases, MlKemV5SymEngine.ExtVal.eval]]
  refine MlKemV5SymEngine.arm64WpFuncM_of_stepLogOpsFast (ecfg := { align0 := false }) (bases := bases)
    (stackLen := 128) (symMap := fun _ _ => none) (allocaMap := p1AllocaMapExt)
    (fun h => by cases h) hBuf0 (by decide) (fun _ _ _ h => by cases h) hAlloca
    (fun _ _ _ h => by cases h)
    (fun bi w off ev hR => by
      cases bi with
      | succ _ => simp at hR
      | zero =>
        refine ⟨.init hdrPtr dqHdr hdr, rfl, ?_⟩
        rw [show bases (0 + 1) = hdrPtr from rfl]
        split at hR <;> simp only [Option.some.injEq, reduceCtorEq] at hR
        · subst hR
          rw [ProofLib.Core.V5.BufCell.read_init_w8 hdrPtr dqHdr hdr 0 (by omega) (by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < hdr.length),
            MlKemV5SymEngine.ExtVal.eval]
        all_goals
          subst hR
          exact ProofLib.Core.V5.BufCell.read_init_w128 hdrPtr dqHdr hdr _ (by omega) (by omega))
    rfl hSt1 fun hVal1 => ?_
  have hBuf5Eq : MlKemV5SymEngine.applyWritesRev bases buf0 wlog1 = buf5 := by
    rw [hW1]; rfl
  rw [hBuf5Eq]
  have hBuf5Len : buf5.length = 128 := by
    rw [← hBuf5Eq, MlKemV5SymEngine.applyWritesRev_length bases buf0 wlog1 (hBuf0 ▸ hVal1), hBuf0]
  refine MlKemV5SymEngine.arm64WpFuncM_of_stepLogOpsFast (ecfg := { align0 := false }) (bases := bases)
    (stackLen := 128) (symMap := fun _ _ => none) (allocaMap := p1AllocaMapExt)
    (fun h => by cases h) hBuf5Len (by decide) (fun _ _ _ h => by cases h) hAlloca
    (fun w off ev hR => by
      split at hR <;> simp only [Option.some.injEq, reduceCtorEq] at hR
      all_goals
        subst hR
        refine ⟨by decide, ?_⟩
        rw [← AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
        exact ProofLib.V4.Val.decodeLE_encodeLE .w128 (v := .v128 _) rfl)
    (fun _ _ _ _ h => by simp at h) hEx1 hSt2 fun _ => ?_
  have hCopy := topCopyBytes_take64 hBuf0 hHdr
  set buf9 := MlKemV5SymEngine.applyWritesRev bases buf5 wlog2
  have hBuf9Eq : buf9 =
      let b6 := updateBytes buf5 0 [hdr.getD 0 0#8]
      let b7 := updateBytes b6 33 (leBytes128 (word128OfBytesLE buf5 96))
      let b8 := updateBytes b7 17 (leBytes128 (word128OfBytesLE buf5 80))
      updateBytes b8 1 (leBytes128 (word128OfBytesLE buf5 64)) := by
    rw [show buf9 = MlKemV5SymEngine.applyWritesRev bases buf5 wlog2 from rfl, hW2]
    have hZ : ((hdr.getD 0 0#8).zeroExtend 64).truncate 8 = hdr.getD 0 0#8 := by bv_omega
    simp only [MlKemV5SymEngine.applyWritesRev, MlKemV5SymEngine.ExtVal.eval, Val.encodeLE, hZ]; rfl
  have hL9 : buf9.length = 128 := hBuf9Eq ▸ hCopy.1
  have hTake64 : buf9.take 64 = hdr.take 64 := hBuf9Eq ▸ hCopy.2
  simp only [evalPromotedOps]
  rw [envGetList_map_extEval, hCallArgs]
  simp only [List.map, MlKemV5SymEngine.ExtVal.eval, bases]
  have hCallSer : (topDivEnvCtx pl).calls 0 1 (encaps1DivSerV4Spec pl .full dqRand (hdr.take 64) randBytes) :=
    ⟨rfl, rfl, .full, dqRand, hdr.take 64, randBytes, rfl⟩
  have hDiv64 : ¬ Shake128MatrixTerminates ((hdr.take 64).take 32) 3 := by
    simpa [List.take_take, Nat.min_eq_left (by decide : 32 ≤ 64)] using hDiv
  refine ProofLib.Arm64.V5.arm64WpFuncM_call (encaps1DivSerV4Spec pl .full dqRand (hdr.take 64) randBytes) hCallSer
    (F := ptsTo (ab 0 + 64#64) .full (buf9.drop 64) ∗ ptsTo hdrPtr dqHdr hdr ∗ F) ?_ fun _ => ?_
  · have hSp64 : ptsTo (ab 0) .full buf9 =
        (ptsTo (ab 0) .full (hdr.take 64) ∗ ptsTo (ab 0 + 64#64) .full (buf9.drop 64)) := by
      have h := AtomSep.ptsTo_append (addr := ab 0) (dq := .full) (bs1 := buf9.take 64) (bs2 := buf9.drop 64)
        (by rw [← List.length_append, List.take_append_drop, hL9]; decide)
      rw [List.take_append_drop, List.length_take, hL9] at h; simpa [hTake64] using h
    dsimp only [encaps1DivSerV4Spec, bases, roF, interpBufMem, ProofLib.Core.V5.interpBufCell]
    simp only [ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj, ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo,
      ProofLib.Arm64.V4.arm64V4Arch_logic_emp, sepConj_emp, hSp64]
    refine Entails.trans (by sep_perm :
      ((ptsTo (ab 0) .full (hdr.take 64) ∗ ptsTo (ab 0 + 64#64) .full (buf9.drop 64)) ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl ∗ F) ⊢
      ((ptsTo (ab 0) .full (hdr.take 64) ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl) ∗
        (ptsTo (ab 0 + 64#64) .full (buf9.drop 64) ∗ ptsTo hdrPtr dqHdr hdr ∗ F))) (sepConj_mono ?_ (Entails.refl _))
    refine Entails.trans ?_ (sepExists_intro _ sretPtr)
    refine Entails.trans ?_ (sepExists_intro _ (ab 0))
    refine Entails.trans ?_ (sepExists_intro _ randPtr)
    refine Entails.trans ?_ (sepExists_intro _ esPtr)
    refine Entails.trans ?_ (sepExists_intro _ esLen)
    refine Entails.trans ?_ (sepExists_intro _ ssPtr)
    refine Entails.trans ?_ (sepExists_intro _ ssLen)
    exact pure_sepConj_intro_left ⟨rfl, hss, by simp [List.length_take]; omega, hRand, hDiv64⟩ (Entails.refl _)
  · dsimp only [encaps1DivSerV4Spec]
    exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim)

private def topDivV4Spec (pl : LinkPlacement) (dqHdr dqRand : Dfrac)
    (hdr randBytes : List (BitVec 8)) : ProofLib.V4.V4CallSpec SepProp where
  cc := 0
  pre args :=
    ∃ₛ sretPtr : BitVec 64, ∃ₛ hdrPtr : BitVec 64, ∃ₛ hdrLen : BitVec 64,
    ∃ₛ randPtr : BitVec 64, ∃ₛ esPtr : BitVec 64, ∃ₛ esLen : BitVec 64,
    ∃ₛ ssPtr : BitVec 64, ∃ₛ ssLen : BitVec 64,
      ⌜args = [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 hdrLen, .int .w64 randPtr,
          .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] ∧
        hdr.length = hdrLen.toNat ∧ 32 ≤ ssLen.toNat ∧ randBytes.length = 32 ∧
        ¬ CryptoGames.MLKEM.Mlkem768Encaps1Terminates hdr⌝ ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl
  post _ _ := ⌜False⌝

private theorem topDiv_abiCallOk (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    (dqHdr dqRand : Dfrac) (hdr randBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr encapsulate1Atom.id)
      (stopAllowedMon (partialStopMon onExit) ∗ Encaps1LoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cryptoMlKemEncaps1Top_cc 18336
        (topDivV4Spec pl dqHdr dqRand hdr randBytes)) .sysv := by
  refine ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith
    (topDiv_lowerSoundPartial onExit hpl) fun args ab _ => ?_
  rw [show ProofLib.Arm64.V4.allocaRes cryptoMlKemEncaps1Top_l1.allocas ab = (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) from rfl,
    sepConj_emp]; dsimp only [topDivV4Spec]
  refine Entails.trans (Entails.of_eq (by rw [sepConj_comm (stopAllowedMon _), sepConj_assoc])) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sretPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun hdrPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun hdrLen => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun randPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esLen => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ssPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ssLen => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hArgs, hx1, hss, hRand, hdiv⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand randBytes ∗ encaps1RoPts pl ∗ stopAllowedMon (partialStopMon onExit))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  subst hArgs
  have hHdr64 : 64 ≤ hdr.length := Nat.le_of_not_lt fun hlt => hdiv (Or.inl hlt)
  change _ ⊢ wpBlockPartial arm64V4Arch .erased (topDivEnvCtx pl) {} cryptoMlKemEncaps1Top_l1 ab _ _ (fun o _ => onExit o) 0 _
  exact top_b0_to_b2 (by omega) (top_b2_diverge hss hHdr64 (by rw [hx1]; exact hdrLen.isLt) hRand (fun h => hdiv (Or.inr h)))

public instance instSepNoStopEncaps1LoadedCtx (pl : LinkPlacement) :
    SepNoStop (Encaps1LoadedCtx pl) := by
  unfold Encaps1LoadedCtx LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon.EncapsStateToBytesCtx
    LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.KeccakNeonLoadedCtx
    Encaps1Defs.Encaps1RoDataCtx Encaps1Defs.Encaps1SampleRoCtx
    Encaps1Defs.Encaps1CbdRoCtxA Encaps1Defs.Encaps1CbdRoCtxB Encaps1Defs.Encaps1InvRoCtx
  infer_instance

private theorem encaps1LoadedCtx_extract_ro (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗ encaps1RoPts pl := by
  have hRo : ∀ atom (bs : List (BitVec 8)) (n : Nat),
      atom.relocs = [] → atom.bytes.length = atom.size → n ≤ atom.size → (atom.bytes.drop 0).take n = bs →
      RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded bs := fun atom bs n hRel hSz hLe hEq => by
    have h := AtomSep.ObjLink.RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl) (off := 0) (len := n) hRel hSz (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hEq] at h
  have hSample := sepConj_mono (hRo LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off0Atom encaps1SampleRo0Bytes 16 (by decide) (by decide) (by decide) (by decide))
    (sepConj_mono (hRo LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off10Atom encaps1SampleRo10Bytes 16 (by decide) (by decide) (by decide) (by decide))
      (hRo LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off20Atom encaps1SampleRo20Bytes 16 (by decide) (by decide) (by decide) (by decide)))
  have hRc := hRo LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.keccakRcAtom.bytes 192 (by decide) (by decide) (by decide) (by decide)
  dsimp only [encaps1RoPts]
  exact Entails.trans (Encaps1Defs.dup_ctx_roData (Encaps1Defs.ctx_sampleRo pl))
    (Entails.trans (sepConj_mono (Encaps1Defs.dup_ctx_roData (Encaps1Defs.ctx_keccakRc pl)) hSample)
      (Entails.trans (sepConj_mono (sepConj_mono (Entails.refl _) hRc) (Entails.refl _)) (by sep_perm)))

public theorem step_encaps1_diverge_execAt_of_onStop
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Encaps1Placement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac}
    {hdr rand : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0)
    (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat)
    (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32)
    (hdiv : ¬ CryptoGames.MLKEM.Mlkem768Encaps1Terminates hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemEncaps1Sym →
      MachineRegs.ofState u = rb → u.mem.readBytes rb.x0 hdr.length = hdr →
      (∀ (mu : Arm64.Process.MtState) (mon : Bool), Arm64.Process.IsSingleThreadMonOf mu u mon →
        ∀ msf : Arm64.Process.MtState, Arm64.Process.MtSteps Program.pureMem mu msf →
          msf.procStatus = .Running) → onStop u) :
    (stopAllowed onStop ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand)) ⊢
      ExecAt onExit (pl.symAddr mlkemEncaps1Sym) := by
  refine AtomSep.ExecAt.stop_of_partial_false_mt (rb := rb) (ptr := rb.x0) (dq := dqHdr) (bs := hdr)
    (Entails.trans (by sep_perm) (AtomSep.sepConj_elim_left _ _)) ?_ hstop
  rw [hpl.sym_encaps1]
  have hContFalse : emp ⊢ (∀ₛ pc',
      (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ ⌜False⌝) -∗ ExecAt (fun _ => False) pc') := by
    refine sepForall_intro fun pc' => sepImp_intro ?_
    rw [emp_sepConj]
    refine pure_sepConj_elim_left fun _ => sepExists_elim fun rb' =>
      Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ (⌜AtomSep.CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed)) (pure_sepConj_elim_left False.elim)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono ?_ hContFalse) (AtomSep.Reaches.iff_execAt.mp (topDiv_abiCallOk (fun _ => False) hpl dqHdr dqRand hdr rand rb stackNeed hsp hstack)))
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (encaps1LoadedCtx_extract_ro pl) (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm :
    (stopAllowedMon (partialStopMon (fun _ => False)) ∗ (Encaps1LoadedCtx pl ∗ encaps1RoPts pl) ∗
      regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand) ⊢
    ((stopAllowedMon (partialStopMon (fun _ => False)) ∗ Encaps1LoadedCtx pl) ∗
      regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ (ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand ∗ encaps1RoPts pl))) ?_
  refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, topDivV4Spec]
  refine Entails.trans ?_ (sepExists_intro _ rb.x8)
  refine Entails.trans ?_ (sepExists_intro _ rb.x0)
  refine Entails.trans ?_ (sepExists_intro _ rb.x1)
  refine Entails.trans ?_ (sepExists_intro _ rb.x2)
  refine Entails.trans ?_ (sepExists_intro _ rb.x3)
  refine Entails.trans ?_ (sepExists_intro _ rb.x4)
  refine Entails.trans ?_ (sepExists_intro _ rb.x5)
  refine Entails.trans ?_ (sepExists_intro _ rb.x6)
  exact pure_sepConj_intro_left ⟨rfl, hx1, hx6, hrand, hdiv⟩ (Entails.refl _)

end

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5Encaps
