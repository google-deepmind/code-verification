/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Tight `2 ^ 27` Hybrid `KemShCr` Native Linker (`ClampResp`)

Untrusted, proof-side only (`std3` axioms only, `0 sorry`). Builds on `ClampRespBase`
(§§1–3: deterministic response-clamp transformation, tight `2 ^ 27` size/time bounds, and
shadow-snapshot `SnapAgree` lockstep `CoupPure` simulation) to close §§4–7:

4. **§4. Worst-Case Halting & Honest Response Fit:** derives `RAMStage1ChainHaltsByKindAt` and
   `RAMStage1ChainHonestRespAt` at `ansA := hybridShcrAnsBudget S` for `clampShcrTransducer`.
5. **§5. Total `primQueryBudget S b` Query Cap (`clampShcr_hQCap`):** proves the `primSpec`
   query cap across all `AdvGameBounded` adversaries.
6. **§6. Direct `CoupPure` Honest `KemShCr` Equality (`clampShcr_kemShCr_eq`):** proves exact
   advantage equality with the unmodified canonical `shcr` transducer using
   `CanonKiShcrHon32.kiShcr_honestStep32_at`.
7. **§7. Tight `2 ^ 27` Hybrid `shcr` Native Linker (`hybrid_shcr_link_tight`):** composes
   everything with `Link2At.shcr_exec_thm_at` at `0 B` diff across
   `Computational/Proofs/WordRAM/Link/**`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampResp

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinBudget
  RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  RAMWidthOK ShortAnsAt TwoStageRAMTransducer capQ₀ eqOnAnsAt evalRAMPhase packBits
  ramInstrPreCost ramKindIO ramLoad ramProgramBits ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel
  supportAnsAt unifBridge unpackWords wordsFor writeWords)
open _root_.ReductionDsl (Comp Env Iface Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv
  KeyIndAdversary KeyIndQuery KeyIndResponse Primitives QueryBudget Setup
  isPrimQuery₀ keyIndSpec kyberPkLen primBaseImpl primImpl primQueryBudget primSpec
  sampleCoins32 sampleKemKeyGen)
open _root_.SignalPqxdh.Costed (PB)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight keyIndKindCounts keyIndQueryKind
  primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (KemShCrNativeRAMWithin SpqrOutBounded
  pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (hybridShcrAnsBudget
  hybridShcrAnsBudget_le_n two_le_hybridShcrAnsBudget)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32 (KiPauseHon32 KiStHon32
  kiShcr_honestStep32_at)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase (ClampPostRel HasDesPrologue SnapAgree
  castProg_field_eq clampPhase clampPhase_agree_coup_query clampPhase_agree_coup_resume
  clampShcrTransducer clampShcr_rawStats2 coupPure_refl_mem encode_keyIndNoneResp
  kiShcr_arm2T_hasDesPrologue mem_support_of_simulateQ mkPrimLink2Params_desc_le_tight_local
  plainPhase_agree_coup pqCanonTSplit_shift_le_ramTimeSplit pqCanonTUnif_shift_le_ramTime
  ramRunWithin_det_halt ramRunWithin_det_step ramWidthOK_mul_lt_local snapAgree_refl
  stepFuel_add_40 support_simulateQ_nonempty)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At (RAMStage1ChainHaltsByKindAt
  RAMStage1ChainHonestRespAt RAMStage1LoopHaltsByKindAt RAMStage1LoopHonestRespAt
  RAMStage2PausedHaltsByKindAt RAMStage2PostLoopHaltsByKindAt
  RAMStage2PostLoopHonestRespAt shcr_exec_thm_at)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ shcrKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_prod_len
  primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats2)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (guardedQueriesWithin_mono
  phaseOKG_where_halts_and_sub_guarded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2
  canonAuthPrimR2_totalQueries tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64 canonKeyIndHeadlineRedsT_shcr_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqPrimToAuthR2_totalQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (ramPhaseHaltsAt_wireIso
  shortAnsAt_wireIso_iff touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere
  supportHonest_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (keyIndNIO_ge_n ki_shcr_fuels_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndHeadlineReds_of_ge64 canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace shcrIn₁_fit shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline (kiShcrQC_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  compQFit_of_queriesIn kiShcr_honestAns_to_nativeAnsA kiShcr_hw0 kiShcr_shortAns_to_nativeAnsA
  queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  gsupp_canonKiPrim_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal (KiHonPull kiShcr_queries_at
  kiShcr_strongPhasesQ_at kiShcr_touched_at)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (isQueryBoundP_query_one
  isQueryBoundP_query_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped
  keyIndAdvOK_clampBudget pqCanonQFix pqCanonQKind pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of keyIndAnsCap
  keyIndPqMFRedsOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
  (canonSpace_lt_two_pow_w_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  PrimAnsHonest RAMPhaseHaltsAt RAMStage2DoneHaltsByKind ShcrIn₁Honest ShcrIn₂Honest UnboundedSide
  isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO pqPrimAnsBudget
  pqxdhRAMTimeMin supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_left
  isQueryBoundP_of_bind_right_mem_support kemShCr_eq_of_primBaseImpl_coup linkChooseW linkFindW
  mkPrimLink2Params mkShcrNat mkShcrNat_bounded p_length_lt_pow_of_bits
  pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure linkProg1 linkProg2)
open Computational.Proofs.WordRAM.Link.TransducerLink2Coupling (shortAnsNonemptyAt_pqPrim
  simulateQ_unifBridge)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (keyIndGame_decR_encode)
open Computational.Proofs.WordRAM.Session.WireTransport (evalRAMPhase_transport
  ramRunPhase_transport)

/-! ## §4. Worst-Case Halting (`RAMStage1ChainHaltsByKindAt`) & Honest Response Fit -/

private theorem canonSpace_add_one_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    1 < capAddr ∧ Fits w (capAddr + 1) := by
  intro capAddr
  have hrt : ∀ c : ℕ, 32000 * c + 500 * ((b.q_total + 1) * (keyIndNIO n + 1)) + 1 ≤
      _root_.MainSecurity.RAMBound.ramTime c b.q_total (keyIndNIO n) := fun c => by
    simp only [_root_.MainSecurity.RAMBound.ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    omega
  have hU : pqCanonTUnif S b (keyIndNIO n) + 1 ≤ pqxdhRAMTime S b (keyIndNIO n) := by
    unfold pqCanonTUnif pqxdhRAMTime; exact hrt _
  have hSp : pqCanonTSplit S b b.q_ro (keyIndNIO n) + 1 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) := by
    unfold pqCanonTSplit pqxdhRAMTimeSplit; exact hrt _
  have hMin : min (pqCanonTUnif S b (keyIndNIO n)) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) + 1 ≤
      pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) := by
    unfold pqxdhRAMTimeMin
    exact le_min (Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hU)
      (Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) 1) hSp)
  have hCapLe : capAddr ≤ 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 := by
    dsimp only [capAddr]; unfold canonSpace
    generalize min (pqCanonTUnif S b (keyIndNIO n)) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) = m at hMin ⊢
    generalize pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) = tm at hMin ⊢
    generalize keyIndNIO n = nio
    omega
  have hMulLt := ramWidthOK_mul_lt_local h.widthOK
  have hw64 := h.hw64
  have hPos : 1 < capAddr := by
    dsimp only [capAddr]; unfold canonSpace
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 _)
  refine ⟨hPos, ?_⟩
  unfold Fits
  have h2 : 2 * (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) ≤
      (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hM1 : 1 ≤ 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 :=
    Nat.succ_le_succ (Nat.zero_le _)
  generalize capAddr = cA at hCapLe ⊢
  generalize 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 = M at hCapLe hMulLt h2 hM1 ⊢
  omega

private theorem keyIndGame_decR_noneResp (S : Setup) (t : KeyIndQuery S) :
    [false, false] = BitCodec.encode ((keyIndGame S).decR t [false, false]) := by
  rw [← encode_keyIndNoneResp, keyIndGame_decR_encode]

private theorem envGet_zero_loc {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem envGet_succ_loc {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (x : a.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ b) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem not_inr_mem_gsupp_wrapInl {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Ans : AnsPred I} {Γ : List (Ty pqAtomicSig)}
    {A B : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ A) (ρ : Env Γ) (y : B.denote) :
    Sum.inr y ∉ gsupp I Ans (wireEval (.bind c (.ret (.inl .v0))) ρ) := by
  intro h
  obtain ⟨u, _, hu⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim h
  simp [wireEval, gsupp, OptionT.run_pure, _root_.ReductionDsl.Expr.eval] at hu

private theorem wireEval_wk1_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.compRename
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1 c)
        (.cons a (.cons b ρ)) =
      wireEval c (.cons a ρ) :=
  Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1
    (.cons a ρ) (.cons a (.cons b ρ)) (fun v => by cases v <;> rfl)

private theorem mem_gsupp_dispatchKeyIndQ_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Ans : AnsPred I} (S : Setup) {R : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps I [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a2 : Comp pqAtomicOps I [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a3 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a4 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a5 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a6 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a7 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a8 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a9 : Comp pqAtomicOps I [_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a10 : Comp pqAtomicOps I [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a11 : Comp pqAtomicOps I [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a12 : Comp pqAtomicOps I [_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a13 : Comp pqAtomicOps I [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a14 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {s : shcrKindStTy.denote} (t : KeyIndQuery S) {v : R.denote}
    (hv : v ∈ gsupp I Ans
      (wireEval (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    match t with
    | .initPrin u => v ∈ gsupp I Ans (wireEval a1 (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .corruptIK u => v ∈ gsupp I Ans (wireEval a2 (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .genSPK u j => v ∈ gsupp I Ans (wireEval a3 (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .genOPK u j o => v ∈ gsupp I Ans (wireEval a4 (.cons (u, j, o) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .initiateOPK u i bu => v ∈ gsupp I Ans (wireEval a5 (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .initiateNoOPK u i bu => v ∈ gsupp I Ans (wireEval a6 (.cons (u, i, _root_.ReductionDsl.bundleV bu) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .acceptOPK k j o hdr => v ∈ gsupp I Ans (wireEval a7 (.cons (k, j, o, _root_.ReductionDsl.hdrV hdr) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .acceptNoOPK k j l hdr => v ∈ gsupp I Ans (wireEval a8 (.cons (k, j, l, _root_.ReductionDsl.hdrV hdr) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .testSession sid => v ∈ gsupp I Ans (wireEval a9 (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .roQuery sec => v ∈ gsupp I Ans (wireEval a10 (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .revealDhSecrets => v ∈ gsupp I Ans (wireEval a11 (.cons () (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .revealSessionKey sid => v ∈ gsupp I Ans (wireEval a12 (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .registerKey sk => v ∈ gsupp I Ans (wireEval a13 (.cons sk (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    | .revealSpkSk u j => v ∈ gsupp I Ans (wireEval a14 (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) := by
  cases t <;> (
    dsimp only [dispatchKeyIndQ, wireEval, pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec,
      _root_.ReductionDsl.keyIndQenc, _root_.ReductionDsl.Expr.eval,
      envGet_zero_loc, envGet_succ_loc] at hv
    try simp only [wireEval_wk1_loc] at hv
    exact hv)

private theorem dispatchKeyIndQ_pause_only_init {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Ans : AnsPred I} (S : Setup) {A B : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps I [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a2 : Comp pqAtomicOps I [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a3 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a4 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a5 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] (.sum A B)}
    {a6 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), shcrKindStTy, (pqKeyIndCodec S).Q] (.sum A B)}
    {a7 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a8 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a9 : Comp pqAtomicOps I [_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a10 : Comp pqAtomicOps I [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a11 : Comp pqAtomicOps I [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a12 : Comp pqAtomicOps I [_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a13 : Comp pqAtomicOps I [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {a14 : Comp pqAtomicOps I [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] A}
    {s : shcrKindStTy.denote} {t : KeyIndQuery S} {y : B.denote}
    (hv : Sum.inr y ∈ gsupp I Ans
      (wireEval (dispatchKeyIndQ S .v1
        (.bind a1 (.ret (.inl .v0))) (.bind a2 (.ret (.inl .v0)))
        (.bind a3 (.ret (.inl .v0))) (.bind a4 (.ret (.inl .v0)))
        a5 a6
        (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0)))
        (.bind a9 (.ret (.inl .v0))) (.bind a10 (.ret (.inl .v0)))
        (.bind a11 (.ret (.inl .v0))) (.bind a12 (.ret (.inl .v0)))
        (.bind a13 (.ret (.inl .v0))) (.bind a14 (.ret (.inl .v0))))
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    hybridShcrAnsBudget S t = 2 ^ 15 := by
  have hD := mem_gsupp_dispatchKeyIndQ_loc S t hv
  cases t <;> first | rfl | exact absurd hD (not_inr_mem_gsupp_wrapInl _ _ y)

/-- Any pause output `.inr _` of `(canonKiShcrHR2 S b w hw0).handlePre` on any `gsupp` run occurs
only on `.initiateOPK` / `.initiateNoOPK`, both of which have `hybridShcrAnsBudget S t = 2 ^ 15`. -/
private theorem kiShcr_handlePre_pause_budget (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (canonKiShcrHR2 S b w hw0).σ.denote) (t : KeyIndQuery S)
    {ch : Bytes} {pv : (canonKiShcrHR2 S b w hw0).π.denote} {s' : (canonKiShcrHR2 S b w hw0).σ.denote}
    (hv : Sum.inr (ch, pv, s') ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    hybridShcrAnsBudget S t = 2 ^ 15 := by
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap (shcrKeyInd1KeyKindAtomicProgH S b).handlePre
    (shcrKH_toAuth_inRange S b).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) hv
  dsimp only [shcrKeyInd1KeyKindAtomicProgH,
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.shcr1KeyKindHandlePreCH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrKindHandlePreCH] at hv0
  exact dispatchKeyIndQ_pause_only_init S
    (A := .prod ((pqKeyIndCodec S).R) shcrKindStTy)
    (B := .prod (PB 1568) (.prod (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy))
    hv0

private theorem kiShcr_queriesIn_loc (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).init ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).chDone ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).finish ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).handlePre ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).resume ∧
    QueriesIn (KiPrimInlTag tightWidths) (canonKiShcrHR2 S b w hw0).handlePost :=
  let R0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  ⟨queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.init,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.chDone,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.finish,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePre,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.resume,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePost⟩

set_option linter.style.haveILetI false in
private theorem gq_of_static_loc {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ) {Q : ℕ}
    (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    GuardedQueriesWithin (kiPrJ w hw0)
      (fun g x y =>
        ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
        pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
      (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ) := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  exact guardedQueriesWithin_mono _ _ _ _ hle
    (wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ
      (compQFit_of_queriesIn _ cm hQin ρ))

set_option linter.style.haveILetI false in
private theorem restrictAnsAt_wire_nonempty {w : ℕ} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    ∀ q, (support (restrictAnsAt (spec := wireSpec (kiPrJ w hw0))
      (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) q)).Nonempty := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  rintro (u | gq)
  · exact ⟨⟨0, Nat.succ_pos u⟩, by simp [restrictAnsAt]⟩
  · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_pqPrim ((kiPrWS w hw0).wireIso.toQ gq)
    have haW := (shortAnsAt_wireIso_iff (kiPrWS w hw0).wireIso pqPrimAnsBudget gq a).mp ha
    exact ⟨(kiPrWS w hw0).wireIso.ansBack gq a, by
      simp only [restrictAnsAt, support_map, Set.mem_image]
      exact ⟨⟨_, haW⟩, by simp, rfl⟩⟩

set_option linter.style.haveILetI false in
/-- Reusable `RAMPhaseHaltsAt primSpec` builder for `initP` (starting from `RAMSnapshot.empty`). -/
private theorem initPhase_halts_prim {w T Q capAddr S_mem : ℕ} (hw0 : 0 < w)
    {p : RAMProgram numRegs} {bs : List Bool}
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hCapLeS : capAddr + 1 ≤ S_mem)
    (hOK : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        p T (RAMSnapshot.empty numRegs) bs cm ρ m Rel)
    (hGQ : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ))
    (hTch : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ {out c_end},
        some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T (RAMSnapshot.empty numRegs) bs) →
        ∀ a ∈ c_end.touched, a < capAddr)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : ∀ out (c0 : RAMCfg numRegs) (v : τ.denote),
      v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) →
      Rel (out, ⟨c0.data, c0.touched⟩) (m v) →
      (∀ a ∈ c0.touched, a < capAddr) →
      post out ⟨c0.data, c0.touched⟩) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_mem pqPrimAnsBudget post
      (RAMSnapshot.empty numRegs) bs := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  refine ramPhaseHaltsAt_wireIso (kiPrWS w hw0).wireIso fun o ho => ?_
  have hoW : o ∈ supportWhere (ShortAnsAt (wireSpec (kiPrJ w hw0))
      (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ))
      (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T (RAMSnapshot.empty numRegs) bs) := by
    rwa [← supportAnsAt_eq_supportWhere]
  obtain ⟨hoAns, out, c0, rfl, hTime, hQ, v, -, hvG, hRel⟩ :=
    phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
      p T Q (RAMSnapshot.empty numRegs) bs cm ρ m Rel hOK _ (kiShcr_shortAns_to_nativeAnsA hw0) hGQ o hoW
  have hT0 := hTch hoAns
  exact ⟨out, c0, rfl, hTime, hQ,
    touched_card_le_of_lt (fun a ha => Nat.lt_succ_of_lt (hT0 a ha)) hCapLeS,
    hPost out c0 v hvG hRel hT0⟩

set_option linter.style.haveILetI false in
/-- Reusable `RAMPhaseHaltsAt primSpec` builder for any **unwrapped** non-init phase (`chDoneP`,
`finishP`) using `plainPhase_agree_coup` against the unmodified shadow snapshot `snap_o`. -/
private theorem plainPhase_halts_prim {w T Q capAddr S_mem : ℕ} (hw64 : 64 ≤ w)
    (hCapPos : 1 < capAddr) (hCapLeS : capAddr + 1 ≤ S_mem)
    {p : RAMProgram numRegs} (hDes : HasDesPrologue p)
    {snap_c snap_o : RAMSnapshot numRegs} {bs : List Bool}
    (hAg : SnapAgree capAddr snap_c snap_o)
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
    (cm : Comp pqAtomicOps (kiPrJ w (kiShcr_hw0 hw64)) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        p T snap_o bs cm ρ m Rel)
    (hGQ : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ))
    {PostRaw : List Bool → Prop}
    (hTch : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ {out c_end},
        some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap_o bs) →
        (∀ a ∈ c_end.touched, a < capAddr) ∧ PostRaw out)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : let hw0 := kiShcr_hw0 hw64
      ∀ out (c_c c_o : RAMCfg numRegs) (v : τ.denote),
        SnapAgree capAddr ⟨c_c.data, c_c.touched⟩ ⟨c_o.data, c_o.touched⟩ →
        (∀ a ∈ c_o.touched, a < capAddr) →
        v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) →
        Rel (out, ⟨c_o.data, c_o.touched⟩) (m v) →
        PostRaw out →
        post out ⟨c_c.data, c_c.touched⟩) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_mem pqPrimAnsBudget post snap_c bs := by
  let hw0 := kiShcr_hw0 hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  set impl := restrictAnsAt (spec := wireSpec (kiPrJ w hw0))
    (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ)
  have hRaw : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec (kiPrJ w hw0))
      w RAMMacros.none p T snap_o bs)),
      ∃ out c_o, o = some (out, c_o) ∧ c_o.time ≤ T ∧ c_o.queries ≤ Q ∧
        (∀ a ∈ c_o.touched, a < capAddr) ∧ PostRaw out ∧
        ∃ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ),
          Rel (out, ⟨c_o.data, c_o.touched⟩) (m v) := by
    intro o ho
    have hoW : o ∈ supportWhere (ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap_o bs) := by
      rwa [← supportAnsAt_eq_supportWhere]
    obtain ⟨hoAns, out, c_o, rfl, hTm, hQ, v, -, hvG, hRel⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        p T Q snap_o bs cm ρ m Rel hOK _ (kiShcr_shortAns_to_nativeAnsA hw0) hGQ o hoW
    obtain ⟨hTc, hPR⟩ := hTch hoAns
    exact ⟨out, c_o, rfl, hTm, hQ, hTc, hPR, v, hvG, hRel⟩
  obtain ⟨J, hJ1, hJ2, hJR⟩ := plainPhase_agree_coup impl (restrictAnsAt_wire_nonempty hw0)
    p bs hw64 hCapPos hDes hAg (fun o ho => by
      obtain ⟨out, c_o, hEq, -, -, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩)
  refine ramPhaseHaltsAt_wireIso (kiPrWS w hw0).wireIso fun o' ho' => ?_
  change o' ∈ support (simulateQ impl _) at ho'
  rw [← hJ1, support_map, Set.mem_image] at ho'
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := ho'
  obtain ⟨out, c_c, c_o, rfl, rfl, hTmEq, hQEq, hAg'⟩ := hJR _ hab
  have hb : some (out, c_o) ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec (kiPrJ w hw0))
      w RAMMacros.none p T snap_o bs)) := by
    rw [← hJ2, support_map]; exact ⟨(some (out, c_c), some (out, c_o)), hab, rfl⟩
  obtain ⟨out₂, c_o₂, hEq, hTm, hQ, hTc, hPR, v, hvG, hRel⟩ := hRaw _ hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
  exact ⟨out, c_c, rfl, hTmEq ▸ hTm, hQEq ▸ hQ,
    touched_card_le_of_lt hAg'.2.2 hCapLeS,
    hPost out c_c c_o v hAg' hTc hvG hRel hPR⟩

set_option linter.style.haveILetI false in
/-- Reusable `RAMPhaseHaltsAt primSpec` builder for any **query-clamped** phase (`handlePreP`,
`handlePostP`, `isResume = false`) using `clampPhase_agree_coup_query` against shadow `snap_o`. -/
private theorem clampPhase_halts_prim_query {S : Setup} {w T Q capAddr S_mem : ℕ}
    {isPre : Bool} (hw64 : 64 ≤ w)
    (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr) (hCapLeS : capAddr + 1 ≤ S_mem)
    {p : RAMProgram numRegs} (hDes : HasDesPrologue p)
    (t : KeyIndQuery S) {snap_c snap_o : RAMSnapshot numRegs}
    (hAg : SnapAgree capAddr snap_c snap_o)
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
    (cm : Comp pqAtomicOps (kiPrJ w (kiShcr_hw0 hw64)) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        p T snap_o (BitCodec.encode t) cm ρ m Rel)
    (hGQ : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ))
    {PostRaw : List Bool → Prop}
    (hTch : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ {out c_end},
        some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap_o (BitCodec.encode t)) →
        (∀ a ∈ c_end.touched, a < capAddr) ∧ PostRaw out)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : let hw0 := kiShcr_hw0 hw64
      let capVal := if isPre then hybridShcrAnsBudget S t + 1 else hybridShcrAnsBudget S t
      ∀ out' (c_end' : RAMCfg numRegs) out (c_h : RAMCfg numRegs) (v : τ.denote),
        ClampPostRel T capAddr isPre false capVal out' c_end' out c_h →
        (∀ a ∈ c_h.touched, a < capAddr) →
        v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) →
        Rel (out, ⟨c_h.data, c_h.touched⟩) (m v) →
        PostRaw out →
        post out' ⟨c_end'.data, c_end'.touched⟩) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none (clampPhase capAddr isPre false p) (T + 40) Q S_mem
      pqPrimAnsBudget post snap_c (BitCodec.encode t) := by
  let hw0 := kiShcr_hw0 hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  set impl := restrictAnsAt (spec := wireSpec (kiPrJ w hw0))
    (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ)
  have hRaw : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec (kiPrJ w hw0))
      w RAMMacros.none p T snap_o (BitCodec.encode t))),
      ∃ out c_h, o = some (out, c_h) ∧ c_h.queries ≤ Q ∧
        (∀ a ∈ c_h.touched, a < capAddr) ∧ PostRaw out ∧
        ∃ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ),
          Rel (out, ⟨c_h.data, c_h.touched⟩) (m v) := by
    intro o ho
    have hoW : o ∈ supportWhere (ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap_o (BitCodec.encode t)) := by
      rwa [← supportAnsAt_eq_supportWhere]
    obtain ⟨hoAns, out, c_h, rfl, -, hQ, v, -, hvG, hRel⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        p T Q snap_o (BitCodec.encode t) cm ρ m Rel hOK _ (kiShcr_shortAns_to_nativeAnsA hw0) hGQ o hoW
    obtain ⟨hTc, hPR⟩ := hTch hoAns
    exact ⟨out, c_h, rfl, hQ, hTc, hPR, v, hvG, hRel⟩
  obtain ⟨J, hJ1, hJ2, hJR⟩ := clampPhase_agree_coup_query impl (restrictAnsAt_wire_nonempty hw0)
    (isPre := isPre) (T := T) p t hw64 hCapFit hCapPos hDes hAg
    (fun o ho => by obtain ⟨out, c_h, hEq, -, hTc, -⟩ := hRaw o ho; exact ⟨out, c_h, hEq, hTc⟩)
  refine ramPhaseHaltsAt_wireIso (kiPrWS w hw0).wireIso fun o' ho' => ?_
  change o' ∈ support (simulateQ impl _) at ho'
  rw [← hJ1, support_map, Set.mem_image] at ho'
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := ho'
  obtain ⟨out', c_end', out, c_h, rfl, rfl, hRelC⟩ := hJR _ hab
  have hb : some (out, c_h) ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec (kiPrJ w hw0))
      w RAMMacros.none p T snap_o (BitCodec.encode t))) := by
    rw [← hJ2, support_map]; exact ⟨(some (out', c_end'), some (out, c_h)), hab, rfl⟩
  obtain ⟨out₂, c_h₂, hEq, hQ, hTc, hPR, v, hvG, hRel⟩ := hRaw _ hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
  exact ⟨out', c_end', rfl, hRelC.1, hRelC.2.1 ▸ hQ,
    touched_card_le_of_lt hRelC.2.2.1.2.2 hCapLeS,
    hPost out' c_end' out c_h v hRelC hTc hvG hRel hPR⟩

set_option linter.style.haveILetI false in
/-- Reusable `RAMPhaseHaltsAt primSpec` builder for `resumeP` (`isResume = true`) using
`clampPhase_agree_coup_resume` against shadow `snap_o`. -/
private theorem clampPhase_halts_prim_resume {w T Q capAddr S_mem : ℕ}
    (hw64 : 64 ≤ w)
    (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr) (hCapLeS : capAddr + 1 ≤ S_mem)
    {p : RAMProgram numRegs} (hDes : HasDesPrologue p)
    {bs : List Bool} {snap_c snap_o : RAMSnapshot numRegs}
    (hAg : SnapAgree capAddr snap_c snap_o)
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
    (cm : Comp pqAtomicOps (kiPrJ w (kiShcr_hw0 hw64)) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        p T snap_o bs cm ρ m Rel)
    (hGQ : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ))
    {PostRaw : List Bool → Prop}
    (hTch : let hw0 := kiShcr_hw0 hw64
      letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ {out c_end},
        some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap_o bs) →
        (∀ a ∈ c_end.touched, a < capAddr) ∧ PostRaw out)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : let hw0 := kiShcr_hw0 hw64
      ∀ out' (c_end' : RAMCfg numRegs) out (c_h : RAMCfg numRegs) (v : τ.denote),
        ClampPostRel T capAddr false true (2 ^ 15) out' c_end' out c_h →
        (∀ a ∈ c_h.touched, a < capAddr) →
        v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) →
        Rel (out, ⟨c_h.data, c_h.touched⟩) (m v) →
        PostRaw out →
        post out' ⟨c_end'.data, c_end'.touched⟩) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none (clampPhase capAddr false true p) (T + 40) Q S_mem
      pqPrimAnsBudget post snap_c bs := by
  let hw0 := kiShcr_hw0 hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  set impl := restrictAnsAt (spec := wireSpec (kiPrJ w hw0))
    (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ)
  have hRaw : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec (kiPrJ w hw0))
      w RAMMacros.none p T snap_o bs)),
      ∃ out c_h, o = some (out, c_h) ∧ c_h.queries ≤ Q ∧
        (∀ a ∈ c_h.touched, a < capAddr) ∧ PostRaw out ∧
        ∃ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ),
          Rel (out, ⟨c_h.data, c_h.touched⟩) (m v) := by
    intro o ho
    have hoW : o ∈ supportWhere (ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap_o bs) := by
      rwa [← supportAnsAt_eq_supportWhere]
    obtain ⟨hoAns, out, c_h, rfl, -, hQ, v, -, hvG, hRel⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        p T Q snap_o bs cm ρ m Rel hOK _ (kiShcr_shortAns_to_nativeAnsA hw0) hGQ o hoW
    obtain ⟨hTc, hPR⟩ := hTch hoAns
    exact ⟨out, c_h, rfl, hQ, hTc, hPR, v, hvG, hRel⟩
  obtain ⟨J, hJ1, hJ2, hJR⟩ := clampPhase_agree_coup_resume impl (restrictAnsAt_wire_nonempty hw0)
    p bs hw64 hCapFit hCapPos hDes hAg
    (fun o ho => by obtain ⟨out, c_h, hEq, -, hTc, -⟩ := hRaw o ho; exact ⟨out, c_h, hEq, hTc⟩)
  refine ramPhaseHaltsAt_wireIso (kiPrWS w hw0).wireIso fun o' ho' => ?_
  change o' ∈ support (simulateQ impl _) at ho'
  rw [← hJ1, support_map, Set.mem_image] at ho'
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := ho'
  obtain ⟨out', c_end', out, c_h, rfl, rfl, hRelC⟩ := hJR _ hab
  have hb : some (out, c_h) ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec (kiPrJ w hw0))
      w RAMMacros.none p T snap_o bs)) := by
    rw [← hJ2, support_map]; exact ⟨(some (out', c_end'), some (out, c_h)), hab, rfl⟩
  obtain ⟨out₂, c_h₂, hEq, hQ, hTc, hPR, v, hvG, hRel⟩ := hRaw _ hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
  exact ⟨out', c_end', rfl, hRelC.1, hRelC.2.1 ▸ hQ,
    touched_card_le_of_lt hRelC.2.2.1.2.2 hCapLeS,
    hPost out' c_end' out c_h v hRelC hTc hvG hRel hPR⟩

private theorem headline_shcr_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := kiShcr_hw0 hw
    let F := canonKeyIndHeadlineFuels S b n
    (canonKeyIndHeadlineReds S b w n).shcr =
      arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
        (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost := by
  rw [canonKeyIndHeadlineReds_of_ge64 S b hw n]; rfl

/-- All 6 phase-program & fuel projection equalities of `clampShcrTransducer` against `arm2T`,
keeping `clampShcrTransducer` opaque inside recursive halting callbacks (no `whnf` blowup). -/
private theorem clampShcr_proj_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (capAddr : ℕ) :
    let hw0 := kiShcr_hw0 hw
    let F := canonKeyIndHeadlineFuels S b n
    let T_arm := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b hw n]; rfl
    let R' := clampShcrTransducer capAddr R hR
    (R'.initP = T_arm.initP ∧ R'.tInit = T_arm.tInit) ∧
    (R'.chDoneP = T_arm.chDoneP ∧ R'.tCD = T_arm.tCD) ∧
    (R'.finishP = T_arm.finishP ∧ R'.tFin = T_arm.tFin) ∧
    (R'.handlePreP = clampPhase capAddr true false T_arm.handlePreP ∧
      ∀ t, stepFuel w R'.tPre R'.tPreK (keyIndGame S) t =
        stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t + 40) ∧
    (R'.resumeP = clampPhase capAddr false true T_arm.resumeP ∧ R'.tRes = T_arm.tRes + 40) ∧
    (R'.handlePostP = clampPhase capAddr false false T_arm.handlePostP ∧
      ∀ t, stepFuel w R'.tPost R'.tPostK (keyIndGame S) t =
        stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t + 40) := by
  intro hw0 F T_arm R hR R'
  have hEqR : R = T_arm := headline_shcr_eq_arm2T S b hw n
  refine ⟨⟨castProg_field_eq hEqR hR rfl (·.initP), by dsimp only [R', clampShcrTransducer]; exact congrArg TwoStageRAMTransducer.tInit hEqR⟩,
    ⟨castProg_field_eq hEqR hR rfl (·.chDoneP), by dsimp only [R', clampShcrTransducer]; exact congrArg TwoStageRAMTransducer.tCD hEqR⟩,
    ⟨castProg_field_eq hEqR hR rfl (·.finishP), by dsimp only [R', clampShcrTransducer]; exact congrArg TwoStageRAMTransducer.tFin hEqR⟩,
    ⟨by dsimp only [R', clampShcrTransducer]; rw [castProg_field_eq hEqR hR rfl (·.handlePreP)],
     fun t => by dsimp only [R', clampShcrTransducer]; rw [stepFuel_add_40,
       congrArg TwoStageRAMTransducer.tPre hEqR, congrArg TwoStageRAMTransducer.tPreK hEqR]⟩,
    ⟨by dsimp only [R', clampShcrTransducer]; rw [castProg_field_eq hEqR hR rfl (·.resumeP)],
     by dsimp only [R', clampShcrTransducer]; rw [congrArg TwoStageRAMTransducer.tRes hEqR]⟩,
    ⟨by dsimp only [R', clampShcrTransducer]; rw [castProg_field_eq hEqR hR rfl (·.handlePostP)],
     fun t => by dsimp only [R', clampShcrTransducer]; rw [stepFuel_add_40,
       congrArg TwoStageRAMTransducer.tPost hEqR, congrArg TwoStageRAMTransducer.tPostK hEqR]⟩⟩

private def KiStHon32R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop := KiStHon32

private def KiPauseHon32R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).π.denote → Prop := KiPauseHon32

private theorem canonKiShcrHR2_totalQueries_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := canonKiShcrHR2 S b w hw0
    Rd.init.queries (fun _ => 1) (fun _ => 0) +
      b.q_total * max (Rd.handlePre.queries (fun _ => 1) (fun _ => 0))
        (Rd.handlePost.queries (fun _ => 1) (fun _ => 0)) +
      max (Rd.chDone.queries (fun _ => 1) (fun _ => 0))
        (Rd.resume.queries (fun _ => 1) (fun _ => 0)) +
      Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤ primQueryBudget S b := by
  let Rd0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  have hQ0 : Rd0.totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
    (totalQueries_clampIn2 _ _ _ _).le.trans (shcrKeyInd1KeyKindAtomicProgH_q_prim S b)
  have h1 := totalQueries_reSampR2 (f := pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total
  have h2 := canonAuthPrimR2_totalQueries tightWidths
    (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight) (fun _ => rfl)
    (pqPrimToAuthR2 Rd0) b.q_total
  have h3 := pqPrimToAuthR2_totalQueries Rd0 b.q_total
  exact le_trans (le_of_eq (h1.trans (h2.trans h3))) hQ0

private theorem kiShcr_queries_at_R (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0))
    (U : (g : (kiPrJ w hw0).Tag) → ((kiPrJ w hw0).dom g).denote → Prop) :
    let Rd := canonKiShcrHR2 S b w hw0
    Rd.init.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.chDone.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.resume.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    Rd.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0 ∧
    Rd.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0 ∧
    ∀ (s : Rd.σ.denote) (t : KeyIndQuery S), (keyIndGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw0) A U (fun _ => 1)
        (pqCanonQKind S b b.q_ro 1) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ∧
      GuardedQueriesWithin (kiPrJ w hw0) A U (fun _ => 1)
        (pqCanonQKind S b b.q_ro 1) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
  kiShcr_queries_at S b hw0 A U

private theorem kiShcr_honestStep32_at_R {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) :
    let hw0 := kiShcr_hw0 h.hw64; let Rd := canonKiShcrHR2 S b w hw0
    let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
    (∀ (x : Bytes × Bytes) v,
      v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.init (.cons x .nil)) → KiStHon32R hw0 v.2) ∧
    (∀ (s : Rd.σ.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32R hw0 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        match v with
        | .inl (r, s') =>
            (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 s'
        | .inr (_, pv, s') =>
            KiPauseHon32R hw0 pv ∧ KiStHon32R hw0 s' ∧ hybridShcrAnsBudget S t = 2 ^ 15) ∧
    (∀ (pv : Rd.π.denote) (s : Rd.σ.denote) (t : KeyIndQuery S) (y : Bytes × Bytes),
      KiStHon32R hw0 s → KiPauseHon32R hw0 pv → hybridShcrAnsBudget S t = 2 ^ 15 →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 v.2) ∧
    (∀ (s : Rd.σ.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32R hw0 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 v.2) :=
  kiShcr_honestStep32_at h hnQ

attribute [local irreducible] canonKiShcrHR2

set_option linter.style.haveILetI false in
private theorem clampShcr_postLoopHaltsAt {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)
    (S_mem : ℕ) (hCapLeS : canonSpace S b b.q_ro (keyIndNIO n) + 1 ≤ S_mem)
    (x₂ : Bytes × Bytes) :
    let hw0 := kiShcr_hw0 h.hw64
    let P0 := kiShcr_strongPhasesQ_at h hn hn_io
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b h.hw64 n]; rfl
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs)
      (s : (canonKiShcrHR2 S b w hw0).σ.denote),
      SnapAgree capAddr snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.Inv₂ x₂ k rem snap_o s →
      P0.Reach₂ x₂ k rem s →
      RAMStage2PostLoopHaltsByKindAt (shcrWire (keyIndGame S))
        (clampShcrTransducer capAddr R hR) w RAMMacros.none 2
        (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) n S_mem
        (hybridShcrAnsBudget S) pqPrimAnsBudget x₂ k rem snap_c := by
  intro hw0 P0 capAddr R hR
  let Rd := canonKiShcrHR2 S b w hw0
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, -, hPFin, -, -, hPPost⟩ := clampShcr_proj_eq S b h.hw64 n capAddr
  obtain ⟨-, hDesFin, -, -, hDesPost⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, -, qiFin, -, -, qiPost⟩ := kiShcr_queriesIn_loc S b hw0
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨-, -, qFin, -, -, qPost0, qKind1⟩ := kiShcr_queries_at_R S b hw0
    (fun g x y =>
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
    (fun g _ => KiPrimInlTag tightWidths g)
  have hTch := kiShcr_touched_at h hn hn_io
  have hFinPhase : ∀ k rem snap_c snap_o s, SnapAgree capAddr snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.Inv₂ x₂ k rem snap_o s → P0.Reach₂ x₂ k rem s →
      ∀ (c₀ : Bool), ((shcrWire (keyIndGame S)).cAOut.encode c₀).length ≤ n →
        RAMPhaseHaltsAt primSpec w RAMMacros.none (clampShcrTransducer capAddr R hR).finishP
          (clampShcrTransducer capAddr R hR).tFin (pqCanonQFix S b b.q_ro) S_mem pqPrimAnsBudget
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S_mem) ∧
            ∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail))
          snap_c ((shcrWire (keyIndGame S)).cAOut.encode c₀ ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
    intro k rem snap_c snap_o s hAg hTo hI hRc c₀ _
    rw [hPFin.1, hPFin.2]
    exact plainPhase_halts_prim h.hw64 hCapPos hCapLeS hDesFin hAg Rd.finish
      (.cons s (.cons c₀ (.cons x₂ .nil))) _ _
      (P0.postFin x₂ k rem snap_o s hI hRc c₀)
      (gq_of_static_loc hw0 Rd.finish (.cons s (.cons c₀ (.cons x₂ .nil))) qiFin qFin)
      (fun ho => hTch.2.2.2.2.2.1 x₂ k rem snap_o s hI hRc hTo c₀ ho)
      (fun out c_c _ _ hAg' _ _ _ hPR => ⟨fun a ha => lt_of_lt_of_le (hAg'.2.2 a ha) hCapLeS, hPR⟩)
  intro k
  induction k with
  | zero => exact fun rem snap_c snap_o s hAg hTo hI hRc => hFinPhase 0 rem snap_c snap_o s hAg hTo hI hRc
  | succ k ih =>
      intro rem snap_c snap_o s hAg hTo hI hRc
      refine ⟨hFinPhase (k + 1) rem snap_c snap_o s hAg hTo hI hRc, fun t kk hk hrem hq => ?_⟩
      have hGQ : GuardedQueriesWithin (kiPrJ w hw0)
          (fun g x y =>
            ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
            pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
          (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) (pqCanonQKind S b b.q_ro kk)
          (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
        rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
        · exact gq_of_static_loc hw0 Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) qiPost qPost0
        · exact (qKind1 s t hk).2
      dsimp only [R, shcrWire]; rw [hPPost.1, hPPost.2 t]
      exact clampPhase_halts_prim_query (isPre := false) h.hw64 hCapFit hCapPos hCapLeS hDesPost t hAg
        Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ _
        (P0.post x₂ k rem snap_o s t kk hk hrem hq hI hRc) hGQ
        (fun ho => hTch.2.2.2.2.2.2 x₂ k rem snap_o s t kk hk hrem hq hI hRc hTo ho)
        (fun out' c_end' out c_h v hC hTc hvG hRel hPR => by
          have hRch' := P0.reachPost x₂ k rem s t kk hk hrem hq hRc v hvG
          have hDecEq : out' = BitCodec.encode ((keyIndGame S).decR t out') := by
            by_cases hLe : out.length ≤ hybridShcrAnsBudget S t
            · rw [hC.2.2.2.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hLe)]; exact hPR
            · rw [hC.2.2.2.2.2 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)]
              exact keyIndGame_decR_noneResp S t
          exact ⟨fun a ha => lt_of_lt_of_le (hC.2.2.1.2.2 a ha) hCapLeS, hDecEq,
            hC.2.2.2.2.1, ih _ ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ v.2
              hC.2.2.1 hTc hRel.2 hRch'⟩)

set_option linter.style.haveILetI false in
private theorem clampShcr_pausedHaltsAt {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)
    (S_mem : ℕ) (hCapLeS : canonSpace S b b.q_ro (keyIndNIO n) + 1 ≤ S_mem) :
    let hw0 := kiShcr_hw0 h.hw64
    let P0 := kiShcr_strongPhasesQ_at h hn hn_io
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b h.hw64 n]; rfl
    ∀ (rem : Fin 2 → ℕ) (t : KeyIndQuery S) (snap_c snap_o : RAMSnapshot numRegs)
      (pv : (canonKiShcrHR2 S b w hw0).π.denote) (s : (canonKiShcrHR2 S b w hw0).σ.denote),
      hybridShcrAnsBudget S t = 2 ^ 15 →
      SnapAgree capAddr snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.InvP rem t snap_o pv s →
      P0.ReachP rem t pv s →
      RAMStage2PausedHaltsByKindAt (shcrWire (keyIndGame S))
        (clampShcrTransducer capAddr R hR) w RAMMacros.none 2 b.q_total rem
        (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro)
        n (keyIndNIO n) S_mem (hybridShcrAnsBudget S) pqPrimAnsBudget t snap_c := by
  intro hw0 P0 capAddr R hR rem t snap_c snap_o pv s hBud hAg hTo hI hRc x₂ hx₂
  let Rd := canonKiShcrHR2 S b w hw0
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, -, -, -, hPRes, -⟩ := clampShcr_proj_eq S b h.hw64 n capAddr
  obtain ⟨-, -, hDesRes, -, -⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, -, -, -, qiRes, -⟩ := kiShcr_queriesIn_loc S b hw0
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨-, -, -, qRes, -, -, -⟩ := kiShcr_queries_at S b hw0
    (fun g x y =>
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
    (fun g _ => KiPrimInlTag tightWidths g)
  have hTch := kiShcr_touched_at h hn hn_io
  rw [hPRes.1, hPRes.2]
  exact clampPhase_halts_prim_resume h.hw64 hCapFit hCapPos hCapLeS hDesRes hAg Rd.resume
    (.cons s (.cons pv (.cons x₂ .nil))) _ _
    (P0.res rem t snap_o pv s hI hRc x₂ hx₂)
    (gq_of_static_loc hw0 Rd.resume (.cons s (.cons pv (.cons x₂ .nil))) qiRes qRes)
    (fun ho => hTch.2.2.2.2.1 rem t snap_o pv s hI hRc hTo x₂ hx₂ ho)
    (fun out' c_end' out c_h v hC hTc hvG hRel hPR => by
      have hRch' := P0.reachRes rem t pv s hRc x₂ hx₂ v hvG
      have hDecEq : out' = BitCodec.encode ((keyIndGame S).decR t out') := by
        by_cases hLe : out.length ≤ 2 ^ 15
        · rw [hC.2.2.2.1 hLe]; exact hPR
        · rw [hC.2.2.2.2.2 (by omega)]; exact keyIndGame_decR_noneResp S t
      exact ⟨fun a ha => lt_of_lt_of_le (hC.2.2.1.2.2 a ha) hCapLeS, hDecEq,
        hBud ▸ hC.2.2.2.2.1,
        clampShcr_postLoopHaltsAt h hn hn_io S_mem hCapLeS x₂ b.q_total rem
          ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ v.2 hC.2.2.1 hTc hRel.2 hRch'⟩)

set_option linter.style.haveILetI false in
private theorem clampShcr_stage1LoopHaltsAt {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)
    (S_mem : ℕ) (hCapLeS : canonSpace S b b.q_ro (keyIndNIO n) + 1 ≤ S_mem) :
    let hw0 := kiShcr_hw0 h.hw64
    let P0 := kiShcr_strongPhasesQ_at h hn hn_io
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b h.hw64 n]; rfl
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs)
      (s : (canonKiShcrHR2 S b w hw0).σ.denote),
      SnapAgree capAddr snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.Inv₁ k rem snap_o s →
      P0.Reach₁ k rem s →
      RAMStage1LoopHaltsByKindAt (shcrWire (keyIndGame S))
        (clampShcrTransducer capAddr R hR) w RAMMacros.none 2 b.q_total
        (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
        (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
        n (keyIndNIO n) S_mem (hybridShcrAnsBudget S) pqPrimAnsBudget pqPrimAnsBudget
        (fun _ => True) k rem snap_c := by
  intro hw0 P0 capAddr R hR
  let Rd := canonKiShcrHR2 S b w hw0
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, hPCD, hPFin, hPPre, -, -⟩ := clampShcr_proj_eq S b h.hw64 n capAddr
  obtain ⟨hDesCD, hDesFin, -, hDesPre, -⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, qiCD, qiFin, qiPre, -, -⟩ := kiShcr_queriesIn_loc S b hw0
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨-, qCD, qFin, -, qPre0, -, qKind1⟩ := kiShcr_queries_at_R S b hw0
    (fun g x y =>
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
    (fun g _ => KiPrimInlTag tightWidths g)
  have hTch := kiShcr_touched_at h hn hn_io
  have hChDone : ∀ k rem snap_c snap_o s, SnapAgree capAddr snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.Inv₁ k rem snap_o s → P0.Reach₁ k rem s →
      ∀ (c₀ : Bool), ((shcrWire (keyIndGame S)).cAOut.encode c₀).length ≤ n →
        RAMPhaseHaltsAt primSpec w RAMMacros.none (clampShcrTransducer capAddr R hR).chDoneP
          (clampShcrTransducer capAddr R hR).tCD (pqCanonQFix S b b.q_ro) S_mem pqPrimAnsBudget
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S_mem) ∧
            (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
            RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) (clampShcrTransducer capAddr R hR)
              w RAMMacros.none (pqCanonQFix S b b.q_ro) (keyIndNIO n) S_mem pqPrimAnsBudget c₀ snap')
          snap_c ((shcrWire (keyIndGame S)).cAOut.encode c₀) := by
    intro k rem snap_c snap_o s hAg hTo hI hRc c₀ _
    rw [hPCD.1, hPCD.2]
    refine plainPhase_halts_prim h.hw64 hCapPos hCapLeS hDesCD hAg Rd.chDone
      (.cons s (.cons c₀ .nil)) _ _
      (P0.cd k rem snap_o s hI hRc c₀)
      (gq_of_static_loc hw0 Rd.chDone (.cons s (.cons c₀ .nil)) qiCD qCD)
      (fun ho => hTch.2.1 k rem snap_o s hI hRc hTo c₀ ho)
      (fun out c_c c_o v hAg' hTc' hvG hRel hPR => ?_)
    obtain ⟨ch, tail, hDec⟩ := hPR
    refine ⟨fun a ha => lt_of_lt_of_le (hAg'.2.2 a ha) hCapLeS, ⟨ch, tail, hDec, trivial⟩, fun x₂ hx₂ => ?_⟩
    have hRD := P0.reachCD k rem s c₀ hRc v hvG
    rw [hPFin.1, hPFin.2]
    exact plainPhase_halts_prim h.hw64 hCapPos hCapLeS hDesFin hAg' Rd.finish
      (.cons s (.cons c₀ (.cons x₂ .nil))) _ _
      (P0.done c₀ ⟨c_o.data, c_o.touched⟩ s hRel.2 hRD x₂ hx₂)
      (gq_of_static_loc hw0 Rd.finish (.cons s (.cons c₀ (.cons x₂ .nil))) qiFin qFin)
      (fun ho => hTch.2.2.1 c₀ ⟨c_o.data, c_o.touched⟩ s hRel.2 hRD hTc' x₂ hx₂ ho)
      (fun outF cFc _ _ hAgF _ _ _ hPRF => ⟨fun a ha => lt_of_lt_of_le (hAgF.2.2 a ha) hCapLeS, hPRF⟩)
  intro k
  induction k with
  | zero => exact fun rem snap_c snap_o s hAg hTo hI hRc => hChDone 0 rem snap_c snap_o s hAg hTo hI hRc
  | succ k ih =>
      intro rem snap_c snap_o s hAg hTo hI hRc
      refine ⟨hChDone (k + 1) rem snap_c snap_o s hAg hTo hI hRc, fun t kk hk hrem hq => ?_⟩
      have hGQ : GuardedQueriesWithin (kiPrJ w hw0)
          (fun g x y =>
            ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
            pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
          (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) (pqCanonQKind S b b.q_ro kk)
          (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
        rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
        · exact gq_of_static_loc hw0 Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) qiPre qPre0
        · exact (qKind1 s t hk).1
      dsimp only [R, shcrWire]; rw [hPPre.1, hPPre.2 t]
      exact clampPhase_halts_prim_query (isPre := true) h.hw64 hCapFit hCapPos hCapLeS hDesPre t hAg
        Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ _
        (P0.pre k rem snap_o s t kk hk hrem hq hI hRc) hGQ
        (fun ho => hTch.2.2.2.1 k rem snap_o s t kk hk hrem hq hI hRc hTo ho)
        (fun out' c_end' out c_h v hC hTc hvG hRel hPR => by
          have hReach := P0.reachPre k rem s t kk hk hrem hq hRc v hvG
          refine ⟨fun a ha => lt_of_lt_of_le (hC.2.2.1.2.2 a ha) hCapLeS, ?_⟩
          rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
          · obtain ⟨resp, rfl, -, hInv1⟩ := hRel
            have hPostPre := hC.2.2.2.2
            simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre
            by_cases hLe : resp.length + 1 ≤ hybridShcrAnsBudget S t + 1
            · rw [hPostPre.1 hLe]
              exact ⟨hPR, by omega, ih _ ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ s'
                hC.2.2.1 hTc hInv1 hReach⟩
            · rw [hPostPre.2 (by simp only [List.length_cons]; omega)]
              exact ⟨keyIndGame_decR_noneResp S t, two_le_hybridShcrAnsBudget S t,
                ih _ ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ s'
                  hC.2.2.1 hTc hInv1 hReach⟩
          · obtain ⟨chBits, rfl, -, hInvP⟩ := hRel
            have hPostPre := hC.2.2.2.2
            simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre
            rw [hPostPre]
            obtain ⟨ch', tail, hDec⟩ := hPR
            have hBud := kiShcr_handlePre_pause_budget S b hw0 s t hvG
            exact ⟨⟨ch', tail, hDec, trivial⟩,
              clampShcr_pausedHaltsAt h hn hn_io S_mem hCapLeS _ t
                ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ pv s' hBud
                hC.2.2.1 hTc hInvP hReach⟩)

set_option linter.style.haveILetI false in
/-- **Worst-case per-query halting certificate (`RAMStage1ChainHaltsByKindAt`)** for
`clampShcrTransducer` at `ansA := hybridShcrAnsBudget S`. -/
private theorem clampShcr_chainHaltsAt {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)
    (S_mem : ℕ) (hCapLeS : canonSpace S b b.q_ro (keyIndNIO n) + 1 ≤ S_mem) :
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b h.hw64 n]; rfl
    RAMStage1ChainHaltsByKindAt (shcrWire (keyIndGame S))
      (clampShcrTransducer capAddr R hR) w RAMMacros.none 2 b.q_total b.q_total
      (keyIndKindCounts b)
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
      n (keyIndNIO n) S_mem (hybridShcrAnsBudget S) pqPrimAnsBudget pqPrimAnsBudget
      (fun _ => True) := by
  intro capAddr R hR x₁ hx₁
  let hw0 := kiShcr_hw0 h.hw64
  let Rd := canonKiShcrHR2 S b w hw0
  let P0 := kiShcr_strongPhasesQ_at h hn hn_io
  obtain ⟨hPInit, -, -, -, -, -⟩ := clampShcr_proj_eq S b h.hw64 n capAddr
  obtain ⟨qiI, -, -, -, -, -⟩ := kiShcr_queriesIn_loc S b hw0
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  obtain ⟨qI, -, -, -, -, -, -⟩ := kiShcr_queries_at S b hw0
    (fun g x y =>
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
    (fun g _ => KiPrimInlTag tightWidths g)
  have hTch := kiShcr_touched_at h hn hn_io
  rw [hPInit.1, hPInit.2]
  refine initPhase_halts_prim hw0 Rd.init (.cons x₁ .nil) _ _ hCapLeS (P0.init x₁ hx₁)
    (gq_of_static_loc hw0 Rd.init (.cons x₁ .nil) qiI qI) (fun ho => hTch.1 x₁ hx₁ ho)
    (fun out c0 v hvG hRel hT0 => ?_)
  exact ⟨fun a ha => lt_of_lt_of_le (Nat.lt_succ_of_lt (hT0 a ha)) hCapLeS, ⟨(), out, rfl⟩,
    clampShcr_stage1LoopHaltsAt h hn hn_io S_mem hCapLeS b.q_total (keyIndKindCounts b)
      ⟨c0.data, c0.touched⟩ ⟨c0.data, c0.touched⟩ v.2 (snapAgree_refl hT0) hT0
      hRel.2 (P0.reachInit x₁ hx₁ v hvG)⟩

private theorem supportHonest_prim_subset_ansAt {α : Type} (oa : OracleComp (unifSpec + primSpec) α) :
    supportHonest PrimAnsHonest oa ⊆ supportAnsAt (spec := primSpec) pqPrimAnsBudget oa := by
  intro x hx
  rw [supportAnsAt_eq_supportWhere]; rw [supportHonest_eq_supportWhere] at hx
  have hSub : ∀ {β : Type} (m : OracleComp (unifSpec + primSpec) β),
      supportWhere PrimAnsHonest m ⊆ supportWhere (ShortAnsAt primSpec pqPrimAnsBudget) m := by
    intro β m
    induction m using OracleComp.inductionOn with
    | pure _ => exact Set.Subset.rfl
    | query_bind q k ih =>
        rcases q with u | gq
        · intro y hy; simp only [supportWhere, construct_query_bind, Set.mem_iUnion] at hy ⊢
          obtain ⟨v, hv⟩ := hy; exact ⟨v, ih v hv⟩
        · intro y hy; simp only [supportWhere, construct_query_bind, Set.mem_iUnion] at hy ⊢
          obtain ⟨a, ⟨P, hP, hSpqr, ha⟩, hy'⟩ := hy
          refine ⟨a, ?_, ih a hy'⟩
          rw [pqPrimAnsBudget_eq_primAnsBudget]
          exact primImpl_shortAnsAt hP hSpqr gq a ha
  exact hSub oa hx

private theorem evalRAMPhase_honest_of_halts {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    ∀ pr ∈ supportHonest PrimAnsHonest (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs),
      post pr.1 pr.2 := by
  intro pr hpr
  have hpr' := supportHonest_prim_subset_ansAt _ hpr
  unfold evalRAMPhase at hpr'
  dsimp only [supportAnsAt] at hpr'
  rw [simulateQ_bind, mem_support_bind_iff] at hpr'
  obtain ⟨o, ho, hpr''⟩ := hpr'
  obtain ⟨out, c, rfl, -, -, -, hP⟩ := hH o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr''
  subst hpr''; exact hP

/-- **Honest-challenger per-query response-fit certificate (`RAMStage1ChainHonestRespAt`)** for
`clampShcrTransducer`, derived directly from `clampShcr_chainHaltsAt`. -/
private theorem clampShcr_honestRespAt {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n) :
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b h.hw64 n]; rfl
    RAMStage1ChainHonestRespAt (shcrWire (keyIndGame S))
      (clampShcrTransducer capAddr R hR) w RAMMacros.none 2 b.q_total b.q_total
      (keyIndKindCounts b) n (hybridShcrAnsBudget S)
      ShcrIn₁Honest ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True) := by
  intro capAddr R hR
  have hChain := clampShcr_chainHaltsAt h hn hn_io (capAddr + 1) le_rfl
  have hPostLoop : ∀ k rem snap x₂,
      RAMStage2PostLoopHaltsByKindAt (shcrWire (keyIndGame S)) (clampShcrTransducer capAddr R hR)
        w RAMMacros.none 2 (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) n (capAddr + 1)
        (hybridShcrAnsBudget S) pqPrimAnsBudget x₂ k rem snap →
      RAMStage2PostLoopHonestRespAt (shcrWire (keyIndGame S)) (clampShcrTransducer capAddr R hR)
        w RAMMacros.none 2 n (hybridShcrAnsBudget S) PrimAnsHonest k rem snap := by
    intro k; induction k with
    | zero => intro _ _ _ _; trivial
    | succ k ih =>
        intro rem snap x₂ ⟨_, hStep⟩ t kk hk hrem hq p hp
        obtain ⟨-, hDec, hLen, hNext⟩ := evalRAMPhase_honest_of_halts (hStep t kk hk hrem hq) p hp
        exact ⟨hDec, hLen, ih _ p.2 x₂ hNext⟩
  have hLoop : ∀ k rem snap,
      RAMStage1LoopHaltsByKindAt (shcrWire (keyIndGame S)) (clampShcrTransducer capAddr R hR)
        w RAMMacros.none 2 b.q_total (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
        (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
        n (keyIndNIO n) (capAddr + 1) (hybridShcrAnsBudget S) pqPrimAnsBudget pqPrimAnsBudget
        (fun _ => True) k rem snap →
      RAMStage1LoopHonestRespAt (shcrWire (keyIndGame S)) (clampShcrTransducer capAddr R hR)
        w RAMMacros.none 2 b.q_total n (hybridShcrAnsBudget S) ShcrIn₂Honest
        PrimAnsHonest PrimAnsHonest (fun _ => True) k rem snap := by
    intro k; induction k with
    | zero => exact fun _ _ _ _ _ _ _ => trivial
    | succ k ih =>
        intro rem snap ⟨_, hPre⟩
        refine ⟨fun _ _ _ _ => trivial, fun t kk hk hrem hq p hp => ?_⟩
        obtain ⟨-, hOut⟩ := evalRAMPhase_honest_of_halts (hPre t kk hk hrem hq) p hp
        rcases p with ⟨out, snap'⟩
        cases out with
        | nil => exact hOut
        | cons b0 tl =>
            cases b0 with
            | false => exact ⟨hOut.1, hOut.2.1, ih _ snap' hOut.2.2⟩
            | true =>
                refine ⟨trivial, fun x₂ hx₂ p₁ hp₁ => ?_⟩
                obtain ⟨-, hDec, hLen, hPost⟩ :=
                  evalRAMPhase_honest_of_halts (hOut.2 x₂ (shcrIn₂_fit (keyIndGame S) n _ x₂ hx₂)) p₁ hp₁
                exact ⟨hDec, hLen, hPostLoop b.q_total _ p₁.2 x₂ hPost⟩
  intro x₁ hx₁ p₀ hp₀
  obtain ⟨-, -, hL⟩ := evalRAMPhase_honest_of_halts (hChain x₁ (shcrIn₁_fit (keyIndGame S) n x₁ hx₁)) p₀ hp₀
  exact hLoop b.q_total (keyIndKindCounts b) p₀.2 hL

/-! ## §5. Total `primQueryBudget S b` Query Cap (`clampShcr_hQCap`) -/

private def StepQueriesOK {r : ℕ} (c : RAMCfg r) : RAMStep r → Prop
  | .fault => True
  | .next c' | .halt _ c' => c.queries ≤ c'.queries

private theorem ramStep_queries_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    StepQueriesOK c st := by
  unfold ramStep at hst
  cases hp : p[c.pc]? with
  | none => simp [hp] at hst; subst hst; trivial
  | some instr =>
      simp only [hp] at hst
      cases instr with
      | const _ _ | bin _ _ _ _ =>
          simp only [support_pure, Set.mem_singleton_iff] at hst
          subst hst; split_ifs <;> first | exact le_rfl | trivial
      | copy _ _ | jump _ | branch _ _ | load _ _ | store _ _ =>
          simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; exact le_rfl
      | rand _ _ =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
          obtain ⟨_, _, rfl⟩ := hst; split_ifs <;> first | exact le_rfl | trivial
      | query ptr len out outLen =>
          dsimp only at hst
          split_ifs at hst with hF
          · cases hD : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp [hD] at hst; subst hst; trivial
            | some qa =>
                simp only [hD, mem_support_bind_iff] at hst
                obtain ⟨_, _, hst⟩ := hst
                split_ifs at hst <;> (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
                · exact Nat.le_succ _
                · trivial
          · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial
      | «macro» _ _ _ _ _ =>
          dsimp only [RAMMacros.none] at hst
          split_ifs at hst <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial)
      | halt _ _ =>
          dsimp only at hst
          split_ifs at hst <;> (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
          · exact le_rfl
          · trivial

private theorem ramRunWithin_queries_le {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) {out : List Bool} {c_h : RAMCfg r},
      some (out, c_h) ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)) →
      c.queries ≤ c_h.queries
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_h, h => by
      dsimp only [ramRunWithin] at h
      rw [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      have hst' := mem_support_of_simulateQ impl _ hst
      have hQ1 : StepQueriesOK c st := by
        unfold ramStepWithin at hst'
        cases hp : p[c.pc]? with
        | none => simp [hp] at hst'; subst hst'; trivial
        | some instr =>
            simp only [hp] at hst'
            split_ifs at hst' with hPre
            · rw [mem_support_bind_iff] at hst'
              obtain ⟨s0, hs0, hs1⟩ := hst'
              have hq0 := ramStep_queries_le hs0
              cases s0 with
              | fault => simp at hs1; subst hs1; trivial
              | next c' =>
                  dsimp only at hs1
                  split_ifs at hs1 <;> (simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1)
                  · exact hq0
                  · trivial
              | halt out' c' =>
                  dsimp only at hs1
                  split_ifs at hs1 <;> (simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1)
                  · exact hq0
                  · trivial
            · simp at hst'; subst hst'; trivial
      cases st with
      | fault => simp at hcont
      | halt out' c' =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
            Prod.mk.injEq] at hcont
          obtain ⟨_, rfl⟩ := hcont; exact hQ1
      | next c' => exact le_trans hQ1 (ramRunWithin_queries_le impl fuel c' hcont)

private theorem ramRunWithin_isQueryBoundP_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansW q a) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
          (ramRunWithin (spec := W) w RAMMacros.none p T fuel c)),
        ∃ out c_h, o = some (out, c_h) ∧ c_h.queries ≤ Q) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W) ansW)
          (ramRunWithin (spec := W) w RAMMacros.none p T fuel c))
        (fun q => q.isRight = true) (Q - c.queries)
  | 0, c, hH => by
      exfalso; obtain ⟨_, _, hEq, _⟩ := hH none (by simp [ramRunWithin]); cases hEq
  | fuel + 1, c, hH => by
      set impl := restrictAnsAt (spec := W) ansW
      have hNEimpl : ∀ q, (support (impl q)).Nonempty := by
        rintro (u | gq)
        · exact ⟨⟨0, Nat.succ_pos u⟩, by simp [impl, restrictAnsAt]⟩
        · obtain ⟨a, ha⟩ := hNE gq
          exact ⟨a, by simp only [impl, restrictAnsAt, support_map, Set.mem_image]; exact ⟨⟨a, ha⟩, by simp, rfl⟩⟩
      have hNoNone : none ∉ support (simulateQ impl (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c)) :=
        fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
      have hPcLt : c.pc < p.length := by
        by_contra hGe; apply hNoNone
        have hNone : p[c.pc]? = none := List.getElem?_eq_none (by omega)
        simp [ramRunWithin, ramStepWithin, hNone]
      have hp : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hPcLt
      have hPre : c.time + ramInstrPreCost w RAMMacros.none p[c.pc] c.data.regs ≤ T := by
        by_contra hGt; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hGt]
      cases hI : p[c.pc] with
      | const d v =>
          rw [hI] at hp hPre
          have hFit : Fits w v := by by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          set c' : RAMCfg r := { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]; dsimp only [c']; rw [ite_eq_left hFit]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | copy d s =>
          rw [hI] at hp hPre
          set c' : RAMCfg r := { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | bin f d i j =>
          rw [hI] at hp hPre
          have hFit : Fits w (f.eval (c.data.regs i) (c.data.regs j)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          set c' : RAMCfg r := { c with pc := c.pc + 1, data := c.data.set d (f.eval (c.data.regs i) (c.data.regs j)), time := c.time + 1 }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]; dsimp only [c']; rw [ite_eq_left hFit]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | load d a =>
          rw [hI] at hp hPre
          set c' : RAMCfg r :=
            { c with
              pc := c.pc + 1,
              data := c.data.set d (c.data.mem (c.data.regs a)),
              time := c.time + 1,
              touched := insert (c.data.regs a) c.touched }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | store a s =>
          rw [hI] at hp hPre
          set c' : RAMCfg r :=
            { c with
              pc := c.pc + 1,
              data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
              time := c.time + 1,
              touched := insert (c.data.regs a) c.touched }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | jump t =>
          rw [hI] at hp hPre
          set c' : RAMCfg r := { c with pc := t, time := c.time + 1 }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | branch cnd t =>
          rw [hI] at hp hPre
          set holds := match cnd with
            | .eq i j => decide (c.data.regs i = c.data.regs j)
            | .lt i j => decide (c.data.regs i < c.data.regs j)
          set c' : RAMCfg r := { c with pc := if holds = true then t else c.pc + 1, time := c.time + 1 }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.next c') := by
            unfold ramStep; rw [hp]; dsimp only [c', holds]
            cases cnd with
            | eq i j => by_cases hC : c.data.regs i = c.data.regs j <;> simp [hC]
            | lt i j => by_cases hC : c.data.regs i < c.data.regs j <;> simp [hC]
          have hS := ramRunWithin_det_step (fuel := fuel) impl hp hPre hStep (by simp [ramInstrPreCost] at hPre; dsimp [c']; omega)
          rw [hS] at hH ⊢; exact ramRunWithin_isQueryBoundP_of_halts hNE fuel c' hH
      | halt ptr len =>
          rw [hI] at hp hPre
          have hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFit, h]
          set out0 := unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)
          set c_h0 : RAMCfg r :=
            { c with
              time := c.time + 1 + wordsFor w (c.data.regs len),
              touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) }
          have hStep : ramStep (spec := W) w RAMMacros.none p c = pure (.halt out0 c_h0) := by
            unfold ramStep; rw [hp]; dsimp only [out0, c_h0]; rw [ite_eq_left hFit]
          rw [ramRunWithin_det_halt (fuel := fuel) impl hp hPre hStep hT]
          simp
      | «macro» _ _ _ _ _ =>
          rw [hI] at hp hPre; exfalso; apply hNoNone
          simp [ramRunWithin, ramStepWithin, hp, ramStep, RAMMacros.none]
      | rand d s =>
          rw [hI] at hp hPre
          have hT1 : c.time + 1 ≤ T := by simp [ramInstrPreCost] at hPre; omega
          dsimp only [ramRunWithin]
          rw [simulateQ_bind]; unfold ramStepWithin; rw [hp]; simp only [hPre, ↓reduceIte]
          unfold ramStep; rw [hp]; simp only [bind_assoc, simulateQ_bind]
          refine (isQueryBoundP_bind (n := 0) (m := Q - c.queries)
            (isQueryBoundP_query_zero (unifSpec + specAnsAt W ansW) (fun q => q.isRight = true)
              (.inl (c.data.regs s)) (by simp)) fun v hv => ?_).mono (by omega)
          have hFit : Fits w v.val := by
            by_contra h; apply hNoNone
            simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc,
              simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, hv, by simp [h]⟩
          simp only [hFit, ↓reduceIte, hT1, pure_bind, simulateQ_pure]
          exact ramRunWithin_isQueryBoundP_of_halts hNE fuel _ fun o ho => hH o (by
            simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc,
              simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, hv, by simpa [hFit, hT1] using ho⟩)
      | query ptr len out outLen =>
          rw [hI] at hp hPre
          have hFQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          rcases hDec : BitCodec.decode (α := W.Domain)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, tail⟩
          · exfalso; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFQ, hDec]
          · dsimp only [ramRunWithin]
            rw [simulateQ_bind]; unfold ramStepWithin; rw [hp]; simp only [hPre, ↓reduceIte]
            unfold ramStep; rw [hp]; simp only [hFQ, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
            have hQB1 : IsQueryBoundP (impl (.inr q)) (fun t => t.isRight = true) 1 := by
              change IsQueryBoundP (Subtype.val <$> (query (spec := unifSpec + specAnsAt W ansW) (.inr q))) _ 1
              rw [map_eq_bind_pure_comp]
              exact (isQueryBoundP_bind (n := 1) (m := 0)
                (isQueryBoundP_query_one (unifSpec + specAnsAt W ansW) (fun t => t.isRight = true) (.inr q))
                fun _ _ => by simp).mono (by omega)
            have hQStep : c.queries + 1 ≤ Q := by
              obtain ⟨a₀, ha₀⟩ := hNEimpl (.inr q)
              set bits₀ := BitCodec.encode (⟨q, a₀⟩ : Σ q' : W.Domain, W.Range q')
              set ws₀ := packBits w bits₀
              have hFO₀ : Fits w bits₀.length ∧ Fits w (c.data.regs out + ws₀.length) := by
                by_contra hNF; apply hNoNone
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨a₀, ha₀, by simp [bits₀, ws₀, hNF]⟩
              have hTO₀ : c.time + 1 + wordsFor w (c.data.regs len) + ws₀.length ≤ T := by
                by_contra hGt; apply hNoNone
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨a₀, ha₀, by simp [bits₀, ws₀, hFO₀, hGt]⟩
              set c_q0 : RAMCfg r :=
                { pc := c.pc + 1
                  data := ⟨Function.update c.data.regs outLen bits₀.length, writeWords c.data.mem (c.data.regs out) ws₀⟩
                  time := c.time + 1 + wordsFor w (c.data.regs len) + ws₀.length
                  queries := c.queries + 1
                  touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                    Finset.Ico (c.data.regs out) (c.data.regs out + ws₀.length) }
              obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNEimpl
                (ramRunWithin (spec := W) w RAMMacros.none p T fuel c_q0)
              have hoFull : o ∈ support (simulateQ impl (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c)) := by
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨a₀, ha₀, by simpa [bits₀, ws₀, hFO₀, hTO₀, c_q0] using ho⟩
              obtain ⟨out', c_h, rfl, hQc⟩ := hH o hoFull
              exact le_trans (ramRunWithin_queries_le impl fuel c_q0 ho) hQc
            refine (isQueryBoundP_bind (n := 1) (m := Q - (c.queries + 1)) hQB1 fun ans hans => ?_).mono (by omega)
            set bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
            set ws := packBits w bits
            have hFO : Fits w bits.length ∧ Fits w (c.data.regs out + ws.length) := by
              by_contra hNF; apply hNoNone
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simp [bits, ws, hNF]⟩
            have hTO : c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T := by
              by_contra hGt; apply hNoNone
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simp [bits, ws, hFO, hGt]⟩
            simp only [hFO, hTO, and_self, ↓reduceIte, pure_bind, simulateQ_pure]
            exact ramRunWithin_isQueryBoundP_of_halts hNE fuel _ fun o ho => hH o (by
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simpa [bits, ws, hFO, hTO] using ho⟩)

private theorem evalRAMPhase_isQueryBoundP_of_halts {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))
      (fun q => q.isRight = true) Q := by
  have hLoad : ∃ c₀, ramLoad w snap bs = some c₀ ∧ c₀.queries = 0 := by
    cases hl : ramLoad w snap bs with
    | none =>
        exfalso
        obtain ⟨_, _, hEq, -⟩ := hH none (by simp [supportAnsAt, ramRunPhase, hl])
        cases hEq
    | some c₀ =>
        refine ⟨c₀, rfl, ?_⟩
        unfold ramLoad at hl; dsimp only at hl; split_ifs at hl
        cases hl; rfl
  obtain ⟨c₀, hL, hc0q⟩ := hLoad
  unfold evalRAMPhase ramRunPhase
  rw [hL]; dsimp only; rw [simulateQ_bind]
  refine (isQueryBoundP_bind (n := Q) (m := 0) ?_ fun o _ => ?_).mono (by omega)
  · have hRun : ∀ o ∈ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c₀)),
        ∃ out c_h, o = some (out, c_h) ∧ c_h.queries ≤ Q := fun o ho => by
      obtain ⟨out, c_h, hEq, -, hQ, -⟩ := hH o (by simpa [supportAnsAt, ramRunPhase, hL] using ho)
      exact ⟨out, c_h, hEq, hQ⟩
    simpa [hc0q] using ramRunWithin_isQueryBoundP_of_halts shortAnsNonemptyAt_pqPrim T c₀ hRun
  · cases o <;> simp

private theorem evalRAMPhase_supportAnsAt_post {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    ∀ pr ∈ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs)),
      post pr.1 pr.2 := by
  intro pr hpr
  unfold evalRAMPhase at hpr
  rw [simulateQ_bind, mem_support_bind_iff] at hpr
  obtain ⟨o, ho, hpr'⟩ := hpr
  obtain ⟨out, c_h, rfl, -, -, -, hP⟩ := hH o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr'
  subst hpr'; exact hP

private theorem advGameBounded_inl {S : Setup} {qrem n : ℕ} {rem : Fin 2 → ℕ}
    {u : unifSpec.Domain} {mx : (unifSpec + keyIndSpec S).Range (.inl u) → OracleComp (unifSpec + keyIndSpec S) Bool}
    (hB : AdvGameBounded (shcrWire (keyIndGame S)).game qrem rem n
      (OracleComp.queryBind (.inl u) mx)) (v : (unifSpec + keyIndSpec S).Range (.inl u)) :
    AdvGameBounded (shcrWire (keyIndGame S)).game qrem rem n (mx v) :=
  ⟨by have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hB.1).2 v; simpa using h1,
   fun kk => by have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hB.2.1 kk)).2 v; simpa [isGameKind] using h2,
   hB.2.2 v⟩

private theorem advGameBounded_inr_pos {S : Setup} {n : ℕ} {rem : Fin 2 → ℕ}
    {t : KeyIndQuery S} {mx : (unifSpec + keyIndSpec S).Range (.inr t) → OracleComp (unifSpec + keyIndSpec S) Bool}
    (hB : AdvGameBounded (shcrWire (keyIndGame S)).game 0 rem n
      (OracleComp.queryBind (.inr t) mx)) : False := by
  have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hB.1).1
  simp at h1

private theorem advGameBounded_inr_step {S : Setup} {qrem' n : ℕ} {rem : Fin 2 → ℕ}
    {t : KeyIndQuery S} {mx : (unifSpec + keyIndSpec S).Range (.inr t) → OracleComp (unifSpec + keyIndSpec S) Bool}
    (hB : AdvGameBounded (shcrWire (keyIndGame S)).game (qrem' + 1) rem n
      (OracleComp.queryBind (.inr t) mx)) :
    let kk : Fin 2 := keyIndQueryKind t
    0 < rem kk ∧ ((keyIndGame S).encQ t).length ≤ n ∧
    ∀ a, AdvGameBounded (shcrWire (keyIndGame S)).game qrem'
      (Function.update rem kk (rem kk - 1)) n (mx a) := by
  intro kk
  have hk : (keyIndGame S).kind t = kk.val := rfl
  refine ⟨?_, hB.2.2.1, fun a => ⟨?_, fun j => ?_, hB.2.2.2 a⟩⟩
  · have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hB.2.1 kk)).1
    have hK : isGameKind (shcrWire (keyIndGame S)).game kk (.inr t) = true := by
      simp [isGameKind, shcrWire, hk]
    simp only [hK, not_true_eq_false, false_or] at h1; exact h1
  · have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hB.1).2 a; simpa using h1
  · have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hB.2.1 j)).2 a
    by_cases hj : j = kk
    · subst hj
      have hK : isGameKind (shcrWire (keyIndGame S)).game kk (.inr t) = true := by
        simp [isGameKind, shcrWire, hk]
      simpa [hK, Function.update_self] using h2
    · have hK : isGameKind (shcrWire (keyIndGame S)).game j (.inr t) = false := by
        simp only [isGameKind, shcrWire, hk, decide_eq_false_iff_not]; exact fun hEq => hj (Fin.ext hEq.symm)
      simpa [hK, Function.update_of_ne hj] using h2

set_option linter.style.haveILetI false in
/-- **Total `primQueryBudget S b` query cap (`hQCap`)** for `clampShcrTransducer` across all
`AdvGameBounded` adversaries `oa'`. -/
private theorem clampShcr_hQCap {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n) :
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R.r = numRegs := by dsimp only [R]; rw [headline_shcr_eq_arm2T S b h.hw64 n]; rfl
    ∀ (x₁ x₂ : Bytes × Bytes),
      (BitCodec.encode x₁).length ≤ keyIndNIO n →
      (BitCodec.encode x₂).length ≤ keyIndNIO n →
      ∀ (oa' : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa' →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
            let (_, mid) ← (clampShcrTransducer capAddr R hR).eval1Kernel w RAMMacros.none
              (shcrWire (keyIndGame S)) (fun _ => oa') x₁ b.q_total
            (clampShcrTransducer capAddr R hR).eval2Kernel w RAMMacros.none
              (shcrWire (keyIndGame S)) mid x₂ b.q_total)
          (fun q => q.isRight = true) (primQueryBudget S b) := by
  intro capAddr R hR x₁ x₂ hx₁ hx₂ oa' hAGB
  let hw0 := kiShcr_hw0 h.hw64
  let Rd := canonKiShcrHR2 S b w hw0
  let P0 := kiShcr_strongPhasesQ_at h hn hn_io
  let R' := clampShcrTransducer capAddr R hR
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨hPInit, hPCD, hPFin, hPPre, hPRes, hPPost⟩ := clampShcr_proj_eq S b h.hw64 n capAddr
  obtain ⟨hDesCD, hDesFin, hDesRes, hDesPre, hDesPost⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨qiI, qiCD, qiFin, qiPre, qiRes, qiPost⟩ := kiShcr_queriesIn_loc S b hw0
  have hTch := kiShcr_touched_at h hn hn_io
  let qI := Rd.init.queries (fun _ => 1) (fun _ => 0)
  let qCD := Rd.chDone.queries (fun _ => 1) (fun _ => 0)
  let qRes := Rd.resume.queries (fun _ => 1) (fun _ => 0)
  let qFin := Rd.finish.queries (fun _ => 1) (fun _ => 0)
  let qPre := Rd.handlePre.queries (fun _ => 1) (fun _ => 0)
  let qPost := Rd.handlePost.queries (fun _ => 1) (fun _ => 0)
  let impl := restrictAnsAt (spec := primSpec) pqPrimAnsBudget
  have hTotLe : qI + b.q_total * max qPre qPost + max qCD qRes + qFin ≤ primQueryBudget S b :=
    canonKiShcrHR2_totalQueries_le S b hw0
  have hInitH : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.initP R'.tInit qI (capAddr + 1) pqPrimAnsBudget
      (fun _ snap' => ∃ snap_o s, SnapAgree capAddr snap' snap_o ∧ (∀ a ∈ snap_o.touched, a < capAddr) ∧
        P0.Inv₁ b.q_total (keyIndKindCounts b) snap_o s ∧ P0.Reach₁ b.q_total (keyIndKindCounts b) s)
      (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode x₁) := by
    rw [hPInit.1, hPInit.2]
    exact initPhase_halts_prim hw0 Rd.init (.cons x₁ .nil) _ _ le_rfl (P0.init x₁ hx₁)
      (gq_of_static_loc hw0 Rd.init (.cons x₁ .nil) qiI le_rfl) (fun ho => hTch.1 x₁ hx₁ ho)
      (fun _ c0 v hvG hRel hT0 =>
        ⟨⟨c0.data, c0.touched⟩, v.2, snapAgree_refl hT0, hT0, hRel.2, P0.reachInit x₁ hx₁ v hvG⟩)
  have hStage2 : ∀ (oa2 : OracleComp (unifSpec + keyIndSpec S) Bool)
      {qrem f2 : ℕ} (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs) (s : Rd.σ.denote),
      qrem ≤ f2 →
      AdvGameBounded (shcrWire (keyIndGame S)).game qrem rem n oa2 →
      SnapAgree capAddr snap_c snap_o → (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.Inv₂ x₂ f2 rem snap_o s → P0.Reach₂ x₂ f2 rem s →
      IsQueryBoundP (simulateQ impl (do
        let (b2, snapF) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R'.handlePostP
          (stepFuel w R'.tPost R'.tPostK (keyIndGame S)) (keyIndGame S) (shcrWire (keyIndGame S)).cAOut oa2 f2 snap_c
        let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R'.finishP R'.tFin snapF
          ((shcrWire (keyIndGame S)).cAOut.encode b2 ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
        pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
        (fun q => q.isRight = true) (qrem * qPost + qFin) := by
    intro oa2
    induction oa2 using OracleComp.inductionOn with
    | pure b2 =>
        intro qrem f2 rem snap_c snap_o s _ _ hAg hTo hI hRc
        have hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.finishP R'.tFin qFin (capAddr + 1) pqPrimAnsBudget
            (fun _ _ => True) snap_c
            ((shcrWire (keyIndGame S)).cAOut.encode b2 ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
          rw [hPFin.1, hPFin.2]
          exact plainPhase_halts_prim h.hw64 hCapPos le_rfl hDesFin hAg Rd.finish
            (.cons s (.cons b2 (.cons x₂ .nil))) _ _
            (P0.postFin x₂ f2 rem snap_o s hI hRc b2)
            (gq_of_static_loc hw0 Rd.finish (.cons s (.cons b2 (.cons x₂ .nil))) qiFin le_rfl)
            (fun ho => hTch.2.2.2.2.2.1 x₂ f2 rem snap_o s hI hRc hTo b2 ho)
            (fun _ _ _ _ _ _ _ _ _ => trivial)
        simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind]
        exact (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hFin) (m := 0) fun _ _ => by simp).mono
          (by omega)
    | query_bind q mx ih =>
        intro qrem f2 rem snap_c snap_o s hLe hB hAg hTo hI hRc
        rcases q with u | t
        · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          refine (isQueryBoundP_bind (n := 0) (m := qrem * qPost + qFin)
            (isQueryBoundP_query_zero (unifSpec + specAnsAt primSpec pqPrimAnsBudget)
              (fun q => q.isRight = true) (.inl u) (by simp)) fun v _ => ?_).mono (by omega)
          simpa only [runRAMHandleLoop, simulateQ_bind] using
            ih v rem snap_c snap_o s hLe (advGameBounded_inl hB v) hAg hTo hI hRc
        · rcases qrem with _ | qrem'
          · exact (advGameBounded_inr_pos hB).elim
          · rcases f2 with _ | f2'
            · omega
            · set kk : Fin 2 := keyIndQueryKind t
              have hk : (keyIndGame S).kind t = kk.val := rfl
              obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB
              have hPostH : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.handlePostP
                  (stepFuel w R'.tPost R'.tPostK (keyIndGame S) t) qPost (capAddr + 1) pqPrimAnsBudget
                  (fun _ snap' => ∃ snap_o' s', SnapAgree capAddr snap' snap_o' ∧
                    (∀ a ∈ snap_o'.touched, a < capAddr) ∧
                    P0.Inv₂ x₂ f2' (Function.update rem kk (rem kk - 1)) snap_o' s' ∧
                    P0.Reach₂ x₂ f2' (Function.update rem kk (rem kk - 1)) s')
                  snap_c ((keyIndGame S).encQ t) := by
                rw [hPPost.1, hPPost.2 t]
                exact clampPhase_halts_prim_query (isPre := false) h.hw64 hCapFit hCapPos le_rfl hDesPost t hAg
                  Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ _
                  (P0.post x₂ f2' rem snap_o s t kk hk hrem hq hI hRc)
                  (gq_of_static_loc hw0 Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) qiPost le_rfl)
                  (fun ho => hTch.2.2.2.2.2.2 x₂ f2' rem snap_o s t kk hk hrem hq hI hRc hTo ho)
                  (fun _ _ _ c_h v hC hTc hvG hRel _ =>
                    ⟨⟨c_h.data, c_h.touched⟩, v.2, hC.2.2.1, hTc, hRel.2,
                     P0.reachPost x₂ f2' rem s t kk hk hrem hq hRc v hvG⟩)
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hPostH)
                (m := qrem' * qPost + qFin) fun pr hpr => ?_).mono
                (by rw [Nat.add_one_mul]; omega)
              obtain ⟨snap_o', s', hAg', hTo', hI', hRc'⟩ := evalRAMPhase_supportAnsAt_post hPostH pr hpr
              simpa only [runRAMHandleLoop, simulateQ_bind] using
                ih ((keyIndGame S).decR t pr.1) _ pr.2 snap_o' s' (by omega) (hB' _) hAg' hTo' hI' hRc'
  have hStage12 : ∀ (oa1 : OracleComp (unifSpec + keyIndSpec S) Bool)
      {qrem f1 : ℕ} (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs) (s : Rd.σ.denote),
      qrem ≤ f1 → qrem ≤ b.q_total →
      AdvGameBounded (shcrWire (keyIndGame S)).game qrem rem n oa1 →
      SnapAgree capAddr snap_c snap_o → (∀ a ∈ snap_o.touched, a < capAddr) →
      P0.Inv₁ f1 rem snap_o s → P0.Reach₁ f1 rem s →
      IsQueryBoundP (simulateQ impl (do
        let (_, mid) ← runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R'.handlePreP
          (stepFuel w R'.tPre R'.tPreK (keyIndGame S)) R'.chDoneP R'.tCD (keyIndGame S)
          (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut oa1 f1 snap_c
        R'.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total))
        (fun q => q.isRight = true) (qrem * max qPre qPost + max qCD qRes + qFin) := by
    intro oa1
    induction oa1 using OracleComp.inductionOn with
    | pure b1 =>
        intro qrem f1 rem snap_c snap_o s _ _ _ hAg hTo hI hRc
        have hEq : (do
            let (_, mid) ← runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R'.handlePreP
              (stepFuel w R'.tPre R'.tPreK (keyIndGame S)) R'.chDoneP R'.tCD (keyIndGame S)
              (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut (pure b1) f1 snap_c
            R'.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total) =
          (do
            let (_, snap1) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R'.chDoneP R'.tCD snap_c
              ((shcrWire (keyIndGame S)).cAOut.encode b1)
            let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R'.finishP R'.tFin snap1
              ((shcrWire (keyIndGame S)).cAOut.encode b1 ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) := by
          simp [runRAMStage1Loop, TwoStageRAMTransducer.eval2Kernel]
        rw [hEq]
        have hCD : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.chDoneP R'.tCD qCD (capAddr + 1) pqPrimAnsBudget
            (fun _ snap1 => ∃ snap_o1 s1, SnapAgree capAddr snap1 snap_o1 ∧
              (∀ a ∈ snap_o1.touched, a < capAddr) ∧ P0.InvD b1 snap_o1 s1 ∧ P0.ReachD b1 s1)
            snap_c ((shcrWire (keyIndGame S)).cAOut.encode b1) := by
          rw [hPCD.1, hPCD.2]
          exact plainPhase_halts_prim h.hw64 hCapPos le_rfl hDesCD hAg Rd.chDone
            (.cons s (.cons b1 .nil)) _ _
            (P0.cd f1 rem snap_o s hI hRc b1)
            (gq_of_static_loc hw0 Rd.chDone (.cons s (.cons b1 .nil)) qiCD le_rfl)
            (fun ho => hTch.2.1 f1 rem snap_o s hI hRc hTo b1 ho)
            (fun _ _ c_o v hAg' hTc' hvG hRel _ =>
              ⟨⟨c_o.data, c_o.touched⟩, s, hAg', hTc', hRel.2, P0.reachCD f1 rem s b1 hRc v hvG⟩)
        rw [simulateQ_bind]
        refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hCD) (m := qFin) fun pr hpr => ?_).mono
          (by have := le_max_left qCD qRes; omega)
        obtain ⟨snap_o1, s1, hAg1, hTo1, hID, hRD⟩ := evalRAMPhase_supportAnsAt_post hCD pr hpr
        have hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.finishP R'.tFin qFin (capAddr + 1) pqPrimAnsBudget
            (fun _ _ => True) pr.2
            ((shcrWire (keyIndGame S)).cAOut.encode b1 ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
          rw [hPFin.1, hPFin.2]
          exact plainPhase_halts_prim h.hw64 hCapPos le_rfl hDesFin hAg1 Rd.finish
            (.cons s1 (.cons b1 (.cons x₂ .nil))) _ _
            (P0.done b1 snap_o1 s1 hID hRD x₂ hx₂)
            (gq_of_static_loc hw0 Rd.finish (.cons s1 (.cons b1 (.cons x₂ .nil))) qiFin le_rfl)
            (fun ho => hTch.2.2.1 b1 snap_o1 s1 hID hRD hTo1 x₂ hx₂ ho)
            (fun _ _ _ _ _ _ _ _ _ => trivial)
        rw [simulateQ_bind]
        exact (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hFin) (m := 0) fun _ _ => by simp).mono
          (by omega)
    | query_bind q mx ih =>
        intro qrem f1 rem snap_c snap_o s hLe hLeTot hB hAg hTo hI hRc
        rcases q with u | t
        · simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          refine (isQueryBoundP_bind (n := 0) (m := qrem * max qPre qPost + max qCD qRes + qFin)
            (isQueryBoundP_query_zero (unifSpec + specAnsAt primSpec pqPrimAnsBudget)
              (fun q => q.isRight = true) (.inl u) (by simp)) fun v _ => ?_).mono (by omega)
          simpa only [runRAMStage1Loop, simulateQ_bind] using
            ih v rem snap_c snap_o s hLe hLeTot (advGameBounded_inl hB v) hAg hTo hI hRc
        · rcases qrem with _ | qrem'
          · exact (advGameBounded_inr_pos hB).elim
          · rcases f1 with _ | f1'
            · omega
            · set kk : Fin 2 := keyIndQueryKind t
              have hk : (keyIndGame S).kind t = kk.val := rfl
              obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB
              have hPreH : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.handlePreP
                  (stepFuel w R'.tPre R'.tPreK (keyIndGame S) t) qPre (capAddr + 1) pqPrimAnsBudget
                  (fun out snap' =>
                    match out with
                    | true :: _ => ∃ snap_o' pv s', SnapAgree capAddr snap' snap_o' ∧
                        (∀ a ∈ snap_o'.touched, a < capAddr) ∧
                        P0.InvP (Function.update rem kk (rem kk - 1)) t snap_o' pv s' ∧
                        P0.ReachP (Function.update rem kk (rem kk - 1)) t pv s'
                    | false :: _ => ∃ snap_o' s', SnapAgree capAddr snap' snap_o' ∧
                        (∀ a ∈ snap_o'.touched, a < capAddr) ∧
                        P0.Inv₁ f1' (Function.update rem kk (rem kk - 1)) snap_o' s' ∧
                        P0.Reach₁ f1' (Function.update rem kk (rem kk - 1)) s'
                    | [] => False)
                  snap_c ((keyIndGame S).encQ t) := by
                rw [hPPre.1, hPPre.2 t]
                exact clampPhase_halts_prim_query (isPre := true) h.hw64 hCapFit hCapPos le_rfl hDesPre t hAg
                  Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ _
                  (P0.pre f1' rem snap_o s t kk hk hrem hq hI hRc)
                  (gq_of_static_loc hw0 Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) qiPre le_rfl)
                  (fun ho => hTch.2.2.2.1 f1' rem snap_o s t kk hk hrem hq hI hRc hTo ho)
                  (fun out' c_end' out c_h v hC hTc hvG hRel _ => by
                    have hReach := P0.reachPre f1' rem s t kk hk hrem hq hRc v hvG
                    rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
                    · obtain ⟨resp, rfl, -, hInv1⟩ := hRel
                      have hPostPre := hC.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre
                      by_cases hLeR : resp.length + 1 ≤ hybridShcrAnsBudget S t + 1
                      · rw [hPostPre.1 hLeR]; exact ⟨⟨c_h.data, c_h.touched⟩, s', hC.2.2.1, hTc, hInv1, hReach⟩
                      · rw [hPostPre.2 (by simp only [List.length_cons]; omega)]
                        exact ⟨⟨c_h.data, c_h.touched⟩, s', hC.2.2.1, hTc, hInv1, hReach⟩
                    · obtain ⟨chBits, rfl, -, hInvP⟩ := hRel
                      have hPostPre := hC.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre
                      rw [hPostPre]; exact ⟨⟨c_h.data, c_h.touched⟩, pv, s', hC.2.2.1, hTc, hInvP, hReach⟩)
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hPreH)
                (m := qrem' * max qPre qPost + max qCD qRes + qFin) fun pr hpr => ?_).mono
                (by have := le_max_left qPre qPost; rw [Nat.add_one_mul]; omega)
              have hCase := evalRAMPhase_supportAnsAt_post hPreH pr hpr
              rcases pr with ⟨out', snap'⟩
              cases out' with
              | nil => exact hCase.elim
              | cons b0 tl =>
                  cases b0 with
                  | false =>
                      obtain ⟨snap_o', s', hAg', hTo', hI', hRc'⟩ := hCase
                      simpa only [runRAMStage1Loop, simulateQ_bind] using
                        ih ((keyIndGame S).decR t tl) _ snap' snap_o' s' (by omega) (by omega) (hB' _) hAg' hTo' hI' hRc'
                  | true =>
                      obtain ⟨snap_o', pv, s', hAg', hTo', hIP, hRP⟩ := hCase
                      simp only [simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel, simulateQ_bind]
                      have hResH : RAMPhaseHaltsAt primSpec w RAMMacros.none R'.resumeP R'.tRes qRes
                          (capAddr + 1) pqPrimAnsBudget
                          (fun _ snap1 => ∃ snap_o1 s1, SnapAgree capAddr snap1 snap_o1 ∧
                            (∀ a ∈ snap_o1.touched, a < capAddr) ∧
                            P0.Inv₂ x₂ b.q_total (Function.update rem kk (rem kk - 1)) snap_o1 s1 ∧
                            P0.Reach₂ x₂ b.q_total (Function.update rem kk (rem kk - 1)) s1)
                          snap' ((shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
                        rw [hPRes.1, hPRes.2]
                        exact clampPhase_halts_prim_resume h.hw64 hCapFit hCapPos le_rfl hDesRes hAg'
                          Rd.resume (.cons s' (.cons pv (.cons x₂ .nil))) _ _
                          (P0.res _ t snap_o' pv s' hIP hRP x₂ hx₂)
                          (gq_of_static_loc hw0 Rd.resume (.cons s' (.cons pv (.cons x₂ .nil))) qiRes le_rfl)
                          (fun ho => hTch.2.2.2.2.1 _ t snap_o' pv s' hIP hRP hTo' x₂ hx₂ ho)
                          (fun _ _ _ c_h v hC hTc hvG hRel _ =>
                            ⟨⟨c_h.data, c_h.touched⟩, v.2, hC.2.2.1, hTc, hRel.2,
                             P0.reachRes _ t pv s' hRP x₂ hx₂ v hvG⟩)
                      refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hResH)
                        (m := qrem' * qPost + qFin) fun pr1 hpr1 => ?_).mono
                        (by
                          have h1 := le_max_right qCD qRes
                          have h2 := Nat.mul_le_mul_left qrem' (le_max_right qPre qPost)
                          omega)
                      obtain ⟨snap_o1, s1, hAg1, hTo1, hI2, hR2⟩ := evalRAMPhase_supportAnsAt_post hResH pr1 hpr1
                      simpa only [runRAMHandleLoop, simulateQ_bind, simulateQ_pure, shcrWire] using
                        hStage2 (mx ((keyIndGame S).decR t pr1.1)) _ pr1.2 snap_o1 s1 (by omega)
                          (hB' _) hAg1 hTo1 hI2 hR2
  dsimp only [TwoStageRAMTransducer.eval1Kernel]
  simp only [bind_assoc, simulateQ_bind]
  refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hInitH)
    (m := b.q_total * max qPre qPost + max qCD qRes + qFin) fun pr0 hpr0 => ?_).mono (by omega)
  obtain ⟨snap_o0, s0, hAg0, hTo0, hI0, hR0⟩ := evalRAMPhase_supportAnsAt_post hInitH pr0 hpr0
  simpa only [R', impl, shcrWire, simulateQ_bind] using
    hStage12 oa' (keyIndKindCounts b) pr0.2 snap_o0 s0 le_rfl le_rfl hAGB hAg0 hTo0 hI0 hR0

/-! ## §6. Direct `CoupPure` Honest `KemShCr` Equality (`clampShcr_kemShCr_eq`) -/

private theorem support_simulateQ_subset_supportWhere {ι : Type} {S₀ : OracleSpec ι}
    (P : ∀ q : S₀.Domain, S₀.Range q → Prop)
    (impl : QueryImpl (unifSpec + S₀) ProbComp)
    (hP : ∀ q a, a ∈ support (impl (.inr q)) → P q a) {α : Type} :
    ∀ (oa : OracleComp (unifSpec + S₀) α),
      support (simulateQ impl oa) ⊆ supportWhere P oa := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => exact Set.Subset.rfl
  | query_bind q k ih =>
      rcases q with u | gq
      · intro y hy
        rw [simulateQ_bind, mem_support_bind_iff] at hy
        obtain ⟨v, _, hyv⟩ := hy
        simp only [supportWhere, construct_query_bind, Set.mem_iUnion]
        exact ⟨v, ih v hyv⟩
      · intro y hy
        rw [simulateQ_bind, mem_support_bind_iff] at hy
        obtain ⟨a, ha, hya⟩ := hy
        rw [simulateQ_spec_query] at ha
        simp only [supportWhere, construct_query_bind, Set.mem_iUnion]
        exact ⟨a, hP gq a ha, ih a hya⟩

private theorem shcrIn1_len_of_keygen {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk sk : Bytes} (hks : (pk, sk) ∈ support (sampleKemKeyGen P)) :
    ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ 2 ^ 18 := by
  unfold sampleKemKeyGen at hks; rcases (mem_support_bind_iff _ _ _).1 hks with ⟨seed, _, hEq⟩
  simp only [support_pure, Set.mem_singleton_iff] at hEq; have hk := hP.kemKeyGen_valid seed
  have hpk : pk.length = kyberPkLen := by
    have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact hk.1
  have hsk : sk.length = 3168 := by
    have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [h2]; exact hk.2
  dsimp only [kyberPkLen] at hpk; refine ⟨⟨hpk.le, hsk.le⟩, ?_⟩
  rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hpk, hsk]; decide

private theorem shcrIn2_len_of_encaps {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk' r ss ct : Bytes} (hEnc : P.kemEncaps pk' r = some (ss, ct)) :
    ShcrIn₂Honest pk' (ss, ct) ∧ (BitCodec.encode (ss, ct)).length ≤ 2 ^ 18 := by
  have hk := hP.kemEncaps_len pk' r ss ct hEnc
  exact ⟨⟨hk.1, hk.2⟩, by rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hk.1, hk.2]; decide⟩

private theorem support_primBaseImpl_subset_restrictAnsAt_loc {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type}
    (M : OracleComp (unifSpec + primSpec) α) :
    support (simulateQ (primBaseImpl P) M) ⊆
      support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) M) := by
  have hFit : ∀ (q : primSpec.Domain) (a : primSpec.Range q),
      a ∈ support (primImpl P q) → ShortAnsAt primSpec pqPrimAnsBudget q a := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  induction M using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i _ ih =>
      intro y hy; dsimp only [primBaseImpl] at hy; rw [simulateQ_bind, mem_support_bind_iff] at hy
      obtain ⟨u, hu, hyu⟩ := hy; rw [simulateQ_bind, mem_support_bind_iff]
      rcases i with _ | pq
      · exact ⟨u, by simp [restrictAnsAt], ih u hyu⟩
      · rw [show simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P)
            (liftM ((unifSpec + primSpec).query (.inr pq))) = primImpl P pq by simp] at hu
        exact ⟨u, by
          rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [support_map]
          exact ⟨⟨u, hFit pq u hu⟩, by simp, rfl⟩, ih u hyu⟩

private theorem simQ_capQ0_bridge_eq_loc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) {k : ℕ} {α : Type} (c : OracleComp (unifSpec + primSpec) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) c)
      (fun q => q.isRight = true) k) :
    simulateQ (primBaseImpl P) (capQ₀ ![isPrimQuery₀] ![k]
      (simulateQ (unifBridge primSpec).toQueryImpl c)) = simulateQ (primBaseImpl P) c := by
  rw [simulateQ_unifBridge]
  have hFit : ∀ (q : primSpec.Domain) (a : primSpec.Range q),
      a ∈ support (primImpl P q) → ShortAnsAt primSpec pqPrimAnsBudget q a := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  exact simulateQ_capQ_eq_of_restrictAnsAt ![isPrimQuery₀] ![k] (fun _ => default) hFit c
    fun ⟨j, hj⟩ => by
      cases j; exact isQueryBoundP_mono_pred _ (fun i hi => by cases i <;> exact hi) hB; omega

private theorem shcrAdvOf_eq_uncapped_loc {S : Setup} {b : QueryBudget} {w n : ℕ}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (R : TwoStageRAMTransducer)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQCap : ∀ x₁ x₂ : Bytes × Bytes,
      (BitCodec.encode x₁).length ≤ keyIndNIO n →
      (BitCodec.encode x₂).length ≤ keyIndNIO n →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) x₁ b.q_total
        R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
        (fun q => q.isRight = true) (primQueryBudget S b)) :
    KemShCr P (shcrAdvOf w R (keyIndGame S) oa b.q_total (primQueryBudget S b)) =
      KemShCr P
        { State := RAMTransducerMid (keyIndSpec S) Bool R.r
          choosePk := fun pk sk => R.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total
          findCollision := fun mid ss ct => R.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
          q_prim := primQueryBudget S b } := by
  refine kemShCr_eq_of_primBaseImpl_coup P _ _ (fun _ s₁ s₂ => s₁ = s₂) ?_ ?_
  · intro pk sk hks
    have hx₁ : (BitCodec.encode (pk, sk)).length ≤ keyIndNIO n :=
      le_trans (shcrIn1_len_of_keygen hP hks).2 (by unfold keyIndNIO; omega)
    have hD2 : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ keyIndNIO n := by
      rw [encode_prod_len, encode_bytes_len]
      simp only [List.length_nil]; unfold keyIndNIO; omega
    have hB1 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total))
        (fun q => q.isRight = true) (primQueryBudget S b) := by
      have hB12 := hQCap (pk, sk) ([], []) hx₁ hD2
      rw [simulateQ_bind] at hB12
      exact isQueryBoundP_of_bind_left _ _ _ hB12
    have hEq1 := simQ_capQ0_bridge_eq_loc hP hSpqr _ hB1
    have hEq2 : simulateQ (primBaseImpl P) (R.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total) =
        simulateQ (primBaseImpl P) (R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total) :=
      congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _)
    exact (CoupPure.of_eq (hEq1.trans hEq2.symm)).mono fun _ _ h => by cases h; exact ⟨rfl, rfl⟩
  · intro pk sk pk' st₁ st₂ r ss ct hks hMem₂ hEq _ hEnc
    subst hEq
    have hx₁ : (BitCodec.encode (pk, sk)).length ≤ keyIndNIO n :=
      le_trans (shcrIn1_len_of_keygen hP hks).2 (by unfold keyIndNIO; omega)
    have hx₂ : (BitCodec.encode (ss, ct)).length ≤ keyIndNIO n :=
      le_trans (shcrIn2_len_of_encaps hP hEnc).2 (by unfold keyIndNIO; omega)
    have hMemK : (pk', st₁) ∈ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total)) := by
      have hEq1 : simulateQ (primBaseImpl P)
          (R.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total) =
          simulateQ (primBaseImpl P)
          (R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total) :=
        congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _)
      have hMem' : (pk', st₁) ∈ support (simulateQ (primBaseImpl P)
          (R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => oa) (pk, sk) b.q_total)) :=
        hEq1 ▸ hMem₂
      exact support_primBaseImpl_subset_restrictAnsAt_loc hP hSpqr _ hMem'
    have hB2 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) st₁ (ss, ct) b.q_total))
        (fun q => q.isRight = true) (primQueryBudget S b) := by
      have hB12 := hQCap (pk, sk) (ss, ct) hx₁ hx₂
      rw [simulateQ_bind] at hB12
      have hB2' := isQueryBoundP_of_bind_right_mem_support _ _ _ hMemK hB12
      exact hB2'
    have hEq1 := simQ_capQ0_bridge_eq_loc hP hSpqr _ hB2
    have hEq2 : simulateQ (primBaseImpl P) (R.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) st₁ (ss, ct) b.q_total) =
        simulateQ (primBaseImpl P) (R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) st₁ (ss, ct) b.q_total) :=
      congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _)
    exact hEq1.trans hEq2.symm

private theorem evalRAMPhase_mem_support_elim {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} (impl : QueryImpl (unifSpec + W) ProbComp)
    (p : RAMProgram r) (snap : RAMSnapshot r) (bs : List Bool) (pr : List Bool × RAMSnapshot r)
    (h : pr ∈ support (simulateQ impl (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))) :
    ∃ o ∈ support (simulateQ impl (ramRunPhase (spec := W) w RAMMacros.none p T snap bs)),
      pr = match o with | some (out, c) => (out, ⟨c.data, c.touched⟩) | none => ([], RAMSnapshot.empty r) := by
  unfold evalRAMPhase at h; rw [simulateQ_bind, mem_support_bind_iff] at h
  obtain ⟨o, ho, hp⟩ := h
  cases o with
  | none => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp; exact ⟨none, ho, hp⟩
  | some oc => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp; exact ⟨some oc, ho, hp⟩

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Exact honest `KemShCr` advantage preservation** between the response-clamped transducer
`clampShcrTransducer` and the unmodified canonical `shcr` transducer `R0`: proved by direct
`CoupPure` simulation under `primBaseImpl P`, using `CanonKiShcrHon32.kiShcr_honestStep32_at` to
show that honest responses never exceed `hybridShcrAnsBudget S t` so the clamp epilogue is a
transparent pass-through on every honest run. -/
private theorem clampShcr_kemShCr_eq {S : Setup} {b : QueryBudget} {w n : ℕ}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    let R0 := (canonKeyIndHeadlineReds S b w n).shcr
    let hR : R0.r = numRegs := by dsimp only [R0]; rw [headline_shcr_eq_arm2T S b hs.1.1 n]; rfl
    KemShCr P (shcrAdvOf w R0 (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)) =
      KemShCr P (shcrAdvOf w (clampShcrTransducer capAddr R0 hR) (keyIndGame S) A.1.run b.q_total
        (primQueryBudget S b)) := by
  intro capAddr R0 hR
  let h := KiShcrWidthHyps.ofUnboundedSide hs hb
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hn_io : n ≤ keyIndNIO n := keyIndNIO_ge_n n
  have hAGB : AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n A.1.run :=
    keyIndBoundedAdv_advGameBounded A hFit
  let R' := clampShcrTransducer capAddr R0 hR
  let hw0 := kiShcr_hw0 h.hw64
  let P0 := kiShcr_strongPhasesQ_at h hn hn_io
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  have hEqR := headline_shcr_eq_arm2T S b h.hw64 n
  obtain ⟨hDesCD, hDesFin, hDesRes, hDesPre, hDesPost⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨qiI, qiCD, qiFin, qiPre, qiRes, qiPost⟩ := kiShcr_queriesIn_loc S b hw0
  obtain ⟨hHonI, hHonPre, hHonRes, hHonPost⟩ := kiShcr_honestStep32_at_R h hn
  have hTch := kiShcr_touched_at h hn hn_io
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  set implWire : QueryImpl (unifSpec + wireSpec (kiPrJ w hw0)) ProbComp :=
    (primBaseImpl P) ∘ₛ (kiPrWS w hw0).wireIso.impl
  have hNEw : ∀ q, (support (implWire q)).Nonempty := fun q => OracleComp.support_nonempty (implWire q)
  have hHonW : ∀ q a, a ∈ support (implWire (.inr q)) → KiHonPull hw0 q a := fun ⟨g, x⟩ y hy => by
    simp only [implWire, QueryImpl.apply_compose,
      Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl, simulateQ_map,
      primBaseImpl, support_map, Set.mem_image] at hy
    obtain ⟨a', ha', rfl⟩ := hy
    rw [show simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P)
        (query (Sum.inr ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩))) =
        primImpl P ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩) by simp] at ha'
    exact ⟨a', ⟨P, hP, hSpqr, ha'⟩, rfl⟩
  have hSupHon : ∀ {α : Type} (m : OracleComp (unifSpec + wireSpec (kiPrJ w hw0)) α),
      support (simulateQ implWire m) ⊆ supportWhere (KiHonPull hw0) m :=
    fun m => support_simulateQ_subset_supportWhere (KiHonPull hw0) implWire hHonW m
  have hHonPA : ∀ g x y, KiPrimInlTag tightWidths g → KiHonPull hw0 ⟨g, x⟩ y →
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y :=
    fun g x y hg ⟨a', ha', he⟩ => he ▸ kiShcr_honestAns_to_nativeAnsA hw0 g x a' hg ha'
  have hTransEval : ∀ {p : RAMProgram numRegs} {T_p : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool},
      simulateQ (primBaseImpl P) (evalRAMPhase (spec := primSpec) w RAMMacros.none p T_p snap bs) =
        simulateQ implWire (evalRAMPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T_p snap bs) :=
    fun {p T_p snap bs} => by rw [evalRAMPhase_transport (kiPrWS w hw0).wireIso, ← QueryImpl.simulateQ_compose]
  -- Support-characterization helper for any phase of `R0` under `implWire`
  have hSuppR0 : ∀ {p : RAMProgram numRegs} {T_p : ℕ} {snap_o : RAMSnapshot numRegs} {bs : List Bool}
      {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
      (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
      (Rel : List Bool × RAMSnapshot numRegs → β → Prop) {PostRaw : List Bool → Prop},
      QueriesIn (KiPrimInlTag tightWidths) cm →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        p T_p snap_o bs cm ρ m Rel →
      (∀ {out c_end}, some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T_p snap_o bs) →
        (∀ a ∈ c_end.touched, a < capAddr) ∧ PostRaw out) →
      ∀ o ∈ support (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T_p snap_o bs)),
        ∃ out c_o, o = some (out, c_o) ∧ (∀ a ∈ c_o.touched, a < capAddr) ∧ PostRaw out ∧
          ∃ v ∈ supportWhere (KiHonPull hw0) (wireEval cm ρ),
            v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) ∧
            Rel (out, ⟨c_o.data, c_o.touched⟩) (m v) := by
    intro p T_p snap_o bs Γ τ β cm ρ m Rel PostRaw hQin hOK hTc o ho
    have hoW := hSupHon _ ho
    have hGQ : GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y => KiHonPull hw0 ⟨g, x⟩ y ∧ pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y)
        (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1)
        (cm.queries (fun _ => 1) (fun _ => 0)) (wireEval cm ρ) :=
      wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ (compQFit_of_queriesIn _ cm hQin ρ)
    obtain ⟨hoAns, out, c_o, rfl, -, -, v, hvH, hvG, hRel⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun g _ => KiPrimInlTag tightWidths g)
        p T_p (cm.queries (fun _ => 1) (fun _ => 0)) snap_o bs cm ρ m Rel hOK (KiHonPull hw0)
        hHonPA hGQ o hoW
    obtain ⟨hT0, hPR⟩ := hTc hoAns
    exact ⟨out, c_o, rfl, hT0, hPR, v, hvH, hvG, hRel⟩
  -- Helper lifting a `ramRunPhase` `CoupPure` to an `evalRAMPhase` `CoupPure` with right-side support attached
  have hLiftEval : ∀ {p₁ p₂ : RAMProgram numRegs} {T₁ T₂ : ℕ} {s₁ s₂ : RAMSnapshot numRegs} {bs : List Bool}
      {R_run : Option (List Bool × RAMCfg numRegs) → Option (List Bool × RAMCfg numRegs) → Prop}
      {R_out : List Bool × RAMSnapshot numRegs → List Bool × RAMSnapshot numRegs → Prop},
      CoupPure R_run
        (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₁ T₁ s₁ bs))
        (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₂ T₂ s₂ bs)) →
      (∀ o₁ o₂, R_run o₁ o₂ →
        o₂ ∈ support (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₂ T₂ s₂ bs)) →
        ∃ out₁ c₁ out₂ c₂, o₁ = some (out₁, c₁) ∧ o₂ = some (out₂, c₂) ∧
          R_out (out₁, ⟨c₁.data, c₁.touched⟩) (out₂, ⟨c₂.data, c₂.touched⟩)) →
      CoupPure R_out
        (simulateQ (primBaseImpl P) (evalRAMPhase (spec := primSpec) w RAMMacros.none p₁ T₁ s₁ bs))
        (simulateQ (primBaseImpl P) (evalRAMPhase (spec := primSpec) w RAMMacros.none p₂ T₂ s₂ bs)) := by
    intro p₁ p₂ T₁ T₂ s₁ s₂ bs R_run R_out hC hImp
    rw [hTransEval, hTransEval]
    unfold evalRAMPhase; rw [simulateQ_bind, simulateQ_bind]
    obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
    have hC' : CoupPure (fun o₁ o₂ => R_run o₁ o₂ ∧
        o₂ ∈ support (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₂ T₂ s₂ bs)))
        (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₁ T₁ s₁ bs))
        (simulateQ implWire (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₂ T₂ s₂ bs)) :=
      ⟨J, hJ1, hJ2, fun pr hpr => ⟨hJR pr hpr, by rw [← hJ2, support_map]; exact ⟨pr, hpr, rfl⟩⟩⟩
    refine CoupPure.bind hC' fun o₁ o₂ ⟨hR12, ho₂⟩ => ?_
    obtain ⟨out₁, c₁, out₂, c₂, rfl, rfl, hRo⟩ := hImp o₁ o₂ hR12 ho₂
    simp only [simulateQ_pure]; exact CoupPure.pure hRo
  -- Strip `capQ₀` off both `R0` and `R'`
  have hQCap0 : ∀ x₁ x₂ : Bytes × Bytes,
      (BitCodec.encode x₁).length ≤ keyIndNIO n →
      (BitCodec.encode x₂).length ≤ keyIndNIO n →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R0.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) x₁ b.q_total
        R0.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
        (fun q => q.isRight = true) (primQueryBudget S b) := fun x₁ x₂ hx₁ hx₂ =>
    (kiShcrQC_closed S b w n hs hb).queryCaps x₁ x₂ hx₁ hx₂ A.1.run hAGB (keyIndAdvOK_clampBudget A.2)
  have hQCap' : ∀ x₁ x₂ : Bytes × Bytes,
      (BitCodec.encode x₁).length ≤ keyIndNIO n →
      (BitCodec.encode x₂).length ≤ keyIndNIO n →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R'.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) x₁ b.q_total
        R'.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
        (fun q => q.isRight = true) (primQueryBudget S b) := fun x₁ x₂ hx₁ hx₂ =>
    clampShcr_hQCap h hn hn_io x₁ x₂ hx₁ hx₂ A.1.run hAGB
  rw [shcrAdvOf_eq_uncapped_loc hP hSpqr R0 A.1.run hQCap0,
    shcrAdvOf_eq_uncapped_loc hP hSpqr R' A.1.run hQCap']
  -- Transport `R0` to `T_arm` (definitionally `r = numRegs`) so `R0` and `R'` share register count `numRegs`
  set T_arm := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
    (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b h.hw64 n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
  have hAdvR0Eq :
      KemShCr P
        { State := RAMTransducerMid (keyIndSpec S) Bool R0.r
          choosePk := fun pk sk => R0.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) (pk, sk) b.q_total
          findCollision := fun mid ss ct => R0.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
          q_prim := primQueryBudget S b } =
      KemShCr P
        { State := RAMTransducerMid (keyIndSpec S) Bool numRegs
          choosePk := fun pk sk => T_arm.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) (pk, sk) b.q_total
          findCollision := fun mid ss ct => T_arm.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
          q_prim := primQueryBudget S b } := by
    have hCongr : ∀ (R₁ R₂ : TwoStageRAMTransducer), R₁ = R₂ →
        KemShCr P
          { State := RAMTransducerMid (keyIndSpec S) Bool R₁.r
            choosePk := fun pk sk => R₁.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) (pk, sk) b.q_total
            findCollision := fun mid ss ct => R₁.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
            q_prim := primQueryBudget S b } =
        KemShCr P
          { State := RAMTransducerMid (keyIndSpec S) Bool R₂.r
            choosePk := fun pk sk => R₂.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run) (pk, sk) b.q_total
            findCollision := fun mid ss ct => R₂.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) mid (ss, ct) b.q_total
            q_prim := primQueryBudget S b } := fun _ _ hE => by subst hE; rfl
    exact hCongr R0 T_arm hEqR
  rw [hAdvR0Eq]; symm
  -- Direct `CoupPure` between `R'` (clamped) and `T_arm` (unmodified)
  obtain ⟨hPInit, hPCD, hPFin, hPPre, hPRes, hPPost⟩ := clampShcr_proj_eq S b h.hw64 n capAddr
  let MidRel (_ : Bytes) (m_c m_o : RAMTransducerMid (keyIndSpec S) Bool numRegs) : Prop :=
    match m_c, m_o with
    | .done b_c snap_c, .done b_o snap_o =>
        b_c = b_o ∧ SnapAgree capAddr snap_c snap_o ∧ (∀ a ∈ snap_o.touched, a < capAddr) ∧
        ∃ s, P0.InvD b_o snap_o s ∧ P0.ReachD b_o s
    | .paused t_c snap_c k_c, .paused t_o snap_o k_o =>
        ∃ (rem : Fin 2 → ℕ) (qrem : ℕ) (pv : (canonKiShcrHR2 S b w hw0).π.denote)
          (s : (canonKiShcrHR2 S b w hw0).σ.denote),
          t_c = t_o ∧ HEq k_c k_o ∧ qrem ≤ b.q_total ∧
          (∀ a, AdvGameBounded (shcrWire (keyIndGame S)).game qrem rem n (k_o a)) ∧
          SnapAgree capAddr snap_c snap_o ∧ (∀ a ∈ snap_o.touched, a < capAddr) ∧
          P0.InvP rem t_o snap_o pv s ∧ P0.ReachP rem t_o pv s ∧
          KiPauseHon32R hw0 pv ∧ KiStHon32R hw0 s ∧ hybridShcrAnsBudget S t_o = 2 ^ 15
    | _, _ => False
  have hCoupCongr : ∀ {α β : Type} {Rel : α → β → Prop} {p₁ p₂ : ProbComp α} {q₁ q₂ : ProbComp β},
      p₁ = p₂ → q₁ = q₂ → CoupPure Rel p₂ q₂ → CoupPure Rel p₁ q₁ := by
    rintro _ _ _ _ _ _ _ rfl rfl hC; exact hC
  refine kemShCr_eq_of_primBaseImpl_coup P _ _ MidRel ?_ ?_
  · -- Stage 1 coupling: `R'.eval1` vs `T_arm.eval1`
    intro pk sk hks
    refine hCoupCongr
      (congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _))
      (congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _)) ?_
    have hx₁ : ((shcrWire (keyIndGame S)).cIn₁.encode (pk, sk)).length ≤ keyIndNIO n :=
      le_trans (shcrIn1_len_of_keygen hP hks).2 (by unfold keyIndNIO; omega)
    have hStage1Loop : ∀ (oa1 : OracleComp (unifSpec + keyIndSpec S) Bool) {qrem f1 : ℕ}
        (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs) (s : (canonKiShcrHR2 S b w hw0).σ.denote),
        qrem ≤ f1 → qrem ≤ b.q_total →
        AdvGameBounded (shcrWire (keyIndGame S)).game qrem rem n oa1 →
        SnapAgree capAddr snap_c snap_o → (∀ a ∈ snap_o.touched, a < capAddr) →
        P0.Inv₁ f1 rem snap_o s → P0.Reach₁ f1 rem s → KiStHon32R hw0 s →
        CoupPure (fun x y => x.1 = y.1 ∧ MidRel x.1 x.2 y.2)
          (simulateQ (primBaseImpl P) (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
            (clampPhase capAddr true false T_arm.handlePreP)
            (fun t => stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t + 40)
            T_arm.chDoneP T_arm.tCD
            (keyIndGame S) (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut oa1 f1 snap_c))
          (simulateQ (primBaseImpl P) (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
            T_arm.handlePreP (stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S)) T_arm.chDoneP T_arm.tCD
            (keyIndGame S) (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut oa1 f1 snap_o)) := by
      intro oa1
      induction oa1 using OracleComp.inductionOn with
      | pure b1 =>
          intro qrem f1 rem snap_c snap_o s _ _ _ hAg hTo hI hRc _
          simp only [runRAMStage1Loop, OracleComp.construct_pure, simulateQ_bind, simulateQ_pure]
          have hRaw := hSuppR0 _ _ _ _ qiCD (P0.cd f1 rem snap_o s hI hRc b1)
            (fun ho => hTch.2.1 f1 rem snap_o s hI hRc hTo b1 ho)
          have hStep := hLiftEval
            (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree capAddr pr_c.2 pr_o.2 ∧
              (∀ a ∈ pr_o.2.touched, a < capAddr) ∧ ∃ s1, P0.InvD b1 pr_o.2 s1 ∧ P0.ReachD b1 s1)
            (plainPhase_agree_coup implWire hNEw T_arm.chDoneP _ h.hw64 hCapPos hDesCD hAg
              (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩))
            (fun o₁ o₂ ⟨out, c_c, c_o, h1, h2, _, _, hAg'⟩ ho₂ => by
              obtain ⟨out₂, c₂, hEq, hTc, -, v, -, hvG, hRel⟩ := hRaw o₂ ho₂
              rw [h2] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
              exact ⟨out, c_c, out, c_o, h1, h2, rfl, hAg', hTc, s, hRel.2, P0.reachCD f1 rem s b1 hRc v hvG⟩)
          refine CoupPure.bind hStep fun pr_c pr_o ⟨hOutEq, hAg', hTc, s1, hID, hRD⟩ => ?_
          rw [hOutEq]; exact CoupPure.pure ⟨rfl, rfl, hAg', hTc, s1, hID, hRD⟩
      | query_bind q mx ih =>
          intro qrem f1 rem snap_c snap_o s hLe hLeTot hB hAg hTo hI hRc hsH
          rcases q with u | t
          · simp only [runRAMStage1Loop, OracleComp.construct_query_bind, simulateQ_bind, primBaseImpl]
            refine CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, _⟩ => ?_
            exact ih v rem snap_c snap_o s hLe hLeTot (advGameBounded_inl hB v) hAg hTo hI hRc hsH
          · rcases qrem with _ | qrem'
            · exact (advGameBounded_inr_pos hB).elim
            · rcases f1 with _ | f1'
              · omega
              · set kk : Fin 2 := keyIndQueryKind t
                have hk : (keyIndGame S).kind t = kk.val := rfl
                obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB
                simp only [runRAMStage1Loop, OracleComp.construct_query_bind, simulateQ_bind]
                have hRaw := hSuppR0 _ _ _ _ qiPre (P0.pre f1' rem snap_o s t kk hk hrem hq hI hRc)
                  (fun ho => hTch.2.2.2.1 f1' rem snap_o s t kk hk hrem hq hI hRc hTo ho)
                have hStep := hLiftEval
                  (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree capAddr pr_c.2 pr_o.2 ∧
                    (∀ a ∈ pr_o.2.touched, a < capAddr) ∧
                    ∃ v, Computational.Proofs.WordRAM.Compile.TwoStage.PreRel
                        (canonKiShcrHR2 S b w hw0) t (keyIndGame S) (shcrWire (keyIndGame S)).cCh
                        (P0.Inv₁ f1' (Function.update rem kk (rem kk - 1)))
                        (P0.InvP (Function.update rem kk (rem kk - 1)) t) pr_o v ∧
                      (match v with
                      | .inl (_, s') => P0.Reach₁ f1' (Function.update rem kk (rem kk - 1)) s'
                      | .inr (_, pv, s') => P0.ReachP (Function.update rem kk (rem kk - 1)) t pv s') ∧
                      (match v with
                      | .inl (r, s') =>
                          (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 s'
                      | .inr (_, pv, s') =>
                          KiPauseHon32R hw0 pv ∧ KiStHon32R hw0 s' ∧ hybridShcrAnsBudget S t = 2 ^ 15))
                  (clampPhase_agree_coup_query implWire hNEw (isPre := true)
                    (T := stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t)
                    T_arm.handlePreP t h.hw64 hCapFit hCapPos hDesPre hAg
                    (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩))
                  (fun o₁ o₂ ⟨out', c_end', out, c_h, h1, h2, hC⟩ ho₂ => by
                    obtain ⟨out₂, c₂, hEq, hTc, hPR, v, hvH, hvG, hRel⟩ := hRaw o₂ ho₂
                    rw [h2] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
                    have h32 := hHonPre s t hq hsH v hvH hvG
                    have hRch := P0.reachPre f1' rem s t kk hk hrem hq hRc v hvG
                    have hOutEq : out' = out := by
                      rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
                      · obtain ⟨resp, rfl, hDec, -⟩ := hRel
                        have hLen : resp.length ≤ hybridShcrAnsBudget S t := by
                          have hPR' : resp = BitCodec.encode ((keyIndGame S).decR t resp) := hPR
                          rw [hPR', hDec]; exact h32.1
                        exact hC.2.2.2.1 (by simp only [List.length_cons, ↓reduceIte]; omega)
                      · obtain ⟨chBits, rfl, -, -⟩ := hRel
                        have hPostPre := hC.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre; exact hPostPre
                    exact ⟨out', c_end', out, c_h, h1, h2, hOutEq, hC.2.2.1, hTc, v, hRel, hRch, h32⟩)
                refine CoupPure.bind hStep fun pr_c pr_o ⟨hOutEq, hAg', hTc, v, hRel, hRch, h32⟩ => ?_
                rw [hOutEq]
                rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
                · obtain ⟨resp, hEqR', -, hInv1⟩ := hRel
                  rw [hEqR']
                  exact ih ((keyIndGame S).decR t resp) _ pr_c.2 pr_o.2 s'
                    (by omega) (by omega) (hB' _) hAg' hTc hInv1 hRch h32.2
                · obtain ⟨chBits, hEqR', -, hInvP⟩ := hRel
                  rw [hEqR']; simp only [simulateQ_pure]
                  exact CoupPure.pure ⟨rfl, Function.update rem kk (rem kk - 1), qrem', pv, s',
                    rfl, HEq.rfl, by omega, hB', hAg', hTc, hInvP, hRch, h32.1, h32.2.1, h32.2.2⟩
    dsimp only [TwoStageRAMTransducer.eval1Kernel]
    refine hCoupCongr (simulateQ_bind _ _ _) (simulateQ_bind _ _ _) ?_
    have hInitEq : simulateQ (primBaseImpl P) (evalRAMPhase (spec := primSpec) w RAMMacros.none R'.initP R'.tInit
        (RAMSnapshot.empty R'.r) ((shcrWire (keyIndGame S)).cIn₁.encode (pk, sk))) =
        simulateQ (primBaseImpl P) (evalRAMPhase (spec := primSpec) w RAMMacros.none T_arm.initP T_arm.tInit
        (RAMSnapshot.empty T_arm.r) ((shcrWire (keyIndGame S)).cIn₁.encode (pk, sk))) :=
      congrArg (simulateQ (primBaseImpl P))
        (congrArg₂ (fun p t => evalRAMPhase (spec := primSpec) w RAMMacros.none p t
          (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode (pk, sk))) hPInit.1 hPInit.2)
    have hRawI := hSuppR0 _ _ _ _ qiI (P0.init (pk, sk) hx₁)
      (fun ho => ⟨hTch.1 (pk, sk) hx₁ ho, trivial⟩)
    refine CoupPure.bind (hCoupCongr hInitEq rfl (coupPure_refl_mem _))
      fun (pr₀ : List Bool × RAMSnapshot numRegs) (pr₁ : List Bool × RAMSnapshot numRegs) ⟨hPrEq, hpr₀⟩ => ?_
    subst hPrEq
    have hpr₀' : pr₀ ∈ support (simulateQ implWire (evalRAMPhase (spec := wireSpec (kiPrJ w hw0)) (r := numRegs)
        w RAMMacros.none T_arm.initP T_arm.tInit (RAMSnapshot.empty numRegs)
        ((shcrWire (keyIndGame S)).cIn₁.encode (pk, sk)))) :=
      (hTransEval (p := T_arm.initP) (T_p := T_arm.tInit)
        (snap := RAMSnapshot.empty numRegs)
        (bs := (shcrWire (keyIndGame S)).cIn₁.encode (pk, sk))) ▸ hpr₀
    obtain ⟨o0, ho0, hpr0'⟩ := evalRAMPhase_mem_support_elim (r := numRegs) implWire T_arm.initP
      (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode (pk, sk)) pr₀ hpr₀'
    obtain ⟨out0, c0, rfl, hT0, -, v0, hv0H, hv0G, hRel0⟩ := hRawI o0 ho0
    subst hpr0'
    have hL1Congr : ∀ {p1 p2 : RAMProgram numRegs} {f1 f2 : KeyIndQuery S → ℕ}
        {q1 q2 : RAMProgram numRegs} {t1 t2 : ℕ},
        p1 = p2 → f1 = f2 → q1 = q2 → t1 = t2 →
        runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none p1 f1 q1 t1
          (keyIndGame S) (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
          A.1.run b.q_total ⟨c0.data, c0.touched⟩ =
        runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none p2 f2 q2 t2
          (keyIndGame S) (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
          A.1.run b.q_total ⟨c0.data, c0.touched⟩ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
    have hL1Eq := hL1Congr hPPre.1 (funext hPPre.2) hPCD.1 hPCD.2
    exact hCoupCongr (congrArg (simulateQ (primBaseImpl P)) hL1Eq) rfl
      (hStage1Loop A.1.run (keyIndKindCounts b) ⟨c0.data, c0.touched⟩ ⟨c0.data, c0.touched⟩ v0.2
        le_rfl le_rfl hAGB (snapAgree_refl hT0) hT0 hRel0.2 (P0.reachInit (pk, sk) hx₁ v0 hv0G)
        (hHonI (pk, sk) v0 hv0G))
  · -- Stage 2 equality via `CoupPure.eq`: `R'.eval2` = `T_arm.eval2`
    intro pk sk pk' st_c st_o r ss ct _ _ hMid _ hEnc
    have hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode (ss, ct)).length ≤ keyIndNIO n :=
      le_trans (shcrIn2_len_of_encaps hP hEnc).2 (by unfold keyIndNIO; omega)
    refine (congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _)).trans
      ((CoupPure.eq ?_).trans (congrArg (simulateQ (primBaseImpl P)) (simulateQ_unifBridge _)).symm)
    cases st_c with
    | done b_c snap_c =>
        cases st_o with
        | paused _ _ _ => exact hMid.elim
        | done b_o snap_o =>
            obtain ⟨rfl, hAg, hTo, s, hID, hRD⟩ := hMid
            dsimp only [TwoStageRAMTransducer.eval2Kernel]
            rw [hPFin.1, hPFin.2, simulateQ_bind, simulateQ_bind]
            have hRaw := hSuppR0 _ _ _ _ qiFin (P0.done b_c snap_o s hID hRD (ss, ct) hx₂)
              (fun ho => hTch.2.2.1 b_c snap_o s hID hRD hTo (ss, ct) hx₂ ho)
            have hStep := hLiftEval
              (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1)
              (plainPhase_agree_coup implWire hNEw T_arm.finishP _ h.hw64 hCapPos hDesFin hAg
                (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩))
              (fun o₁ o₂ ⟨out, c_c, c_o, h1, h2, _⟩ _ => ⟨out, c_c, out, c_o, h1, h2, rfl⟩)
            refine CoupPure.bind hStep fun pr_c pr_o hEqOut => ?_
            simp only [simulateQ_pure]; rw [hEqOut]; exact CoupPure.pure rfl
    | paused t_c snap_c k_c =>
        cases st_o with
        | done _ _ => exact hMid.elim
        | paused t_o snap_o k_o =>
            obtain ⟨rem, qrem, pv, s, rfl, hKeq, hQle, hBk, hAg, hTo, hIP, hRP, hpH, hsH, hBud⟩ := hMid
            cases hKeq
            have hPostLoop : ∀ (oa2 : OracleComp (unifSpec + keyIndSpec S) Bool) {qr f2 : ℕ}
                (rm : Fin 2 → ℕ) (sc so : RAMSnapshot numRegs) (st : (canonKiShcrHR2 S b w hw0).σ.denote),
                qr ≤ f2 →
                AdvGameBounded (shcrWire (keyIndGame S)).game qr rm n oa2 →
                SnapAgree capAddr sc so → (∀ a ∈ so.touched, a < capAddr) →
                P0.Inv₂ (ss, ct) f2 rm so st → P0.Reach₂ (ss, ct) f2 rm st → KiStHon32R hw0 st →
                CoupPure (fun x y => x.1 = y.1 ∧ SnapAgree capAddr x.2 y.2 ∧
                    (∀ a ∈ y.2.touched, a < capAddr) ∧
                    ∃ k' rm' s', P0.Inv₂ (ss, ct) k' rm' y.2 s' ∧ P0.Reach₂ (ss, ct) k' rm' s')
                  (simulateQ (primBaseImpl P) (runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none
                    (clampPhase capAddr false false T_arm.handlePostP)
                    (fun t => stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t + 40) (keyIndGame S)
                    (shcrWire (keyIndGame S)).cAOut oa2 f2 sc))
                  (simulateQ (primBaseImpl P) (runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none
                    T_arm.handlePostP (stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S)) (keyIndGame S)
                    (shcrWire (keyIndGame S)).cAOut oa2 f2 so)) := by
              intro oa2
              induction oa2 using OracleComp.inductionOn with
              | pure b2 =>
                  intro qr f2 rm sc so st _ _ hAg2 hTo2 hI2 hRc2 _
                  simp only [runRAMHandleLoop, OracleComp.construct_pure, simulateQ_pure]
                  exact CoupPure.pure ⟨rfl, hAg2, hTo2, f2, rm, st, hI2, hRc2⟩
              | query_bind q mx ih =>
                  intro qr f2 rm sc so st hLe2 hB2 hAg2 hTo2 hI2 hRc2 hsH2
                  rcases q with u | t
                  · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind, primBaseImpl]
                    refine CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, _⟩ => ?_
                    exact ih v rm sc so st hLe2 (advGameBounded_inl hB2 v) hAg2 hTo2 hI2 hRc2 hsH2
                  · rcases qr with _ | qr'
                    · exact (advGameBounded_inr_pos hB2).elim
                    · rcases f2 with _ | f2'
                      · omega
                      · set kk : Fin 2 := keyIndQueryKind t
                        have hk : (keyIndGame S).kind t = kk.val := rfl
                        obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB2
                        simp only [runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind]
                        have hRaw := hSuppR0 _ _ _ _ qiPost (P0.post (ss, ct) f2' rm so st t kk hk hrem hq hI2 hRc2)
                          (fun ho => hTch.2.2.2.2.2.2 (ss, ct) f2' rm so st t kk hk hrem hq hI2 hRc2 hTo2 ho)
                        have hStep := hLiftEval
                          (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree capAddr pr_c.2 pr_o.2 ∧
                            (∀ a ∈ pr_o.2.touched, a < capAddr) ∧
                            ∃ s', P0.Inv₂ (ss, ct) f2' (Function.update rm kk (rm kk - 1)) pr_o.2 s' ∧
                              P0.Reach₂ (ss, ct) f2' (Function.update rm kk (rm kk - 1)) s' ∧ KiStHon32R hw0 s')
                          (clampPhase_agree_coup_query implWire hNEw (isPre := false)
                            (T := stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t)
                            T_arm.handlePostP t h.hw64 hCapFit hCapPos hDesPost hAg2
                            (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩))
                          (fun o₁ o₂ ⟨out', c_end', out, c_h, h1, h2, hC⟩ ho₂ => by
                            obtain ⟨out₂, c₂, hEq, hTc, hPR, v, hvH, hvG, hRel⟩ := hRaw o₂ ho₂
                            rw [h2] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
                            have h32 := hHonPost st t hq hsH2 v hvH hvG
                            have hOutEq : out' = out := hC.2.2.2.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hPR, hRel.1]; exact h32.1)
                            exact ⟨out', c_end', out, c_h, h1, h2, hOutEq, hC.2.2.1, hTc, v.2, hRel.2,
                              P0.reachPost (ss, ct) f2' rm st t kk hk hrem hq hRc2 v hvG, h32.2⟩)
                        refine CoupPure.bind hStep fun pr_c pr_o ⟨hOutEq, hAg', hTc, s', hI', hRc', hsH'⟩ => ?_
                        rw [hOutEq]
                        exact ih _ _ pr_c.2 pr_o.2 s' (by omega) (hB' _) hAg' hTc hI' hRc' hsH'
            dsimp only [TwoStageRAMTransducer.eval2Kernel]
            simp only [simulateQ_bind]
            rw [hPRes.1, hPRes.2]
            have hRawRes := hSuppR0 _ _ _ _ qiRes (P0.res rem t_c snap_o pv s hIP hRP (ss, ct) hx₂)
              (fun ho => hTch.2.2.2.2.1 rem t_c snap_o pv s hIP hRP hTo (ss, ct) hx₂ ho)
            have hStepRes := hLiftEval
              (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree capAddr pr_c.2 pr_o.2 ∧
                (∀ a ∈ pr_o.2.touched, a < capAddr) ∧
                ∃ s1, P0.Inv₂ (ss, ct) b.q_total rem pr_o.2 s1 ∧ P0.Reach₂ (ss, ct) b.q_total rem s1 ∧
                  KiStHon32R hw0 s1)
              (clampPhase_agree_coup_resume implWire hNEw (T := T_arm.tRes)
                T_arm.resumeP _ h.hw64 hCapFit hCapPos hDesRes hAg
                (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRawRes o ho; exact ⟨out, c_o, hEq, hTc⟩))
              (fun o₁ o₂ ⟨out', c_end', out, c_h, h1, h2, hC⟩ ho₂ => by
                obtain ⟨out₂, c₂, hEq, hTc, hPR, v, hvH, hvG, hRel⟩ := hRawRes o₂ ho₂
                rw [h2] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
                have h32 := hHonRes pv s t_c (ss, ct) hsH hpH hBud v hvH hvG
                have hOutEq : out' = out := hC.2.2.2.1 (by rw [hPR, hRel.1, ← hBud]; exact h32.1)
                exact ⟨out', c_end', out, c_h, h1, h2, hOutEq, hC.2.2.1, hTc, v.2, hRel.2,
                  P0.reachRes rem t_c pv s hRP (ss, ct) hx₂ v hvG, h32.2⟩)
            refine CoupPure.bind hStepRes fun pr_c pr_o ⟨hOutEq, hAg1, hTc1, s1, hI1, hRc1, hsH1⟩ => ?_
            rw [hOutEq]
            have hPostCongr : ∀ {p1 p2 : RAMProgram numRegs} {f1 f2 : KeyIndQuery S → ℕ},
                p1 = p2 → f1 = f2 →
                runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none p1 f1 (keyIndGame S)
                  (shcrWire (keyIndGame S)).cAOut (k_c ((keyIndGame S).decR t_c pr_o.1)) b.q_total pr_c.2 =
                runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none p2 f2 (keyIndGame S)
                  (shcrWire (keyIndGame S)).cAOut (k_c ((keyIndGame S).decR t_c pr_o.1)) b.q_total pr_c.2 := by
              rintro _ _ _ _ rfl rfl; rfl
            have hPostEq := hPostCongr hPPost.1 (funext hPPost.2)
            refine CoupPure.bind
              (hCoupCongr (congrArg (simulateQ (primBaseImpl P)) hPostEq) rfl
                (hPostLoop (k_c ((keyIndGame S).decR t_c pr_o.1)) rem pr_c.2 pr_o.2 s1
                  hQle (hBk _) hAg1 hTc1 hI1 hRc1 hsH1))
              fun f_c f_o ⟨hBEq, hAg2, hTc2, k', rm', s', hI2, hRc2⟩ => ?_
            rw [hBEq, hPFin.1, hPFin.2]
            have hRawFin := hSuppR0 _ _ _ _ qiFin (P0.postFin (ss, ct) k' rm' f_o.2 s' hI2 hRc2 f_o.1)
              (fun ho => hTch.2.2.2.2.2.1 (ss, ct) k' rm' f_o.2 s' hI2 hRc2 hTc2 f_o.1 ho)
            have hStepFin := hLiftEval
              (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1)
              (plainPhase_agree_coup implWire hNEw T_arm.finishP _ h.hw64 hCapPos hDesFin hAg2
                (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRawFin o ho; exact ⟨out, c_o, hEq, hTc⟩))
              (fun o₁ o₂ ⟨out, c_c, c_o, h1, h2, _⟩ _ => ⟨out, c_c, out, c_o, h1, h2, rfl⟩)
            refine CoupPure.bind hStepFin fun out_c out_o hEqO => ?_
            simp only [simulateQ_pure]; rw [hEqO]; exact CoupPure.pure rfl

/-! ## §7. Tight `2 ^ 27` Hybrid `shcr` Native Linker (`hybrid_shcr_link_tight`) -/

/-- **Tight `2 ^ 27` hybrid `shcr` native linker** at `ansA := hybridShcrAnsBudget S`,
`nIO := keyIndNIO n`, with `0 B` diff across `Computational/Proofs/WordRAM/Link/**`. -/
theorem hybrid_shcr_link_tight
    {S : Setup} {P : Primitives} {b : QueryBudget} {w n T_A D_A : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinBudget (keyIndSpec S) w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    let R_shcr := (canonKeyIndHeadlineRedsT S b w n).shcr
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
      KemShCrNativeRAMWithin w (2 * pqxdhTimeH S b b.q_ro T_A (keyIndNIO n))
        (pqxdhDescH (2 ^ 27) D_A) shcrNat ∧
      KemShCr P (shcrAdvOf w R_shcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)) ≤
        KemShCr P shcrNat := by
  intro R_shcr
  let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
  let R0 := (canonKeyIndHeadlineReds S b w n).shcr
  have hR0T : R_shcr = R0 := canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n
  have hR : R0.r = numRegs := by
    dsimp only [R0]; rw [headline_shcr_eq_arm2T S b hs.1.1 n]; rfl
  let R' := clampShcrTransducer capAddr R0 hR
  let h := KiShcrWidthHyps.ofUnboundedSide hs hb
  have hn_io : n ≤ keyIndNIO n := keyIndNIO_ge_n n
  have hCapLt192 : capAddr < 2 ^ 192 :=
    lt_of_lt_of_le (canonSpace_lt_two_pow_w_of_ramWidthOK h.widthOK) (Nat.pow_le_pow_right (by decide) hs.1.2)
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, hFit⟩ := hA
  have hRunA := hRunA0 () (by decide)
  have hPLen : p_A.length < 2 ^ w := p_length_lt_pow_of_bits p_A hDA (by omega)
  let dAnsBits := BitCodec.encode KeyIndResponse.noneResp
  let dCh : Bytes := []; let dOut : Bytes := []
  let T_H := pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)
  let P_lk := mkPrimLink2Params w n (keyIndNIO n) b.q_total (primQueryBudget S b)
    dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut)
  let T_unif := pqCanonTUnif S b (keyIndNIO n) + 80 * (b.q_total + 1)
  let T_split := pqCanonTSplit S b b.q_ro (keyIndNIO n) + 80 * (b.q_total + 1)
  have hF0 := ki_shcr_fuels_ok S b hs (canonKeyIndSplitNums S b) (canonKeyIndSplitOK S b).shcr
  have hEqR : R0 = (keyIndPqMFRedsOf S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).shcr :=
    congrArg (·.shcr) (canonKeyIndHeadlineReds_of_ge64 S b hs.1.1 n)
  have hF : R0.tPre ≤ pqCanonTUnif S b (keyIndNIO n) ∧
      R0.tPost ≤ pqCanonTUnif S b (keyIndNIO n) ∧
      R0.tInit + R0.tCD + R0.tRes + R0.tFin + b.q_total * max R0.tPre R0.tPost ≤
        pqCanonTUnif S b (keyIndNIO n) ∧
      (R0.tPreK.length = 2 ∧ R0.tPostK.length = 2 ∧
        R0.tInit + R0.tCD + R0.tRes + R0.tFin +
          ∑ k : Fin 2, keyIndKindCounts b k *
            (max (R0.tPreK.getD k.val 0) (R0.tPostK.getD k.val 0) + ramKindIO w n) ≤
          pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
    rw [hEqR]; exact hF0
  have hTotUnif : R'.tInit + R'.tCD + R'.tRes + R'.tFin + b.q_total * max R'.tPre R'.tPost ≤ T_unif := by
    dsimp only [R', clampShcrTransducer, T_unif]
    have hMx : max (R0.tPre + 40) (R0.tPost + 40) = max R0.tPre R0.tPost + 40 := by omega
    rw [hMx, Nat.mul_add]
    have := hF.2.2.1; omega
  have hKind2 : R'.tPreK.length = 2 ∧ R'.tPostK.length = 2 ∧
      R'.tInit + R'.tCD + R'.tRes + R'.tFin +
        ∑ k : Fin 2, keyIndKindCounts b k *
          (max (R'.tPreK.getD k.val 0) (R'.tPostK.getD k.val 0) + ramKindIO w n) ≤ T_split := by
    obtain ⟨hL1, hL2, hSum0⟩ := hF.2.2.2
    refine ⟨by simp [R', clampShcrTransducer, hL1], by simp [R', clampShcrTransducer, hL2], ?_⟩
    dsimp only [R', clampShcrTransducer, T_split]
    have hGet : ∀ (l : List ℕ) (k : ℕ), k < l.length →
        (l.map (· + 40)).getD k 0 = l.getD k 0 + 40 := fun l k hk => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hSumEq :
        ∑ k : Fin 2, keyIndKindCounts b k *
          (max ((R0.tPreK.map (· + 40)).getD k.val 0) ((R0.tPostK.map (· + 40)).getD k.val 0) + ramKindIO w n) =
        (∑ k : Fin 2, keyIndKindCounts b k *
          (max (R0.tPreK.getD k.val 0) (R0.tPostK.getD k.val 0) + ramKindIO w n)) +
          40 * (keyIndKindCounts b 0 + keyIndKindCounts b 1) := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      rw [hGet R0.tPreK 0 (by omega), hGet R0.tPostK 0 (by omega),
          hGet R0.tPreK 1 (by omega), hGet R0.tPostK 1 (by omega)]
      have h0 : max (R0.tPreK.getD 0 0 + 40) (R0.tPostK.getD 0 0 + 40) =
          max (R0.tPreK.getD 0 0) (R0.tPostK.getD 0 0) + 40 := by omega
      have h1 : max (R0.tPreK.getD 1 0 + 40) (R0.tPostK.getD 1 0 + 40) =
          max (R0.tPreK.getD 1 0) (R0.tPostK.getD 1 0) + 40 := by omega
      rw [h0, h1]; ring
    rw [hSumEq]
    have hc0 : keyIndKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
    have hc1 : keyIndKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
    omega
  have hCapLeS : capAddr + 1 ≤ min T_unif T_split + keyIndNIO n + 2 := by
    dsimp only [capAddr, T_unif, T_split]; unfold canonSpace
    generalize pqCanonTUnif S b (keyIndNIO n) = u
    generalize pqCanonTSplit S b b.q_ro (keyIndNIO n) = sp
    generalize keyIndNIO n = nio
    omega
  have hdAns8 : dAnsBits.length ≤ 8 := by
    dsimp only [dAnsBits]; rw [encode_keyIndNoneResp]; decide
  have hEncPos : ∀ t : KeyIndQuery S, 1 ≤ (BitCodec.encode t).length := fun t => by
    cases t <;> (simp only [BitCodec.encode, SignalPqxdh.NativeCodecs.enc,
      List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ := shcr_exec_thm_at S hP hSpqr dAnsBits (hybridShcrAnsBudget S)
    (R := R') (advOK := KeyIndAdvOK S b)
    (lawful_keyIndQuery S) hEncPos (fun _ _ => rfl) rfl (fun t => (keyIndQueryKind t).isLt)
    ⟨fun _ => .noneResp, fun _ => rfl⟩
    (hybridShcrAnsBudget_le_n hs.2.1)
    (fun t => by rw [show dAnsBits.length = 2 by dsimp [dAnsBits]; rw [encode_keyIndNoneResp]; rfl]; exact two_le_hybridShcrAnsBudget S t)
    hs.1 hs.2.1 hs.2.2.1 le_rfl (Nat.le_add_right b.q_ro b.q_roRoot) hOK hPLen hdAns8
    ⟨hRunA.1, hRunA.2.1, hRunA.2.2, keyIndBoundedAdv_advGameBounded A hFit, A.2,
      fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1, hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2⟩⟩
    (pqCanonTUnif_shift_le_ramTime S b b.q_ro (by have := hs.2.1; change 2 ^ 16 ≤ n at this; omega))
    (pqCanonTSplit_shift_le_ramTimeSplit S b b.q_ro (by have := hs.2.1; change 2 ^ 16 ≤ n at this; omega) le_rfl le_rfl)
    (by
      change R0.tPre + 40 ≤ pqCanonTUnif S b (keyIndNIO n) + 80 * (b.q_total + 1)
      have := hF.1; omega)
    hTotUnif hKind2
    (clampShcr_chainHaltsAt h hs.2.2.1 hn_io (min T_unif T_split + keyIndNIO n + 2) hCapLeS)
    (clampShcr_honestRespAt h hs.2.2.1 hn_io)
    (fun x₁ x₂ hx₁ hx₂ oa' hBnd _ => clampShcr_hQCap h hs.2.2.1 hn_io x₁ x₂ hx₁ hx₂ oa' hBnd)
  have hRaw' : RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0 R' := by
    have hCongrC : ∀ {R₁ R₂ : TwoStageRAMTransducer} (hEq : R₁ = R₂) (h1 : R₁.r = numRegs) (h2 : R₂.r = numRegs),
        clampShcrTransducer capAddr R₁ h1 = clampShcrTransducer capAddr R₂ h2 := fun hEq _ _ => by subst hEq; rfl
    dsimp only [R']
    rw [← hCongrC hR0T (by dsimp only [R_shcr]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]; rfl) hR]
    exact clampShcr_rawStats2 hs hCapLt192
  have hDesc : ramProgramBits (linkProg1 P_lk R' p_A) + ramProgramBits (linkProg2 P_lk R' p_A) +
      (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ pqxdhDescH (2 ^ 27) D_A :=
    mkPrimLink2Params_desc_le_tight_local (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc1 := 20) (K_pc2 := 20)
      hRaw' (by decide) natFieldBits_two_pow_20_le (by decide) (by decide) (by decide) (by decide) (by decide)
      hs.1 hs.2.2.1 (Nat.le_max_left _ _) hOK hDA hBitsA
      ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩
  refine ⟨mkShcrNat P_lk R' p_A T_H (primQueryBudget S b),
    ⟨mkShcrNat_bounded w n (keyIndNIO n) b.q_total (primQueryBudget S b) (by have := hs.1.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R' p_A T_H, le_rfl⟩,
    ⟨linkChooseW P_lk R' p_A dCh T_H, linkFindW P_lk R' p_A dOut T_H,
      ⟨_root_.Computational.Proofs.WordRAM.Link.NativePhaseReloc.linkRegs R'.r (r_A + 2),
        linkProg1 P_lk R' p_A, linkProg2 P_lk R' p_A, dCh, dOut, id, T_H, T_H, Sp, by omega, hDesc,
        fun x₁ hx₁ => ⟨hHalts x₁ hx₁, by
          unfold eqOnAnsAt; dsimp only [mkShcrNat, linkChooseW, P_lk, mkPrimLink2Params]
          rw [Functor.map_map]; rfl⟩,
        fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  rw [hR0T, clampShcr_kemShCr_eq hP hSpqr hs hb A hFit]
  exact hAdvLe

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampResp
