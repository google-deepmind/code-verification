/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.LeafCostBounds -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1 -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.CliPqAdapterDefs
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Proofs.LegacySpec.Session.StatementSession  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.E2E.Dsl.TablesHonest -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SM.GameCosted

/-!
# Costed Binary-Harness to Model-State Adapter

Constructs the `ReductionDsl.CostedReduction` adapters `cliToModelAdapterProg` (list-backed) and
`cliToModelAdapterProgTbl` (`Ty.tbl`-backed) over `e2eAdapterOps`, `e2eBhAdapterCodec`, and
`e2eBhAdapterIface`. Establishes concrete step-cost, syntax-size, and query-count bounds,
per-instance `IsQueryBoundP` transfer, and exact experiment equivalence with `L_bh`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Computational.Proofs.E2E.Dsl.CliAdapterCosted

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Expr Comp Ops Samplers Iface GameCodec
  CostedReduction handlerImpl OpsSizeHonest SampSizeHonest bits)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoGames.LibsignalSession (PublicKey IdentityKey Crypto GhostState)
open CryptoVerification.LibsignalSession (CostedFits GRedBounded)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (Bytes BinState RecordExtras BHDRCtlQuery bhDrCtlSpec BHAdapterInstMeta
  ModelDriverBase BHE2EDrvState BHE2ESmResp bhGameSpec bhTargetGameSpec bhInitRegId bhBaseMirror
  bhBaseOpkOk bhDecodePreKeyMsgE bhHdrOfPreKeyMsg bhExpectedPreKeyMsg bhWrapSendOut
  bhBinStateOfParty bhSmDefaultWithSpqr CliGameAdversary cliGameSpec cliGameAdversaryReassoc
  CliGameAdversaryQueryBounded CliGameAdversaryPerInstanceBounded bhIsInstQueryWithSpqr
  BhShallowRed bhFwdU L_bh bhShallowWrapWhisper bhShallowSplitWhisper bhShallowParsePreKey
  bhShallowStepMirrorGuard bhShallowUpdateInstMeta bhShallowBobUpdate bhShallowAliceUpdate
  bhShallowQueryTarget bhShallowAdapterGameStep bhShallowAdapterImpl
  bhClassifyComposed bhClassifyGame
  bhClassifyGameOnly bhClassifyTarget bhClassifyTargetOnly isQueryBoundP_bhAdvRun
  cliE2EDrvImplWith cliE2EExpWithKi CliAdapterState cliAdapterInitState cliAdapterStepImplWith
  simulateQ_cliE2EDrvImplWith_adapter_run wirePrekey wireWhisper shortCiphertext
  allTestedSessionsFresh bhDrvKiQueryOk bhE2EDrvInstClean bhE2EDrvWon bhE2EInstIkACorr
  bhE2EMirror bhE2EStepLocalSm bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhNoOpkRespPromoted
  bhPackSmResp bhUnpackSmResp compositionLocalStart configRefuseEarlyBobCorr oracleImplRM
  paramsIdsWithSpqr sessionSchemeFixedSpk smSchemeCoinLogged)
open Computational.Proofs.LibsignalCli.Oom.Faithful (instLawfulMonadWriterTList)
open CryptoVerification.E2E.Costed (e2eSig PB B PU32 U32 FinT PlainT BV512 BinStT GhostStT
  bundleT bundleV bundleOfV hdrT hdrV hdrOfV sidT sidV sidOfV keyIndQT keyIndQenc keyIndQdec
  keyIndRT keyIndRenc keyIndRdec smQT smQenc smRT smRdec recvResultT recvResultEnc recvResultDec
  partyToBool boolToParty E2EPureOp e2ePureOps e2eAdapterOps E2EAdapterTag e2eSamplers
  e2eAdapterIface e2eAdapterCodec gRedBounded_of_bounds costedFits_iff_fits
  e2eRecordExtras e2eEncodeSessionRecord)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterPureOp eval_adapterPureOp cost_adapterPureOp
  adapterInstMetaT adapterStateTy adapterNoneSmRespExpr adapterCrArm adapterCrArm_cost
  e2eAdapterOps_sizeHonest e2eSamplers_sizeHonest
  bundleOfV_bundleV bundleV_bundleOfV hdrOfV_hdrV hdrV_hdrOfV
  sidOfV_sidV keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc
  recvResultDec_recvResultEnc boolToParty_partyToBool partyToBool_boolToParty)
open Computational.Proofs.E2E.Dsl.LeafCostBounds (e2eAdapterCostBudget bhAdapterCostBudgetHonest
  e2eAdapterCostBudgetPreBlock e2eAdapterCostBudgetUniform12 m0AdapterCostBudget
  adapterPerStepBudget adapterPerStepBudgetPreBlock
  totalCost_le_e2eAdapterCostBudgetPreBlock_of_step totalCost_le_e2eAdapterCostBudget_of_step
  e2eAdapterCostBudgetPreBlock_le_uniform12 e2eAdapterCostBudgetUniform12_le_m0AdapterCostBudget
  fits_bool_two)

/-! ## Codec abbreviations and mirror state -/

open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (
  bhCtlUnStart e2eBhAdapterIface e2eBhAdapterCodec CliToModelAdapterProgHonest cliQuery isEmptyBytesExpr capOkBytesExpr initRegIdExpr packBytesLE pack1568Key4 bundlesTblTy opksTblTy sendsHalfTblTy drvMirrorTblTy cliAdapterTblStateTy prinsTblOfList bundlesTblOfList opksTblOfList sendsOpkTblOfList sendsNoOpkTblOfList drvMirrorTblToV natListLitE byte1ToNatE pack8BytesE pack32PbytesE pack56BytesE pack392BytesE pack1568Key4E tset2E tset3E tset6E stepBaseMirrorTblExpr guardPromoteTblExpr cliBobUpdateStateTblExpr cliAliceUpdateStateTblExpr cliAdapterKiOrCtlArmTbl cliAdapterTrArmTbl cliAdapterChArmTbl cliAdapterDlArmTbl cliAdapterIjArmTbl cliAdapterHandleTbl cliToModelAdapterProgTbl natListLitCost natListLitE_cost natListLitE_size bits_256_pow_8 bits_pow_mul bits_256_pow_56 size_cliToModelAdapterProgTbl_le_reductionSizeBudget)

/-- List-backed `ReductionDsl` mirror type `(prins, (bundles, (opks, sends)))` for `ModelDriverBase S`. -/
@[expose, reducible] def drvMirrorTy (S : SignalPqxdh.Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (.list (.prod (FinT S.N_id) (PB 32)))
    (.prod (.list (.prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568))))
      (.prod
        (.list (.prod (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) (PB 32)))
        (.list (.prod (sidT S) (.prod bundleT hdrT)))))

@[expose, reducible] def cliAdapterStateTy (S : SignalPqxdh.Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  adapterStateTy (drvMirrorTy S ℓ)

abbrev RefAdapterState (S : SignalPqxdh.Setup) : Type :=
  (ℕ → Option (BHAdapterInstMeta S)) × (ℕ → Bool) × ModelDriverBase S

@[expose] def sendEntryToV {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (x : SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput × SignalPqxdh.HandshakeHdr) :
    (Ty.prod (sidT (ℓ := ℓ) S) (.prod bundleT hdrT)).denote :=
  (sidV (ℓ := ℓ) x.1, (bundleV (ℓ := ℓ) x.2.1, hdrV (ℓ := ℓ) x.2.2))

@[expose] def drvMirrorToV {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S) :
    (drvMirrorTy S ℓ).denote :=
  (d.prins, (d.bundles, (d.opks, d.sends.map (sendEntryToV (ℓ := ℓ)))))

@[expose] def instMetaToV {S : SignalPqxdh.Setup} {ℓ : ℕ} (inst : BHAdapterInstMeta S) :
    (adapterInstMetaT (ℓ := ℓ)).denote :=
  ((bhInitRegId inst.sid,
    (BitVec.ofNat 32 inst.u_resp.val,
     (inst.bobRemoteRegId, hdrV (ℓ := ℓ) inst.hdr))),
   inst.bobAccepted)

@[expose] def cliAdapterStateToV {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : RefAdapterState S) :
    (cliAdapterStateTy S ℓ).denote :=
  (fun k => (σ.1 k).map instMetaToV, (σ.2.1, drvMirrorToV σ.2.2))

/-! ## Pure `ReductionDsl` helper expressions -/

section Helpers

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

theorem eval_isEmptyBytesExpr {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ) :
    (isEmptyBytesExpr e).eval ρ = (e.eval ρ).isEmpty := by
  unfold isEmptyBytesExpr
  have aux : ∀ xs : Bytes, decide (xs.length = 0) = xs.isEmpty := fun xs => by cases xs <;> rfl
  exact aux (e.eval ρ)


theorem eval_capOkBytesExpr {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ) :
    (capOkBytesExpr e).eval ρ = decide ((e.eval ρ).length ≤ stdinCapBytes) := by
  unfold capOkBytesExpr
  have aux : ∀ n : ℕ, (!decide (stdinCapBytes < n)) = decide (n ≤ stdinCapBytes) := fun n => by
    by_cases h : n ≤ stdinCapBytes
    · have hnot : ¬ stdinCapBytes < n := Nat.not_lt.mpr h
      simp [h, hnot]
    · have hlt : stdinCapBytes < n := Nat.lt_of_not_ge h
      simp [h, hlt]
  exact aux (e.eval ρ).length

theorem eval_and_capOkBytesExpr_checkShort_none {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ) :
    (Expr.and (capOkBytesExpr e)
      (adapterPureOp .checkShortCiphertext (.pair e .none))).eval ρ =
      (decide ((e.eval ρ).length ≤ stdinCapBytes) && shortCiphertext (e.eval ρ)) := by
  change ((capOkBytesExpr e).eval ρ &&
      (adapterPureOp .checkShortCiphertext (.pair e .none)).eval ρ) = _
  rw [eval_capOkBytesExpr, eval_adapterPureOp]
  dsimp only [Expr.eval, E2EPureOp.eval]
  rw [Bool.and_true]

theorem eval_and_capOkBytesExpr_checkShort_some {Γ : List (Ty (e2eSig ℓ))}
    (e inner : Expr (e2eAdapterOps ℓ decT encT) Γ (B 32)) (ρ : Env Γ) :
    (Expr.and (capOkBytesExpr e)
      (adapterPureOp .checkShortCiphertext (.pair e (.some inner)))).eval ρ =
      (decide ((e.eval ρ).length ≤ stdinCapBytes) &&
        shortCiphertext (e.eval ρ) &&
        decide ((inner.eval ρ).length + 2048 < 2 ^ 32)) := by
  change ((capOkBytesExpr e).eval ρ &&
      (adapterPureOp .checkShortCiphertext (.pair e (.some inner))).eval ρ) = _
  rw [eval_capOkBytesExpr, eval_adapterPureOp]
  dsimp only [Expr.eval, E2EPureOp.eval]
  rw [← Bool.and_assoc]

@[expose] def sidEqExpr {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ .bool :=
  .letE (.pair s₁ s₂)
    (.caseSum (.fst .v0)
      (.caseSum (.snd .v1)
        (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v1) (.fst .v0)))
              (adapterPureOp (.finEq S.N_send_opk) (.pair (.snd .v1) (.snd .v0))))
        (.bool false))
      (.caseSum .v0
        (.caseSum (.snd .v2)
          (.bool false)
          (.caseSum .v0
            (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v2) (.fst .v0)))
                  (adapterPureOp (.finEq S.N_send_no_opk) (.pair (.snd .v2) (.snd .v0))))
            (.bool false)))
        (.caseSum .v0
          (.caseSum (.snd .v3)
            (.bool false)
            (.caseSum .v0
              (.bool false)
              (.caseSum .v0
                (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v3) (.fst .v0)))
                  (.and (adapterPureOp (.finEq S.N_recv)
                          (.pair (.fst (.snd .v3)) (.fst (.snd .v0))))
                        (adapterPureOp (.finEq S.N_opk)
                          (.pair (.snd (.snd .v3)) (.snd (.snd .v0))))))
                (.bool false))))
          (.caseSum (.snd .v3)
            (.bool false)
            (.caseSum .v0
              (.bool false)
              (.caseSum .v0
                (.bool false)
                (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v3) (.fst .v0)))
                  (.and (adapterPureOp (.finEq S.N_recv)
                          (.pair (.fst (.snd .v3)) (.fst (.snd .v0))))
                        (adapterPureOp (.finEq S.N_no_opk)
                          (.pair (.snd (.snd .v3)) (.snd (.snd .v0))))))))))))

private theorem e2ePureOp_eval_finEq {ℓ n : ℕ} (p : Fin n × Fin n) :
    E2EPureOp.eval ℓ (.finEq n) p = (p.1 == p.2) := rfl

theorem eval_sidEqExpr {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) (ρ : Env Γ) :
    (sidEqExpr s₁ s₂).eval ρ = (sidOfV (ℓ := ℓ) (s₁.eval ρ) == sidOfV (ℓ := ℓ) (s₂.eval ρ)) := by
  unfold sidEqExpr
  change Expr.eval _ (Env.cons (t := .prod (sidT S) (sidT S)) (s₁.eval ρ, s₂.eval ρ) ρ) = _
  generalize s₁.eval ρ = v₁; generalize s₂.eval ρ = v₂
  rcases v₁ with ⟨u₁, i₁⟩ | (⟨u₁, i₁⟩ | (⟨k₁, j₁, o₁⟩ | ⟨k₁, j₁, l₁⟩)) <;>
    (rcases v₂ with ⟨u₂, i₂⟩ | (⟨u₂, i₂⟩ | (⟨k₂, j₂, o₂⟩ | ⟨k₂, j₂, l₂⟩)) <;>
      first | rfl |
        (simp [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
          eval_adapterPureOp, e2ePureOp_eval_finEq, sidOfV, BEq.beq]))

theorem eval_initRegIdExpr {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) (ρ : Env Γ) :
    (initRegIdExpr s).eval ρ = bhInitRegId (sidOfV (ℓ := ℓ) (s.eval ρ)) := by
  rcases h : s.eval ρ with ⟨u, i⟩ | (⟨u, i⟩ | (⟨k, j, o⟩ | ⟨k, j, l⟩)) <;>
    (simp only [initRegIdExpr, Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get, h,
      eval_adapterPureOp, sidOfV, bhInitRegId, CryptoVerification.E2E.bhDrvSessionInitPrin?];
     dsimp only [E2EPureOp.eval])

@[expose] def stepBaseMirrorExpr {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ) :=
  .letE (.pair drv (.pair kq kr))
    (.caseSum (.fst (.snd .v0))
      (.caseSum (.snd (.snd .v1))
        (.fst .v2)
        (.caseSum .v0
          (.pair (.cons (.pair .v2 (.fst .v0)) (.fst (.fst .v3)))
                 (.snd (.fst .v3)))
          (.fst .v3)))
      (.caseSum .v0
        (.fst .v2)
        (.caseSum .v0
          (.caseSum (.snd (.snd .v3))
            (.fst .v4)
            (.caseSum .v0
              (.fst .v5)
              (.caseSum .v0
                (.fst .v6)
                (.caseSum .v0
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                       .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                     let spkB := .fst (.snd (.snd .v0))
                     let pqspkB := .fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
                     .pair (.fst dE)
                       (.pair (.cons (.pair .v5 (.pair spkB pqspkB)) (.fst (.snd dE)))
                              (.snd (.snd dE))))
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          (.caseSum .v0
            (.caseSum (.snd (.snd .v4))
              (.fst .v5)
              (.caseSum .v0
                (.fst .v6)
                (.caseSum .v0
                  (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                     .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                   .pair (.fst dE)
                     (.pair (.fst (.snd dE))
                       (.pair (.cons (.pair .v3 .v0) (.fst (.snd (.snd dE))))
                              (.snd (.snd (.snd dE))))))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.caseSum .v0
              (.caseSum (.snd (.snd .v5))
                (.fst .v6)
                (.caseSum .v0
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                    (.caseSum .v0
                      (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                      (.caseSum .v0
                        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                        (.caseSum .v0
                          (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                             .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                           let uib := .v6
                           let sidE : Expr (e2eAdapterOps ℓ decT encT) _ (sidT S) :=
                             .inl (.pair (.fst uib) (.fst (.snd uib)))
                           let bndE := .snd (.snd uib)
                           .pair (.fst dE)
                             (.pair (.fst (.snd dE))
                               (.pair (.fst (.snd (.snd dE)))
                                 (.cons (.pair sidE (.pair bndE .v0)) (.snd (.snd (.snd dE)))))))
                          (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
              (.caseSum .v0
                (.caseSum (.snd (.snd .v6))
                  (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.caseSum .v0
                    (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                    (.caseSum .v0
                      (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                      (.caseSum .v0
                        (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                        (.caseSum .v0
                          (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                          (.caseSum .v0
                            (let dE : Expr (e2eAdapterOps ℓ decT encT) _ (drvMirrorTy S ℓ) :=
                               .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                             let uib := .v6
                             let sidE : Expr (e2eAdapterOps ℓ decT encT) _ (sidT S) :=
                               .inr (.inl (.pair (.fst uib) (.fst (.snd uib))))
                             let bndE := .snd (.snd uib)
                             .pair (.fst dE)
                               (.pair (.fst (.snd dE))
                                 (.pair (.fst (.snd (.snd dE)))
                                   (.cons (.pair sidE (.pair bndE .v0)) (.snd (.snd (.snd dE)))))))
                            (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
                (.fst .v6)))))))

private theorem bhBaseMirror_corruptIK {S : SignalPqxdh.Setup} (d : ModelDriverBase S)
    (u : Fin S.N_id) (r : SignalPqxdh.KeyIndResponse) :
    bhBaseMirror d (.corruptIK u) r = d := by
  cases r <;> rfl

private theorem bhBaseMirror_initPrin_inr2 {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S)
    (u : Fin S.N_id) (r) :
    bhBaseMirror d (.initPrin u) (keyIndRdec (ℓ := ℓ) (.inr (.inr r))) = d := by
  rcases r with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))) <;> rfl

private theorem bhBaseMirror_genSPK_inr5 {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S)
    (u : Fin S.N_id) (j : Fin S.N_recv) (r) :
    bhBaseMirror d (.genSPK u j) (keyIndRdec (ℓ := ℓ) (.inr (.inr (.inr (.inr (.inr r)))))) = d := by
  rcases r with _ | (_ | (_ | (_ | (_ | _)))) <;> rfl

private theorem bhBaseMirror_genOPK_inr3 {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (r) :
    bhBaseMirror d (.genOPK u j o) (keyIndRdec (ℓ := ℓ) (.inr (.inr (.inr r)))) = d := by
  rcases r with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl

private theorem bhBaseMirror_initiateOPK_inr6 {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bnd : SignalPqxdh.PreKeyBundleInput) (r) :
    bhBaseMirror d (.initiateOPK u i bnd)
      (keyIndRdec (ℓ := ℓ) (.inr (.inr (.inr (.inr (.inr (.inr r))))))) = d := by
  rcases r with _ | (_ | (_ | (_ | _))) <;> rfl

private theorem bhBaseMirror_initiateNoOPK_inr6 {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bnd : SignalPqxdh.PreKeyBundleInput) (r) :
    bhBaseMirror d (.initiateNoOPK u i bnd)
      (keyIndRdec (ℓ := ℓ) (.inr (.inr (.inr (.inr (.inr (.inr r))))))) = d := by
  rcases r with _ | (_ | (_ | (_ | _))) <;> rfl

private theorem bhBaseMirror_other_q {S : SignalPqxdh.Setup} {ℓ : ℕ} (d : ModelDriverBase S)
    (rest) (r : SignalPqxdh.KeyIndResponse) :
    bhBaseMirror d (keyIndQdec (ℓ := ℓ) (.inr (.inr (.inr (.inr (.inr (.inr rest))))))) r = d := by
  rcases rest with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> cases r <;> rfl

private theorem eval_caseSum_inl {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {l : Expr O (a :: Γ) t} {r : Expr O (b :: Γ) t}
    {ρ : Env Γ} {x : a.denote} (he : e.eval ρ = .inl x) :
    (Expr.caseSum e l r).eval ρ = l.eval (Env.cons x ρ) := by
  simp only [Expr.eval, he]

private theorem eval_caseSum_inr {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {l : Expr O (a :: Γ) t} {r : Expr O (b :: Γ) t}
    {ρ : Env Γ} {y : b.denote} (he : e.eval ρ = .inr y) :
    (Expr.caseSum e l r).eval ρ = r.eval (Env.cons y ρ) := by
  simp only [Expr.eval, he]

theorem eval_stepBaseMirrorExpr {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT)
    (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d) :
    (stepBaseMirrorExpr drv kq kr).eval ρ =
      drvMirrorToV (ℓ := ℓ)
        (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))) := by
  unfold stepBaseMirrorExpr
  change Expr.eval _ (Env.cons (t := .prod (drvMirrorTy S ℓ) (.prod (keyIndQT S) keyIndRT))
    (drv.eval ρ, (kq.eval ρ, kr.eval ρ)) ρ) = _
  rw [hdrv]; generalize kq.eval ρ = qv; generalize kr.eval ρ = rv
  rcases qv with u | (u | (⟨u, j⟩ | (⟨u, j, o⟩ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | rest)))))
  · rw [eval_caseSum_inl rfl]
    rcases rv with _ | (⟨ik, _⟩ | r)
    · rfl
    · rfl
    · exact congrArg (drvMirrorToV (ℓ := ℓ)) (bhBaseMirror_initPrin_inr2 d u r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    exact congrArg (drvMirrorToV (ℓ := ℓ)) (bhBaseMirror_corruptIK d u _).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with b | r; · rfl
    rw [eval_caseSum_inr rfl]
    exact congrArg (drvMirrorToV (ℓ := ℓ)) (bhBaseMirror_genSPK_inr5 d u j r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with pk | r; · rfl
    rw [eval_caseSum_inr rfl]
    exact congrArg (drvMirrorToV (ℓ := ℓ)) (bhBaseMirror_genOPK_inr3 d u j o r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl,
      eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with h | r; · rfl
    rw [eval_caseSum_inr rfl]
    exact congrArg (drvMirrorToV (ℓ := ℓ))
      (bhBaseMirror_initiateOPK_inr6 d u i (bundleOfV (ℓ := ℓ) bnd) r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl,
      eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with h | r; · rfl
    rw [eval_caseSum_inr rfl]
    exact congrArg (drvMirrorToV (ℓ := ℓ))
      (bhBaseMirror_initiateNoOPK_inr6 d u i (bundleOfV (ℓ := ℓ) bnd) r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl,
      eval_caseSum_inr rfl, eval_caseSum_inr rfl]
    exact congrArg (drvMirrorToV (ℓ := ℓ)) (bhBaseMirror_other_q d rest _).symm

@[local simp] private theorem env_get_zero {S0 : Sig} {Γ0 : List (Ty S0)} {t0 : Ty S0}
    (v : t0.denote) (ρ : Env Γ0) :
    (Env.cons v ρ).get Var.zero = v := rfl

@[local simp] private theorem env_get_succ {S0 : Sig} {Γ0 : List (Ty S0)} {t0 u0 : Ty S0}
    (v : u0.denote) (ρ : Env Γ0) (i : Var Γ0 t0) :
    (Env.cons v ρ).get (Var.succ i) = ρ.get i := rfl

@[expose] def opkOkPredExpr {Γ : List (Ty (e2eSig ℓ))} :
    Expr (e2eAdapterOps ℓ decT encT)
      (.prod (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) (PB 32) ::
       .prod PU32 (PB 32) ::
       .prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568)) :: Γ) .bool :=
  let u' := .fst (.fst .v0)
  let j' := .fst (.snd (.fst .v0))
  let o := .snd (.snd (.fst .v0))
  let pk := .snd .v0
  let opkId := .fst .v1
  let opkPk := .snd .v1
  let u_resp := .fst (.fst .v2)
  let j_resp := .snd (.fst .v2)
  let oVal := adapterPureOp (.finVal S.N_opk) o
  .and (adapterPureOp (.finEq S.N_id) (.pair u' u_resp))
    (.and (adapterPureOp (.finEq S.N_recv) (.pair j' j_resp))
      (.and (adapterPureOp .pu32Eq (.pair (adapterPureOp .pu32OfNat oVal) opkId))
        (.and (.eqN oVal (adapterPureOp .pu32ToNat opkId))
              (adapterPureOp (.pbytesEq 32 32) (.pair pk opkPk)))))

private theorem eval_opkOkPredExpr {Γ : List (Ty (e2eSig ℓ))}
    (oe : (Ty.prod (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) (PB (ℓ := ℓ) 32)).denote)
    (opkPair : (Ty.prod (PU32 (ℓ := ℓ)) (PB 32)).denote)
    (bFound : (Ty.prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB (ℓ := ℓ) 32) (PB 1568))).denote)
    (ρ : Env Γ) :
    (opkOkPredExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)).eval
        (Env.cons oe (Env.cons opkPair (Env.cons bFound ρ))) =
      (oe.1.1 == bFound.1.1 && oe.1.2.1 == bFound.1.2 &&
       UInt32.ofNat oe.1.2.2.val == opkPair.1 &&
       oe.1.2.2.val == opkPair.1.toNat && oe.2 == opkPair.2) := by
  rcases oe with ⟨⟨u', j', o⟩, pk⟩
  rcases opkPair with ⟨opkId, opkPk⟩
  rcases bFound with ⟨⟨u_resp, j_resp⟩, _⟩
  simp only [opkOkPredExpr, Expr.eval, eval_adapterPureOp,
    Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
  dsimp only [E2EPureOp.eval]
  simp [BEq.beq, Bool.and_assoc]
  rfl

/-- List-backed `startDR` promotion guard expression on `(drv, sid)`. -/
@[expose] def guardPromoteExpr {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    Expr (e2eAdapterOps ℓ decT encT) Γ (.opt adapterInstMetaT) :=
  .letE (.pair drv sid)
    (.caseOpt
      (.findB S.N_send_tot (.snd (.snd (.snd (.fst .v0))))
        (sidEqExpr (.fst .v0) (.snd .v1)))
      .none
      (.caseOpt
        (.findB S.N_spk_tot (.fst (.snd (.fst .v1)))
          (let bnd := .fst (.snd .v1)
           let hdr := .snd (.snd .v1)
           let bndSpkB := .fst (.snd (.snd bnd))
           let bndPqspkB := .fst (.snd (.snd (.snd (.snd (.snd (.snd bnd))))))
           let hdrSpkId := .fst (.snd (.snd hdr))
           let hdrPqspkId := .fst (.snd (.snd (.snd (.snd hdr))))
           let jU32 := adapterPureOp .pu32OfNat (adapterPureOp (.finVal S.N_recv) (.snd (.fst .v0)))
           .and (adapterPureOp (.pbytesEq 32 32) (.pair (.fst (.snd .v0)) bndSpkB))
             (.and (adapterPureOp (.pbytesEq 1568 1568) (.pair (.snd (.snd .v0)) bndPqspkB))
               (.and (adapterPureOp .pu32Eq (.pair hdrSpkId jU32))
                     (adapterPureOp .pu32Eq (.pair hdrPqspkId jU32))))))
        .none
        (let prinsOk : Expr (e2eAdapterOps ℓ decT encT) _ .bool :=
           .anyB S.N_id (.fst (.fst .v2))
             (.and (adapterPureOp (.finEq S.N_id) (.pair (.fst .v0) (.fst (.fst .v1))))
                   (adapterPureOp (.pbytesEq 32 32)
                     (.pair (.snd .v0) (.fst (.fst (.snd .v2))))))
         let bndOpkOpt := .fst (.snd (.snd (.snd (.snd (.fst (.snd .v1))))))
         let opkOk : Expr (e2eAdapterOps ℓ decT encT) _ .bool :=
           .caseOpt bndOpkOpt
             (.bool true)
             (.anyB S.N_opk_tot (.fst (.snd (.snd (.fst .v3)))) opkOkPredExpr)
         .ite (.and prinsOk opkOk)
           (let regIdA := initRegIdExpr (.snd .v2)
            let regIdB := adapterPureOp .u32OfNat
              (adapterPureOp (.finVal S.N_id) (.fst (.fst .v0)))
            let hdr := .snd (.snd .v1)
            .some (.pair (.pair regIdA (.pair regIdB (.pair regIdA hdr))) (.bool false)))
           .none)))

private theorem list_find?_map {α β : Type} (f : α → β) (l : List α) (p : β → Bool) :
    (l.map f).find? p = (l.find? (fun a => p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f a) <;> simp [ih]

theorem eval_guardPromoteExpr {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S))
    (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d)
    (hPrins : d.prins.length ≤ S.N_id)
    (hBundles : d.bundles.length ≤ S.N_spk_tot)
    (hOpks : d.opks.length ≤ S.N_opk_tot)
    (hSends : d.sends.length ≤ S.N_send_tot) :
    (guardPromoteExpr drv sid).eval ρ =
      ((bhShallowStepMirrorGuard
        (.inr (d, sidOfV (ℓ := ℓ) (sid.eval ρ)))).2).map (instMetaToV (ℓ := ℓ)) := by
  have hSendsMap : (d.sends.map (sendEntryToV (S := S) (ℓ := ℓ))).length ≤ S.N_send_tot := by
    simpa using hSends
  unfold guardPromoteExpr
  change Expr.eval _ (Env.cons (t := .prod (drvMirrorTy S ℓ) (sidT S)) (drv.eval ρ, sid.eval ρ) ρ) = _
  rw [hdrv]
  dsimp only [bhShallowStepMirrorGuard, drvMirrorToV, Expr.eval, env_get_zero, env_get_succ,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [List.take_of_length_le hSendsMap, list_find?_map]
  rw [show List.find? _ d.sends =
        d.sends.find? (fun x => x.1 == sidOfV (ℓ := ℓ) (sid.eval ρ)) by
      apply List.find?_congr rfl
      intro ⟨s, b, h⟩ _
      rw [eval_sidEqExpr]
      dsimp only [sendEntryToV, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
      rw [sidOfV_sidV]]
  cases hSend : d.sends.find? (fun x => x.1 == sidOfV (ℓ := ℓ) (sid.eval ρ)) with
  | none => rfl
  | some sbh =>
    rcases sbh with ⟨sFound, bnd, hdr⟩
    simp only [Option.map, sendEntryToV, Expr.eval, eval_adapterPureOp,
      bundleV, hdrV, env_get_zero, env_get_succ,
      List.take_of_length_le hBundles]
    dsimp only [E2EPureOp.eval]
    have hFindBnd :
        (d.bundles.find? fun be =>
          be.2.1 == bnd.spkB && (be.2.2 == bnd.pqspkB &&
            (hdr.spkId == UInt32.ofNat be.1.2.val &&
              hdr.pqspkId == UInt32.ofNat be.1.2.val))) =
        (d.bundles.find? fun x =>
          x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
          hdr.spkId == UInt32.ofNat x.1.2.val &&
          hdr.pqspkId == UInt32.ofNat x.1.2.val) := by
      apply List.find?_congr rfl
      intro ⟨⟨u, j⟩, ⟨spkB, pqspkB⟩⟩ _
      simp only [Bool.and_assoc]
    rw [hFindBnd]
    cases hBnd : d.bundles.find? (fun x =>
        x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
        hdr.spkId == UInt32.ofNat x.1.2.val &&
        hdr.pqspkId == UInt32.ofNat x.1.2.val) with
    | none => rfl
    | some ujSpk =>
      rcases ujSpk with ⟨⟨u_resp, j_resp⟩, spkPair⟩
      unfold bhBaseOpkOk
      cases hopk : bnd.opkB? with
      | none =>
        simp only [List.take_of_length_le hPrins]
        cases hGuard : ((d.prins.any fun x => x.1 == u_resp && x.2 == bnd.ikB) && true)
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, instMetaToV, hdrV]
          rw [eval_initRegIdExpr]
          rfl
      | some opkPair =>
        rcases opkPair with ⟨opkId, opkPk⟩
        simp only [eval_opkOkPredExpr, List.take_of_length_le hPrins, List.take_of_length_le hOpks]
        cases hGuard : ((d.prins.any fun x => x.1 == u_resp && x.2 == bnd.ikB) &&
            (d.opks.any fun x =>
              x.1.1 == u_resp && x.1.2.1 == j_resp &&
                UInt32.ofNat x.1.2.2.val == opkId &&
                x.1.2.2.val == UInt32.toNat opkId && x.2 == opkPk))
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, instMetaToV, hdrV]
          rw [eval_initRegIdExpr]
          rfl

@[expose] def cliBobUpdateStateExpr {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterStateTy S ℓ))
    (instIdxVar : Var (.opt recvResultT :: Γ) .nat)
    (instVar : Var (.opt recvResultT :: Γ) adapterInstMetaT)
    (mRegIdVar : Var (.opt recvResultT :: Γ) U32) :
    Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ) (cliAdapterStateTy S ℓ) :=
  .caseOpt .v0 (.var σVar)
    (.caseSum .v0 (.var (.succ (.succ σVar)))
      (let σE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ σVar))
       let idxE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ instIdxVar))
       let instE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ instVar))
       let mRegE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ mRegIdVar))
       let regIdA := Expr.fst (.fst instE)
       let regIdB := Expr.fst (.snd (.fst instE))
       let oldBobRem := Expr.fst (.snd (.snd (.fst instE)))
       let instHdr := Expr.snd (.snd (.snd (.fst instE)))
       let bobAcc := Expr.snd instE
       let newBobRem := Expr.ite (.not bobAcc) mRegE oldBobRem
       let newInst := Expr.pair (.pair regIdA (.pair regIdB (.pair newBobRem instHdr))) (.bool true)
       .pair (.tset (.fst σE) idxE (.some newInst)) (.snd σE)))

@[expose] def cliAliceUpdateStateExpr {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt recvResultT :: Γ) (cliAdapterStateTy S ℓ))
    (instIdxVar : Var (.opt recvResultT :: Γ) .nat) :
    Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ) (cliAdapterStateTy S ℓ) :=
  .caseOpt .v0 (.var σVar)
    (.caseSum .v0 (.var (.succ (.succ σVar)))
      (let σE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ σVar))
       let idxE := Expr.var (O := e2eAdapterOps ℓ decT encT) (.succ (.succ instIdxVar))
       .pair (.fst σE)
         (.pair (.tset (.fst (.snd σE)) idxE (.bool true))
                (.snd (.snd σE)))))

/-! ## List-backed adapter `cliToModelAdapterProg` -/

@[expose] def cliAdapterKiOrCtlArm (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseSum .v0
    (.bind (cliQuery E2EAdapterTag.ki .v0)
      (.ret (.pair (.inl (.inl .v0))
        (.pair (.fst .v3)
          (.pair (.fst (.snd .v3))
            (stepBaseMirrorExpr (.snd (.snd .v3)) .v1 .v0))))))
    (.bind (cliQuery E2EAdapterTag.ctl .v0)
      (.caseOpt .v0
        (.ret (.pair (.inl (.inr .none)) .v3))
        (.caseOpt (guardPromoteExpr (.snd (.snd .v4)) .v2)
          (.ret (.pair (.inl (.inr (.some .v0))) .v4))
          (.ret (.pair (.inl (.inr (.some .v1)))
            (.pair (.tset (.fst .v5) .v1 (.some .v0)) (.snd .v5)))))))

@[expose] def cliAdapterTrArm (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (.prod PlainT (.opt BV512)),
       .prod .nat smQT, cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseOpt (.tget (.fst .v2) (.fst .v1))
    (.ret (.pair adapterNoneSmRespExpr .v2))
    (.bind (cliQuery E2EAdapterTag.tr (.pair (.fst .v2) .v1))
      (.caseOpt .v0
        (.ret (.pair adapterNoneSmRespExpr .v4))
        (let regIdA := Expr.fst (.fst .v2)
         let instHdr := Expr.snd (.snd (.snd (.fst .v2)))
         let wire :=
           Expr.ite (.fst .v3)
             (adapterPureOp .wrapWhisperWire .v0)
             (.ite (.tget (.fst (.snd .v5)) (.fst .v4))
               (adapterPureOp .wrapWhisperWire .v0)
               (adapterPureOp .wrapPreKeyWire (.pair regIdA (.pair instHdr .v0))))
         .ret (.pair (.inr (.pair (.some wire) (.pair .none .none))) .v5))))

@[expose] def cliAdapterChArm (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))),
       .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
         (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)),
       .prod .nat smQT, cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseOpt (.tget (.fst .v3) (.fst .v2))
    (.ret (.pair adapterNoneSmRespExpr .v3))
    (.bind (cliQuery E2EAdapterTag.ch (.pair (.fst .v3) .v1))
      (.caseOpt .v0
        (.ret (.pair adapterNoneSmRespExpr .v5))
        (let regIdA := Expr.fst (.fst .v2)
         let instHdr := Expr.snd (.snd (.snd (.fst .v2)))
         let wire :=
           Expr.ite (.fst .v3)
             (adapterPureOp .wrapWhisperWire .v0)
             (.ite (.tget (.fst (.snd .v6)) (.fst .v5))
               (adapterPureOp .wrapWhisperWire .v0)
               (adapterPureOp .wrapPreKeyWire (.pair regIdA (.pair instHdr .v0))))
         .ret (.pair (.inr (.pair (.some wire) (.pair .none .none))) .v6))))

@[expose] def cliAdapterDlArm (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (B 32),
       .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
       .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
         (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)),
       .prod .nat smQT, cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .ite (.fst .v0)
    (.caseOpt (.tget (.fst .v4) (.fst .v3))
      (.ret (.pair adapterNoneSmRespExpr .v4))
      (.caseOpt (adapterPureOp .parsePreKeyWire (.snd .v1))
        (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v1))
          (.bind (cliQuery E2EAdapterTag.ij
              (.pair (.fst .v4) (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
            (.ret (.pair adapterNoneSmRespExpr .v6)))
          (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
            (.ite (isEmptyBytesExpr .v0)
              (.bind (cliQuery E2EAdapterTag.ij
                  (.pair (.fst .v5) (.pair (.bool true) (adapterPureOp .wrapWhisperWire .v0))))
                (.ret (.pair adapterNoneSmRespExpr
                  (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
              (.bind (cliQuery E2EAdapterTag.dl (.pair (.fst .v5) (.pair (.bool true) .v0)))
                (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                  (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.bind (cliQuery E2EAdapterTag.ij (.pair (.fst .v6) (.pair (.bool true) (.snd .v3))))
              (.ret (.pair adapterNoneSmRespExpr
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
        (.ite (isEmptyBytesExpr (.snd (.snd .v0)))
          (.bind (cliQuery E2EAdapterTag.ij
              (.pair (.fst .v5)
                (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd (.snd .v0))))))
            (.ret (.pair adapterNoneSmRespExpr
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.bind (.ret (.fst .v5))
            (.bind (.ret (.fst .v1))
              (.bind (cliQuery E2EAdapterTag.dl (.pair .v1 .v4))
                (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                  (cliBobUpdateStateExpr
                    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                    (.succ (.succ .zero))
                    (.succ (.succ (.succ (.succ .zero))))
                    (.succ .zero))))))))))
    (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v0))
      (.ite (isEmptyBytesExpr (.snd .v0))
        (.bind (cliQuery E2EAdapterTag.dl (.pair (.fst .v3) .v0))
          (.ret (.pair (.inr (.pair .none (.pair .v0 .none))) .v5)))
        (.ret (.pair adapterNoneSmRespExpr .v4)))
      (.ite (isEmptyBytesExpr .v0)
        (.ret (.pair adapterNoneSmRespExpr .v5))
        (.bind (.ret (.fst .v4))
          (.bind (cliQuery E2EAdapterTag.dl (.pair .v0 (.pair (.bool false) .v1)))
            (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
              (cliAliceUpdateStateExpr
                (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
                (.succ .zero))))))))

@[expose] def cliAdapterIjArm (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [.prod .bool (B 32),
       .sum (.prod .bool (B 32)) .bool,
       .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
       .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
         (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)),
       .prod .nat smQT, cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .ite (.fst .v0)
    (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v0))
      (.caseOpt (adapterPureOp .parsePreKeyWire (.snd .v0))
        (.bind (cliQuery E2EAdapterTag.ij
            (.pair (.fst .v4) (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v0)))))
          (.ret (.pair adapterNoneSmRespExpr .v6)))
        (.ite (.and (capOkBytesExpr (.snd .v1))
            (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) (.some (.snd (.snd .v0))))))
          (.caseOpt (.tget (.fst .v6) (.fst .v5))
            (.bind (cliQuery E2EAdapterTag.ij (.pair (.fst .v5) .v1))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (let bobAcc := Expr.snd .v0
             let regIdA := Expr.fst (.fst .v0)
             let instHdr := Expr.snd (.snd (.snd (.fst .v0)))
             let eqHdrExpr : Expr (e2eAdapterOps ℓ decT encT) _ .bool :=
               .caseOpt (adapterPureOp .partneredInnerBytes
                   (.pair bobAcc (.pair regIdA (.pair instHdr (.snd .v2)))))
                 (.bool false) (.bool true)
             .ite (isEmptyBytesExpr (.snd (.snd .v1)))
               (.ite eqHdrExpr
                 (.bind (cliQuery E2EAdapterTag.ij
                     (.pair (.fst .v6)
                       (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v2)))))
                   (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                     (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
                 (.bind (cliQuery E2EAdapterTag.ij (.pair (.fst .v6) .v2))
                   (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                     (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
               (.bind (cliQuery E2EAdapterTag.ij (.pair (.fst .v6) .v2))
                 (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                   (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
          (.bind (cliQuery E2EAdapterTag.ij
              (.pair (.fst .v5)
                (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
            (.ret (.pair adapterNoneSmRespExpr
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.ite (.and (capOkBytesExpr (.snd .v1))
          (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none)))
        (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
          (.ite (isEmptyBytesExpr .v0)
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5)
                  (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5) (.pair (.bool true) .v0)))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          (.bind (cliQuery E2EAdapterTag.ij
              (.pair (.fst .v6)
                (.pair (.bool true) (adapterPureOp .wrapWhisperWire .v1))))
            (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
        (.bind (cliQuery E2EAdapterTag.ij
            (.pair (.fst .v5)
              (.pair (.bool true) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
          (.ret (.pair adapterNoneSmRespExpr
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.caseOpt (adapterPureOp .splitWhisperWire (.snd .v0))
      (.ret (.pair adapterNoneSmRespExpr .v5))
      (.ite (.and (capOkBytesExpr (.snd .v1))
          (adapterPureOp .checkShortCiphertext (.pair (.snd .v1) .none)))
        (.caseOpt (adapterPureOp .parsePreKeyWire .v0)
          (.ite (isEmptyBytesExpr .v0)
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair (.fst .v5)
                  (.pair (.bool false) (adapterPureOp .wrapWhisperWire (.snd .v1)))))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.bind (.ret (.fst .v5))
              (.bind (cliQuery E2EAdapterTag.ij (.pair .v0 (.pair (.bool false) .v1)))
                (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                  (cliAliceUpdateStateExpr
                    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                    (.succ .zero)))))))
          (.bind (.ret (.fst .v6))
            (.bind (cliQuery E2EAdapterTag.ij
                (.pair .v0 (.pair (.bool false) (adapterPureOp .wrapWhisperWire .v2))))
              (.ret (.pair (.inr (.pair .none (.pair .v0 .none)))
                (cliAliceUpdateStateExpr
                  (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                  (.succ .zero)))))))
        (.ret (.pair adapterNoneSmRespExpr .v6))))

@[expose] def cliAdapterHandle {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      [cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]
      (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ)) :=
  .caseSum (.var (.succ .zero))
    (cliAdapterKiOrCtlArm S ℓ decT encT)
    (.caseSum (.snd .v0)
      (cliAdapterTrArm S ℓ decT encT)
      (.caseSum .v0
        (cliAdapterChArm S ℓ decT encT)
        (.caseSum .v0
          (cliAdapterDlArm S ℓ decT encT)
          (.caseSum .v0
            (cliAdapterIjArm S ℓ decT encT)
            (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT
              (drvMirrorTy S ℓ))))))

/-- List-backed `ReductionDsl.CostedReduction` adapter `cliToModelAdapterProg`. -/
@[expose] def cliToModelAdapterProg {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    CliToModelAdapterProgHonest S ℓ decT encT where
  σ := cliAdapterStateTy S ℓ
  init :=
    .ret (.pair
      .unit
      (.pair (.tconst .none)
        (.pair (.tconst (.bool false))
          (.pair .nil (.pair .nil (.pair .nil .nil))))))
  handle := cliAdapterHandle decT encT S ℓ
  finish := .ret (.var (.succ .zero))

end Helpers

/-! ## Cost, size, and query bounds -/

private theorem cost_lin_const {c k m x : ℕ} (h : c ≤ k) : c ≤ k + m * x :=
  h.trans (Nat.le_add_right k (m * x))

private theorem cost_lin_var {k m x : ℕ} (hm : 1 ≤ m) : x ≤ k + m * x := by
  calc x = 1 * x := (Nat.one_mul x).symm
    _ ≤ m * x := Nat.mul_le_mul_right x hm
    _ ≤ k + m * x := Nat.le_add_left _ _

private theorem cost_lin_mul {a k m x : ℕ} (hm : a ≤ m) : a * x ≤ k + m * x :=
  (Nat.mul_le_mul_right x hm).trans (Nat.le_add_left _ _)

private theorem cost_lin_max {c a b k m x : ℕ}
    (hc : c + 1 ≤ k) (ha : a ≤ (k - c - 1) + m * x) (hb : b ≤ (k - c - 1) + m * x) :
    c + max a b + 1 ≤ k + m * x := by
  have := Nat.max_le.mpr ⟨ha, hb⟩; omega

private theorem cost_lin_add_const_r {a b k m x : ℕ}
    (hb : b ≤ k) (ha : a ≤ (k - b) + m * x) : a + b ≤ k + m * x := by omega

private theorem cost_lin_add_const_l {a b k m x : ℕ}
    (ha : a ≤ k) (hb : b ≤ (k - a) + m * x) : a + b ≤ k + m * x := by omega

private theorem cost_lin_add_var_r {a k m x : ℕ}
    (hm : 1 ≤ m) (ha : a ≤ k + (m - 1) * x) : a + x ≤ k + m * x := by
  rcases m with _ | m; · omega
  simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at ha ⊢; omega

private theorem cost_lin_add_var_l {b k m x : ℕ}
    (hm : 1 ≤ m) (hb : b ≤ k + (m - 1) * x) : x + b ≤ k + m * x := by
  rcases m with _ | m; · omega
  simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at hb ⊢; omega

private theorem cost_lin_add_lin_r {a c k m x : ℕ}
    (hc : c ≤ k) (hm : 1 ≤ m) (ha : a ≤ (k - c) + (m - 1) * x) :
    a + (x + c) ≤ k + m * x := by
  rcases m with _ | m; · omega
  simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at ha ⊢; omega

private theorem cost_lin_add_lin_r' {a c k m x : ℕ}
    (hc : c ≤ k) (hm : 1 ≤ m) (ha : a ≤ (k - c) + (m - 1) * x) :
    a + (c + x) ≤ k + m * x := by
  rcases m with _ | m; · omega
  simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at ha ⊢; omega

private theorem cost_max0 {c a b k : ℕ}
    (hc : c + 1 ≤ k) (ha : a ≤ k - c - 1) (hb : b ≤ k - c - 1) :
    c + max a b + 1 ≤ k := by
  have := Nat.max_le.mpr ⟨ha, hb⟩; omega

private theorem cost_add0_r {a b k : ℕ} (hb : b ≤ k) (ha : a ≤ k - b) : a + b ≤ k := by omega

private theorem cost_add0_l {a b k : ℕ} (ha : a ≤ k) (hb : b ≤ k - a) : a + b ≤ k := by omega

private theorem cost_add0_mono {a a' b b' k : ℕ}
    (hk : a' + b' ≤ k) (ha : a ≤ a') (hb : b ≤ b') : a + b ≤ k :=
  (Nat.add_le_add ha hb).trans hk

local macro "solve_cost_lin4" : tactic =>
  `(tactic| (
    repeat' (first
      | (refine cost_lin_const ?_; decide)
      | (refine cost_lin_var ?_; decide)
      | (refine cost_lin_mul ?_; decide)
      | (with_reducible refine cost_lin_max ?_ ?_ ?_; decide)
      | (with_reducible refine cost_lin_add_const_r ?_ ?_; decide)
      | (with_reducible refine cost_lin_add_const_l ?_ ?_; decide)
      | (with_reducible refine cost_lin_add_var_r ?_ ?_; decide)
      | (with_reducible refine cost_lin_add_var_l ?_ ?_; decide)
      | (with_reducible refine cost_lin_add_lin_r ?_ ?_ ?_; decide; decide)
      | (with_reducible refine cost_lin_add_lin_r' ?_ ?_ ?_; decide; decide))))

local macro "peel_cost0" : tactic =>
  `(tactic| (
    repeat' (first
      | decide
      | (with_reducible refine cost_max0 ?_ ?_ ?_; decide)
      | (with_reducible refine cost_add0_r ?_ ?_; decide)
      | (with_reducible refine cost_add0_l ?_ ?_; decide))))

section CostAndQueryBounds
attribute [local simp] env_get_zero env_get_succ

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

theorem init_cost_cliToModelAdapterProg :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).init.cost ≤ 24 := by
  dsimp [cliToModelAdapterProg, Comp.cost, Expr.cost]; omega

theorem finish_cost_cliToModelAdapterProg :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).finish.cost ≤ 4 := by
  dsimp [cliToModelAdapterProg, Comp.cost, Expr.cost]; omega

private theorem sidEqExpr_cost_le {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    (sidEqExpr s₁ s₂).cost ≤ s₁.cost + s₂.cost + 48 := by
  dsimp only [sidEqExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  refine (Nat.add_le_add_right (Nat.add_le_add_left (by decide : _ ≤ 45) _) 1).trans ?_
  omega

private theorem initRegIdExpr_cost_le {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    (initRegIdExpr s).cost ≤ s.cost + 16 := by
  dsimp only [initRegIdExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0]
  refine (Nat.add_le_add_right (Nat.add_le_add_left (by decide : _ ≤ 13) _) 1).trans ?_
  omega

private theorem stepBaseMirrorExpr_cost_le {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) :
    (stepBaseMirrorExpr drv kq kr).cost ≤ drv.cost + kq.cost + kr.cost + 256 := by
  dsimp only [stepBaseMirrorExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  refine (Nat.add_le_add_right (Nat.add_le_add_left (by decide : _ ≤ 250) _) 1).trans ?_
  omega

private theorem guardPromoteExpr_cost_le {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    (guardPromoteExpr drv sid).cost ≤
      drv.cost + sid.cost + 64 * S.N_send_tot + 3300 * S.N_spk_tot + 96 * S.N_id + 160 * S.N_opk_tot + 128 := by
  have hSid := sidEqExpr_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ) (.fst .v0) (.snd .v1)
  have hReg := initRegIdExpr_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := .prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568)) ::
      .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ) (.snd .v2)
  dsimp [guardPromoteExpr, opkOkPredExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hSid hReg ⊢
  have hSendMul := Nat.mul_le_mul_left S.N_send_tot
    (show (sidEqExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ)
      (Expr.var Var.zero).fst (Expr.var (Var.succ Var.zero)).snd).cost + 1 ≤ 64 by omega)
  rw [Nat.mul_comm S.N_send_tot 64] at hSendMul; omega

private theorem cliAdapterKiOrCtlArm_cost_le :
    (cliAdapterKiOrCtlArm S ℓ decT encT).cost ≤
      1000 + 64 * S.N_send_tot + 3300 * S.N_spk_tot + 96 * S.N_id + 160 * S.N_opk_tot := by
  have hMir := stepBaseMirrorExpr_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
    (.snd (.snd .v3)) .v1 .v0
  have hGrd := guardPromoteExpr_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
    (.snd (.snd .v4)) .v2
  dsimp only [cliAdapterKiOrCtlArm, cliQuery, e2eBhAdapterIface, e2eAdapterIface,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hMir hGrd ⊢; omega

private theorem cliAdapterTrArm_cost_le : (cliAdapterTrArm S ℓ decT encT).cost ≤ 512 + 4 * (ℓ / 32) := by
  dsimp only [cliAdapterTrArm, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr,
    Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega

private theorem cliAdapterChArm_cost_le : (cliAdapterChArm S ℓ decT encT).cost ≤ 512 + 5 * (ℓ / 32) := by
  dsimp only [cliAdapterChArm, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr,
    Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; omega

private theorem cliAdapterDlArm_cost_le : (cliAdapterDlArm S ℓ decT encT).cost ≤ 1024 + 4 * (ℓ / 32) := by
  have hB32 : bits (32 : ℕ+) = 6 := by decide
  have hB0 : bits 0 = 1 := by decide
  dsimp only [cliAdapterDlArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr, isEmptyBytesExpr,
    cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost,
    cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [hB32, hB0, show ((32 : ℕ+) : ℕ) = 32 from rfl]
  solve_cost_lin4

private theorem cliAdapterIjArm_cost_le : (cliAdapterIjArm S ℓ decT encT).cost ≤ 1024 + 4 * (ℓ / 32) := by
  have hB32 : bits (32 : ℕ+) = 6 := by decide
  have hB0 : bits 0 = 1 := by decide
  have hBCap : bits stdinCapBytes = 21 := by decide
  dsimp only [cliAdapterIjArm, cliAliceUpdateStateExpr, isEmptyBytesExpr, capOkBytesExpr,
    cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost,
    cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [hB32, hB0, hBCap, show ((32 : ℕ+) : ℕ) = 32 from rfl]
  solve_cost_lin4

theorem handle_only_cost_cliToModelAdapterProg_le :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).handle.cost ≤
      57000 + 8 * (ℓ / 32) + 64 * S.N_send_tot + 3300 * S.N_spk_tot +
        96 * S.N_id + 160 * S.N_opk_tot := by
  have h1 := cliAdapterKiOrCtlArm_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h2 := cliAdapterTrArm_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h3 := cliAdapterChArm_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h4 := cliAdapterDlArm_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h5 := cliAdapterIjArm_cost_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h6 := adapterCrArm_cost S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT (drvMirrorTy S ℓ)
  dsimp only [cliToModelAdapterProg, cliAdapterHandle, Comp.cost, Expr.cost, Expr.v0]
  generalize (cliAdapterKiOrCtlArm S ℓ decT encT).cost = c1 at h1 ⊢
  generalize (cliAdapterTrArm S ℓ decT encT).cost = c2 at h2 ⊢
  generalize (cliAdapterChArm S ℓ decT encT).cost = c3 at h3 ⊢
  generalize (cliAdapterDlArm S ℓ decT encT).cost = c4 at h4 ⊢
  generalize (cliAdapterIjArm S ℓ decT encT).cost = c5 at h5 ⊢
  generalize (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT (drvMirrorTy S ℓ)).cost = c6 at h6 ⊢
  omega

theorem handle_cost_cliToModelAdapterProg_of_codecCost_le
    {c : ℕ} (hc : c ≤ 64) :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).handle.cost + c ≤
      58000 + 8 * (ℓ / 32) + 64 * S.N_send_tot + 3300 * S.N_spk_tot +
        96 * S.N_id + 160 * S.N_opk_tot := by
  have h := handle_only_cost_cliToModelAdapterProg_le (S := S) (ℓ := ℓ) decT encT; omega

theorem handle_cost_cliToModelAdapterProg_le :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).handle.cost +
        (e2eBhAdapterCodec S ℓ).codecCost ≤
      58000 + 8 * (ℓ / 32) + 64 * S.N_send_tot + 3300 * S.N_spk_tot +
        96 * S.N_id + 160 * S.N_opk_tot :=
  handle_cost_cliToModelAdapterProg_of_codecCost_le decT encT (by dsimp [e2eBhAdapterCodec, e2eAdapterCodec]; omega)

theorem totalCost_cliToModelAdapterProg_le_preBlock
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).totalCost (b.q_total + qStart + qDR) ≤
      e2eAdapterCostBudgetPreBlock S b qStart qDR ℓ := by
  apply totalCost_le_e2eAdapterCostBudgetPreBlock_of_step
  · have hI := init_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT
    have hF := finish_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT
    unfold adapterPerStepBudgetPreBlock; omega
  · dsimp [e2eBhAdapterIface, e2eAdapterIface, adapterPerStepBudgetPreBlock]; omega
  · have hH := handle_cost_cliToModelAdapterProg_le (S := S) (ℓ := ℓ) decT encT
    unfold adapterPerStepBudgetPreBlock; omega

theorem totalQueries_cliToModelAdapterProg_eq (q : ℕ) :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).totalQueries
      (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, cliToModelAdapterProg, cliAdapterHandle,
    cliAdapterKiOrCtlArm, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
    adapterCrArm, cliQuery, Comp.queries]

theorem totalQueries_cliToModelAdapterProg_le (q : ℕ) :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q :=
  (totalQueries_cliToModelAdapterProg_eq (S := S) (ℓ := ℓ) decT encT q).le

theorem init_size_cliToModelAdapterProg :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).init.size ≤ 32 := by
  dsimp [cliToModelAdapterProg, Comp.size, Expr.size]; omega

theorem finish_size_cliToModelAdapterProg :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).finish.size ≤ 8 := by
  dsimp [cliToModelAdapterProg, Comp.size, Expr.size]; omega

private theorem sidEqExpr_size_le {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    (sidEqExpr s₁ s₂).size ≤ 4 * s₁.size + 4 * s₂.size + 128 := by
  dsimp [sidEqExpr, Expr.size, Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp,
    E2EPureOp.opSize, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; omega

private theorem initRegIdExpr_size_le {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    (initRegIdExpr s).size ≤ 2 * s.size + 32 := by
  dsimp [initRegIdExpr, Expr.size, Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp,
    E2EPureOp.opSize, Expr.v0]; omega

private theorem stepBaseMirrorExpr_size_le {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT) :
    (stepBaseMirrorExpr drv kq kr).size ≤ 32 * drv.size + 32 * kq.size + 32 * kr.size + 1024 := by
  dsimp [stepBaseMirrorExpr, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; omega

private theorem guardPromoteExpr_size_le {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) :
    (guardPromoteExpr drv sid).size ≤
      8 * drv.size + 8 * sid.size + 4 * bits S.N_send_tot + 4 * bits S.N_spk_tot +
        4 * bits S.N_id + 4 * bits S.N_opk_tot + 640 := by
  have hSid := sidEqExpr_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ) (.fst .v0) (.snd .v1)
  have hReg := initRegIdExpr_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := .prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568)) ::
      .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ) (.snd .v2)
  dsimp [guardPromoteExpr, opkOkPredExpr, Expr.size, Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp,
    E2EPureOp.opSize, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hSid hReg ⊢; omega

private theorem cliAdapterKiOrCtlArm_size_le :
    (cliAdapterKiOrCtlArm S ℓ decT encT).size ≤
      2560 + 4 * bits S.N_send_tot + 4 * bits S.N_spk_tot + 4 * bits S.N_id + 4 * bits S.N_opk_tot := by
  have hMir := stepBaseMirrorExpr_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
    (.snd (.snd .v3)) .v1 .v0
  have hGrd := guardPromoteExpr_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
    (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
    (.snd (.snd .v4)) .v2
  dsimp only [cliAdapterKiOrCtlArm, cliQuery, e2eBhAdapterIface, e2eAdapterIface,
    Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hMir hGrd ⊢; omega

private theorem cliAdapterTrArm_size_le : (cliAdapterTrArm S ℓ decT encT).size ≤ 256 := by
  dsimp only [cliAdapterTrArm, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr,
    Comp.size, Expr.size, Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp, E2EPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega

private theorem cliAdapterChArm_size_le : (cliAdapterChArm S ℓ decT encT).size ≤ 256 := by
  dsimp only [cliAdapterChArm, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr,
    Comp.size, Expr.size, Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp, E2EPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; omega

private theorem cliAdapterDlArm_size_le : (cliAdapterDlArm S ℓ decT encT).size ≤ 1024 := by
  have hB0 : bits 0 = 1 := by decide
  dsimp only [cliAdapterDlArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr, isEmptyBytesExpr,
    cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.size, Expr.size,
    Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp, E2EPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [hB0]; omega

private theorem cliAdapterIjArm_size_le : (cliAdapterIjArm S ℓ decT encT).size ≤ 1536 := by
  have hB0 : bits 0 = 1 := by decide
  have hBCap : bits stdinCapBytes = 21 := by decide
  dsimp only [cliAdapterIjArm, cliAliceUpdateStateExpr, isEmptyBytesExpr, capOkBytesExpr,
    cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.size, Expr.size,
    Computational.Proofs.E2E.Dsl.TablesHonest.size_adapterPureOp, E2EPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [hB0, hBCap]; omega

theorem size_cliToModelAdapterProg_le_params :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).size ≤
      8192 + 16 * bits (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot) := by
  have hI := init_size_cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT
  have hF := finish_size_cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT
  have h1 := cliAdapterKiOrCtlArm_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h2 := cliAdapterTrArm_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h3 := cliAdapterChArm_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h4 := cliAdapterDlArm_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h5 := cliAdapterIjArm_size_le (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
  have h6 := Computational.Proofs.E2E.Dsl.TablesHonest.adapterCrArm_size S ℓ
    BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT (drvMirrorTy S ℓ)
  have hb1 := Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono (a := S.N_send_tot) (b := S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot) (by omega)
  have hb2 := Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono (a := S.N_spk_tot) (b := S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot) (by omega)
  have hb3 := Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono (a := S.N_id) (b := S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot) (by omega)
  have hb4 := Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono (a := S.N_opk_tot) (b := S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot) (by omega)
  dsimp only [CostedReduction.size, cliToModelAdapterProg, cliAdapterHandle, Comp.size, Expr.size, Expr.v0] at hI hF ⊢; omega

theorem size_cliToModelAdapterProg_le_of_setup_le {B : ℕ}
    (hSetup : S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot ≤ B) :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).size ≤
      _root_.ReductionDsl.reductionSizeBudget + 2 ^ 12 * bits B :=
  Computational.Proofs.ReductionDsl.SizeBudgetBridge.size_le_budget_of_log_cost_mono
    (by decide) (by decide) hSetup (size_cliToModelAdapterProg_le_params (S := S) (ℓ := ℓ) decT encT)

theorem size_cliToModelAdapterProg_le_preBlock
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) :
    (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).size ≤
      _root_.ReductionDsl.reductionSizeBudget +
        2 ^ 12 * bits (e2eAdapterCostBudgetPreBlock S b qStart qDR ℓ) := by
  apply size_cliToModelAdapterProg_le_of_setup_le
  unfold e2eAdapterCostBudgetPreBlock
  calc S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot
      = 1 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot) := (Nat.one_mul _).symm
    _ ≤ (2 ^ 8 * (b.q_total + qStart + qDR + 1)) *
          (S.N_id + 16 * S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 10) :=
        Nat.mul_le_mul (by omega) (by omega)

section CompQueryHelpers
variable {Sig0 : Sig} {ι : Type} {T : OracleSpec ι} {O : Ops Sig0} {I : Iface Sig0 T}
variable (P : ι → Prop) [DecidablePred P]

private theorem qb0_ret {Γ : List (Ty Sig0)} {t : Ty Sig0} {e : Expr O Γ t} {ρ : Env Γ} :
    ((Comp.ret e : Comp O I Γ t).eval ρ).IsQueryBoundP P 0 := isQueryBoundP_pure P (e.eval ρ) 0

private theorem qb0_ite {Γ : List (Ty Sig0)} {t : Ty Sig0} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : (c.eval ρ).IsQueryBoundP P 0) (hd : (d.eval ρ).IsQueryBoundP P 0) :
    ((Comp.ite b c d).eval ρ).IsQueryBoundP P 0 := by simp only [Comp.eval]; split_ifs; exact hc; exact hd

private theorem qb0_caseOpt {Γ : List (Ty Sig0)} {a t : Ty Sig0} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hn : (n.eval ρ).IsQueryBoundP P 0) (hs : ∀ x, (s.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseOpt e n s).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval]; cases e.eval ρ with | none => exact hn | some x => exact hs x

private theorem qb0_caseSum_inl {Γ : List (Ty Sig0)} {a b t : Ty Sig0} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ} {x : a.denote}
    (he : e.eval ρ = .inl x) (hl : (l.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by simp only [Comp.eval, he]; exact hl

private theorem qb0_caseSum_inr {Γ : List (Ty Sig0)} {a b t : Ty Sig0} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ} {y : b.denote}
    (he : e.eval ρ = .inr y) (hr : (r.eval (.cons y ρ)).IsQueryBoundP P 0) :
    ((Comp.caseSum e l r).eval ρ).IsQueryBoundP P 0 := by simp only [Comp.eval, he]; exact hr

private theorem qb0_bind_ret {Γ : List (Ty Sig0)} {a t : Ty Sig0} {e : Expr O Γ a}
    {k : Comp O I (a :: Γ) t} {ρ : Env Γ} (hk : (k.eval (.cons (e.eval ρ) ρ)).IsQueryBoundP P 0) :
    ((Comp.bind (.ret e) k).eval ρ).IsQueryBoundP P 0 := by simpa [Comp.eval] using hk

private theorem qb0_bind {Γ : List (Ty Sig0)} {a t : Ty Sig0} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) t} {ρ : Env Γ} (hc : (c.eval ρ).IsQueryBoundP P 0)
    (hk : ∀ x, (k.eval (.cons x ρ)).IsQueryBoundP P 0) :
    ((Comp.bind c k).eval ρ).IsQueryBoundP P 0 := by
  simpa [Comp.eval] using isQueryBoundP_bind hc (fun x _ => hk x)

private theorem qb0_query {Γ : List (Ty Sig0)} {g : I.Tag} {e : Expr O Γ (I.dom g)} {ρ : Env Γ}
    (hg : ¬ P (I.enc g (e.eval ρ))) :
    ((Comp.query g e : Comp O I Γ (I.cod g)).eval ρ).IsQueryBoundP P 0 := by
  simp only [Comp.eval, isQueryBoundP_map_iff, isQueryBoundP_query_iff]; exact fun h => False.elim (hg h)

end CompQueryHelpers

private theorem isQueryBoundP_e2eBhAdapterIface_fwdU
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool) (n : ℕ) :
    ((e2eBhAdapterIface S ℓ).fwdU n).IsQueryBoundP (fun q => bhClassifyTarget pKi pCtl pInst q = true) 0 :=
  (isQueryBoundP_query_iff (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
    (fun q => bhClassifyTarget pKi pCtl pInst q = true) (Sum.inl n) 0).2 (by simp [bhClassifyTarget])

private theorem simulateQ_run_stateT_of_step_le {ι κ σ α : Type} {G : OracleSpec κ} {T : OracleSpec ι}
    {P_src : κ → Prop} [DecidablePred P_src] {P_tgt : ι → Prop} [DecidablePred P_tgt]
    {impl : QueryImpl G (StateT σ (OracleComp T))}
    (hstep : ∀ q s, ((impl q).run s).IsQueryBoundP P_tgt (if P_src q then 1 else 0))
    {oa : OracleComp G α} {n : ℕ} (hoa : oa.IsQueryBoundP P_src n) (s : σ) :
    ((simulateQ impl oa).run s).IsQueryBoundP P_tgt n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure a => simp [simulateQ_pure]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa; rw [simulateQ_query_bind, StateT.run_bind]
    by_cases hp : P_src q
    · have hpos : 0 < n := hoa.1.resolve_left (not_not.mpr hp)
      refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (by simpa [hp] using hoa.2 z.1) z.2).mono ?_
      simp only [hp, ↓reduceIte]; omega
    · refine (isQueryBoundP_bind (hstep q s) fun z _ => ih z.1 (by simpa [hp] using hoa.2 z.1) z.2).mono ?_
      simp only [hp, ↓reduceIte]; omega

private theorem isQueryBoundP_congr_pred_local {ι α : Type} {spec : OracleSpec ι}
    {p q : ι → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x ↔ q x)
    {oa : OracleComp spec α} {n : ℕ} (h : oa.IsQueryBoundP p n) : oa.IsQueryBoundP q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1.imp (mt (hpq t).mpr) id, fun u => ?_⟩
    by_cases ht : p t
    · simpa [ht, (hpq t).mp ht] using ih u (by simpa [ht] using h.2 u)
    · simpa [ht, mt (hpq t).mpr ht] using ih u (by simpa [ht] using h.2 u)

private theorem isQueryBoundP_adapterProg_eval
    (R : CostedReduction (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
      (bhGameSpec S ℓ (BitVec 512)) (e2eBhAdapterCodec S ℓ) .unit .unit .bool .bool)
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    (hinit : (R.init.eval (.cons () .nil)).IsQueryBoundP (fun q => bhClassifyTarget pKi pCtl pInst q = true) 0)
    (hfin : ∀ s' b, (R.finish.eval (.cons s' (.cons b .nil))).IsQueryBoundP (fun q => bhClassifyTarget pKi pCtl pInst q = true) 0)
    (hhandle : ∀ s t, (R.handle.eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) (if bhClassifyGameOnly pKi pCtl pInst t then 1 else 0))
    (A : CliGameAdversary S ℓ (BitVec 512)) (n : ℕ)
    (h : A.run.IsQueryBoundP (fun q => bhClassifyComposed pKi pCtl pInst q = true) n) :
    (R.eval (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) n := by
  let P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop := fun q => bhClassifyTarget pKi pCtl pInst q = true
  have hstep : ∀ q s, ((R.impl q).run s).IsQueryBoundP P_tgt (if bhClassifyGame pKi pCtl pInst q = true then 1 else 0) := fun q s => by
    cases q with
    | inl m =>
      show ((e2eBhAdapterIface S ℓ).fwdU m >>= fun a => pure (a, s)).IsQueryBoundP P_tgt 0
      exact isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_e2eBhAdapterIface_fwdU pKi pCtl pInst m) (fun a _ => isQueryBoundP_pure P_tgt (a, s) 0)
    | inr t =>
      show (R.handle.eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil)) >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec t p.1, p.2)).IsQueryBoundP P_tgt (if bhClassifyGameOnly pKi pCtl pInst t = true then 1 else 0)
      simpa only [Nat.add_zero] using isQueryBoundP_bind (hhandle s t) (fun p _ => isQueryBoundP_pure P_tgt ((e2eBhAdapterCodec S ℓ).rdec t p.1, p.2) 0)
  have hsim := simulateQ_run_stateT_of_step_le hstep (isQueryBoundP_bhAdvRun pKi pCtl pInst A n h)
  unfold CostedReduction.eval
  exact (isQueryBoundP_bind hinit fun ⟨_, s⟩ _ => isQueryBoundP_bind (hsim s) fun ⟨b, s'⟩ _ => hfin s' b).mono (by omega)

private theorem perInstanceQueryBounds_of_eval
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (A : CliGameAdversary S ℓ (BitVec 512)) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hEval : ∀ pKi pCtl pInst n,
      A.run.IsQueryBoundP (fun q => bhClassifyComposed pKi pCtl pInst q = true) n →
      B_A.IsQueryBoundP (fun q => bhClassifyTarget pKi pCtl pInst q = true) n)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false) q = true) b.q_ro ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..) (fun _ => false) (fun _ => false) q = true) S.N_send_tot ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..) (fun _ => false) (fun _ => false) q = true) S.N_recv_tot ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true) b.q_total ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true) b.q_on ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true) S.N_send_tot ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true) qStart ∧
    B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true) (∑ k ∈ Finset.range qStart, qs k) ∧
    (∀ k < qStart, B_A.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) q = true) (qs k)) := by
  rcases hA with ⟨⟨hRo, hSend, hRecv, hTot, hOn, hCtl, hDr⟩, hStart, hInst⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> first | (cases kq <;> simp [bhClassifyComposed]) | simp [bhClassifyComposed]) hRo)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> first | (cases kq <;> simp [bhClassifyComposed]) | simp [bhClassifyComposed]) hSend)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> first | (cases kq <;> simp [bhClassifyComposed]) | simp [bhClassifyComposed]) hRecv)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> simp [bhClassifyComposed]) hTot)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> first | (cases kq <;> simp [bhClassifyComposed]) | simp [bhClassifyComposed]) hOn)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> simp [bhClassifyComposed]) hCtl)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> simp [bhClassifyComposed]) hStart)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> simp [bhClassifyComposed]) hDr)
  · exact hEval _ _ _ _ (isQueryBoundP_congr_pred_local (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> simp [bhClassifyComposed, bhIsInstQueryWithSpqr]) (hInst k hk))

private theorem cliAdapterHandle_queries :
    (cliAdapterHandle decT encT S ℓ).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [cliAdapterHandle, cliAdapterKiOrCtlArm, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm,
    cliAdapterIjArm, adapterCrArm, cliQuery, Comp.queries]

set_option linter.unusedSimpArgs false in
private theorem isQueryBoundP_cliAdapterHandle_eval_ij_cr
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    (s : (cliAdapterStateTy S ℓ).denote) (i : ℕ) (sq : (Party × Bytes) ⊕ Party) (hpFalse : pInst i = false) :
    ((cliAdapterHandle decT encT S ℓ).eval
      (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i, match sq with | .inl pc => .inl (.inr pc) | .inr p => .inr p⟩)) .nil))).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) 0 := by
  let P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop := fun q => bhClassifyTarget pKi pCtl pInst q = true
  rcases sq with ⟨p, c⟩ | p
  · unfold cliAdapterHandle
    refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_))))
    unfold cliAdapterIjArm cliQuery
    repeat' first
      | with_reducible exact qb0_ret P_tgt
      | with_reducible apply qb0_ite P_tgt
      | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
      | with_reducible apply qb0_bind_ret P_tgt
      | refine qb0_bind P_tgt (qb0_query P_tgt (by
          simp only [P_tgt, e2eBhAdapterIface, e2eAdapterIface, bhClassifyTarget, bhClassifyTargetOnly,
            Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get, hpFalse, Bool.false_eq_true, not_false_eq_true])) (fun _ => ?_)
  · unfold cliAdapterHandle
    refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl ?_))))
    unfold adapterCrArm
    refine qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_bind P_tgt (qb0_query P_tgt ?_) (fun _ => qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_ret P_tgt)))
    simp [P_tgt, e2eBhAdapterIface, e2eAdapterIface, bhClassifyTarget, bhClassifyTargetOnly, Expr.eval, Expr.v0, Expr.v1, Expr.v5, Env.get, hpFalse]

set_option linter.unusedSimpArgs false in
private theorem isQueryBoundP_cliAdapterHandle_eval
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    (s : (cliAdapterStateTy S ℓ).denote) (t : (bhGameSpec S ℓ (BitVec 512)).Domain) :
    ((cliAdapterHandle decT encT S ℓ).eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) (if bhClassifyGameOnly pKi pCtl pInst t then 1 else 0) := by
  let P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop := fun q => bhClassifyTarget pKi pCtl pInst q = true
  by_cases hp : bhClassifyGameOnly pKi pCtl pInst t = true
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h hp), ← cliAdapterHandle_queries (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)]
    exact Comp.queryBound_eval P_tgt (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      (isQueryBoundP_e2eBhAdapterIface_fwdU pKi pCtl pInst) _ _
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hp h)]
    have hpFalse : bhClassifyGameOnly pKi pCtl pInst t = false := Bool.eq_false_iff.mpr hp
    rcases t with (kq | ⟨sid⟩) | ⟨i, (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
    · simp only [bhClassifyGameOnly] at hpFalse
      unfold cliAdapterHandle; refine qb0_caseSum_inl P_tgt rfl ?_; unfold cliAdapterKiOrCtlArm cliQuery
      refine qb0_caseSum_inl P_tgt rfl (qb0_bind P_tgt (qb0_query P_tgt ?_) (fun _ => qb0_ret P_tgt))
      simp [P_tgt, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec, bhClassifyTarget, bhClassifyTargetOnly,
        Expr.eval, Expr.v0, Env.get, keyIndQdec_keyIndQenc, hpFalse]
    · simp only [bhClassifyGameOnly] at hpFalse
      unfold cliAdapterHandle; refine qb0_caseSum_inl P_tgt rfl ?_; unfold cliAdapterKiOrCtlArm cliQuery
      refine qb0_caseSum_inr P_tgt rfl (qb0_bind P_tgt (qb0_query P_tgt ?_) (fun _ =>
        qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_ret P_tgt))))
      simp [P_tgt, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec, bhCtlUnStart, bhClassifyTarget, bhClassifyTargetOnly,
        Expr.eval, Expr.v0, Env.get, sidOfV_sidV, hpFalse]
    · simp only [bhClassifyGameOnly] at hpFalse
      unfold cliAdapterHandle; refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_); unfold cliAdapterTrArm cliQuery
      refine qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_bind P_tgt (qb0_query P_tgt ?_) (fun _ => qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_ret P_tgt)))
      simp [P_tgt, e2eBhAdapterIface, e2eAdapterIface, bhClassifyTarget, bhClassifyTargetOnly, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, hpFalse]
    · simp only [bhClassifyGameOnly] at hpFalse
      unfold cliAdapterHandle; refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_)); unfold cliAdapterChArm cliQuery
      refine qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_bind P_tgt (qb0_query P_tgt ?_) (fun _ => qb0_caseOpt P_tgt (qb0_ret P_tgt) (fun _ => qb0_ret P_tgt)))
      simp [P_tgt, e2eBhAdapterIface, e2eAdapterIface, bhClassifyTarget, bhClassifyTargetOnly, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, hpFalse]
    · simp only [bhClassifyGameOnly] at hpFalse
      unfold cliAdapterHandle; refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_)))
      unfold cliAdapterDlArm cliQuery; cases p <;>
      · repeat' first
          | with_reducible exact qb0_ret P_tgt
          | with_reducible apply qb0_ite P_tgt
          | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
          | with_reducible apply qb0_bind_ret P_tgt
          | refine qb0_bind P_tgt (qb0_query P_tgt (by
              simp only [P_tgt, e2eBhAdapterIface, e2eAdapterIface, bhClassifyTarget, bhClassifyTargetOnly,
                Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get, hpFalse, Bool.false_eq_true, not_false_eq_true])) (fun _ => ?_)
    · exact isQueryBoundP_cliAdapterHandle_eval_ij_cr decT encT pKi pCtl pInst s i (.inl (p, c)) hpFalse
    · exact isQueryBoundP_cliAdapterHandle_eval_ij_cr decT encT pKi pCtl pInst s i (.inr p) hpFalse

theorem isQueryBoundP_cliToModelAdapterProg_eval
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    (A : CliGameAdversary S ℓ (BitVec 512)) (n : ℕ)
    (h : A.run.IsQueryBoundP (fun q => bhClassifyComposed pKi pCtl pInst q = true) n) :
    ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) n :=
  isQueryBoundP_adapterProg_eval decT encT _ pKi pCtl pInst (qb0_ret _) (fun _ _ => qb0_ret _)
    (isQueryBoundP_cliAdapterHandle_eval decT encT pKi pCtl pInst) A n h

/-- Per-instance `IsQueryBoundP` transfer for `cliToModelAdapterProg`. -/
theorem cliToModelAdapterProg_perInstanceQueryBounds
    (A : CliGameAdversary S ℓ (BitVec 512))
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let B_A :=
      (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget
        (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false) q = true)
      b.q_ro ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget
        (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
        (fun _ => false) (fun _ => false) q = true)
      S.N_send_tot ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget
        (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
        (fun _ => false) (fun _ => false) q = true)
      S.N_recv_tot ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true)
      b.q_total ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      S.N_send_tot ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
      (∑ k ∈ Finset.range qStart, qs k) ∧
    (∀ k < qStart, B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) q = true)
      (qs k)) := by
  have ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := perInstanceQueryBounds_of_eval _ A b qStart qs
    (fun pKi pCtl pInst n h => isQueryBoundP_cliToModelAdapterProg_eval decT encT pKi pCtl pInst A n h) hA
  exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩

end CostAndQueryBounds

/-! ## Experiment equivalence with `L_bh` -/

section ExperimentEquivalence
attribute [local simp] env_get_zero env_get_succ

private theorem probComp_bind_congr_support {α β : Type} (oa : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support oa, f a = g a) : oa >>= f = oa >>= g := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t mx ih =>
    simp only [bind_assoc]; congr 1; funext u
    exact ih u fun a ha => h a (by simp only [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

private theorem probComp_bind_eq_map_bind {α β γ : Type} (oa : ProbComp α) {f : α → ProbComp γ}
    {g : α → ProbComp β} (m : β → γ) (h : ∀ a ∈ support oa, f a = m <$> g a) :
    (oa >>= f) = m <$> (oa >>= g) := by
  rw [map_bind]; exact probComp_bind_congr_support oa h

private theorem stateT_run_monadLift_mem_support {σ α β : Type} {m : ProbComp α}
    {k : α → StateT σ ProbComp β} {s : σ} {out : β × σ}
    (h : out ∈ support ((liftM m >>= k).run s)) : ∃ a ∈ support m, out ∈ support ((k a).run s) := by
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  rcases h with ⟨⟨a, s'⟩, ⟨a', ha', hpair⟩, hk⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨a, ha', hk⟩

private theorem stateT_get_mem {σ α : Type} {k : σ → StateT σ ProbComp α} {st : σ} {out : α × σ}
    (h : out ∈ support ((get >>= k).run st)) : out ∈ support ((k st).run st) := by
  simpa only [StateT.run_bind, StateT.run_get, pure_bind] using h

private theorem stateT_set_bind_mem {σ α : Type} {s1 : σ} {k : PUnit → StateT σ ProbComp α}
    {st : σ} {out : α × σ}
    (h : out ∈ support (((set s1 : StateT σ ProbComp PUnit) >>= k).run st)) :
    out ∈ support ((k ()).run s1) := by
  simpa only [StateT.run_bind, StateT.run_set, pure_bind] using h

private theorem stateT_pure_mem {σ α : Type} {a : α} {st : σ} {out : α × σ}
    (h : out ∈ support ((pure a : StateT σ ProbComp α).run st)) : out = (a, st) := by
  simpa only [StateT.run_pure, support_pure, Set.mem_singleton_iff] using h

private theorem stateT_set_pure_mem {σ α : Type} {s1 : σ} {a : α} {st : σ} {out : α × σ}
    (h : out ∈ support (((set s1 : StateT σ ProbComp PUnit) >>= fun _ => pure a).run st)) :
    out = (a, s1) :=
  stateT_pure_mem (stateT_set_bind_mem h)

private theorem stateT_pure_bind_mem {σ α β : Type} {a : α} {k : α → StateT σ ProbComp β}
    {st : σ} {out : β × σ}
    (h : out ∈ support (((pure a : StateT σ ProbComp α) >>= k).run st)) :
    out ∈ support ((k a).run st) := by
  simpa only [StateT.run_bind, StateT.run_pure, pure_bind] using h

private theorem stateT_ite_pure_mem {σ α : Type} {c : Prop} [Decidable c] {a : α}
    {k : StateT σ ProbComp α} {st : σ} {out : α × σ}
    (h : out ∈ support ((if c then pure a else k).run st)) :
    (c ∧ out = (a, st)) ∨ (¬ c ∧ out ∈ support (k.run st)) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, stateT_pure_mem h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

private theorem stateT_ite_mem {σ α : Type} {c : Prop} [Decidable c]
    {k1 k2 : StateT σ ProbComp α} {st : σ} {out : α × σ}
    (h : out ∈ support ((if c then k1 else k2).run st)) :
    (c ∧ out ∈ support (k1.run st)) ∨ (¬ c ∧ out ∈ support (k2.run st)) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

private theorem e2eReadProstVarint_eq : ∀ bs : List (BitVec 8),
    CryptoVerification.E2E.Costed.e2eReadProstVarint bs = CryptoVerification.E2E.bhReadProstVarint bs
  | [] => rfl
  | b :: rest => by
    simp only [CryptoVerification.E2E.Costed.e2eReadProstVarint, CryptoVerification.E2E.bhReadProstVarint]
    split_ifs
    · rfl
    · rw [e2eReadProstVarint_eq rest]

private theorem e2eDecodePreKeyRaw_eq (c : Bytes) :
    CryptoVerification.E2E.Costed.e2eDecodePreKeyRaw c = CryptoVerification.E2E.bhDecodePreKeyMsgERaw c := by
  have hOpt : ∀ bs, CryptoVerification.E2E.Costed.e2eParseOptPreKeyId bs = CryptoVerification.E2E.bhParseOptPreKeyId bs
    | [] => rfl | b :: rest => by simp only [CryptoVerification.E2E.Costed.e2eParseOptPreKeyId, CryptoVerification.E2E.bhParseOptPreKeyId, e2eReadProstVarint_eq]
  have hU32 : ∀ k bs, CryptoVerification.E2E.Costed.e2eParseUint32Field k bs = CryptoVerification.E2E.bhParseUint32Field k bs
    | _, [] => rfl | k, b :: rest => by simp only [CryptoVerification.E2E.Costed.e2eParseUint32Field, CryptoVerification.E2E.bhParseUint32Field, e2eReadProstVarint_eq]
  have hInn : ∀ bs, CryptoVerification.E2E.Costed.e2eParseInnerMsgField bs = CryptoVerification.E2E.bhParseInnerMsgFieldWithRest bs
    | [] => rfl
    | b :: rest => by
      by_cases hb : b = 0x22#8
      · subst hb; simp only [CryptoVerification.E2E.Costed.e2eParseInnerMsgField, CryptoVerification.E2E.bhParseInnerMsgFieldWithRest, e2eReadProstVarint_eq]
      · simp [CryptoVerification.E2E.Costed.e2eParseInnerMsgField, CryptoVerification.E2E.bhParseInnerMsgFieldWithRest, hb]
  rcases c with _ | ⟨t, _ | ⟨v, proto⟩⟩
  · rfl
  · rfl
  · simp only [CryptoVerification.E2E.Costed.e2eDecodePreKeyRaw, CryptoVerification.E2E.bhDecodePreKeyMsgERaw, hOpt, hU32, hInn]; rfl

theorem e2eDecodePreKeyMsg_eq (c : Bytes) :
    CryptoVerification.E2E.Costed.e2eDecodePreKeyMsg c = bhDecodePreKeyMsgE c := by
  unfold CryptoVerification.E2E.Costed.e2eDecodePreKeyMsg bhDecodePreKeyMsgE
  rw [e2eDecodePreKeyRaw_eq]; cases CryptoVerification.E2E.bhDecodePreKeyMsgERaw c <;> rfl

private theorem parsePreKeyWire_eval_eq (ℓ : ℕ) (c : Bytes) :
    E2EPureOp.eval ℓ .parsePreKeyWire c =
      (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)) := by
  change (e2ePureOps ℓ).eval .parsePreKeyWire c = _
  rw [Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePureOps_eval_parsePreKeyWire_lossless, e2eDecodePreKeyMsg_eq]; rfl

private theorem partneredInnerBytes_isSome_eq_updateInstMeta_fst {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (inst : BHAdapterInstMeta S) (c : Bytes) (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hm : bhDecodePreKeyMsgE c = some m) :
    (match E2EPureOp.eval ℓ .partneredInnerBytes (inst.bobAccepted, (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, c))) with
     | none => false | some _ => true) = (bhShallowUpdateInstMeta inst false false c).1 := by
  dsimp only [E2EPureOp.eval, bhShallowUpdateInstMeta]
  rw [Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePartneredInnerBytes_lossless, e2eDecodePreKeyMsg_eq, hdrOfV_hdrV, hm]
  cases inst.bobAccepted
  · simp only [Bool.not_false, ↓reduceIte]
    have hExp : CryptoVerification.E2E.Costed.e2eExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner =
      bhExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner := rfl
    rw [hExp]
    cases (c == wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner).bytes) <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hHdr : CryptoVerification.E2E.Costed.e2eHdrOfPreKeyMsg m = bhHdrOfPreKeyMsg m := rfl
    rw [hHdr]
    cases (bhHdrOfPreKeyMsg m == inst.hdr) <;> rfl

private theorem bh_split_wrapWhisperWire (y : Bytes) :
    bhShallowSplitWhisper (bhShallowWrapWhisper y) = if y.isEmpty then none else some y := by
  cases y with | nil => rfl | cons b bs => simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem encodeSessionRecord_instMetaToV_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {C : Crypto} {K : MlKem}
    (inst : BHAdapterInstMeta S) (g : GhostState Bytes)
    (hg : Computational.Proofs.E2E.Dsl.SmReachInvParty.PartyReachInv C K g) :
    e2eEncodeSessionRecord (ℓ := ℓ) ((instMetaToV (ℓ := ℓ) inst).1, g) = bhBinStateOfParty inst g := by
  dsimp only [instMetaToV]; rw [hg.encodeSessionRecord_lossless]
  unfold bhBinStateOfParty CryptoVerification.E2E.binStateOfUnderExtras CryptoVerification.E2E.encodeRecordUnderExtras e2eRecordExtras
  rw [hdrOfV_hdrV]; cases g.party <;> rfl

private theorem bhE2EStepLocalSm_support_cases {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} {i : ℕ}
    {sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain}
    {out : CryptoVerification.E2E.BHE2ESmResp ℓ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i sq)) :
    (out.1 = (none, none, none) ∧ (out.2 = σ ∨ ∃ im', out.2 = { σ with instMeta := σ.instMeta.set i im' })) ∨
    ∃ d im gs q' r gs',
      σ.insts[i]? = some d ∧ σ.instMeta[i]? = some im ∧ d.gs = some gs ∧
      (r, gs') ∈ support ((CryptoGames.SM.oracleImplR
        (CryptoVerification.E2E.sessionSchemeFixedSpk
          (CryptoVerification.E2E.paramsIdsWithSpqr C
            (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB)
          ℓ d.spkCoins) (2 + 1) qep
        (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) q').run gs) ∧
      (∀ p m optR, sq = .inl (.inl (.inl (.inl (p, m, optR)))) → q' = sq) ∧
      (∀ p m0 m1 optR, sq = .inl (.inl (.inl (.inr (p, m0, m1, optR)))) → q' = sq) ∧
      (∀ p, sq = .inr p → q' = sq) ∧
      out = (CryptoVerification.E2E.bhPackSmResp q' r,
        { σ with insts := σ.insts.set i { d with gs := some gs' },
                 instMeta := σ.instMeta.set i (if !im.bobAccepted && CryptoVerification.E2E.bhIsBobAcceptSMResp q' r then
                   { im with bobAccepted := true, ikACorrAtAccept := CryptoVerification.E2E.bhE2EInstIkACorr σ d } else im) }) := by
  unfold CryptoVerification.E2E.bhE2EStepLocalSm at hout
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σ i
  · simp only [hcl, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact Or.inl ⟨rfl, Or.inl rfl⟩
  simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hout
  cases hd : σ.insts[i]? with
  | none => simp only [hd, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact Or.inl ⟨rfl, Or.inl rfl⟩
  | some d =>
    cases him : σ.instMeta[i]? with
    | none => simp only [hd, him, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact Or.inl ⟨rfl, Or.inl rfl⟩
    | some im =>
      simp only [hd, him] at hout
      by_cases hcorr : !im.bobAccepted && CryptoVerification.E2E.bhIsBobRecvSMQuery sq && CryptoVerification.E2E.bhE2EInstIkACorr σ d
      · simp only [hcorr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact Or.inl ⟨rfl, Or.inr ⟨_, rfl⟩⟩
      simp only [hcorr, Bool.false_eq_true, ↓reduceIte] at hout
      cases hgs : d.gs with
      | none => simp only [hgs, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact Or.inl ⟨rfl, Or.inl rfl⟩
      | some gs =>
        simp only [hgs] at hout
        let Ret (sq0 : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) : Prop :=
          (out.1 = (none, none, none) ∧ (out.2 = σ ∨ ∃ im', out.2 = { σ with instMeta := σ.instMeta.set i im' })) ∨
          ∃ d im gs q' r gs',
            σ.insts[i]? = some d ∧ σ.instMeta[i]? = some im ∧ d.gs = some gs ∧
            (r, gs') ∈ support ((CryptoGames.SM.oracleImplR
              (CryptoVerification.E2E.sessionSchemeFixedSpk
                (CryptoVerification.E2E.paramsIdsWithSpqr C
                  (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                ℓ d.spkCoins) (2 + 1) qep
              (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) q').run gs) ∧
            (∀ p m optR, sq0 = .inl (.inl (.inl (.inl (p, m, optR)))) → q' = sq0) ∧
            (∀ p m0 m1 optR, sq0 = .inl (.inl (.inl (.inr (p, m0, m1, optR)))) → q' = sq0) ∧
            (∀ p, sq0 = .inr p → q' = sq0) ∧
            out = (CryptoVerification.E2E.bhPackSmResp q' r,
              { σ with insts := σ.insts.set i { d with gs := some gs' },
                       instMeta := σ.instMeta.set i (if !im.bobAccepted && CryptoVerification.E2E.bhIsBobAcceptSMResp q' r then
                         { im with bobAccepted := true, ikACorrAtAccept := CryptoVerification.E2E.bhE2EInstIkACorr σ d } else im) })
        have hStd : ∀ {sq0} q', (∀ p m optR, sq0 = .inl (.inl (.inl (.inl (p, m, optR)))) → q' = sq0) →
            (∀ p m0 m1 optR, sq0 = .inl (.inl (.inl (.inr (p, m0, m1, optR)))) → q' = sq0) →
            (∀ p, sq0 = .inr p → q' = sq0) →
            out ∈ support (do
              let (r, gs') ← (CryptoGames.SM.oracleImplR
                (CryptoVerification.E2E.sessionSchemeFixedSpk
                  (CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                  ℓ d.spkCoins) (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) q').run gs
              let accepted := CryptoVerification.E2E.bhIsBobAcceptSMResp q' r
              let im' := if !im.bobAccepted && accepted then { im with bobAccepted := true, ikACorrAtAccept := CryptoVerification.E2E.bhE2EInstIkACorr σ d } else im
              pure (CryptoVerification.E2E.bhPackSmResp q' r, { σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' })) →
            Ret sq0 := fun q' h1 h2 h3 hrun => by
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrun
          rcases hrun with ⟨⟨r, gs'⟩, hr, rfl⟩; exact Or.inr ⟨d, im, gs, q', r, gs', hd, him, hgs, hr, h1, h2, h3, rfl⟩
        have hPure : ∀ {sq0}, out ∈ support (pure ((none, none, none), σ) : ProbComp _) → Ret sq0 := fun hp => by
          simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact Or.inl ⟨rfl, Or.inl rfl⟩
        rw [← hd, ← him]; change Ret sq
        rcases sq with (((qTr | qCh) | ⟨pDl, cDl⟩) | ⟨pIj, cIj⟩) | qCr
        · exact hStd _ (fun _ _ _ _ => rfl) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
        · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ => rfl) (fun _ h => nomatch h) hout
        · cases pDl <;> dsimp only at hout
          · split_ifs at hout
            · exact hPure hout
            · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
          · split_ifs at hout <;> (cases hdec : bhDecodePreKeyMsgE cDl <;> rw [hdec] at hout <;> dsimp only at hout)
            · exact hPure hout
            · split_ifs at hout
              · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
              · exact hPure hout
            · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
            · split_ifs at hout
              · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
              · exact hPure hout
        · cases pIj <;> dsimp only at hout
          · split_ifs at hout
            · exact hPure hout
            · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
          · split_ifs at hout
            · exact hPure hout
            · cases hdec : bhDecodePreKeyMsgE cIj <;> rw [hdec] at hout <;> dsimp only at hout
              · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
              · split_ifs at hout
                · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h) hout
                · exact hPure hout
        · exact hStd _ (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ _ => rfl) hout

private theorem bhE2EStepLocalSm_cr_partyReachInv {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (hReach : Computational.Proofs.E2E.Dsl.SmReachInv.DrvSmReachInv C K σ)
    (i : ℕ) (p : Party) {r1 : Option Bytes} {r2 : Option (CryptoGames.SM.RecvResult (Plain ℓ))}
    {g : GhostState Bytes} {σ' : BHE2EDrvState S ℓ}
    (hout : ((r1, r2, some g), σ') ∈ support (CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i (.inr p))) :
    Computational.Proofs.E2E.Dsl.SmReachInvParty.PartyReachInv C K g := by
  rcases bhE2EStepLocalSm_support_cases C K qep decT encT hout with ⟨h1, _⟩ | ⟨d, im, gs, q', r, gs', hd, _, hgs, hcr, _, _, hq', hEq⟩
  · simp at h1
  · have hqEq := hq' p rfl; subst hqEq
    have hrEq : r = some g := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).1).2).2.symm
    subst hrEq
    change (some g, gs') ∈ support ((CryptoGames.SM.corrR (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) p).run gs) at hcr
    unfold CryptoGames.SM.corrR at hcr; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr
    split_ifs at hcr
    · simp [StateT.run_pure] at hcr
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hcr
      rcases hcr with ⟨rfl, _⟩; exact (hReach d (List.mem_of_getElem? hd) gs hgs).party p

private theorem versionByte_ne_wireWhisper (v : BitVec 8) :
    CryptoGames.LibsignalSession.versionByte v ≠ wireWhisper :=
  (by decide : ∀ w : BitVec 8, CryptoGames.LibsignalSession.versionByte w ≠ wireWhisper) v

private theorem mut_exec_bind {σ α β : Type} (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    (m >>= f).exec s = match m.exec s with | (.error e, s') => (.error e, s') | (.ok a, s') => (f a).exec s' := by
  unfold CryptoGames.LibsignalSession.Mut.exec; rw [ExceptT.run_bind, StateT.run_bind]
  cases m.run.run s with | mk res _ => cases res <;> rfl

private theorem mut_exec_get {σ : Type} (s : σ) : (get : CryptoGames.LibsignalSession.Mut σ σ).exec s = (.ok s, s) := rfl
private theorem mut_exec_set {σ : Type} (s' s : σ) : (set s' : CryptoGames.LibsignalSession.Mut σ PUnit).exec s = (.ok (), s') := rfl
private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) : (pure a : CryptoGames.LibsignalSession.Mut σ α).exec s = (.ok a, s) := rfl

private theorem fixedSpk_send_wire_props (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ : ℕ)
    (s : BitVec 256) (g : GhostState Bytes) (pt : Plain ℓ) (r : BitVec 512) :
    let ct := ((CryptoVerification.E2E.sessionSchemeFixedSpk
      (CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
      ℓ s).send g pt r).2
    ct.length ≤ 32 * (ℓ / 32) + 450 ∧ ∀ rest, ct ≠ wireWhisper :: rest := by
  dsimp only [CryptoVerification.E2E.sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.send,
    CryptoGames.LibsignalSession.SessionState.messageEncrypt]
  rcases hfrom : CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState.exec g.session with ⟨_ | o0, taken⟩
  · exact ⟨by simp, fun _ h => nomatch h⟩
  · dsimp only; let P0 := CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB
    rcases henc : (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt P0.C P0.codec P0.spqr
        pt.toList (g.session.encryptAddresses (P0.sendAddrs g.party)) r).exec o0 with ⟨_ | msg, o1⟩
    · exact ⟨by simp, fun _ h => nomatch h⟩
    · dsimp only; unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt at henc
      rw [mut_exec_bind, mut_exec_get] at henc; dsimp only at henc
      cases hpan : P0.spqr.sendPanics o0.pqrState r
      · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
        rcases hsp : P0.spqr.send o0.pqrState r with _ | ⟨newPq, pqKey, pqMsg⟩
        · rw [hsp] at henc; cases henc
        · rw [hsp] at henc; dsimp only at henc; rw [mut_exec_bind] at henc
          rcases hnext : o0.senderChainKey.nextChainKey P0.C.F with _ | ckNext
          · rw [hnext] at henc; cases henc
          · rw [hnext] at henc; dsimp only [CryptoGames.LibsignalSession.liftE] at henc; rw [mut_exec_pure] at henc; dsimp only at henc; rw [mut_exec_bind, mut_exec_set] at henc; dsimp only at henc; rw [mut_exec_pure] at henc
            injection henc with hok _; injection hok with hmsg; rw [← hmsg]
            have hct : (CryptoGames.LibsignalSession.aesCbcEncrypt C.E
                ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).cipherKey
                ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).iv pt.toList).length ≤ 32 * (ℓ / 32 + 2) := by
              rw [Computational.Proofs.E2E.Dsl.ClampsLossless.aesCbcEncrypt_length_eq]; omega
            have haddr : ∀ a ∈ g.session.encryptAddresses (P0.sendAddrs g.party), a.length ≤ 128 := fun a ha => by
              unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses at ha
              cases hp : g.session.pendingPreKey
              · simp [hp] at ha
              · simp only [hp, ↓reduceIte] at ha; cases hgP : g.party <;> (rw [hgP] at ha; exact Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128 _ _ _ a ha)
            refine ⟨Computational.Proofs.E2E.Dsl.ClampsLossless.signalMsgNew_serialized_length_le C.F o0.sessionVersion _ _
              o0.senderRatchetKey.publicKey o0.senderChainKey.index o0.previousCounter _ o0.localIdentityKey o0.remoteIdentityKey
              pqMsg hct (Computational.Proofs.E2E.Dsl.SmReachInvParty.spqrV1Send_pqMsg_length_le_96 C.F K o0.pqrState r hsp) haddr,
              fun rest hcons => versionByte_ne_wireWhisper o0.sessionVersion (List.cons.inj hcons).1⟩
      · simp only [hpan, ↓reduceIte] at henc; rw [mut_exec_bind] at henc; cases henc

private def DrvNoWhisperTrans {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) : Prop :=
  ∀ d ∈ σ.insts, ∀ gs ∈ d.gs, ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest

private theorem drvNoWhisperTrans_compositionLocalStart {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool) {σ : BHE2EDrvState S ℓ} (h : DrvNoWhisperTrans σ)
    (sid : SignalPqxdh.SessionId S) {out : Option ℕ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (CryptoVerification.E2E.compositionLocalStart ki C K bMode? σ sid)) :
    DrvNoWhisperTrans out.2 := by
  unfold CryptoVerification.E2E.compositionLocalStart at hout
  split at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h
  · simp only [mem_support_bind_iff] at hout; rcases hout with ⟨⟨kr1, st1⟩, -, hout⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨kr2, st2⟩, -, ac, -, rfl⟩; unfold CryptoVerification.E2E.bhE2EFinishStartSpk
      split
      · split_ifs
        · intro d hd gs hgs; rcases List.mem_append.mp hd with hd0 | hd1
          · exact h d hd0 gs hgs
          · simp only [List.mem_singleton] at hd1; subst hd1; rcases Option.mem_map.mp hgs with ⟨b, -, rfl⟩
            intro rec_ hrec; simp [CryptoGames.SM.initState] at hrec
        · exact h
      · exact h
    | _ => simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h

private theorem epMgmt_trans_eq {ℓ : ℕ} {gs s1 : CryptoGames.SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (hep : gs.epMgmt Δ qep P bad = some s1) : s1.trans = gs.trans := by
  unfold CryptoGames.SM.GameState.epMgmt at hep
  split_ifs at hep <;> cases hep <;> simp [CryptoGames.SM.GameState.leak]

private theorem noWhisper_oracleImplR (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ Δ qep : ℕ)
    (s : BitVec 256) (cfg : CryptoGames.SM.ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (qry : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {gs : CryptoGames.SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (h : ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest)
    {out : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range qry ×
      CryptoGames.SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hout : out ∈ support ((CryptoGames.SM.oracleImplR
      (CryptoVerification.E2E.sessionSchemeFixedSpk
        (CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ s) Δ qep cfg qry).run gs)) :
    ∀ rec_ ∈ out.2.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest := by
  let sm := CryptoVerification.E2E.sessionSchemeFixedSpk
    (CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB) ℓ s
  have hAcc : ∀ P st' pos, ∀ rec_ ∈ (gs.accept P st' pos).trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest :=
    fun P st' pos rec_ hrec => h rec_ (by simp only [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, List.mem_filter] at hrec; exact hrec.1)
  rcases qry with (((⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change out ∈ support ((CryptoGames.SM.transmitR sm Δ qep cfg (P, m, optR)).run gs) at hout
    unfold CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl at hout
    have hout := stateT_get_mem hout
    rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
    have hout := stateT_get_mem hout
    rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
    obtain ⟨⟨coins, bad⟩, -, hout⟩ := stateT_run_monadLift_mem_support hout
    dsimp only at hout
    rcases hep : gs.epMgmt Δ qep P bad with _ | s1
    · rw [hep] at hout; rcases stateT_pure_mem hout with rfl; exact h
    · rw [hep] at hout; dsimp only at hout; rcases stateT_set_pure_mem hout with rfl
      intro rec_ hrec; simp only [CryptoGames.SM.GameState.record, epMgmt_trans_eq hep, List.mem_cons] at hrec
      rcases hrec with rfl | hmem
      · exact (fixedSpk_send_wire_props C K idA idB ℓ s (s1.st P) m coins).2
      · exact h rec_ hmem
  · change out ∈ support ((CryptoGames.SM.challR sm Δ qep cfg (P, m0, m1, optR)).run gs) at hout
    unfold CryptoGames.SM.challR CryptoGames.SM.challImpl at hout
    have hout := stateT_get_mem hout
    rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
    have hout := stateT_get_mem hout
    rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
    obtain ⟨⟨coins, bad⟩, -, hout⟩ := stateT_run_monadLift_mem_support hout
    dsimp only at hout
    rcases hep : gs.epMgmt Δ qep P bad with _ | s1
    · rw [hep] at hout; rcases stateT_pure_mem hout with rfl; exact h
    · rw [hep] at hout; dsimp only at hout
      rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
      rcases stateT_set_pure_mem hout with rfl
      intro rec_ hrec; simp only [CryptoGames.SM.GameState.record, epMgmt_trans_eq hep, List.mem_cons] at hrec
      rcases hrec with rfl | hmem
      · exact (fixedSpk_send_wire_props C K idA idB ℓ s (s1.st P) _ coins).2
      · exact h rec_ hmem
  · change out ∈ support ((CryptoGames.SM.deliverR sm cfg (P, c)).run gs) at hout
    unfold CryptoGames.SM.deliverR at hout
    have hout := stateT_get_mem hout
    rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
    rcases htr : gs.inTransit P.other c with _ | rec0
    · rw [htr] at hout; rcases stateT_pure_mem hout with rfl; exact h
    · rw [htr] at hout; dsimp only at hout
      obtain ⟨rc, -, hout⟩ := stateT_run_monadLift_mem_support hout
      rcases hrecv : sm.receive (gs.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
        rw [hrecv] at hout <;> dsimp only at hout
      · rcases stateT_ite_mem hout with ⟨_, hout⟩ | ⟨_, hout⟩
        · rcases stateT_set_pure_mem hout with rfl; exact h
        · rcases stateT_pure_mem hout with rfl; exact h
      · rcases stateT_ite_mem hout with ⟨_, hout⟩ | ⟨_, hout⟩
        · rcases stateT_set_pure_mem hout with rfl; exact hAcc P st' rec0.pos
        · rcases stateT_set_pure_mem hout with rfl; exact hAcc P st' rec0.pos
  · change out ∈ support ((CryptoGames.SM.injectR sm Δ qep cfg (P, c)).run gs) at hout
    rw [CryptoVerification.E2E.BhAdapterIjHelpersV1.injectR_run] at hout
    split_ifs at hout; · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact h
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨rc, -, rfl⟩; dsimp only [CryptoVerification.E2E.BhAdapterIjHelpersV1.injectPost]
    rcases sm.receive (gs.st P) c rc with _ | ⟨st', t', i', m'⟩; · exact h
    dsimp only; split_ifs <;> first | exact h | exact hAcc P st' ⟨P.other, t', i'⟩
  · change out ∈ support ((CryptoGames.SM.corrR cfg P).run gs) at hout
    unfold CryptoGames.SM.corrR at hout
    have hout := stateT_get_mem hout
    rcases stateT_ite_pure_mem hout with ⟨_, rfl⟩ | ⟨_, hout⟩; · exact h
    rcases stateT_set_pure_mem hout with rfl; exact h

private theorem mem_list_set_or {α : Type} : ∀ (l : List α) (i : ℕ) (x y : α), y ∈ l.set i x → y = x ∨ y ∈ l
  | [], _, _, _, hy => nomatch hy
  | _ :: as, 0, x, y, hy => (List.mem_cons.mp hy).imp id (List.mem_cons_of_mem _)
  | a :: as, i + 1, x, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hmem; · exact Or.inr List.mem_cons_self
    · exact (mem_list_set_or as i x y hmem).imp id (List.mem_cons_of_mem a)

private theorem drvNoWhisperTrans_bhE2EStepLocalSm {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (h : DrvNoWhisperTrans σ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : CryptoVerification.E2E.BHE2ESmResp ℓ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i sq)) :
    DrvNoWhisperTrans out.2 := by
  rcases bhE2EStepLocalSm_support_cases C K qep decT encT hout with ⟨_, h2 | ⟨im', h2⟩⟩ | ⟨d, im, gs, q', r, gs', hd, _, hgs, hstep, _, _, _, rfl⟩
  · rw [h2]; exact h
  · rw [h2]; exact h
  · intro d' hd' gs0 hgs0
    rcases mem_list_set_or σ.insts i { d with gs := some gs' } d' hd' with rfl | hmem
    · simp only [Option.mem_def, Option.some.injEq] at hgs0; subst hgs0
      exact noWhisper_oracleImplR C K d.idA d.idB ℓ (2 + 1) qep d.spkCoins _ q' (h d (List.mem_of_getElem? hd) gs hgs) hstep
    · exact h d' hmem gs0 hgs0

private theorem bhE2EStepLocalSm_send_len_le {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512)) (isCh : Bool)
    {ct : Bytes} {r2 : Option (CryptoGames.SM.RecvResult (Plain ℓ))} {r3 : Option (GhostState Bytes)} {σ' : BHE2EDrvState S ℓ}
    (hout : ((some ct, r2, r3), σ') ∈ support (CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i
      (if isCh then .inl (.inl (.inl (.inr (p, m0, m1, optR)))) else .inl (.inl (.inl (.inl (p, m0, optR))))))) :
    ct.length ≤ 32 * (ℓ / 32) + 450 := by
  rcases bhE2EStepLocalSm_support_cases C K qep decT encT hout with ⟨h1, _⟩ | ⟨d, im, gs, q', r, gs', _, _, _, hstep, htr, hch, _, hEq⟩
  · simp at h1
  · cases isCh
    · simp only [Bool.false_eq_true, ↓reduceIte] at htr hEq; have hqEq := htr p m0 optR rfl; subst hqEq
      have hr : r = some ct := (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm; subst r
      change (some ct, gs') ∈ support ((CryptoGames.SM.transmitR _ (2 + 1) qep _ (p, m0, optR)).run gs) at hstep
      unfold CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl at hstep
      have hstep := stateT_get_mem hstep
      rcases stateT_ite_pure_mem hstep with ⟨_, hEq0⟩ | ⟨_, hstep⟩; · exact nomatch (Prod.mk.inj hEq0).1
      have hstep := stateT_get_mem hstep
      rcases stateT_ite_pure_mem hstep with ⟨_, hEq0⟩ | ⟨_, hstep⟩; · exact nomatch (Prod.mk.inj hEq0).1
      obtain ⟨⟨coins, bad⟩, -, hstep⟩ := stateT_run_monadLift_mem_support hstep
      dsimp only at hstep
      rcases hep : gs.epMgmt (2 + 1) qep p bad with _ | s1
      · rw [hep] at hstep; exact nomatch (Prod.mk.inj (stateT_pure_mem hstep)).1
      · rw [hep] at hstep; dsimp only at hstep
        have hEq1 := Option.some.inj (Prod.mk.inj (stateT_set_pure_mem hstep)).1; subst hEq1
        exact (fixedSpk_send_wire_props C K d.idA d.idB ℓ d.spkCoins (s1.st p) m0 coins).1
    · simp only [↓reduceIte] at hch hEq; have hqEq := hch p m0 m1 optR rfl; subst hqEq
      have hr : r = some ct := (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm; subst r
      change (some ct, gs') ∈ support ((CryptoGames.SM.challR _ (2 + 1) qep _ (p, m0, m1, optR)).run gs) at hstep
      unfold CryptoGames.SM.challR CryptoGames.SM.challImpl at hstep
      have hstep := stateT_get_mem hstep
      rcases stateT_ite_pure_mem hstep with ⟨_, hEq0⟩ | ⟨_, hstep⟩; · exact nomatch (Prod.mk.inj hEq0).1
      have hstep := stateT_get_mem hstep
      rcases stateT_ite_pure_mem hstep with ⟨_, hEq0⟩ | ⟨_, hstep⟩; · exact nomatch (Prod.mk.inj hEq0).1
      obtain ⟨⟨coins, bad⟩, -, hstep⟩ := stateT_run_monadLift_mem_support hstep
      dsimp only at hstep
      rcases hep : gs.epMgmt (2 + 1) qep p bad with _ | s1
      · rw [hep] at hstep; exact nomatch (Prod.mk.inj (stateT_pure_mem hstep)).1
      · rw [hep] at hstep; dsimp only at hstep
        rcases stateT_ite_pure_mem hstep with ⟨_, hEq0⟩ | ⟨_, hstep⟩; · exact nomatch (Prod.mk.inj hEq0).1
        have hEq1 := Option.some.inj (Prod.mk.inj (stateT_set_pure_mem hstep)).1; subst hEq1
        exact (fixedSpk_send_wire_props C K d.idA d.idB ℓ d.spkCoins (s1.st p) _ coins).1

private theorem bhDecodePreKeyMsgE_wireWhisper_cons (r : Bytes) :
    CryptoVerification.E2E.bhDecodePreKeyMsgE (wireWhisper :: r) = none := by
  unfold CryptoVerification.E2E.bhDecodePreKeyMsgE CryptoVerification.E2E.bhDecodePreKeyMsgERaw
  rcases r with _ | ⟨v, proto⟩; · rfl
  · have hne : (wireWhisper == wirePrekey) = false := by decide
    simp [hne]

private theorem bhE2EStepLocalSm_ij_wireWhisper_irrel {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (hNoWhisp : DrvNoWhisperTrans σ) (i : ℕ) (P : Party) (r₁ r₂ : Bytes) :
    CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i (.inl (.inr (P, wireWhisper :: r₁))) =
      CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i (.inl (.inr (P, wireWhisper :: r₂))) := by
  unfold CryptoVerification.E2E.bhE2EStepLocalSm
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σ i
  · simp [hcl]
  simp only [hcl, Bool.false_eq_true, ↓reduceIte]
  rcases hd : σ.insts[i]? with _ | d; · rfl
  rcases him : σ.instMeta[i]? with _ | im; · rfl
  have hBobEq : CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inr (P, wireWhisper :: r₁))) =
      CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inr (P, wireWhisper :: r₂))) := by cases P <;> rfl
  simp only [hBobEq]
  by_cases hcorr : (!im.bobAccepted && CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inr (P, wireWhisper :: r₂))) && CryptoVerification.E2E.bhE2EInstIkACorr σ d) = true
  · simp [hcorr]
  simp only [hcorr, Bool.false_eq_true, ↓reduceIte]
  rcases hgs : d.gs with _ | gs; · rfl
  have hgsNW := hNoWhisp d (List.mem_of_getElem? hd) gs hgs
  have hTr : ∀ r, (gs.inTransit P.other (wireWhisper :: r)).isSome = false := fun r => by
    unfold CryptoGames.SM.GameState.inTransit
    cases hf : gs.trans.find? _ with
    | none => rfl
    | some rec_ =>
      have hpred := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
      exact False.elim (hgsNW rec_ (List.mem_of_find?_eq_some hf) r hpred.2)
  have hRunEq : (CryptoGames.SM.oracleImplR
      (CryptoVerification.E2E.sessionSchemeFixedSpk (CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
      (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) (.inl (.inr (P, wireWhisper :: r₁)))).run gs =
    (CryptoGames.SM.oracleImplR
      (CryptoVerification.E2E.sessionSchemeFixedSpk (CryptoVerification.E2E.paramsIdsWithSpqr C (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
      (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) (.inl (.inr (P, wireWhisper :: r₂)))).run gs := by
    change (CryptoGames.SM.injectR _ _ _ _ (P, wireWhisper :: r₁)).run gs = (CryptoGames.SM.injectR _ _ _ _ (P, wireWhisper :: r₂)).run gs
    rw [CryptoVerification.E2E.BhAdapterIjHelpersV1.injectR_run, CryptoVerification.E2E.BhAdapterIjHelpersV1.injectR_run, hTr r₁, hTr r₂]
    have hc1 : (CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: r₁) = true :=
      CryptoVerification.E2E.BhAdapterIjHelpersV1.ratchetKeyOnCurve_wireWhisper_cons _ decT encT r₁
    have hc2 : (CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).injOK (wireWhisper :: r₂) = true :=
      CryptoVerification.E2E.BhAdapterIjHelpersV1.ratchetKeyOnCurve_wireWhisper_cons _ decT encT r₂
    rw [hc1, hc2]
    cases (gs.win || false || !gs.safeInj (2 + 1) || !true)
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
      dsimp only [CryptoVerification.E2E.BhAdapterIjHelpersV1.injectPost, CryptoVerification.E2E.sessionSchemeFixedSpk]
      rw [CryptoVerification.E2E.BhAdapterIjHelpersV1.params_receive_wireWhisper_cons, CryptoVerification.E2E.BhAdapterIjHelpersV1.params_receive_wireWhisper_cons]
    · rfl
  cases P
  · dsimp only; rw [bhDecodePreKeyMsgE_wireWhisper_cons, bhDecodePreKeyMsgE_wireWhisper_cons]; simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, CryptoVerification.E2E.bhPackSmResp, CryptoVerification.E2E.bhIsBobAcceptSMResp]; rw [hRunEq]; rfl
  · dsimp only; by_cases hba : (!im.bobAccepted) = true
    · simp [hba]
    · simp only [hba, Bool.false_eq_true, ↓reduceIte]; rw [bhDecodePreKeyMsgE_wireWhisper_cons, bhDecodePreKeyMsgE_wireWhisper_cons]; dsimp only [CryptoVerification.E2E.bhPackSmResp, CryptoVerification.E2E.bhIsBobAcceptSMResp]; rw [hRunEq]; rfl

private theorem bhE2EStepLocalSm_ij_wrapWhisperWire_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (hNoWhisp : DrvNoWhisperTrans σ) (i : ℕ) (P : Party) (y : Bytes) :
    CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i (.inl (.inr (P, E2EPureOp.eval ℓ .wrapWhisperWire y))) =
      CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i (.inl (.inr (P, bhShallowWrapWhisper y))) := by
  cases y with
  | nil => rfl
  | cons b bs =>
    dsimp only [E2EPureOp.eval, bhShallowWrapWhisper]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, 32 * (2 * (ℓ / 32) + 26) = m + 1 := ⟨32 * (2 * (ℓ / 32) + 26) - 1, by omega⟩
    rw [hm, List.take_succ_cons]
    exact bhE2EStepLocalSm_ij_wireWhisper_irrel C K qep decT encT hNoWhisp i P _ (b :: bs)

/-! ### Fresh-key and mirror invariants -/

private def initSidToSum? {S : SignalPqxdh.Setup} :
    SignalPqxdh.SessionId S → Option ((Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk))
  | .sendOPK u i => some (.inl (u, i))
  | .sendNoOPK u i => some (.inr (u, i))
  | .recvOPK .. | .recvNoOPK .. => none

private theorem initSidToSum?_inj {S : SignalPqxdh.Setup} {s₁ s₂ : SignalPqxdh.SessionId S}
    {y : (Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk)}
    (h₁ : initSidToSum? s₁ = some y) (h₂ : initSidToSum? s₂ = some y) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [initSidToSum?] at h₁ h₂
  · rcases Sum.inl.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; rfl
  · cases h₁.trans h₂.symm
  · cases h₁.trans h₂.symm
  · rcases Sum.inr.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; rfl

/-- Monotonicity and freshness invariant on a `KeyInd` handler `ki` under which each principal,
SPK bundle, OPK entry, and initiator session ID is recorded at most once in `ModelDriverBase`. -/
structure KiFreshKeys (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)) :
    Prop where
  mono : ∀ kq st kr st', (kr, st') ∈ support ((ki kq).run st) →
    st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
    st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
    st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
    st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
      st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid
  initPrin_fresh : ∀ u st ikPk sPk st',
    (.initPrinResp ikPk sPk, st') ∈ support ((ki (.initPrin u)).run st) →
    u.val ∉ st.principals.map Prod.fst ∧ u.val ∈ st'.principals.map Prod.fst
  genSPK_fresh : ∀ u j st bnd st',
    (.bundleResp bnd, st') ∈ support ((ki (.genSPK u j)).run st) →
    (u.val, j.val) ∉ st.spkBundles.map Prod.fst ∧ (u.val, j.val) ∈ st'.spkBundles.map Prod.fst
  genOPK_fresh : ∀ u j o st pk st',
    (.pkResp pk, st') ∈ support ((ki (.genOPK u j o)).run st) →
    (u.val, j.val, o.val) ∉ st.opkEntries.map Prod.fst ∧
      (u.val, j.val, o.val) ∈ st'.opkEntries.map Prod.fst
  initiateOPK_fresh : ∀ u i bnd st hdr st',
    (.hdrResp hdr, st') ∈ support ((ki (.initiateOPK u i bnd)).run st) →
    SignalPqxdh.SessionId.sendOPK u i ∉ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ∧
      SignalPqxdh.SessionId.sendOPK u i ∈ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid
  initiateNoOPK_fresh : ∀ u i bnd st hdr st',
    (.hdrResp hdr, st') ∈ support ((ki (.initiateNoOPK u i bnd)).run st) →
    SignalPqxdh.SessionId.sendNoOPK u i ∉ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ∧
      SignalPqxdh.SessionId.sendNoOPK u i ∈ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid

private theorem map_proj_preserve {α β : Type} (f : α → β) (l : List α) (g : α → α) (hg : ∀ x, f (g x) = f x) :
    (l.map g).map f = l.map f := by induction l with | nil => rfl | cons x xs ih => simp [hg x, ih]

private theorem not_mem_map_of_any_false {α β : Type} [BEq β] [LawfulBEq β] {l : List α} {f : α → β} {k : β}
    (h : ¬ (l.any fun x => f x == k) = true) : k ∉ l.map f := fun hmem => by
  rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩; exact h (List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true _⟩)

private theorem recordKeyIndResp_preserves {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (r0 : SignalPqxdh.KeyIndRespEntry S) {st st' : SignalPqxdh.KeyIndState S} {u : Unit}
    (h : (u, st') ∈ support ((SignalPqxdh.recordKeyIndResp S P r0).run st)) :
    st'.principals = st.principals ∧ st'.spkBundles = st.spkBundles ∧
    st'.opkEntries = st.opkEntries ∧ st'.sessions = st.sessions := by
  unfold SignalPqxdh.recordKeyIndResp at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hpart : st.sessions.find? (fun s => SignalPqxdh.keyIndPartner P s r0)
  · rw [hpart] at h; dsimp only at h
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hpart] at h; simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private abbrev KiMono {S : SignalPqxdh.Setup} (st st' : SignalPqxdh.KeyIndState S) : Prop :=
  st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
  st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
  st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
  st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
    st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid

private theorem kiMono_refl {S : SignalPqxdh.Setup} (st : SignalPqxdh.KeyIndState S) :
    KiMono st st :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

private theorem runKeyIndInitiate_props (useRo : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    (st st' : SignalPqxdh.KeyIndState S) (kr : SignalPqxdh.KeyIndResponse)
    (h : (kr, st') ∈ support ((SignalPqxdh.runKeyIndInitiate useRo S P sid u bundle).run st)) :
    KiMono st st' ∧
    (∀ hdr, kr = .hdrResp hdr →
      sid ∉ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ∧
        sid ∈ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) := by
  have hNone : (kr, st') = (.noneResp, st) →
      KiMono st st' ∧
      (∀ hdr, kr = .hdrResp hdr →
        sid ∉ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ∧
          sid ∈ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) := fun hEq => by
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨kiMono_refl _, fun _ hkr => nomatch hkr⟩
  unfold SignalPqxdh.runKeyIndInitiate at h
  have h := stateT_get_mem h
  rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨hdup, h⟩; · exact hNone hEq
  have hnotMem := not_mem_map_of_any_false hdup
  rcases hprin : st.principals.find? (fun (idx, _) => idx == u.val) with _ | ⟨_, uEntry⟩
  · rw [hprin] at h; exact hNone (stateT_pure_mem h)
  rw [hprin] at h; dsimp only at h
  rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hNone hEq
  obtain ⟨ekASk, -, h⟩ := stateT_run_monadLift_mem_support h
  obtain ⟨kemCoins, -, h⟩ := stateT_run_monadLift_mem_support h
  rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hNone hEq
  rcases hkem : P.kemEncaps bundle.pqspkB kemCoins with _ | ⟨ss, kemCt⟩
  · rw [hkem] at h; exact hNone (stateT_pure_mem h)
  rw [hkem] at h; dsimp only at h
  obtain ⟨⟨drKeyReal, roCache'⟩, -, h⟩ := stateT_run_monadLift_mem_support h
  dsimp only at h
  cases hpart : SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with
  | some drKeyRand =>
    rw [hpart] at h; dsimp only at h
    have h := stateT_set_bind_mem (stateT_pure_bind_mem h)
    cases hfp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
      (rw [hfp] at h; dsimp only at h; rcases Prod.mk.inj (stateT_pure_mem h) with ⟨_, rfl⟩;
       exact ⟨⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.subset_cons_self _ _⟩,
         fun _ _ => ⟨hnotMem, List.mem_cons_self⟩⟩)
  | none =>
    rw [hpart] at h; dsimp only at h
    obtain ⟨drKeyRand, -, h⟩ := stateT_run_monadLift_mem_support h
    have h := stateT_set_bind_mem h
    cases hfp : SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;>
      (rw [hfp] at h; dsimp only at h; rcases Prod.mk.inj (stateT_pure_mem h) with ⟨_, rfl⟩;
       exact ⟨⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.subset_cons_self _ _⟩,
         fun _ _ => ⟨hnotMem, List.mem_cons_self⟩⟩)

theorem kiFreshKeys_pqxdhKeyIndImpl (useRo : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives) :
    KiFreshKeys S (SignalPqxdh.pqxdhKeyIndImpl useRo S P) where
  mono := by
    intro kq st kr st' h
    have hEqMono : ∀ {a : SignalPqxdh.KeyIndResponse}, (kr, st') = (a, st) → KiMono st st' :=
      fun hEq => by rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact kiMono_refl _
    rcases kq with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, bnd⟩ | ⟨u, i, bnd⟩ |
        ⟨k, j, o, hdr⟩ | ⟨k, j, l, hdr⟩ | sid | secrets | _ | sid | sk | ⟨u, j⟩
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
      obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
      rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
      exact ⟨List.subset_cons_self _ _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases hfind : st.principals.find? _ with _ | ⟨_, _⟩ <;> rw [hfind] at h <;> dsimp only at h
      · exact hEqMono (stateT_pure_mem h)
      · rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
        refine ⟨?_, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
        dsimp only; rw [map_proj_preserve Prod.fst st.principals _ fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl]
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases hp : st.principals.find? _ with _ | ⟨_, _⟩ <;> rw [hp] at h <;> dsimp only at h
      · exact hEqMono (stateT_pure_mem h)
      · obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
        obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
        obtain ⟨⟨_, _⟩, -, h⟩ := stateT_run_monadLift_mem_support h
        dsimp only at h
        obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
        rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
        exact ⟨List.Subset.refl _, List.subset_cons_self _ _, List.Subset.refl _, List.Subset.refl _⟩
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
      rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
      exact ⟨List.Subset.refl _, List.Subset.refl _, List.subset_cons_self _ _, List.Subset.refl _⟩
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      exact (runKeyIndInitiate_props useRo S P (.sendOPK u i) u bnd st st' kr h).1
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      exact (runKeyIndInitiate_props useRo S P (.sendNoOPK u i) u bnd st st' kr h).1
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases h1 : st.principals.find? _ with _ | ⟨_, kEntry⟩; · rw [h1] at h; exact hEqMono (stateT_pure_mem h)
      rw [h1] at h; dsimp only at h
      rcases h2 : st.spkBundles.find? _ with _ | ⟨_, bEntry⟩; · rw [h2] at h; exact hEqMono (stateT_pure_mem h)
      rw [h2] at h; dsimp only at h
      rcases h3 : st.opkEntries.find? _ with _ | ⟨_, oEntry⟩; · rw [h3] at h; exact hEqMono (stateT_pure_mem h)
      rw [h3] at h; dsimp only at h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases h4 : SignalPqxdh.Model.acceptKeys P _ with _ | _; · rw [h4] at h; exact hEqMono (stateT_pure_mem h)
      rw [h4] at h; dsimp only at h
      rcases h5 : P.kemDecaps bEntry.pqspkSk hdr.kemCt with _ | ss; · rw [h5] at h; exact hEqMono (stateT_pure_mem h)
      rw [h5] at h; dsimp only at h
      obtain ⟨⟨drKey, roCache'⟩, -, h⟩ := stateT_run_monadLift_mem_support h
      dsimp only at h
      have h := stateT_set_bind_mem h
      simp only [StateT.run_bind, mem_support_bind_iff] at h
      rcases h with ⟨⟨u0, s2⟩, hrec, h⟩
      have ⟨hP, hB, hO, hS⟩ := recordKeyIndResp_preserves P _ hrec
      have hopk : s2.opkEntries.map Prod.fst = st.opkEntries.map Prod.fst :=
        hO ▸ map_proj_preserve Prod.fst st.opkEntries _ fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl
      have hst' : st' = s2 := by
        cases hfp : SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;>
          (rw [hfp] at h; dsimp only at h; exact (Prod.mk.inj (stateT_pure_mem h)).2)
      subst hst'; rw [hP, hB, hopk, hS]; exact kiMono_refl st
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      rcases h1 : st.principals.find? _ with _ | ⟨_, kEntry⟩; · rw [h1] at h; exact hEqMono (stateT_pure_mem h)
      rw [h1] at h; dsimp only at h
      rcases h2 : st.spkBundles.find? _ with _ | ⟨_, bEntry⟩; · rw [h2] at h; exact hEqMono (stateT_pure_mem h)
      rw [h2] at h; dsimp only at h
      rcases h4 : SignalPqxdh.Model.acceptKeys P _ with _ | _; · rw [h4] at h; exact hEqMono (stateT_pure_mem h)
      rw [h4] at h; dsimp only at h
      rcases h5 : P.kemDecaps bEntry.pqspkSk hdr.kemCt with _ | ss; · rw [h5] at h; exact hEqMono (stateT_pure_mem h)
      rw [h5] at h; dsimp only at h
      obtain ⟨⟨drKey, roCache'⟩, -, h⟩ := stateT_run_monadLift_mem_support h
      dsimp only at h
      have h := stateT_set_bind_mem h
      simp only [StateT.run_bind, mem_support_bind_iff] at h
      rcases h with ⟨⟨u0, s2⟩, hrec, h⟩
      have ⟨hP, hB, hO, hS⟩ := recordKeyIndResp_preserves P _ hrec
      have hst' : st' = s2 := by
        cases hfp : SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;>
          (rw [hfp] at h; dsimp only at h; exact (Prod.mk.inj (stateT_pure_mem h)).2)
      subst hst'; rw [hP, hB, hO, hS]; exact kiMono_refl st
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      cases hs : st.sessions.find? _ with
      | some _ =>
        rw [hs] at h; dsimp only at h
        rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
        refine ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, ?_⟩
        dsimp only; rw [map_proj_preserve SignalPqxdh.KeyIndInitiatorEntry.sid st.sessions _ fun _ => by split_ifs <;> rfl]
      | none =>
        rw [hs] at h; dsimp only at h
        cases hr : st.respSessions.find? _ with
        | none => rw [hr] at h; exact hEqMono (stateT_pure_mem h)
        | some _ => rw [hr] at h; dsimp only at h; rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩; exact kiMono_refl _
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      obtain ⟨⟨_, _⟩, -, h⟩ := stateT_run_monadLift_mem_support h
      dsimp only at h
      rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩; exact kiMono_refl _
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
      exact hEqMono (stateT_pure_mem h)
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      cases hs : st.sessions.find? _ with
      | some e =>
        rw [hs] at h; dsimp only at h
        rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
        rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
        refine ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, ?_⟩
        dsimp only; rw [map_proj_preserve SignalPqxdh.KeyIndInitiatorEntry.sid st.sessions _ fun _ => by split_ifs <;> rfl]
      | none =>
        rw [hs] at h; dsimp only at h
        cases hr : st.respSessions.find? _ with
        | none => rw [hr] at h; exact hEqMono (stateT_pure_mem h)
        | some r =>
          rw [hr] at h; dsimp only at h
          rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact hEqMono hEq
          rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩; exact kiMono_refl _
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases hreg : SignalPqxdh.registerAdvKey P st.advKeys sk with _ | ⟨_, _⟩ <;> rw [hreg] at h <;> dsimp only at h
      · exact hEqMono (stateT_pure_mem h)
      · rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩; exact kiMono_refl _
    · dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
      rcases hspk : st.spkBundles.find? _ with _ | ⟨_, _⟩ <;> rw [hspk] at h <;> dsimp only at h
      · exact hEqMono (stateT_pure_mem h)
      · rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
        refine ⟨List.Subset.refl _, ?_, List.Subset.refl _, List.Subset.refl _⟩
        dsimp only; rw [map_proj_preserve Prod.fst st.spkBundles _ fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl]
  initPrin_fresh := fun u st ikPk sPk st' h => by
    dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
    rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨hdup, h⟩; · exact nomatch (Prod.mk.inj hEq).1
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
    exact ⟨not_mem_map_of_any_false hdup, List.mem_cons_self⟩
  genSPK_fresh := fun u j st bnd st' h => by
    dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
    rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨hdup, h⟩; · exact nomatch (Prod.mk.inj hEq).1
    rcases hp : st.principals.find? (fun (idx, _) => idx == u.val) with _ | ⟨_, _⟩
    · rw [hp] at h; exact nomatch (Prod.mk.inj (stateT_pure_mem h)).1
    rw [hp] at h; dsimp only at h
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    obtain ⟨⟨_, _⟩, -, h⟩ := stateT_run_monadLift_mem_support h
    dsimp only at h
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
    exact ⟨not_mem_map_of_any_false hdup, List.mem_cons_self⟩
  genOPK_fresh := fun u j o st pk st' h => by
    dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h; have h := stateT_get_mem h
    rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨hdup, h⟩; · exact nomatch (Prod.mk.inj hEq).1
    obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    rcases Prod.mk.inj (stateT_set_pure_mem h) with ⟨_, rfl⟩
    exact ⟨not_mem_map_of_any_false hdup, List.mem_cons_self⟩
  initiateOPK_fresh := fun u i bnd st hdr st' h => by
    dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h
    rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact nomatch (Prod.mk.inj hEq).1
    exact (runKeyIndInitiate_props useRo S P (.sendOPK u i) u bnd st st' _ h).2 hdr rfl
  initiateNoOPK_fresh := fun u i bnd st hdr st' h => by
    dsimp only [SignalPqxdh.pqxdhKeyIndImpl] at h
    rcases stateT_ite_pure_mem h with ⟨_, hEq⟩ | ⟨_, h⟩; · exact nomatch (Prod.mk.inj hEq).1
    exact (runKeyIndInitiate_props useRo S P (.sendNoOPK u i) u bnd st st' _ h).2 hdr rfl

theorem kiFreshKeys_pqxdhKeyIndImpl1KeyReal (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives) :
    KiFreshKeys S (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) := by
  have hBase := kiFreshKeys_pqxdhKeyIndImpl false S P
  refine ⟨?_, ?_, hBase.genSPK_fresh, hBase.genOPK_fresh, hBase.initiateOPK_fresh, hBase.initiateNoOPK_fresh⟩
  · intro kq st kr st' h
    cases kq with
    | initPrin u =>
      unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
      split_ifs at h
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; rcases Prod.mk.inj h with ⟨_, rfl⟩
        exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
      · obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at h
        rcases Prod.mk.inj h with ⟨_, rfl⟩; exact ⟨List.subset_cons_self _ _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    | roQuery sec =>
      unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal at h
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      rcases h with ⟨⟨_, _⟩, ⟨_, -, h1⟩, h2⟩; rcases Prod.mk.inj h1 with ⟨_, rfl⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩
      exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    | revealDhSecrets =>
      unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal at h; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      rcases Prod.mk.inj h with ⟨_, rfl⟩; exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
    | _ => exact hBase.mono _ st kr st' h
  · intro u st ikPk sPk st' h
    unfold SignalPqxdh.pqxdhKeyIndImpl1KeyReal at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
    by_cases hdup : (st.principals.any fun (idx, _) => idx == u.val) = true; · simp [hdup, StateT.run_pure] at h
    simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, -, h⟩ := stateT_run_monadLift_mem_support h
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at h
    rcases Prod.mk.inj h with ⟨_, rfl⟩; exact ⟨not_mem_map_of_any_false hdup, List.mem_cons_self⟩

private structure MirrorKiInv {S : SignalPqxdh.Setup} (d : ModelDriverBase S) (st : SignalPqxdh.KeyIndState S) : Prop where
  prins_nodup : (d.prins.map Prod.fst).Nodup
  prins_sub : ∀ u ∈ d.prins.map Prod.fst, u.val ∈ st.principals.map Prod.fst
  bundles_nodup : (d.bundles.map Prod.fst).Nodup
  bundles_sub : ∀ x ∈ d.bundles.map Prod.fst, (x.1.val, x.2.val) ∈ st.spkBundles.map Prod.fst
  opks_nodup : (d.opks.map Prod.fst).Nodup
  opks_sub : ∀ x ∈ d.opks.map Prod.fst, (x.1.val, x.2.1.val, x.2.2.val) ∈ st.opkEntries.map Prod.fst
  sends_nodup : (d.sends.filterMap (fun x => initSidToSum? x.1)).Nodup
  sends_sub : ∀ x ∈ d.sends, (initSidToSum? x.1).isSome = true ∧ x.1 ∈ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid

private theorem mirrorKiInv_empty {S : SignalPqxdh.Setup} (st : SignalPqxdh.KeyIndState S) :
    MirrorKiInv ({} : ModelDriverBase S) st :=
  ⟨List.nodup_nil, fun _ h => (nomatch h), List.nodup_nil, fun _ h => (nomatch h),
   List.nodup_nil, fun _ h => (nomatch h), List.nodup_nil, fun _ h => (nomatch h)⟩

private theorem mirrorKiInv_mono {S : SignalPqxdh.Setup} {d : ModelDriverBase S} {st st' : SignalPqxdh.KeyIndState S}
    (h : MirrorKiInv d st)
    (hm : st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
      st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
      st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
      st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆ st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) :
    MirrorKiInv d st' :=
  ⟨h.prins_nodup, fun u hu => hm.1 (h.prins_sub u hu), h.bundles_nodup, fun x hx => hm.2.1 (h.bundles_sub x hx),
   h.opks_nodup, fun x hx => hm.2.2.1 (h.opks_sub x hx), h.sends_nodup, fun x hx => ⟨(h.sends_sub x hx).1, hm.2.2.2 (h.sends_sub x hx).2⟩⟩

private theorem mirrorKiInv_bhBaseMirror {S : SignalPqxdh.Setup}
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) {d : ModelDriverBase S} {st st' : SignalPqxdh.KeyIndState S}
    (hInv : MirrorKiInv d st) (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse)
    (hStep : (kr, st') ∈ support ((ki kq).run st)) : MirrorKiInv (bhBaseMirror d kq kr) st' := by
  have hM := mirrorKiInv_mono hInv (hKi.mono kq st kr st' hStep)
  cases kq with
  | initPrin u =>
    cases kr with
    | initPrinResp ikPk sPk =>
      obtain ⟨hNot, hIn⟩ := hKi.initPrin_fresh u st ikPk sPk st' hStep
      exact ⟨List.nodup_cons.mpr ⟨fun hu => hNot (hInv.prins_sub u hu), hInv.prins_nodup⟩,
        fun u' hu' => (List.mem_cons.mp hu').elim (fun h => h ▸ hIn) (hM.prins_sub u'),
        hM.bundles_nodup, hM.bundles_sub, hM.opks_nodup, hM.opks_sub, hM.sends_nodup, hM.sends_sub⟩
    | _ => exact hM
  | genSPK u j =>
    cases kr with
    | bundleResp bnd =>
      obtain ⟨hNot, hIn⟩ := hKi.genSPK_fresh u j st bnd st' hStep
      exact ⟨hM.prins_nodup, hM.prins_sub,
        List.nodup_cons.mpr ⟨fun hx => hNot (hInv.bundles_sub (u, j) hx), hInv.bundles_nodup⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hIn) (hM.bundles_sub x),
        hM.opks_nodup, hM.opks_sub, hM.sends_nodup, hM.sends_sub⟩
    | _ => exact hM
  | genOPK u j o =>
    cases kr with
    | pkResp pk =>
      obtain ⟨hNot, hIn⟩ := hKi.genOPK_fresh u j o st pk st' hStep
      exact ⟨hM.prins_nodup, hM.prins_sub, hM.bundles_nodup, hM.bundles_sub,
        List.nodup_cons.mpr ⟨fun hx => hNot (hInv.opks_sub (u, j, o) hx), hInv.opks_nodup⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hIn) (hM.opks_sub x), hM.sends_nodup, hM.sends_sub⟩
    | _ => exact hM
  | initiateOPK u i bnd =>
    cases kr with
    | hdrResp hdr =>
      obtain ⟨hNot, hIn⟩ := hKi.initiateOPK_fresh u i bnd st hdr st' hStep
      refine ⟨hM.prins_nodup, hM.prins_sub, hM.bundles_nodup, hM.bundles_sub, hM.opks_nodup, hM.opks_sub,
        List.nodup_cons.mpr ⟨fun hmem => by rcases List.mem_filterMap.mp hmem with ⟨x, hx, hs⟩; exact hNot ((initSidToSum?_inj hs (rfl : initSidToSum? (.sendOPK u i) = some (.inl (u, i)))) ▸ (hInv.sends_sub x hx).2), hInv.sends_nodup⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hIn⟩) (hM.sends_sub x)⟩
    | _ => exact hM
  | initiateNoOPK u i bnd =>
    cases kr with
    | hdrResp hdr =>
      obtain ⟨hNot, hIn⟩ := hKi.initiateNoOPK_fresh u i bnd st hdr st' hStep
      refine ⟨hM.prins_nodup, hM.prins_sub, hM.bundles_nodup, hM.bundles_sub, hM.opks_nodup, hM.opks_sub,
        List.nodup_cons.mpr ⟨fun hmem => by rcases List.mem_filterMap.mp hmem with ⟨x, hx, hs⟩; exact hNot ((initSidToSum?_inj hs (rfl : initSidToSum? (.sendNoOPK u i) = some (.inr (u, i)))) ▸ (hInv.sends_sub x hx).2), hInv.sends_nodup⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hIn⟩) (hM.sends_sub x)⟩
    | _ => exact hM
  | _ => exact hM

private theorem nodup_length_le_card {α : Type} [DecidableEq α] [Fintype α] {l : List α} (h : l.Nodup) :
    l.length ≤ Fintype.card α := (List.toFinset_card_of_nodup h) ▸ Finset.card_le_univ l.toFinset

private theorem length_filterMap_of_all_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome = true) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: as, hall => by
    have ha := hall a List.mem_cons_self
    cases hf : f a with
    | none => rw [hf] at ha; cases ha
    | some b => simp only [List.filterMap_cons, hf, List.length_cons]; exact congrArg Nat.succ (length_filterMap_of_all_isSome f as fun x hx => hall x (List.mem_cons_of_mem a hx))

private theorem MirrorKiInv.prins_length_le {S : SignalPqxdh.Setup} {d : ModelDriverBase S} {st : SignalPqxdh.KeyIndState S}
    (h : MirrorKiInv d st) : d.prins.length ≤ S.N_id := by simpa using nodup_length_le_card h.prins_nodup

private theorem MirrorKiInv.bundles_length_le {S : SignalPqxdh.Setup} {d : ModelDriverBase S} {st : SignalPqxdh.KeyIndState S}
    (h : MirrorKiInv d st) : d.bundles.length ≤ S.N_spk_tot := by simpa [SignalPqxdh.Setup.N_spk_tot] using nodup_length_le_card h.bundles_nodup

private theorem MirrorKiInv.opks_length_le {S : SignalPqxdh.Setup} {d : ModelDriverBase S} {st : SignalPqxdh.KeyIndState S}
    (h : MirrorKiInv d st) : d.opks.length ≤ S.N_opk_tot := by
  simpa [SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_spk_tot, Nat.mul_assoc] using nodup_length_le_card h.opks_nodup

private theorem MirrorKiInv.sends_length_le {S : SignalPqxdh.Setup} {d : ModelDriverBase S} {st : SignalPqxdh.KeyIndState S}
    (h : MirrorKiInv d st) : d.sends.length ≤ S.N_send_tot := by
  have hlen := nodup_length_le_card h.sends_nodup
  rw [length_filterMap_of_all_isSome _ d.sends fun x hx => (h.sends_sub x hx).1] at hlen
  simpa [SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_send_opk_tot, SignalPqxdh.Setup.N_send_no_opk_tot] using hlen

/-! ### Coupled step simulation -/

private theorem bhE2EStepLocalSm_base_st_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {out : CryptoVerification.E2E.BHE2ESmResp ℓ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ i sq)) :
    out.2.toModelDriverBase = σ.toModelDriverBase ∧ out.2.st = σ.st := by
  rcases bhE2EStepLocalSm_support_cases C K qep decT encT hout with ⟨_, h2 | ⟨_, h2⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · rw [h2]; exact ⟨rfl, rfl⟩
  · rw [h2]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem compositionLocalStart_base_mirror {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    {d : ModelDriverBase S} {σ : BHE2EDrvState S ℓ}
    (hd : d = σ.toModelDriverBase) (hMir : MirrorKiInv d σ.st) (sid : SignalPqxdh.SessionId S)
    {out : Option ℕ × BHE2EDrvState S ℓ}
    (hout : out ∈ support (CryptoVerification.E2E.compositionLocalStart ki C K bMode? σ sid)) :
    d = out.2.toModelDriverBase ∧ MirrorKiInv d out.2.st := by
  unfold CryptoVerification.E2E.compositionLocalStart at hout
  split at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨hd, hMir⟩
  · simp only [mem_support_bind_iff] at hout; rcases hout with ⟨⟨kr1, st1⟩, h1, hout⟩
    have hMir1 := mirrorKiInv_mono hMir (hKi.mono _ σ.st kr1 st1 h1)
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨kr2, st2⟩, h2, ac, -, rfl⟩
      have hMir2 := mirrorKiInv_mono hMir1 (hKi.mono _ st1 kr2 st2 h2)
      unfold CryptoVerification.E2E.bhE2EFinishStartSpk
      split
      · split_ifs <;> exact ⟨hd, hMir2⟩
      · exact ⟨hd, hMir2⟩
    | _ => simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨hd, hMir1⟩

private structure AdapterCouplingInv {S : SignalPqxdh.Setup} {ℓ : ℕ} (C : Crypto) (K : MlKem)
    (s_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) : Prop where
  no_ack : ∀ k inst, s_ad.1 k = some inst → inst.aliceAcked = false
  drv_eq : s_ad.2.2 = σ_e2e.toModelDriverBase
  mirror_ki : MirrorKiInv s_ad.2.2 σ_e2e.st
  reach : Computational.Proofs.E2E.Dsl.SmReachInv.DrvSmReachInv C K σ_e2e
  no_whisp : DrvNoWhisperTrans σ_e2e

private theorem adapterCouplingInv_init {S : SignalPqxdh.Setup} {ℓ : ℕ} (C : Crypto) (K : MlKem) (b secb : Bool) :
    AdapterCouplingInv C K (cliAdapterInitState S) ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb } : BHE2EDrvState S ℓ) :=
  ⟨fun _ _ h => (nomatch h), rfl, mirrorKiInv_empty _, fun _ hd => (nomatch hd), fun _ hd => (nomatch hd)⟩

private theorem adapterCouplingInv_of_sm_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad s_ad' : CliAdapterState S} {σ_e2e σ' : BHE2EDrvState S ℓ}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e)
    (hNoAck' : ∀ k inst, s_ad'.1 k = some inst → inst.aliceAcked = false) (hDrv' : s_ad'.2.2 = s_ad.2.2)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {sr : CryptoVerification.E2E.BHE2ESmResp ℓ}
    (hout : (sr, σ') ∈ support (CryptoVerification.E2E.bhE2EStepLocalSm C K qep decT encT σ_e2e i sq)) :
    AdapterCouplingInv C K s_ad' σ' := by
  obtain ⟨hBaseEq, hStEq⟩ := bhE2EStepLocalSm_base_st_eq C K qep decT encT i sq hout
  exact ⟨hNoAck', by rw [hDrv', hInv.drv_eq, hBaseEq], by rw [hDrv', hStEq]; exact hInv.mirror_ki,
    Computational.Proofs.E2E.Dsl.SmReachInv.drvSmReachInv_bhE2EStepLocalSm C K qep decT encT hInv.reach i sq hout,
    drvNoWhisperTrans_bhE2EStepLocalSm C K qep decT encT hInv.no_whisp i sq hout⟩

abbrev CoinLogM : Type → Type := WriterT (List (BitVec 512)) ProbComp

@[expose] def bhE2EStepLocalSmCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    CoinLogM (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
  if !bhE2EDrvInstClean σ i then return ((none, none, none), σ)
  else
    match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
        let imCorr := { im with bobAccepted := true, ikACorrAtAccept := true }
        let σ' := { σ with instMeta := σ.instMeta.set i imCorr }
        return ((none, none, none), σ')
      else
        match d.gs with
        | none => return ((none, none, none), σ)
        | some gs =>
          let spqr := spqrV1SessionUniformCoins C.F K
          let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
          let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
          let runStd (q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
              (σ0 : BHE2EDrvState S ℓ) : CoinLogM (BHE2ESmResp ℓ × BHE2EDrvState S ℓ) := do
            let (r, gs') ← (oracleImplRM (smSchemeCoinLogged sch) (2 + 1) qep cfg q').run gs
            let accepted := bhIsBobAcceptSMResp q' r
            let im' := if !im.bobAccepted && accepted then
                { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ0 d }
              else im
            let σ1 := { σ0 with insts := σ0.insts.set i { d with gs := some gs' },
                                instMeta := σ0.instMeta.set i im' }
            return (bhPackSmResp q' r, σ1)
          match q with
          | .inl (.inl (.inr (.A, c))) =>
            if (bhDecodePreKeyMsgE c).isSome then return ((none, none, none), σ)
            else runStd q σ
          | .inl (.inr (.A, c)) =>
            if (bhDecodePreKeyMsgE c).isSome then return ((none, none, none), σ)
            else runStd q σ
          | .inl (.inl (.inr (.B, c))) =>
            if !im.bobAccepted then
              match bhDecodePreKeyMsgE c with
              | some m =>
                if c == wirePrekey ::
                    (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes then
                  runStd (.inl (.inl (.inr (.B, m.inner)))) σ
                else return ((none, none, none), σ)
              | none => return ((none, none, none), σ)
            else
              match bhDecodePreKeyMsgE c with
              | some m =>
                if bhHdrOfPreKeyMsg m == d.hdr then
                  runStd (.inl (.inl (.inr (.B, m.inner)))) σ
                else return ((none, none, none), σ)
              | none => runStd (.inl (.inl (.inr (.B, c)))) σ
          | .inl (.inr (.B, c)) =>
            if !im.bobAccepted then return ((none, none, none), σ)
            else
              match bhDecodePreKeyMsgE c with
              | some m =>
                if bhHdrOfPreKeyMsg m == d.hdr && shortCiphertext c &&
                   decide (m.inner.length + 2048 < 2 ^ 32) then
                  runStd (.inl (.inr (.B, m.inner))) σ
                else return ((none, none, none), σ)
              | none => runStd (.inl (.inr (.B, c))) σ
          | _ => runStd q σ
    | _, _ => return ((none, none, none), σ)

@[expose] def cliE2EDrvImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ) CoinLogM) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σ ← get
    if !bhDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if CryptoVerification.E2E.bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← StateT.lift (liftM ((ki kq).run σ.st))
      set (bhE2EMirror { σ with st := st' } kq kr)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σ ← get
    let (idx?, σ') ← StateT.lift (liftM (compositionLocalStart ki C K (some σ.b) σ sid))
    set σ'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σ ← get
    let (sr, σ') ← StateT.lift (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i sq)
    set σ'
    return bhUnpackSmResp sq sr

/-- Send-coin-logged E2E model experiment returning `(out, coinsLog)` where `coinsLog` collects
every 512-bit coin word passed to an SPQR V1 session `send` across all promoted instances. -/
@[expose] def cliE2EExpWithKiCoinLogged (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let (b', σ) ← (simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run
      { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
    if !allTestedSessionsFresh P σ.st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || bhE2EDrvWon σ b)


private def forgetCoinW {α : Type} (m : CoinLogM α) : ProbComp α := Prod.fst <$> m.run

@[simp] private theorem forgetCoinW_pure {α : Type} (a : α) : forgetCoinW (pure a) = pure a := by simp [forgetCoinW]
@[simp] private theorem forgetCoinW_map {α β : Type} (f : α → β) (m : CoinLogM α) : forgetCoinW (f <$> m) = f <$> forgetCoinW m := by simp [forgetCoinW, Functor.map_map]
@[simp] private theorem forgetCoinW_bind {α β : Type} (m : CoinLogM α) (k : α → CoinLogM β) :
    forgetCoinW (m >>= k) = forgetCoinW m >>= fun a => forgetCoinW (k a) := by simp [forgetCoinW, map_eq_bind_pure_comp, bind_assoc]
@[simp] private theorem forgetCoinW_liftM {α : Type} (c : ProbComp α) : forgetCoinW (liftM c) = c := by
  dsimp [forgetCoinW, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]; simp [Functor.map_map]
@[simp] private theorem forgetCoinW_ite {α : Type} (c : Prop) [Decidable c] (t e : CoinLogM α) :
    forgetCoinW (if c then t else e) = if c then forgetCoinW t else forgetCoinW e := by split_ifs <;> rfl

private def forgetCoinS1 {σ α : Type} (m : StateT σ CoinLogM α) : StateT σ ProbComp α := fun s => forgetCoinW (m.run s)

@[simp] private theorem forgetCoinS1_run {σ α : Type} (m : StateT σ CoinLogM α) (s : σ) : (forgetCoinS1 m).run s = forgetCoinW (m.run s) := rfl
@[simp] private theorem forgetCoinS1_pure {σ α : Type} (a : α) : forgetCoinS1 (pure a : StateT σ CoinLogM α) = pure a := by ext s; simp
@[simp] private theorem forgetCoinS1_map {σ α β : Type} (f : α → β) (m : StateT σ CoinLogM α) : forgetCoinS1 (f <$> m) = f <$> forgetCoinS1 m := by ext s; simp [StateT.run_map]
@[simp] private theorem forgetCoinS1_bind {σ α β : Type} (m : StateT σ CoinLogM α) (k : α → StateT σ CoinLogM β) :
    forgetCoinS1 (m >>= k) = forgetCoinS1 m >>= fun a => forgetCoinS1 (k a) := by ext s; simp
@[simp] private theorem forgetCoinS1_get {σ : Type} : forgetCoinS1 (get : StateT σ CoinLogM σ) = get := by ext s; simp
@[simp] private theorem forgetCoinS1_set {σ : Type} (s' : σ) : forgetCoinS1 (set s' : StateT σ CoinLogM PUnit) = set s' := by ext s; simp
@[simp] private theorem forgetCoinS1_lift {σ α : Type} (m : CoinLogM α) :
    forgetCoinS1 (StateT.lift m : StateT σ CoinLogM α) = StateT.lift (forgetCoinW m) := by ext s; simp [StateT.run_lift]
@[simp] private theorem forgetCoinS1_liftM_prob {σ α : Type} (c : ProbComp α) :
    forgetCoinS1 (liftM c : StateT σ CoinLogM α) = liftM c := by
  ext s; change forgetCoinW ((StateT.lift (liftM c : CoinLogM α)).run s) = (StateT.lift c).run s; simp [StateT.run_lift]
@[simp] private theorem forgetCoinS1_liftStateT {σ α : Type} (x : StateT σ ProbComp α) :
    forgetCoinS1 (CryptoVerification.E2E.liftStateT (n := CoinLogM) x) = x := by ext s; exact forgetCoinW_liftM (x s)

private theorem forgetCoinS1_oracleImplRM_smSchemeCoinLogged {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : CryptoGames.SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (Δ qep : ℕ) (cfg : CryptoGames.SM.ConfigR St Msg C)
    (q : (CryptoGames.SM.spec St Msg (BitVec 512) C).Domain) :
    forgetCoinS1 (oracleImplRM (smSchemeCoinLogged sch) Δ qep cfg q) = CryptoGames.SM.oracleImplR sch Δ qep cfg q := by
  have hsend : ∀ s m r, forgetCoinW ((smSchemeCoinLogged sch).send s m r) = pure (sch.send s m r) := fun _ _ _ => by simp [smSchemeCoinLogged, forgetCoinW]
  have hrecv : ∀ s c rc, forgetCoinW ((smSchemeCoinLogged sch).receive s c rc) = pure (sch.receive s c rc) := fun _ _ _ => by simp [smSchemeCoinLogged]
  rcases q with (((⟨p, m, r⟩ | ⟨p, m₀, m₁, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · change forgetCoinS1 (CryptoVerification.E2E.transmitRM (smSchemeCoinLogged sch) Δ qep cfg (p, m, r)) = CryptoGames.SM.transmitR sch Δ qep cfg (p, m, r)
    ext gs; unfold CryptoVerification.E2E.transmitRM CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl CryptoGames.SMSchemeR.sendPart
    simp only [forgetCoinS1_run, StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs p; · simp [StateT.run_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win; swap; · simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, forgetCoinW_bind, forgetCoinW_liftM, bind_assoc]
    congr 1; funext ⟨cns, bad⟩; rcases h : gs.epMgmt Δ qep p bad with _ | s₁ <;> simp [h, hsend, StateT.run_pure, StateT.run_map, StateT.run_set, StateT.run_bind]
  · change forgetCoinS1 (CryptoVerification.E2E.challRM (smSchemeCoinLogged sch) Δ qep cfg (p, m₀, m₁, r)) = CryptoGames.SM.challR sch Δ qep cfg (p, m₀, m₁, r)
    ext gs; unfold CryptoVerification.E2E.challRM CryptoGames.SM.challR CryptoGames.SM.challImpl CryptoGames.SMSchemeR.sendPart
    simp only [forgetCoinS1_run, StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs p; · simp [StateT.run_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win; swap; · simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, forgetCoinW_bind, forgetCoinW_liftM, bind_assoc]
    congr 1; funext ⟨cns, bad⟩; rcases h : gs.epMgmt Δ qep p bad with _ | s₁
    · simp [h, StateT.run_pure]
    · by_cases hc : s₁.safeCh Δ p = false ∨ cfg.base.challAllowedIn (s₁.epoch p) = false <;> simp [h, hc, hsend, StateT.run_pure, StateT.run_map, StateT.run_set, StateT.run_bind]
  · change forgetCoinS1 (CryptoVerification.E2E.deliverRM (smSchemeCoinLogged sch) cfg (p, c)) = CryptoGames.SM.deliverR sch cfg (p, c)
    ext gs; unfold CryptoVerification.E2E.deliverRM CryptoGames.SM.deliverR
    simp only [forgetCoinS1_run, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win; swap; · simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]; rcases gs.inTransit p.other c with _ | r; · simp [StateT.run_pure]
    dsimp only; simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, forgetCoinW_bind, forgetCoinW_liftM, hrecv, pure_bind, bind_assoc]
    congr 1; funext rc; rcases sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩ <;> dsimp only <;> split_ifs <;> simp [StateT.run_pure, StateT.run_map, StateT.run_set]
  · change forgetCoinS1 (CryptoVerification.E2E.injectRM (smSchemeCoinLogged sch) Δ qep cfg (p, c)) = CryptoGames.SM.injectR sch Δ qep cfg (p, c)
    ext gs; unfold CryptoVerification.E2E.injectRM CryptoGames.SM.injectR
    simp only [forgetCoinS1_run, StateT.run_bind, StateT.run_get, pure_bind]
    cases (gs.win || (gs.inTransit p.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c)); swap; · simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, forgetCoinW_bind, forgetCoinW_liftM, hrecv, pure_bind, bind_assoc]
    congr 1; funext rc; rcases sch.receive (gs.st p) c rc with _ | ⟨st', t', i', m'⟩ <;> dsimp only <;> (try split_ifs) <;> simp [StateT.run_pure, StateT.run_map, StateT.run_set]
  · exact forgetCoinS1_liftStateT (CryptoGames.SM.corrR cfg p)

private theorem forgetCoinW_bhE2EStepLocalSmCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ) (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    forgetCoinW (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i q) = bhE2EStepLocalSm C K qep decT encT σ i q := by
  unfold bhE2EStepLocalSmCoinLogged bhE2EStepLocalSm
  cases (!bhE2EDrvInstClean σ i); swap; · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases σ.insts[i]? with _ | d; · simp
  rcases σ.instMeta[i]? with _ | im; · simp
  dsimp only; cases (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d); swap; · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases d.gs with _ | gs; · simp
  dsimp only
  rcases q with (((q₁ | q₂) | ⟨p, c⟩) | ⟨p, c⟩) | q₅
  · rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp
  · rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp
  · cases p <;> dsimp only
    · split_ifs
      · simp
      · rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp
    · split_ifs <;> (rcases bhDecodePreKeyMsgE c with _ | m <;> dsimp only <;> try split_ifs) <;> first | (rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp) | simp
  · cases p <;> dsimp only
    · split_ifs
      · simp
      · rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp
    · split_ifs
      · simp
      · rcases bhDecodePreKeyMsgE c with _ | m <;> dsimp only <;> (try split_ifs) <;> first | (rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp) | simp
  · rw [forgetCoinW_bind, ← forgetCoinS1_run, forgetCoinS1_oracleImplRM_smSchemeCoinLogged]; simp

private theorem forgetCoinS1_cliE2EDrvImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    forgetCoinS1 (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT q) = cliE2EDrvImplWith P ki C K qep decT encT q := by
  rcases q with n | ((kq | ⟨sid⟩) | ⟨i, sq⟩)
  · simp [cliE2EDrvImplWithCoinLogged, cliE2EDrvImplWith]
  · ext σ; unfold cliE2EDrvImplWithCoinLogged cliE2EDrvImplWith
    simp only [forgetCoinS1_run, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp [StateT.run_pure, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_map]
  · unfold cliE2EDrvImplWithCoinLogged cliE2EDrvImplWith; simp only [forgetCoinS1_bind, forgetCoinS1_get]
    congr 1; funext σ; simp only [forgetCoinS1_lift, forgetCoinW_liftM]; rfl
  · unfold cliE2EDrvImplWithCoinLogged cliE2EDrvImplWith; simp only [forgetCoinS1_bind, forgetCoinS1_get]
    congr 1; funext σ; simp only [forgetCoinS1_lift, forgetCoinW_bhE2EStepLocalSmCoinLogged]; rfl

private theorem forgetCoinS1_simulateQ {ι σ α : Type} {spec : OracleSpec ι}
    {implM : QueryImpl spec (StateT σ CoinLogM)} {impl : QueryImpl spec (StateT σ ProbComp)}
    (h : ∀ q, forgetCoinS1 (implM q) = impl q) (oa : OracleComp spec α) :
    forgetCoinS1 (simulateQ implM oa) = simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, forgetCoinS1_bind, h]
    congr 1; funext u; exact ih u

theorem cliE2EExpWithKiCoinLogged_fst (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Prod.fst <$> cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B =
      cliE2EExpWithKi secb S P ki C K ℓ qep decT encT B := by
  change forgetCoinW _ = cliE2EExpWithKi secb S P ki C K ℓ qep decT encT B
  unfold cliE2EExpWithKi; simp only [forgetCoinW_bind, forgetCoinW_liftM]
  congr 1; funext b; rw [← forgetCoinS1_run, forgetCoinS1_simulateQ (forgetCoinS1_cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) B]
  congr 1; funext ⟨b', σ⟩; split_ifs <;> simp

private theorem mem_support_bhE2EStepLocalSm_of_coinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} {i : ℕ} {q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain}
    {out : BHE2ESmResp ℓ × BHE2EDrvState S ℓ} {w : List (BitVec 512)}
    (h : (out, w) ∈ support (WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i q))) :
    out ∈ support (bhE2EStepLocalSm C K qep decT encT σ i q) := by
  rw [← forgetCoinW_bhE2EStepLocalSmCoinLogged, forgetCoinW, map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff]
  exact ⟨(out, w), h, by simp only [support_pure, Set.mem_singleton_iff]⟩

private theorem run_liftM_prob {α : Type} (c : ProbComp α) :
    WriterT.run (liftM c : CoinLogM α) = (fun a => (a, ([] : List (BitVec 512)))) <$> c := rfl

private theorem run_bhE2EStepLocalSmCoinLogged_ij {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ) (p : Party) (c : Bytes) :
    WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i (.inl (.inr (p, c)))) =
      (fun x => (x, ([] : List (BitVec 512)))) <$> bhE2EStepLocalSm C K qep decT encT σ i (.inl (.inr (p, c))) := by
  have hInj : ∀ {Key St Msg C0 : Type} [DecidableEq Msg] [DecidableEq C0]
      (sch : CryptoGames.SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C0) (Δ qep0 : ℕ) (cfg : CryptoGames.SM.ConfigR St Msg C0)
      (p0 : Party) (c0 : C0) (gs0 : CryptoGames.SM.GameState St Msg C0),
      WriterT.run ((CryptoVerification.E2E.injectRM (smSchemeCoinLogged sch) Δ qep0 cfg (p0, c0)).run gs0) =
        (fun x => (x, ([] : List (BitVec 512)))) <$> (CryptoGames.SM.injectR sch Δ qep0 cfg (p0, c0)).run gs0 := by
    intro Key St Msg C0 _ _ sch Δ qep0 cfg p0 c0 gs0
    have hrecv : ∀ s ct rc, WriterT.run ((smSchemeCoinLogged sch).receive s ct rc) = pure (sch.receive s ct rc, ([] : List (BitVec 512))) :=
      fun _ _ _ => by simp [smSchemeCoinLogged]
    unfold CryptoVerification.E2E.injectRM CryptoGames.SM.injectR; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (gs0.win || (gs0.inTransit p0.other c0).isSome || !(gs0.safeInj Δ) || !(cfg.injOK c0)); swap; · simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
      WriterT.run_bind, hrecv, run_liftM_prob, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.nil_append]
    congr 1; funext rc; rcases sch.receive (gs0.st p0) c0 rc with _ | ⟨st', t', i', m'⟩ <;> dsimp only <;> (try split_ifs) <;>
      simp [StateT.run_pure, StateT.run_map, StateT.run_set, List.empty_eq]
  unfold bhE2EStepLocalSmCoinLogged bhE2EStepLocalSm
  cases (!bhE2EDrvInstClean σ i); swap; · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases σ.insts[i]? with _ | d; · simp
  rcases σ.instMeta[i]? with _ | im; · simp
  dsimp only; cases (!im.bobAccepted && bhIsBobRecvSMQuery (.inl (.inr (p, c))) && bhE2EInstIkACorr σ d); swap; · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases d.gs with _ | gs; · simp
  have hStd : ∀ p' c', WriterT.run (do
      let (r, gs') ← (oracleImplRM (smSchemeCoinLogged (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)) (2 + 1) qep (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT) (.inl (.inr (p', c')))).run gs
      let accepted := bhIsBobAcceptSMResp (.inl (.inr (p', c'))) r
      let im' := if !im.bobAccepted && accepted then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
      return (bhPackSmResp (.inl (.inr (p', c'))) r, { σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' })) =
    (fun x => (x, ([] : List (BitVec 512)))) <$> (do
      let (r, gs') ← (CryptoGames.SM.oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT) (.inl (.inr (p', c')))).run gs
      let accepted := bhIsBobAcceptSMResp (.inl (.inr (p', c'))) r
      let im' := if !im.bobAccepted && accepted then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
      return (bhPackSmResp (.inl (.inr (p', c'))) r, { σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' })) := fun p' c' => by
    simp only [WriterT.run_bind]
    change (WriterT.run ((CryptoVerification.E2E.injectRM _ _ _ _ (p', c')).run gs) >>= _) = (fun x => (x, [])) <$> ((CryptoGames.SM.injectR _ _ _ _ (p', c')).run gs >>= _)
    rw [hInj]; simp only [WriterT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]
  cases p <;> dsimp only
  · split_ifs
    · simp
    · simpa using hStd .A c
  · cases hbob : im.bobAccepted
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases bhDecodePreKeyMsgE c with _ | m <;> dsimp only
      · simpa [hbob] using hStd .B c
      · split_ifs
        · simpa [hbob] using hStd .B m.inner
        · simp

private theorem bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σ : BHE2EDrvState S ℓ} (hNoWhisp : DrvNoWhisperTrans σ) (i : ℕ) (P : Party) (y : Bytes) :
    WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i (.inl (.inr (P, E2EPureOp.eval ℓ .wrapWhisperWire y)))) =
      WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i (.inl (.inr (P, bhShallowWrapWhisper y)))) := by
  rw [run_bhE2EStepLocalSmCoinLogged_ij, run_bhE2EStepLocalSmCoinLogged_ij, bhE2EStepLocalSm_ij_wrapWhisperWire_eq C K qep decT encT hNoWhisp i P y]

private abbrev DrvLogState (S : SignalPqxdh.Setup) (ℓ : ℕ) : Type := BHE2EDrvState S ℓ × List (BitVec 512)

section CouplingCore
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (P : SignalPqxdh.Primitives)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (C : Crypto) (K : MlKem) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private def cliE2EDrvImplWithLogState :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (StateT (DrvLogState S ℓ) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let s ← get
    if !bhDrvKiQueryOk P s.1.toModelDriverBase kq then return .noneResp
    else if CryptoVerification.E2E.bhKiRefusedByInstMeta s.1.instMeta kq then return .noneResp
    else let p ← liftM ((ki kq).run s.1.st); set (bhE2EMirror { s.1 with st := p.2 } kq p.1, s.2); return p.1
  | .inr (.inl (.inr (.startDR sid))) => do
    let s ← get; let p ← liftM (compositionLocalStart ki C K (some s.1.b) s.1 sid); set (p.2, s.2); return p.1
  | .inr (.inr ⟨i, sq⟩) => do
    let s ← get; let p ← liftM (WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT s.1 i sq)); set (p.1.2, s.2 ++ p.2); return bhUnpackSmResp sq p.1.1

private theorem step_cliE2EDrvImplWithCoinLogged_eq_logState
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$> WriterT.run ((cliE2EDrvImplWithCoinLogged P ki C K qep decT encT q).run σ) =
      (cliE2EDrvImplWithLogState P ki C K qep decT encT q).run (σ, log) := by
  rcases q with n | ((kq | ⟨sid⟩) | ⟨i, sq⟩) <;> unfold cliE2EDrvImplWithCoinLogged cliE2EDrvImplWithLogState
  · change _ <$> WriterT.run ((StateT.lift (liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1))))).run σ) = (StateT.lift (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))).run (σ, log)
    simp only [StateT.run_lift, WriterT.run_bind, WriterT.run_pure, run_liftM_prob, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, run_liftM_prob, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, run_liftM_prob, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, List.empty_eq, List.append_nil]

private theorem run_simulateQ_cliE2EDrvImplWithCoinLogged_eq_logState {α : Type}
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (fun x => (x.1.1, (x.1.2, log ++ x.2))) <$> WriterT.run ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) oa).run σ) =
      (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) oa).run (σ, log) := by
  induction oa using OracleComp.inductionOn generalizing σ log with
  | pure a => simp [StateT.run_pure, List.empty_eq]
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, WriterT.run_bind]
    rw [← step_cliE2EDrvImplWithCoinLogged_eq_logState P ki C K qep decT encT q σ log]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    congr 1; funext ⟨⟨u, σ₁⟩, w₁⟩; have ih₁ := ih u σ₁ (log ++ w₁)
    simp only [map_eq_bind_pure_comp, Function.comp_def, List.append_assoc] at ih₁; simpa using ih₁

private theorem run_simulateQ_cliE2EDrvImplWithCoinLogged_nil {α : Type}
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) :
    WriterT.run ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) oa).run σ) =
      (fun x => ((x.1, x.2.1), x.2.2)) <$> (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) oa).run (σ, []) := by
  rw [← run_simulateQ_cliE2EDrvImplWithCoinLogged_eq_logState P ki C K qep decT encT oa σ []]; simp [Functor.map_map]

private theorem simulateQ_nested_run {ι κ σ₁ σ₂ α : Type} {G : OracleSpec κ} {T : OracleSpec ι}
    (inner : QueryImpl T (StateT σ₂ ProbComp)) (outer : QueryImpl G (StateT σ₁ (OracleComp T)))
    (oa : OracleComp G α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ inner ((simulateQ outer oa).run s₁)).run s₂ =
      ((simulateQ (QueryImpl.mk fun q => StateT.mk fun s => simulateQ inner ((outer q).run s)) oa).run s₁).run s₂ := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, run_simulateQ_query_bind, StateT.run_bind]
    exact bind_congr fun ⟨⟨r, s₁'⟩, s₂'⟩ => ih r s₁' s₂'

private def cliAdapterStepImplWithLogState :
    QueryImpl (unifSpec + bhGameSpec S ℓ (BitVec 512)) (StateT (CliAdapterState S) (StateT (DrvLogState S ℓ) ProbComp)) :=
  QueryImpl.mk fun q => StateT.mk fun σ_ad => simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) q).run σ_ad)

private def cliHonestStepImplWith :
    QueryImpl (unifSpec + bhGameSpec S ℓ (BitVec 512)) (StateT (cliAdapterStateTy S ℓ).denote (StateT (DrvLogState S ℓ) ProbComp)) :=
  QueryImpl.mk fun q => StateT.mk fun s => simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT)
    ((handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ) (cliAdapterHandle decT encT S ℓ) q).run s)

private theorem partyEnc_eq_partyToBool (p : Party) : CryptoGames.SM.partyEnc p = partyToBool p := by cases p <;> rfl

private theorem wrapSendWire_eq_of_len_le (inst : BHAdapterInstMeta S) (hAck : inst.aliceAcked = false)
    (bParty ackFlag : Bool) {ct : Bytes} (hct : ct.length ≤ 32 * (ℓ / 32) + 450) :
    (if bParty then E2EPureOp.eval ℓ .wrapWhisperWire ct else if ackFlag then E2EPureOp.eval ℓ .wrapWhisperWire ct
     else E2EPureOp.eval ℓ .wrapPreKeyWire (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct))) =
    (if bParty then bhShallowWrapWhisper ct else if ackFlag then bhShallowWrapWhisper ct else bhWrapSendOut inst .A ct) := by
  have hw := Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePureOps_eval_wrapWhisperWire_lossless ℓ ct (by omega)
  cases bParty <;> cases ackFlag
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (e2ePureOps ℓ).eval .wrapPreKeyWire (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct)) = bhWrapSendOut inst .A ct
    rw [Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePureOps_eval_wrapPreKeyWire_lossless ℓ (bhInitRegId inst.sid) (hdrV (ℓ := ℓ) inst.hdr) ct (by omega)]
    dsimp only [bhWrapSendOut, CryptoVerification.E2E.bhAlicePreKeyMsgE]; rw [hdrOfV_hdrV, hAck]; rfl
  · exact hw
  · exact hw
  · exact hw

private def aliceUpdV (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (sV : (cliAdapterStateTy S ℓ).denote) (i : ℕ) : (cliAdapterStateTy S ℓ).denote :=
  match v with | some (.inr _) => (sV.1, ((fun j => if j = i then true else sV.2.1 j), sV.2.2)) | _ => sV

private def bobUpdV (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (sV : (cliAdapterStateTy S ℓ).denote) (i : ℕ)
    (instV : (adapterInstMetaT (ℓ := ℓ)).denote) (mRegId : BitVec 32) : (cliAdapterStateTy S ℓ).denote :=
  match v with
  | some (.inr _) =>
    let newInst := ((instV.1.1, (instV.1.2.1, (if !instV.2 then mRegId else instV.1.2.2.1, instV.1.2.2.2))), true)
    ((fun j => if j = i then some newInst else sV.1 j), sV.2)
  | _ => sV

private theorem bobUpd_stateToV (optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)))
    (s_ad : CliAdapterState S) (i : ℕ) (inst : BHAdapterInstMeta S) (c : Bytes)
    (m : CryptoVerification.E2E.PreKeyMessageFields) (hm : bhDecodePreKeyMsgE c = some m) :
    bobUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i (instMetaToV (ℓ := ℓ) inst) m.regId =
      cliAdapterStateToV (ℓ := ℓ) (bhShallowBobUpdate s_ad i inst c optR) := by
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩
  · rfl
  · rfl
  · dsimp only [Option.map, recvResultEnc, bobUpdV, bhShallowBobUpdate, bhShallowUpdateInstMeta, cliAdapterStateToV, instMetaToV]
    rw [hm]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]

private theorem eval_cliAliceUpdateStateExpr {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (cliAdapterStateTy S ℓ)) (idxVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) .nat)
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (ρ : Env Γ) :
    (cliAliceUpdateStateExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) σVar idxVar).eval (.cons v ρ) =
      aliceUpdV v ((Expr.var (O := e2eAdapterOps ℓ decT encT) σVar).eval (.cons v ρ)) ((Expr.var (O := e2eAdapterOps ℓ decT encT) idxVar).eval (.cons v ρ)) := by
  rcases v with _ | ⟨_ | _⟩ <;> rfl

private theorem eval_cliBobUpdateStateExpr {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (cliAdapterStateTy S ℓ)) (idxVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) .nat)
    (instVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (adapterInstMetaT (ℓ := ℓ))) (mRegIdVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) U32)
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (ρ : Env Γ) :
    (cliBobUpdateStateExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) σVar idxVar instVar mRegIdVar).eval (.cons v ρ) =
      bobUpdV v ((Expr.var (O := e2eAdapterOps ℓ decT encT) σVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) idxVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) instVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) mRegIdVar).eval (.cons v ρ)) := by
  rcases v with _ | ⟨_ | _⟩ <;> rfl

private theorem comp_eval_ite_of_eq {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {v : Bool}
    (hb : b.eval ρ = v) : (Comp.ite b c d).eval ρ = (if v then c.eval ρ else d.eval ρ) := by rw [Comp.eval, hb]

private theorem comp_eval_caseOpt_of_eq {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)} {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
    {ρ : Env Γ} {v : Option t.denote} (he : e.eval ρ = v) :
    (Comp.caseOpt e n s).eval ρ = Option.casesOn v (n.eval ρ) (fun x => s.eval (.cons x ρ)) := by
  rw [Comp.eval, he]; cases v <;> rfl

private theorem bhShallowBobUpdate_preserves (optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)))
    {s_ad : CliAdapterState S} (hNoAck : ∀ k inst0, s_ad.1 k = some inst0 → inst0.aliceAcked = false)
    (i : ℕ) {inst : BHAdapterInstMeta S} (hInstAck : inst.aliceAcked = false) (c : Bytes) :
    (∀ k inst0, (bhShallowBobUpdate s_ad i inst c optR).1 k = some inst0 → inst0.aliceAcked = false) ∧
    (bhShallowBobUpdate s_ad i inst c optR).2.2 = s_ad.2.2 := by
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩
  · exact ⟨hNoAck, rfl⟩
  · exact ⟨hNoAck, rfl⟩
  · refine ⟨fun k inst0 hk => ?_, rfl⟩
    dsimp only [bhShallowBobUpdate] at hk; by_cases hki : k = i
    · simp only [hki, ↓reduceIte] at hk; injection hk with hk'; rw [← hk']; simp [bhShallowUpdateInstMeta, hInstAck]
    · simp only [hki, ↓reduceIte] at hk; exact hNoAck k inst0 hk

private def StepCoupledEq {α : Type}
    (c_hon : ProbComp ((α × (cliAdapterStateTy S ℓ).denote) × DrvLogState S ℓ))
    (c_ref : ProbComp ((α × CliAdapterState S) × DrvLogState S ℓ)) : Prop :=
  c_hon = (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$> c_ref ∧
  ∀ out ∈ support c_ref, AdapterCouplingInv C K out.1.2 out.2.1

private def EvalArmHon (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
    (c_hon : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote))
    (σ_log : DrvLogState S ℓ) : ProbComp (((bhGameSpec S ℓ (BitVec 512)).Range t × (cliAdapterStateTy S ℓ).denote) × DrvLogState S ℓ) :=
  (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (c_hon >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec t p.1, p.2))).run σ_log

private def EvalArmRef (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
    (c_ref : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) ((bhGameSpec S ℓ (BitVec 512)).Range t × CliAdapterState S))
    (σ_log : DrvLogState S ℓ) : ProbComp (((bhGameSpec S ℓ (BitVec 512)).Range t × CliAdapterState S) × DrvLogState S ℓ) :=
  (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) c_ref).run σ_log

private theorem run_simulateQ_drv_lift_query (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query q)) =
      cliE2EDrvImplWithLogState P ki C K qep decT encT q := by
  simp only [simulateQ_query, OracleSpec.query_def]; dsimp only [OracleQuery.cont, OracleQuery.input]; exact id_map _

private theorem run_simulateQ_drv_sm (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σ_e2e : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))))).run (σ_e2e, log) =
      (WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i sq) >>= fun p =>
        pure (CryptoVerification.E2E.bhUnpackSmResp sq p.1.1, (p.1.2, log ++ p.2))) := by
  rw [run_simulateQ_drv_lift_query]; unfold cliE2EDrvImplWithLogState
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]

private theorem run_simulateQ_drv_ctl (sid : SignalPqxdh.SessionId S) (σ_e2e : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inr (.startDR sid))))))).run (σ_e2e, log) =
      (CryptoVerification.E2E.compositionLocalStart ki C K (some σ_e2e.b) σ_e2e sid >>= fun p => pure (p.1, (p.2, log))) := by
  rw [run_simulateQ_drv_lift_query]; unfold cliE2EDrvImplWithLogState
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]

private theorem run_simulateQ_drv_ki (kq : SignalPqxdh.KeyIndQuery S) (σ_e2e : BHE2EDrvState S ℓ) (log : List (BitVec 512)) :
    (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inl kq)))))).run (σ_e2e, log) =
    (if !CryptoVerification.E2E.bhDrvKiQueryOk P σ_e2e.toModelDriverBase kq then pure (.noneResp, (σ_e2e, log))
     else if CryptoVerification.E2E.bhKiRefusedByInstMeta σ_e2e.instMeta kq then pure (.noneResp, (σ_e2e, log))
     else (ki kq).run σ_e2e.st >>= fun p => pure (p.1, (CryptoVerification.E2E.bhE2EMirror { σ_e2e with st := p.2 } kq p.1, log))) := by
  rw [run_simulateQ_drv_lift_query]; unfold cliE2EDrvImplWithLogState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]

private theorem leaf_ret_none {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) {t : (bhGameSpec S ℓ (BitVec 512)).Domain}
    {rNone : (bhGameSpec S ℓ (BitVec 512)).Range t} (hr : (e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))) = rNone) :
    StepCoupledEq C K
      (EvalArmHon P ki C K qep decT encT t (pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)) (σ_e2e, log))
      (EvalArmRef P ki C K qep decT encT t (pure (rNone, s_ad)) (σ_e2e, log)) := by
  unfold EvalArmHon EvalArmRef; refine ⟨?_, ?_⟩
  · rw [pure_bind]
    change (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT)
      (pure ((e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))), cliAdapterStateToV (ℓ := ℓ) s_ad))).run (σ_e2e, log) = _
    rw [hr]; simp only [simulateQ_pure, StateT.run_pure, map_pure]
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]; rintro out rfl; exact hInv

private theorem leaf_ij_discard {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) {t : (bhGameSpec S ℓ (BitVec 512)).Domain}
    {rNone : (bhGameSpec S ℓ (BitVec 512)).Range t} (hr : (e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))) = rNone)
    (i : ℕ) (bP : Bool) (wHon wRef : Bytes)
    (hStepEq : WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i (.inl (.inr (boolToParty bP, wHon)))) =
      WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i (.inl (.inr (boolToParty bP, wRef))))) :
    StepCoupledEq C K
      (EvalArmHon P ki C K qep decT encT t
        ((Option.map (recvResultEnc (ℓ := ℓ)) <$> (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, .inl (.inr (boolToParty bP, wHon))⟩))) : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _)) >>= fun _ =>
          pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)) (σ_e2e, log))
      (EvalArmRef P ki C K qep decT encT t
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inr ⟨i, .inl (.inr (boolToParty bP, wRef))⟩) >>= fun _ => pure (rNone, s_ad)) (σ_e2e, log)) := by
  unfold EvalArmHon EvalArmRef bhShallowQueryTarget
  have hr' : ∀ sV : (cliAdapterStateTy S ℓ).denote,
      ((pure (.inr (none, (none, none)), sV) : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec t p.1, p.2)) = pure (rNone, sV) :=
    fun sV => by rw [pure_bind]; change (pure ((e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))), sV) : OracleComp _ _) = _; rw [hr]
  rw [bind_assoc]; simp_rw [hr']; simp only [bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [run_simulateQ_drv_sm, run_simulateQ_drv_sm, hStepEq]; simp only [bind_assoc, pure_bind]
  refine ⟨by simp only [map_bind, map_pure], ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨⟨⟨sr, σ'⟩, w⟩, hout, rfl⟩
  exact adapterCouplingInv_of_sm_step C K qep decT encT hInv hInv.no_ack rfl i _ (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout)

private theorem leaf_dl_sm {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (i : ℕ) (p0 : Party) (c0 : Bytes)
    (bP : Bool) (wHon wRef : Bytes)
    (updV : (Ty.opt (recvResultT (ℓ := ℓ))).denote → (cliAdapterStateTy S ℓ).denote)
    (updS : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → CliAdapterState S)
    (hUpdV : ∀ optR, updV (optR.map (recvResultEnc (ℓ := ℓ))) = cliAdapterStateToV (ℓ := ℓ) (updS optR))
    (hUpdInv : ∀ optR, (∀ k inst, (updS optR).1 k = some inst → inst.aliceAcked = false) ∧ (updS optR).2.2 = s_ad.2.2)
    (hStepEq : WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i (.inl (.inl (.inr (boolToParty bP, wHon))))) =
      WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i (.inl (.inl (.inr (boolToParty bP, wRef)))))) :
    StepCoupledEq C K
      (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p0, c0)))⟩)
        ((Option.map (recvResultEnc (ℓ := ℓ)) <$>
          (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, .inl (.inl (.inr (boolToParty bP, wHon)))⟩))) :
            OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _)) >>= fun v =>
          pure (.inr (none, (v, none)), updV v)) (σ_e2e, log))
      (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p0, c0)))⟩)
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inr ⟨i, .inl (.inl (.inr (boolToParty bP, wRef)))⟩) >>= fun optRr =>
          pure (optRr, updS optRr)) (σ_e2e, log)) := by
  unfold EvalArmHon EvalArmRef bhShallowQueryTarget; dsimp only [e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
  simp only [bind_assoc, pure_bind, bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [run_simulateQ_drv_sm, run_simulateQ_drv_sm, hStepEq]; simp only [bind_assoc, pure_bind]
  refine ⟨?_, ?_⟩
  · simp only [map_bind, map_pure]; congr 1; funext ⟨⟨⟨_, optR, _⟩, σ'⟩, w⟩
    dsimp only [CryptoVerification.E2E.bhUnpackSmResp]; rw [hUpdV optR]; rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨⟨⟨sr, σ'⟩, w⟩, hout, rfl⟩
    obtain ⟨hNoAck', hDrv'⟩ := hUpdInv _; exact adapterCouplingInv_of_sm_step C K qep decT encT hInv hNoAck' hDrv' i _ (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout)

private theorem leaf_ij_sm {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (i : ℕ) (p0 : Party) (c0 : Bytes)
    (bP : Bool) (wHon wRef : Bytes)
    (updV : (Ty.opt (recvResultT (ℓ := ℓ))).denote → (cliAdapterStateTy S ℓ).denote)
    (updS : Option (CryptoGames.SM.RecvResult (Plain ℓ)) → CliAdapterState S)
    (hUpdV : ∀ optR, updV (optR.map (recvResultEnc (ℓ := ℓ))) = cliAdapterStateToV (ℓ := ℓ) (updS optR))
    (hUpdInv : ∀ optR, (∀ k inst, (updS optR).1 k = some inst → inst.aliceAcked = false) ∧ (updS optR).2.2 = s_ad.2.2)
    (hStepEq : WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i (.inl (.inr (boolToParty bP, wHon)))) =
      WriterT.run (bhE2EStepLocalSmCoinLogged C K qep decT encT σ_e2e i (.inl (.inr (boolToParty bP, wRef))))) :
    StepCoupledEq C K
      (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p0, c0))⟩)
        ((Option.map (recvResultEnc (ℓ := ℓ)) <$>
          (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, .inl (.inr (boolToParty bP, wHon))⟩))) :
            OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _)) >>= fun v =>
          pure (.inr (none, (v, none)), updV v)) (σ_e2e, log))
      (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p0, c0))⟩)
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inr ⟨i, .inl (.inr (boolToParty bP, wRef))⟩) >>= fun optRr =>
          pure (optRr, updS optRr)) (σ_e2e, log)) := by
  unfold EvalArmHon EvalArmRef bhShallowQueryTarget; dsimp only [e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
  simp only [bind_assoc, pure_bind, bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [run_simulateQ_drv_sm, run_simulateQ_drv_sm, hStepEq]; simp only [bind_assoc, pure_bind]
  refine ⟨?_, ?_⟩
  · simp only [map_bind, map_pure]; congr 1; funext ⟨⟨⟨_, optR, _⟩, σ'⟩, w⟩
    dsimp only [CryptoVerification.E2E.bhUnpackSmResp]; rw [hUpdV optR]; rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨⟨⟨sr, σ'⟩, w⟩, hout, rfl⟩
    obtain ⟨hNoAck', hDrv'⟩ := hUpdInv _; exact adapterCouplingInv_of_sm_step C K qep decT encT hInv hNoAck' hDrv' i _ (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout)

private theorem bhBaseMirror_noneResp (d : ModelDriverBase S) (kq : SignalPqxdh.KeyIndQuery S) :
    bhBaseMirror d kq .noneResp = d := by cases kq <;> rfl

private theorem step_eq_unif {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (n : ℕ) :
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inl n)).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inl n)).run s_ad).run (σ_e2e, log)) := by
  change StepCoupledEq C K ((do let x ← simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n)); pure (x, _)).run _)
    ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (do let u ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n); pure (u, s_ad))).run _)
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  have hq : (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n))).run (σ_e2e, log) =
      ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r => pure (r, (σ_e2e, log))) := by
    simp [cliE2EDrvImplWithLogState, StateT.run_monadLift, monadLift_self]
  rw [hq]; refine ⟨by simp only [bind_assoc, pure_bind, map_bind, map_pure], ?_⟩
  simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨a, -, rfl⟩; exact hInv

private theorem step_eq_ki (hKi : KiFreshKeys S ki) {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    {log : List (BitVec 512)} (hInv : AdapterCouplingInv C K s_ad σ_e2e) (kq : SignalPqxdh.KeyIndQuery S) :
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inl (.inl kq)))).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inr (.inl (.inl kq)))).run s_ad).run (σ_e2e, log)) := by
  dsimp only [cliHonestStepImplWith, cliAdapterStepImplWithLogState, handlerImpl, cliAdapterHandle, Comp.eval, Expr.eval, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, StateT.run_mk]
  change StepCoupledEq C K (EvalArmHon P ki C K qep decT encT (.inl (.inl kq)) ((cliAdapterKiOrCtlArm S ℓ decT encT).eval _) _)
    (EvalArmRef P ki C K qep decT encT (.inl (.inl kq)) (bhShallowAdapterGameStep (.inl (.inl kq)) s_ad) _)
  unfold EvalArmHon EvalArmRef
  dsimp only [cliAdapterKiOrCtlArm, cliQuery, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowStepMirrorGuard,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec]
  rw [keyIndQdec_keyIndQenc]; simp only [bind_assoc, pure_bind, bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [run_simulateQ_drv_ki]
  have hMirEval : ∀ kr, (stepBaseMirrorExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)) (.var .zero)).eval
      (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq)) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad) (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) =
      drvMirrorToV (ℓ := ℓ) (bhBaseMirror s_ad.2.2 kq kr) := fun kr => by
    rw [eval_stepBaseMirrorExpr (d := s_ad.2.2) (hdrv := rfl)]; dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc]
  have hRefuse : StepCoupledEq C K
      (pure ((keyIndRdec (ℓ := ℓ) (keyIndRenc (ℓ := ℓ) .noneResp), ((cliAdapterStateToV (ℓ := ℓ) s_ad).1, (cliAdapterStateToV (ℓ := ℓ) s_ad).2.1,
        (stepBaseMirrorExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
          (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
          (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)) (.var .zero)).eval
          (.cons (keyIndRenc .noneResp) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq)) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad) (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) )), (σ_e2e, log)))
      (pure ((.noneResp, (s_ad.1, s_ad.2.1, bhBaseMirror s_ad.2.2 kq .noneResp)), (σ_e2e, log))) := by
    rw [hMirEval .noneResp, keyIndRdec_keyIndRenc, bhBaseMirror_noneResp]
    exact ⟨by simp only [map_pure]; rfl, fun out hout => by simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact hInv⟩
  cases !CryptoVerification.E2E.bhDrvKiQueryOk P σ_e2e.toModelDriverBase kq
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases CryptoVerification.E2E.bhKiRefusedByInstMeta σ_e2e.instMeta kq
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine ⟨by simp only [map_bind, map_pure]; congr 1; funext ⟨kr, st'⟩; dsimp only; rw [hMirEval kr, keyIndRdec_keyIndRenc]; rfl, ?_⟩
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨⟨kr, st'⟩, hStep, rfl⟩
      exact ⟨hInv.no_ack, by dsimp only [CryptoVerification.E2E.bhE2EMirror]; rw [hInv.drv_eq], mirrorKiInv_bhBaseMirror hKi hInv.mirror_ki kq kr hStep,
        Computational.Proofs.E2E.Dsl.SmReachInv.drvSmReachInv_mirror (hInv.reach : Computational.Proofs.E2E.Dsl.SmReachInv.DrvSmReachInv C K { σ_e2e with st := st' }) kq kr,
        (hInv.no_whisp : DrvNoWhisperTrans { σ_e2e with st := st' })⟩
    · simp only [↓reduceIte, pure_bind]; exact hRefuse
  · simp only [↓reduceIte, pure_bind]; exact hRefuse

set_option linter.unusedSimpArgs false in
private theorem step_eq_ctl (hKi : KiFreshKeys S ki) {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    {log : List (BitVec 512)} (hInv : AdapterCouplingInv C K s_ad σ_e2e) (sid : SignalPqxdh.SessionId S) :
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inl (.inr (.startDR sid))))).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inr (.inl (.inr (.startDR sid))))).run s_ad).run (σ_e2e, log)) := by
  dsimp only [cliHonestStepImplWith, cliAdapterStepImplWithLogState, handlerImpl, cliAdapterHandle, Comp.eval, Expr.eval, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, bhCtlUnStart, StateT.run_mk]
  change StepCoupledEq C K (EvalArmHon P ki C K qep decT encT (.inl (.inr (.startDR sid))) ((cliAdapterKiOrCtlArm S ℓ decT encT).eval _) _)
    (EvalArmRef P ki C K qep decT encT (.inl (.inr (.startDR sid))) (bhShallowAdapterGameStep (.inl (.inr (.startDR sid))) s_ad) _)
  unfold EvalArmHon EvalArmRef
  dsimp only [cliAdapterKiOrCtlArm, cliQuery, bhShallowAdapterGameStep, bhShallowQueryTarget, bhCtlUnStart, Comp.eval, Expr.eval,
    env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec]
  rw [sidOfV_sidV]; simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind]; rw [run_simulateQ_drv_ctl]; simp only [bind_assoc, pure_bind]
  have hGrd : ∀ idx : ℕ, (guardPromoteExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))).eval
      (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid)) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad) (.cons (.inl (.inr (sidV sid))) .nil)))))) =
      ((bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2).map (instMetaToV (ℓ := ℓ)) := fun idx => by
    rw [eval_guardPromoteExpr _ _ s_ad.2.2 _ rfl hInv.mirror_ki.prins_length_le hInv.mirror_ki.bundles_length_le hInv.mirror_ki.opks_length_le hInv.mirror_ki.sends_length_le]
    dsimp only [Expr.eval, env_get_zero, env_get_succ]; rw [sidOfV_sidV]
  have hGuardNoAck : ∀ inst : BHAdapterInstMeta S, (bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2 = some inst → inst.aliceAcked = false := fun inst hg => by
    dsimp only [bhShallowStepMirrorGuard] at hg; split at hg; · cases hg
    split at hg; · cases hg
    split_ifs at hg; injection hg with hg'; rw [← hg']
  refine ⟨?_, ?_⟩
  · simp only [map_bind]; congr 1; funext ⟨optIdx, σ'⟩
    cases optIdx with
    | none => dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v3]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    | some idx =>
      dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v4, Expr.v5]; rw [hGrd idx]
      cases (bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2 with
      | none => dsimp only [Option.map]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
      | some inst =>
        simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v5, pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
        have hTbl : (fun j => if j = idx then some (instMetaToV (ℓ := ℓ) inst) else Option.map (instMetaToV (ℓ := ℓ)) (s_ad.1 j)) =
            (fun k => Option.map (instMetaToV (ℓ := ℓ)) (if k = idx then some inst else s_ad.1 k)) := by funext j; by_cases hj : j = idx <;> simp [hj]
        congr 2; dsimp only [cliAdapterStateToV]; exact congrArg (fun f => (some idx, f, s_ad.2.1, drvMirrorToV (ℓ := ℓ) s_ad.2.2)) hTbl
  · simp only [mem_support_bind_iff]; rintro out ⟨⟨optIdx, σ'⟩, hout, hout2⟩
    obtain ⟨hDrv', hMir'⟩ := compositionLocalStart_base_mirror hKi C K (some σ_e2e.b) hInv.drv_eq hInv.mirror_ki sid hout
    have hReach' := Computational.Proofs.E2E.Dsl.SmReachInv.drvSmReachInv_compositionLocalStart ki C K (some σ_e2e.b) hInv.reach sid hout
    have hNW' := drvNoWhisperTrans_compositionLocalStart ki C K (some σ_e2e.b) hInv.no_whisp sid hout
    cases optIdx with
    | none => simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout2; subst hout2; exact ⟨hInv.no_ack, hDrv', hMir', hReach', hNW'⟩
    | some idx =>
      dsimp only at hout2; cases hG : (bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2 with
      | none => rw [hG] at hout2; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout2; subst hout2; exact ⟨hInv.no_ack, hDrv', hMir', hReach', hNW'⟩
      | some inst =>
        rw [hG] at hout2; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout2; subst hout2
        refine ⟨fun k inst0 hk => ?_, hDrv', hMir', hReach', hNW'⟩
        dsimp only at hk; by_cases hki : k = idx
        · simp only [hki, ↓reduceIte] at hk; injection hk with hk'; rw [← hk']; exact hGuardNoAck inst hG
        · simp only [hki, ↓reduceIte] at hk; exact hInv.no_ack k inst0 hk

private theorem step_eq_send {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512)) (isCh : Bool) :
    let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
      if isCh then .inl (.inl (.inl (.inr (p, m0, m1, optR)))) else .inl (.inl (.inl (.inl (p, m0, optR))))
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run s_ad).run (σ_e2e, log)) := by
  intro sq; cases isCh
  · change StepCoupledEq C K (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩) ((cliAdapterTrArm S ℓ decT encT).eval _) _)
      (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩) (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inl (.inl (p, m0, optR))))⟩) s_ad) _)
    dsimp only [cliAdapterTrArm, cliQuery, bhShallowAdapterGameStep, bhShallowQueryTarget, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    cases hInst : s_ad.1 i with
    | none => rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none by simp [cliAdapterStateToV, hInst]]; dsimp only; exact leaf_ret_none P ki C K qep decT encT hInv rfl
    | some inst =>
      rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) by simp [cliAdapterStateToV, hInst]]; dsimp only
      unfold EvalArmHon EvalArmRef
      dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, e2eBhAdapterIface, e2eAdapterIface]
      rw [boolToParty_partyToBool]; simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind]; rw [run_simulateQ_drv_sm]; simp only [bind_assoc, pure_bind]
      refine ⟨probComp_bind_eq_map_bind _ _ fun ⟨⟨⟨optCt, _, _⟩, σ'⟩, w⟩ hout => ?_, ?_⟩
      · cases optCt with
        | none => dsimp only [CryptoVerification.E2E.bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v4, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
        | some ct =>
          have hlen := bhE2EStepLocalSm_send_len_le C K qep decT encT σ_e2e i p m0 m1 optR false (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout)
          have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst) (partyToBool p) (s_ad.2.1 i) hlen
          dsimp only [CryptoVerification.E2E.bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0, Expr.v2, Expr.v3, Expr.v4, Expr.v5, instMetaToV, cliAdapterStateToV, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
          simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; exact congrArg (fun wire => pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), (σ', log ++ w))) hw
      · simp only [mem_support_bind_iff]; rintro out ⟨⟨⟨⟨optCt, _, _⟩, σ'⟩, w⟩, hout, hout2⟩
        cases optCt <;> (dsimp only [CryptoVerification.E2E.bhUnpackSmResp] at hout2; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout2; subst hout2; exact adapterCouplingInv_of_sm_step C K qep decT encT hInv hInv.no_ack rfl i _ (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout))
  · let chArgs := (partyToBool p, (m0, (m1, optR)))
    change StepCoupledEq C K (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩) ((cliAdapterChArm S ℓ decT encT).eval (.cons chArgs (.cons (.inl chArgs) _))) _)
      (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩) (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩) s_ad) _)
    dsimp only [cliAdapterChArm, cliQuery, bhShallowAdapterGameStep, bhShallowQueryTarget, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    cases hInst : s_ad.1 i with
    | none => rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none by simp [cliAdapterStateToV, hInst]]; dsimp only; exact leaf_ret_none P ki C K qep decT encT hInv rfl
    | some inst =>
      rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) by simp [cliAdapterStateToV, hInst]]; dsimp only
      unfold EvalArmHon EvalArmRef
      dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, e2eBhAdapterIface, e2eAdapterIface, chArgs]
      rw [boolToParty_partyToBool]; simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind]; rw [run_simulateQ_drv_sm]; simp only [bind_assoc, pure_bind]
      refine ⟨probComp_bind_eq_map_bind _ _ fun ⟨⟨⟨optCt, _, _⟩, σ'⟩, w⟩ hout => ?_, ?_⟩
      · cases optCt with
        | none => dsimp only [CryptoVerification.E2E.bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v5, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
        | some ct =>
          have hlen := bhE2EStepLocalSm_send_len_le C K qep decT encT σ_e2e i p m0 m1 optR true (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout)
          have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst) (partyToBool p) (s_ad.2.1 i) hlen
          dsimp only [CryptoVerification.E2E.bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0, Expr.v2, Expr.v3, Expr.v5, Expr.v6, instMetaToV, cliAdapterStateToV, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
          simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; exact congrArg (fun wire => pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), (σ', log ++ w))) hw
      · simp only [mem_support_bind_iff]; rintro out ⟨⟨⟨⟨optCt, _, _⟩, σ'⟩, w⟩, hout, hout2⟩
        cases optCt <;> (dsimp only [CryptoVerification.E2E.bhUnpackSmResp] at hout2; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout2; subst hout2; exact adapterCouplingInv_of_sm_step C K qep decT encT hInv hInv.no_ack rfl i _ (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout))

private theorem step_eq_cr {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (i : ℕ) (p : Party) :
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inr ⟨i, .inr p⟩))).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inr (.inr ⟨i, .inr p⟩))).run s_ad).run (σ_e2e, log)) := by
  let b0 := partyToBool p
  change StepCoupledEq C K
    (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inr p⟩) ((adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT (drvMirrorTy S ℓ)).eval (.cons b0 (.cons (.inr b0) (.cons (.inr (.inr b0)) (.cons (.inr (.inr (.inr b0))) _))))) _)
    (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inr p⟩) (bhShallowAdapterGameStep (.inr ⟨i, .inr p⟩) s_ad) _)
  dsimp only [adapterCrArm, bhShallowAdapterGameStep, bhShallowQueryTarget, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5]
  cases hInst : s_ad.1 i with
  | none => rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none by simp [cliAdapterStateToV, hInst]]; exact leaf_ret_none P ki C K qep decT encT hInv rfl
  | some inst =>
    rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) by simp [cliAdapterStateToV, hInst]]
    unfold EvalArmHon EvalArmRef
    dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v5, e2eBhAdapterIface, e2eAdapterIface, b0]
    rw [boolToParty_partyToBool]; simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind]; rw [run_simulateQ_drv_sm]; simp only [bind_assoc, pure_bind]
    refine ⟨probComp_bind_eq_map_bind _ _ fun ⟨⟨⟨_, _, optG⟩, σ'⟩, w⟩ hout => ?_, ?_⟩
    · cases optG with
      | none => dsimp only [CryptoVerification.E2E.bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec, Option.map]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
      | some g =>
        have hEnc := encodeSessionRecord_instMetaToV_eq (ℓ := ℓ) inst g (bhE2EStepLocalSm_cr_partyReachInv C K qep decT encT hInv.reach i p (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout))
        dsimp only [CryptoVerification.E2E.bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp, E2EPureOp.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v2, e2eBhAdapterCodec, e2eAdapterCodec, smRdec, Option.map]
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; rw [hEnc]; rfl
    · simp only [mem_support_bind_iff]; rintro out ⟨⟨⟨⟨_, _, optG⟩, σ'⟩, w⟩, hout, hout2⟩
      cases optG <;> (dsimp only [CryptoVerification.E2E.bhUnpackSmResp] at hout2; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout2; subst hout2; exact adapterCouplingInv_of_sm_step C K qep decT encT hInv hInv.no_ack rfl i _ (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hout))

private theorem splitWhisperWire_eval_eq (c : Bytes) : E2EPureOp.eval ℓ .splitWhisperWire c = bhShallowSplitWhisper c := by cases c <;> rfl

set_option linter.unusedSimpArgs false in
private theorem step_eq_dl {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (i : ℕ) (p : Party) (c : Bytes) :
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩))).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inr (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩))).run s_ad).run (σ_e2e, log)) := by
  let d1 := (partyToBool p, c)
  change StepCoupledEq C K
    (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) ((cliAdapterDlArm S ℓ decT encT).eval (.cons d1 (.cons (.inl d1) (.cons (.inr (.inl d1)) _)))) _)
    (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) s_ad) _)
  have hAlUpd : ∀ optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)),
      aliceUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i = cliAdapterStateToV (ℓ := ℓ) (bhShallowAliceUpdate s_ad i optR) :=
    fun optR => by rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl
  have hAlInv : ∀ optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)),
      (∀ k inst, (bhShallowAliceUpdate s_ad i optR).1 k = some inst → inst.aliceAcked = false) ∧ (bhShallowAliceUpdate s_ad i optR).2.2 = s_ad.2.2 :=
    fun optR => by rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> exact ⟨hInv.no_ack, rfl⟩
  cases p
  · simp (config := { failIfUnchanged := false }) only [cliAdapterDlArm, cliQuery, bhShallowAdapterGameStep, partyToBool, d1, Comp.eval, Expr.eval, eval_adapterPureOp, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Bool.false_eq_true, ite_true, ite_false]
    rw [splitWhisperWire_eval_eq c]; cases bhShallowSplitWhisper c with
    | none =>
      simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
      cases c.isEmpty
      · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true, ite_false, Comp.eval, Expr.eval, adapterNoneSmRespExpr, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
        exact leaf_ret_none P ki C K qep decT encT hInv rfl
      · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
        exact leaf_dl_sm P ki C K qep decT encT hInv i .A c false c c (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) rfl
    | some body =>
      simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
      cases body.isEmpty
      · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true, ite_false, Comp.eval, Expr.eval, eval_cliAliceUpdateStateExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, boolToParty, pure_bind]
        exact leaf_dl_sm P ki C K qep decT encT hInv i .A c false body body (fun v => aliceUpdV v _ i) (bhShallowAliceUpdate s_ad i) hAlUpd hAlInv rfl
      · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval, Expr.eval, adapterNoneSmRespExpr, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
        exact leaf_ret_none P ki C K qep decT encT hInv rfl
  · simp (config := { failIfUnchanged := false }) only [cliAdapterDlArm, cliQuery, bhShallowAdapterGameStep, partyToBool, d1, Comp.eval, Expr.eval, adapterNoneSmRespExpr, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, ite_true, ite_false]
    cases hInst : s_ad.1 i with
    | none => rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none by simp [cliAdapterStateToV, hInst]]; exact leaf_ret_none P ki C K qep decT encT hInv rfl
    | some inst =>
      rw [show (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) by simp [cliAdapterStateToV, hInst]]
      simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp, bhShallowParsePreKey, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
      rw [parsePreKeyWire_eval_eq]; cases hm : bhDecodePreKeyMsgE c with
      | none =>
        simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval, eval_adapterPureOp, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
        rw [splitWhisperWire_eval_eq c]; cases bhShallowSplitWhisper c with
        | none =>
          simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
          exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true _ _ (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B c)
        | some body =>
          simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp, bhShallowParsePreKey, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
          rw [parsePreKeyWire_eval_eq]; cases bhDecodePreKeyMsgE body with
          | none =>
            simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
            cases body.isEmpty
            · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true, ite_false, Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
              exact leaf_dl_sm P ki C K qep decT encT hInv i .B c true body body (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) rfl
            · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
              exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true _ _ (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B body)
          | some _ =>
            simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
            exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true c c rfl
      | some m =>
        simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
        cases m.inner.isEmpty
        · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true, ite_false, Comp.eval, Expr.eval, eval_cliBobUpdateStateExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, boolToParty, pure_bind]
          exact leaf_dl_sm P ki C K qep decT encT hInv i .B c true c c (fun v => bobUpdV v _ i (instMetaToV (ℓ := ℓ) inst) m.regId)
            (bhShallowBobUpdate s_ad i inst c) (fun o => bobUpd_stateToV o s_ad i inst c m hm) (fun o => bhShallowBobUpdate_preserves o hInv.no_ack i (hInv.no_ack i inst hInst) c) rfl
        · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
          exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true _ _ (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B m.inner)

set_option linter.unusedSimpArgs false in
private theorem step_eq_ij {s_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : AdapterCouplingInv C K s_ad σ_e2e) (i : ℕ) (p : Party) (c : Bytes) :
    StepCoupledEq C K
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inr ⟨i, .inl (.inr (p, c))⟩))).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run (σ_e2e, log))
      (((cliAdapterStepImplWithLogState P ki C K qep decT encT (.inr (.inr ⟨i, .inl (.inr (p, c))⟩))).run s_ad).run (σ_e2e, log)) := by
  let j1 := (partyToBool p, c)
  change StepCoupledEq C K
    (EvalArmHon P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p, c))⟩) ((cliAdapterIjArm S ℓ decT encT).eval (.cons j1 (.cons (.inl j1) (.cons (.inr (.inl j1)) (.cons (.inr (.inr (.inl j1))) _))))) _)
    (EvalArmRef P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p, c))⟩) (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inr (p, c))⟩) s_ad) _)
  have hAlUpd : ∀ optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)),
      aliceUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i = cliAdapterStateToV (ℓ := ℓ) (bhShallowAliceUpdate s_ad i optR) :=
    fun optR => by rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl
  have hAlInv : ∀ optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)),
      (∀ k inst, (bhShallowAliceUpdate s_ad i optR).1 k = some inst → inst.aliceAcked = false) ∧ (bhShallowAliceUpdate s_ad i optR).2.2 = s_ad.2.2 :=
    fun optR => by rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> exact ⟨hInv.no_ack, rfl⟩
  cases p
  · dsimp only [cliAdapterIjArm, cliQuery, bhShallowAdapterGameStep, partyToBool, j1]
    rw [comp_eval_ite_of_eq (v := false) rfl]; simp only [Bool.false_eq_true, ite_false]
    rw [comp_eval_caseOpt_of_eq (v := bhShallowSplitWhisper c) (by dsimp only [Expr.eval, eval_adapterPureOp, Env.get, Expr.v0]; exact splitWhisperWire_eval_eq c)]
    cases bhShallowSplitWhisper c with
    | none => simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, adapterNoneSmRespExpr, Env.get, Expr.v0, Expr.v5]; exact leaf_ret_none P ki C K qep decT encT hInv rfl
    | some body =>
      dsimp only; rw [comp_eval_ite_of_eq (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c) (by rw [eval_and_capOkBytesExpr_checkShort_none]; rfl)]
      cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
      · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, adapterNoneSmRespExpr, Env.get, Expr.v6]; exact leaf_ret_none P ki C K qep decT encT hInv rfl
      · simp only [ite_true]
        rw [comp_eval_caseOpt_of_eq (v := (bhDecodePreKeyMsgE body).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)))
          (by dsimp only [Expr.eval, eval_adapterPureOp, Env.get, Expr.v0]; exact parsePreKeyWire_eval_eq ℓ body)]
        dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey]; cases bhDecodePreKeyMsgE body with
        | none =>
          dsimp (config := { failIfUnchanged := false }) only [Option.map]; rw [bh_split_wrapWhisperWire]
          rw [comp_eval_ite_of_eq (v := body.isEmpty) (by simp only [eval_isEmptyBytesExpr, Expr.eval, Env.get, Expr.v0])]
          cases body.isEmpty
          · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, eval_cliAliceUpdateStateExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v1, Expr.v5, boolToParty, pure_bind]
            exact leaf_ij_sm P ki C K qep decT encT hInv i .A c false body body (fun v => aliceUpdV v _ i) (bhShallowAliceUpdate s_ad i) hAlUpd hAlInv rfl
          · simp (config := { failIfUnchanged := false }) only [ite_true, Comp.eval, Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v1, Expr.v5]
            exact leaf_ij_sm P ki C K qep decT encT hInv i .A c false _ _ (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .A c)
        | some _ =>
          dsimp (config := { failIfUnchanged := false }) only [Option.map]
          simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp, eval_cliAliceUpdateStateExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v2, Expr.v6, boolToParty, pure_bind]
          exact leaf_ij_sm P ki C K qep decT encT hInv i .A c false _ _ (fun v => aliceUpdV v _ i) (bhShallowAliceUpdate s_ad i) hAlUpd hAlInv (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .A body)
  · dsimp only [cliAdapterIjArm, cliQuery, bhShallowAdapterGameStep, partyToBool, j1]
    rw [comp_eval_ite_of_eq (v := true) rfl]; simp only [ite_true]
    rw [comp_eval_caseOpt_of_eq (v := bhShallowSplitWhisper c) (by dsimp only [Expr.eval, eval_adapterPureOp, Env.get, Expr.v0]; exact splitWhisperWire_eval_eq c)]
    cases bhShallowSplitWhisper c with
    | none =>
      rw [comp_eval_caseOpt_of_eq (v := (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)))
        (by dsimp only [Expr.eval, eval_adapterPureOp, Env.get, Expr.v0]; exact parsePreKeyWire_eval_eq ℓ c)]
      dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey]; cases hm : bhDecodePreKeyMsgE c with
      | none =>
        dsimp (config := { failIfUnchanged := false }) only [Option.map]
        simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v4, Expr.v6]
        exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true _ _ (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B c)
      | some m =>
        dsimp (config := { failIfUnchanged := false }) only [Option.map]
        rw [comp_eval_ite_of_eq (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c && decide (m.inner.length + 2048 < 2 ^ 32)) (by rw [eval_and_capOkBytesExpr_checkShort_some]; rfl)]
        cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c && decide (m.inner.length + 2048 < 2 ^ 32))
        · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v1, Expr.v5]
          exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true _ _ (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B c)
        · simp only [ite_true]; cases hInst : s_ad.1 i with
          | none =>
            rw [comp_eval_caseOpt_of_eq (v := none) (by dsimp only [Expr.eval, Env.get, Expr.v5, Expr.v6]; simp [cliAdapterStateToV, hInst])]
            simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v1, Expr.v5]
            exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true c c (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) rfl
          | some inst =>
            rw [comp_eval_caseOpt_of_eq (v := some (instMetaToV (ℓ := ℓ) inst)) (by dsimp only [Expr.eval, Env.get, Expr.v5, Expr.v6]; simp [cliAdapterStateToV, hInst])]
            dsimp only; rw [bh_split_wrapWhisperWire, comp_eval_ite_of_eq (v := m.inner.isEmpty) (by simp only [eval_isEmptyBytesExpr, Expr.eval, Env.get, Expr.v1])]
            cases m.inner.isEmpty
            · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v2, Expr.v6]
              exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true c c (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) rfl
            · simp only [ite_true]
              rw [comp_eval_ite_of_eq (v := (bhShallowUpdateInstMeta inst false false c).1) (by
                dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0, Expr.v2, instMetaToV]
                rw [← partneredInnerBytes_isSome_eq_updateInstMeta_fst (ℓ := ℓ) inst c m hm]
                cases E2EPureOp.eval ℓ .partneredInnerBytes (inst.bobAccepted, (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, c))) <;> rfl)]
              cases (bhShallowUpdateInstMeta inst false false c).1
              · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v2, Expr.v6]
                exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true c c (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) rfl
              · simp (config := { failIfUnchanged := false }) only [ite_true, Comp.eval, Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v2, Expr.v6]
                exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true _ _ (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B c)
    | some body =>
      dsimp only; rw [comp_eval_ite_of_eq (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c) (by rw [eval_and_capOkBytesExpr_checkShort_none]; rfl)]
      cases (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
      · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v1, Expr.v5]
        exact leaf_ij_discard P ki C K qep decT encT hInv rfl i true _ _ (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B c)
      · simp only [ite_true]
        rw [comp_eval_caseOpt_of_eq (v := (bhDecodePreKeyMsgE body).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)))
          (by dsimp only [Expr.eval, eval_adapterPureOp, Env.get, Expr.v0]; exact parsePreKeyWire_eval_eq ℓ body)]
        dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey]; cases bhDecodePreKeyMsgE body with
        | none =>
          dsimp (config := { failIfUnchanged := false }) only [Option.map]; rw [bh_split_wrapWhisperWire]
          rw [comp_eval_ite_of_eq (v := body.isEmpty) (by simp only [eval_isEmptyBytesExpr, Expr.eval, Env.get, Expr.v0])]
          cases body.isEmpty
          · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false, Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v5]
            exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true body body (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) rfl
          · simp (config := { failIfUnchanged := false }) only [ite_true, Comp.eval, Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v1, Expr.v5]
            exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true _ _ (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B c)
        | some _ =>
          dsimp (config := { failIfUnchanged := false }) only [Option.map]
          simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface, Env.get, Expr.v0, Expr.v1, Expr.v6]
          exact leaf_ij_sm P ki C K qep decT encT hInv i .B c true _ _ (fun _ => _) (fun _ => s_ad) (fun _ => rfl) (fun _ => ⟨hInv.no_ack, rfl⟩) (bhE2EStepLocalSmCoinLogged_ij_wrapWhisperWire_eq C K qep decT encT hInv.no_whisp i .B body)

private theorem simulateQ_cliHonestStepImplWith_eq_map {α : Type} (hKi : KiFreshKeys S ki)
    (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) α) {s_ad : CliAdapterState S} {σ_log : DrvLogState S ℓ}
    (hInv : AdapterCouplingInv C K s_ad σ_log.1) :
    (((simulateQ (cliHonestStepImplWith P ki C K qep decT encT) oa).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run σ_log) =
    (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$>
      (((simulateQ (cliAdapterStepImplWithLogState P ki C K qep decT encT) oa).run s_ad).run σ_log) := by
  induction oa using OracleComp.inductionOn generalizing s_ad σ_log with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, StateT.run_bind, run_simulateQ_query_bind, StateT.run_bind]
    have ⟨hStepEq, hStepInv⟩ : StepCoupledEq C K
        (((cliHonestStepImplWith P ki C K qep decT encT q).run (cliAdapterStateToV (ℓ := ℓ) s_ad)).run σ_log)
        (((cliAdapterStepImplWithLogState P ki C K qep decT encT q).run s_ad).run σ_log) := by
      rcases σ_log with ⟨σ_e2e, log⟩
      rcases q with n | ((kq | ctl) | ⟨i, (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩)
      · exact step_eq_unif P ki C K qep decT encT hInv n
      · exact step_eq_ki P ki C K qep decT encT hKi hInv kq
      · cases ctl with | startDR sid => exact step_eq_ctl P ki C K qep decT encT hKi hInv sid
      · exact step_eq_send P ki C K qep decT encT hInv i p m m optR false
      · exact step_eq_send P ki C K qep decT encT hInv i p m0 m1 optR true
      · exact step_eq_dl P ki C K qep decT encT hInv i p c
      · exact step_eq_ij P ki C K qep decT encT hInv i p c
      · exact step_eq_cr P ki C K qep decT encT hInv i p
    rw [hStepEq, bind_map_left]; exact probComp_bind_eq_map_bind _ _ fun ⟨⟨u, s_ad'⟩, σ_log'⟩ hout => ih u (hStepInv _ hout)

end CouplingCore

theorem cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh_of_ki
    (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool) :
    cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ()) =
      cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => B) ()) := by
  have hHonEval : (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) () =
      Prod.fst <$> ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ) (cliAdapterHandle decT encT S ℓ)) B).run
        (cliAdapterStateToV (ℓ := ℓ) (cliAdapterInitState S))) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliToModelAdapterProg, Comp.eval, Expr.eval, Env.get, cliAdapterInitState, cliAdapterStateToV, drvMirrorToV]
    simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  have hRefEval : (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => B) () =
      Prod.fst <$> ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) B).run (cliAdapterInitState S)) := by
    dsimp [BhShallowRed.eval, L_bh]; simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  have hSimEq : ∀ b : Bool,
      ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ())).run { b := b, st := SignalPqxdh.KeyIndState.empty S secb }) =
      ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => B) ())).run { b := b, st := SignalPqxdh.KeyIndState.empty S secb }) := fun b => by
    apply WriterT.ext; rw [run_simulateQ_cliE2EDrvImplWithCoinLogged_nil, run_simulateQ_cliE2EDrvImplWithCoinLogged_nil]
    congr 1; rw [hHonEval, hRefEval]
    simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    rw [simulateQ_nested_run, simulateQ_nested_run]
    change (((simulateQ (cliHonestStepImplWith P ki C K qep decT encT) B).run _).run _ >>= _) =
      (((simulateQ (cliAdapterStepImplWithLogState P ki C K qep decT encT) B).run _).run _ >>= _)
    rw [simulateQ_cliHonestStepImplWith_eq_map P ki C K qep decT encT hKi B (adapterCouplingInv_init C K b secb)]; simp only [bind_map_left]
  unfold cliE2EExpWithKiCoinLogged; simp only [hSimEq]

theorem cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliE2EExpWithKiCoinLogged true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      cliE2EExpWithKiCoinLogged true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) :=
  cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh_of_ki true S P
    (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT (cliGameAdversaryReassoc A)

theorem cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh_of_ki
    (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool) :
    cliE2EExpWithKi secb S P ki C K ℓ qep decT encT
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ()) =
      cliE2EExpWithKi secb S P ki C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => B) ()) := by
  rw [← cliE2EExpWithKiCoinLogged_fst, ← cliE2EExpWithKiCoinLogged_fst,
    cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh_of_ki secb S P hKi C K ℓ qep decT encT B]

theorem cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) :=
  cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh_of_ki true S P
    (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT (cliGameAdversaryReassoc A)

theorem evalDist_cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ())) =
      evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ())) :=
  congrArg evalDist (cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh S P C K ℓ qep decT encT A)

/-- Exact advantage (`boolBias`) equivalence between `cliToModelAdapterProg` and `L_bh` inside
`cliE2EExpWithKi`. -/
theorem boolBias_cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT
        ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()))).boolBias =
      (evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()))).boolBias := by
  rw [evalDist_cliE2EExpWithKi_cliToModelAdapterProg_eq_L_bh S P C K ℓ qep decT encT A]

end ExperimentEquivalence

/-! ## `Ty.tbl`-backed adapter `cliToModelAdapterProgTbl` -/

section TightTblAdapter
section TightTblAdapterBounds
attribute [local simp] env_get_zero env_get_succ

private theorem byte1ToNatE_cost_eq {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∃ c, c ≤ 62 ∧ ∀ {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 1)), (byte1ToNatE e).cost = e.cost + c := by
  have hB0 : bits 0 = 1 := by decide
  refine Exists.intro ?c (And.intro ?hB fun {Γ} e => ?hE)
  case hE => dsimp only [byte1ToNatE, adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, List.length_cons, List.length_nil, Expr.v0]; simp only [PNat.val_ofNat, hB0, Nat.add_assoc]; rfl
  case hB => omega

private theorem pack8BytesE_cost_eq {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∃ c, c ≤ 824 ∧ ∀ {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 8)), (pack8BytesE e).cost = e.cost + c := by
  obtain ⟨cb, hcb, hb⟩ := byte1ToNatE_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  have hL8 : natListLitCost (List.range 8) = 27 := by decide
  have hB0 : bits 0 = 1 := by decide
  have hB256 : bits 256 = 9 := by decide
  refine Exists.intro ?c (And.intro ?hB fun {Γ} e => ?hE)
  case hE => unfold pack8BytesE; dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; rw [natListLitE_cost, hb]; dsimp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, Expr.v2]; simp only [PNat.val_ofNat, hL8, hB0, hB256, Nat.add_assoc]; rfl
  case hB => omega

private theorem pack32PbytesE_cost_eq {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∃ c, c ≤ 3960 ∧ ∀ {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32)), (pack32PbytesE e).cost = e.cost + c := by
  obtain ⟨c8, hc8, h8⟩ := pack8BytesE_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  have hL4 : natListLitCost (List.range 4) = 11 := by decide
  have hB0 : bits 0 = 1 := by decide
  have hB8 : bits 8 = 4 := by decide
  refine Exists.intro ?c (And.intro ?hB fun {Γ} e => ?hE)
  case hE => unfold pack32PbytesE; dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; rw [natListLitE_cost, h8]; dsimp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, Expr.v2]; simp only [PNat.val_ofNat, hL4, hB0, hB8, bits_256_pow_8, Nat.add_assoc]; rfl
  case hB => omega

private theorem pack56BytesE_cost_eq {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∃ c, c ≤ 7200 ∧ ∀ {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 56)), (pack56BytesE e).cost = e.cost + c := by
  obtain ⟨c8, hc8, h8⟩ := pack8BytesE_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  have hL7 : natListLitCost (List.range 7) = 23 := by decide
  have hB0 : bits 0 = 1 := by decide
  have hB8 : bits 8 = 4 := by decide
  refine Exists.intro ?c (And.intro ?hB fun {Γ} e => ?hE)
  case hE => unfold pack56BytesE; dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; rw [natListLitE_cost, h8]; dsimp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, Expr.v2]; simp only [PNat.val_ofNat, hL7, hB0, hB8, bits_256_pow_8, Nat.add_assoc]; rfl
  case hB => omega

private theorem pack392BytesE_cost_eq {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∃ c, c ≤ 59600 ∧ ∀ {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 392)), (pack392BytesE e).cost = e.cost + c := by
  obtain ⟨c56, hc56, h56⟩ := pack56BytesE_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  have hL7 : natListLitCost (List.range 7) = 23 := by decide
  have hB0 : bits 0 = 1 := by decide
  have hB56 : bits 56 = 6 := by decide
  refine Exists.intro ?c (And.intro ?hB fun {Γ} e => ?hE)
  case hE => unfold pack392BytesE; dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; rw [natListLitE_cost, h56]; dsimp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, Expr.v2]; simp only [PNat.val_ofNat, hL7, hB0, hB56, bits_256_pow_56, Nat.add_assoc]; rfl
  case hB => omega

private theorem pack1568Key4E_cost_eq {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∃ c, c ≤ 254200 ∧ ∀ {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 1568)), (pack1568Key4E e).cost = e.cost + c := by
  obtain ⟨c392, hc392, h392⟩ := pack392BytesE_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  have hB0 : bits 0 = 1 := by decide
  have hB392 : bits 392 = 9 := by decide
  have hB784 : bits 784 = 10 := by decide
  have hB1176 : bits 1176 = 11 := by decide
  refine Exists.intro ?c (And.intro ?hB fun {Γ} e => ?hE)
  case hE => unfold pack1568Key4E; dsimp only [Expr.cost]; rw [h392, h392, h392, h392]; simp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, PNat.val_ofNat, hB0, hB392, hB784, hB1176, Nat.add_assoc]; rfl
  case hB => linarith

private theorem cliAdapterKiOrCtlArmTbl_cost_le {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) : (cliAdapterKiOrCtlArmTbl S ℓ decT encT).cost ≤ 261800 := by
  obtain ⟨c1568, hc1568, h1568⟩ := pack1568Key4E_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  obtain ⟨c32, hc32, h32⟩ := pack32PbytesE_cost_eq (ℓ := ℓ) (decT := decT) (encT := encT)
  have hB32 : bits 32 = 6 := by decide
  have hB1568 : bits 1568 = 11 := by decide
  have hMir : (stepBaseMirrorTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v3)) .v1 .v0).cost ≤ 260030 := by
    dsimp only [stepBaseMirrorTblExpr, tset6E, tset3E, tset2E, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    rw [h1568, h32]; dsimp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, Expr.v1]
    peel_cost0
    refine cost_add0_mono (a' := 254250) (b' := 5500) (by decide) ?_ ?_
    · peel_cost0; exact hc1568.trans (by decide)
    · peel_cost0; exact hc32.trans (by decide)
  have hGrd : (guardPromoteTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) .v2).cost ≤ 261030 := by
    dsimp only [guardPromoteTblExpr, initRegIdExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    rw [h1568, h32]; dsimp only [adapterPureOp, e2eAdapterOps, ReductionDsl.Ops.sum, Sum.elim, e2ePureOps, Expr.cost, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    simp only [PNat.val_ofNat, hB32, hB1568]
    peel_cost0
    refine cost_add0_mono (a' := 254210) (b' := 6400) (by decide) ?_ ?_
    · peel_cost0; exact hc1568.trans (by decide)
    · peel_cost0; exact hc32.trans (by decide)
  dsimp only [cliAdapterKiOrCtlArmTbl, cliQuery, e2eBhAdapterIface, e2eAdapterIface, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hMir hGrd ⊢
  generalize (stepBaseMirrorTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v3)) .v1 .v0).cost = cMir at hMir ⊢
  generalize (guardPromoteTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
      (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) .v2).cost = cGrd at hGrd ⊢
  omega

theorem totalCost_cliToModelAdapterProgTbl_le_bhAdapterCostBudget
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) :
    (cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).totalCost (b.q_total + qStart + qDR) ≤
      CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ := by
  let R := cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT
  let qTot := b.q_total + qStart + qDR; let P := 2 ^ 6 * (4 * ℓ + 2 ^ 12)
  have hInitFin : R.init.cost + R.finish.cost ≤ P := by dsimp only [R, P, cliToModelAdapterProgTbl, Comp.cost, Expr.cost]; omega
  have hHandle : R.handle.cost ≤ 262000 + 8 * (ℓ / 32) := by
    have hB32 : bits (32 : ℕ+) = 6 := by decide
    have hB0 : bits 0 = 1 := by decide
    have hBCap : bits stdinCapBytes = 21 := by decide
    have h1 := cliAdapterKiOrCtlArmTbl_cost_le (S := S) (ℓ := ℓ) decT encT
    have h2 : (cliAdapterTrArmTbl S ℓ decT encT).cost ≤ 512 + 4 * (ℓ / 32) := by
      dsimp only [cliAdapterTrArmTbl, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega
    have h3 : (cliAdapterChArmTbl S ℓ decT encT).cost ≤ 512 + 5 * (ℓ / 32) := by
      dsimp only [cliAdapterChArmTbl, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; omega
    have h4 : (cliAdapterDlArmTbl S ℓ decT encT).cost ≤ 1024 + 4 * (ℓ / 32) := by
      dsimp only [cliAdapterDlArmTbl, cliBobUpdateStateTblExpr, cliAliceUpdateStateTblExpr, isEmptyBytesExpr, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
      rw [hB32, hB0, show ((32 : ℕ+) : ℕ) = 32 from rfl]
      solve_cost_lin4
    have h5 : (cliAdapterIjArmTbl S ℓ decT encT).cost ≤ 1024 + 4 * (ℓ / 32) := by
      dsimp only [cliAdapterIjArmTbl, cliAliceUpdateStateTblExpr, isEmptyBytesExpr, capOkBytesExpr, cliQuery, e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
      rw [hB32, hB0, hBCap, show ((32 : ℕ+) : ℕ) = 32 from rfl]
      solve_cost_lin4
    have h6 := adapterCrArm_cost S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT (drvMirrorTblTy S ℓ)
    dsimp only [R, cliToModelAdapterProgTbl, cliAdapterHandleTbl, Comp.cost, Expr.cost, Expr.v0]
    generalize (cliAdapterKiOrCtlArmTbl S ℓ decT encT).cost = c1 at h1 ⊢
    generalize (cliAdapterTrArmTbl S ℓ decT encT).cost = c2 at h2 ⊢
    generalize (cliAdapterChArmTbl S ℓ decT encT).cost = c3 at h3 ⊢
    generalize (cliAdapterDlArmTbl S ℓ decT encT).cost = c4 at h4 ⊢
    generalize (cliAdapterIjArmTbl S ℓ decT encT).cost = c5 at h5 ⊢
    generalize (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) decT encT (drvMirrorTblTy S ℓ)).cost = c6 at h6 ⊢
    omega
  have hCodec : (e2eBhAdapterCodec S ℓ).codecCost ≤ 64 := by dsimp [e2eBhAdapterCodec, e2eAdapterCodec]; omega
  have hStep : max (e2eBhAdapterIface S ℓ).uCost (R.handle.cost + (e2eBhAdapterCodec S ℓ).codecCost) ≤ P := by dsimp only [e2eBhAdapterIface, e2eAdapterIface, P]; omega
  calc R.totalCost qTot
      = (R.init.cost + R.finish.cost) + qTot * max (e2eBhAdapterIface S ℓ).uCost (R.handle.cost + (e2eBhAdapterCodec S ℓ).codecCost) := by dsimp only [CostedReduction.totalCost]; omega
    _ ≤ 1 * P + qTot * P := Nat.add_le_add (by simpa only [Nat.one_mul] using hInitFin) (Nat.mul_le_mul_left qTot hStep)
    _ = (qTot + 1) * P := by rw [← Nat.add_mul, Nat.add_comm]
    _ = 2 ^ 6 * (qTot + 1) * (4 * ℓ + 2 ^ 12) := by dsimp only [P]; rw [← Nat.mul_assoc, Nat.mul_comm (qTot + 1) (2 ^ 6), Nat.mul_assoc]
    _ ≤ CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ := by unfold CryptoVerification.E2E.bhAdapterCostBudget; dsimp only [qTot]; exact Nat.mul_le_mul_left _ (by omega)

theorem size_cliToModelAdapterProgTbl_le_bhAdapterCostBudget
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ) :
    (cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).size ≤
      _root_.ReductionDsl.reductionSizeBudget +
        2 ^ 12 * bits (CryptoVerification.E2E.bhAdapterCostBudget S b qStart qDR ℓ) :=
  Nat.le_trans (size_cliToModelAdapterProgTbl_le_reductionSizeBudget decT encT) (Nat.le_add_right _ _)

theorem totalQueries_cliToModelAdapterProgTbl_eq
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (q : ℕ) :
    (cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).totalQueries
      (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, cliToModelAdapterProgTbl, cliAdapterHandleTbl,
    cliAdapterKiOrCtlArmTbl, cliAdapterTrArmTbl, cliAdapterChArmTbl, cliAdapterDlArmTbl,
    cliAdapterIjArmTbl, adapterCrArm, cliQuery, Comp.queries]

theorem totalQueries_cliToModelAdapterProgTbl_le
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (q : ℕ) :
    (cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q :=
  (totalQueries_cliToModelAdapterProgTbl_eq (S := S) (ℓ := ℓ) decT encT q).le

set_option linter.unusedSimpArgs false in
private theorem isQueryBoundP_cliAdapterHandleTbl_eval_ij_cr {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    (s : (cliAdapterTblStateTy S ℓ).denote) (i : ℕ) (p : Party) (hpFalse : pInst i = false)
    (sq : Option Bytes) :
    let P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop := fun q => bhClassifyTarget pKi pCtl pInst q = true
    let q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
      match sq with | some c => .inl (.inr (p, c)) | none => .inr p
    ((cliAdapterHandleTbl decT encT S ℓ).eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i, q⟩)) .nil))).IsQueryBoundP P_tgt 0 := by
  intro P_tgt q
  cases sq with
  | none =>
    unfold cliAdapterHandleTbl
    refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl ?_))))
    unfold adapterCrArm
    repeat' first
      | with_reducible exact qb0_ret P_tgt
      | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
      | refine qb0_bind P_tgt (qb0_query P_tgt (by
          simp only [P_tgt, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
            bhCtlUnStart, bhClassifyTarget, bhClassifyTargetOnly, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get, keyIndQdec_keyIndQenc, sidOfV_sidV,
            hpFalse, Bool.false_eq_true, not_false_eq_true])) (fun _ => ?_)
  | some c =>
    unfold cliAdapterHandleTbl
    refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_))))
    unfold cliAdapterIjArmTbl cliQuery
    repeat' first
      | with_reducible exact qb0_ret P_tgt
      | with_reducible apply qb0_ite P_tgt
      | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
      | with_reducible apply qb0_bind_ret P_tgt
      | refine qb0_bind P_tgt (qb0_query P_tgt (by
          simp only [P_tgt, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
            bhCtlUnStart, bhClassifyTarget, bhClassifyTargetOnly, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
            Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get, keyIndQdec_keyIndQenc, sidOfV_sidV,
            hpFalse, Bool.false_eq_true, not_false_eq_true])) (fun _ => ?_)

set_option linter.unusedSimpArgs false in
private theorem isQueryBoundP_cliAdapterHandleTbl_eval {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool) (pInst : ℕ → Bool)
    (s : (cliAdapterTblStateTy S ℓ).denote) (t : (bhGameSpec S ℓ (BitVec 512)).Domain) :
    ((cliAdapterHandleTbl decT encT S ℓ).eval (.cons s (.cons ((e2eBhAdapterCodec S ℓ).qenc t) .nil))).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) (if bhClassifyGameOnly pKi pCtl pInst t then 1 else 0) := by
  let P_tgt : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop := fun q => bhClassifyTarget pKi pCtl pInst q = true
  by_cases hp : bhClassifyGameOnly pKi pCtl pInst t = true
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h hp)]
    have hq1 : (cliAdapterHandleTbl decT encT S ℓ).queries (fun _ => 1) (fun _ => 0) = 1 := by
      simp [cliAdapterHandleTbl, cliAdapterKiOrCtlArmTbl, cliAdapterTrArmTbl, cliAdapterChArmTbl, cliAdapterDlArmTbl, cliAdapterIjArmTbl, adapterCrArm, cliQuery, Comp.queries]
    rw [← hq1]; exact Comp.queryBound_eval P_tgt (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      (isQueryBoundP_e2eBhAdapterIface_fwdU pKi pCtl pInst) _ _
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hp h)]
    have hpFalse : bhClassifyGameOnly pKi pCtl pInst t = false := Bool.eq_false_iff.mpr hp
    rcases t with (kq | ⟨sid⟩) | ⟨i, (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
    case inr.inl.inr => exact isQueryBoundP_cliAdapterHandleTbl_eval_ij_cr decT encT pKi pCtl pInst s i p hpFalse (some c)
    case inr.inr => exact isQueryBoundP_cliAdapterHandleTbl_eval_ij_cr decT encT pKi pCtl pInst s i p hpFalse none
    all_goals
      simp only [bhClassifyGameOnly] at hpFalse
      unfold cliAdapterHandleTbl
      first
      | (refine qb0_caseSum_inl P_tgt rfl ?_; unfold cliAdapterKiOrCtlArmTbl cliQuery;
          first | refine qb0_caseSum_inl P_tgt rfl ?_ | refine qb0_caseSum_inr P_tgt rfl ?_)
      | (refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_); unfold cliAdapterTrArmTbl cliQuery)
      | (refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_)); unfold cliAdapterChArmTbl cliQuery)
      | (refine qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inr P_tgt rfl (qb0_caseSum_inl P_tgt rfl ?_))); unfold cliAdapterDlArmTbl cliQuery; cases p)
      all_goals repeat' first
        | with_reducible exact qb0_ret P_tgt
        | with_reducible apply qb0_ite P_tgt
        | (with_reducible apply qb0_caseOpt P_tgt) <;> try intro _
        | with_reducible apply qb0_bind_ret P_tgt
        | refine qb0_bind P_tgt (qb0_query P_tgt (by
            simp only [P_tgt, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec,
              bhCtlUnStart, bhClassifyTarget, bhClassifyTargetOnly, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
              Expr.v3, Expr.v4, Expr.v5, Expr.v6, Env.get, keyIndQdec_keyIndQenc, sidOfV_sidV,
              hpFalse, Bool.false_eq_true, not_false_eq_true])) (fun _ => ?_)

theorem isQueryBoundP_cliToModelAdapterProgTbl_eval
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (pKi : SignalPqxdh.KeyIndQuery S → Bool) (pCtl : BHDRCtlQuery S → Bool)
    (pInst : ℕ → Bool)
    (A : CliGameAdversary S ℓ (BitVec 512)) (n : ℕ)
    (h : A.run.IsQueryBoundP (fun q => bhClassifyComposed pKi pCtl pInst q = true) n) :
    ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
      (fun q => bhClassifyTarget pKi pCtl pInst q = true) n :=
  isQueryBoundP_adapterProg_eval decT encT _ pKi pCtl pInst (qb0_ret _) (fun _ _ => qb0_ret _)
    (isQueryBoundP_cliAdapterHandleTbl_eval decT encT pKi pCtl pInst) A n h

/-- Per-instance `IsQueryBoundP` transfer for `cliToModelAdapterProgTbl`. -/
theorem cliToModelAdapterProgTbl_perInstanceQueryBounds
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let B_A :=
      (cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false) q = true)
      b.q_ro ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget
        (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
        (fun _ => false) (fun _ => false) q = true)
      S.N_send_tot ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget
        (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
        (fun _ => false) (fun _ => false) q = true)
      S.N_recv_tot ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true)
      b.q_total ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget
        (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true)
      b.q_on ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      S.N_send_tot ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart ∧
    B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
      (∑ k ∈ Finset.range qStart, qs k) ∧
    (∀ k < qStart, B_A.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) q = true)
      (qs k)) :=
  perInstanceQueryBounds_of_eval _ A b qStart qs
    (fun pKi pCtl pInst n h => isQueryBoundP_cliToModelAdapterProgTbl_eval decT encT pKi pCtl pInst A n h) hA

end TightTblAdapterBounds

open CryptoVerification.E2E (ofU8)

section TblAdapterCouplingHelpers
set_option linter.unusedSimpArgs false

private theorem packBytesLE_append (xs ys : Bytes) :
    packBytesLE (xs ++ ys) = packBytesLE xs + 256 ^ xs.length * packBytesLE ys := by
  induction xs with | nil => simp [packBytesLE] | cons b xs ih => simp only [List.cons_append, packBytesLE, List.length_cons, ih, Nat.pow_succ]; ring

private theorem packBytesLE_inj_of_length_eq {xs ys : Bytes} (hlen : xs.length = ys.length) (heq : packBytesLE xs = packBytesLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
    cases ys with | nil => simp at hlen | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp only [packBytesLE] at heq
      have hx := x.isLt; have hy := y.isLt
      rw [BitVec.eq_of_toNat_eq (by omega : x.toNat = y.toNat), ih hlen (by omega)]

private theorem ofU8_inj {xs ys : SignalPqxdh.Bytes} (h : ofU8 xs = ofU8 ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [ofU8] at h ⊢
  | cons x xs ih => cases ys with | nil => simp [ofU8] at h | cons y ys =>
    simp only [ofU8, List.map_cons, List.cons.injEq] at h; rw [UInt8.eq_of_toBitVec_eq h.1, ih h.2]

private theorem pack1568Key4_inj {xs ys : SignalPqxdh.Bytes} (hx : xs.length = 1568) (hy : ys.length = 1568)
    (h : pack1568Key4 xs = pack1568Key4 ys) : xs = ys := by
  unfold pack1568Key4 at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨h0, h1, h2, h3⟩
  have hbx : (ofU8 xs).length = 1568 := by simp [ofU8, hx]
  have hby : (ofU8 ys).length = 1568 := by simp [ofU8, hy]
  have eqSlice : ∀ off, off + 392 ≤ 1568 → packBytesLE (((ofU8 xs).drop off).take 392) = packBytesLE (((ofU8 ys).drop off).take 392) →
      ((ofU8 xs).drop off).take 392 = ((ofU8 ys).drop off).take 392 := fun off hoff =>
    packBytesLE_inj_of_length_eq (by rw [List.length_take, List.length_drop, List.length_take, List.length_drop]; omega)
  have hdecomp : ∀ bs : Bytes, bs.length = 1568 →
      bs = (bs.drop 0).take 392 ++ (bs.drop 392).take 392 ++ (bs.drop 784).take 392 ++ (bs.drop 1176).take 392 := fun bs hbs => by
    have d3 : bs.drop 1176 = (bs.drop 1176).take 392 := (List.take_of_length_le (by rw [List.length_drop]; omega)).symm
    have d2 : bs.drop 784 = (bs.drop 784).take 392 ++ (bs.drop 1176).take 392 := by rw [← d3]; conv_lhs => rw [← List.take_append_drop 392 (bs.drop 784)]; simp only [List.drop_drop]
    have d1 : bs.drop 392 = (bs.drop 392).take 392 ++ (bs.drop 784).take 392 ++ (bs.drop 1176).take 392 := by rw [List.append_assoc, ← d2]; conv_lhs => rw [← List.take_append_drop 392 (bs.drop 392)]; simp only [List.drop_drop]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc ((bs.drop 392).take 392), ← d1]; simp only [List.drop_zero]; exact (List.take_append_drop 392 bs).symm
  exact ofU8_inj (by rw [hdecomp (ofU8 xs) hbx, hdecomp (ofU8 ys) hby, eqSlice 0 (by omega) h0, eqSlice 392 (by omega) h1, eqSlice 784 (by omega) h2, eqSlice 1176 (by omega) h3])

private theorem foldr_congr_mem {α β : Type} {f g : α → β → β} {l : List α} (z : β) (h : ∀ x ∈ l, ∀ acc, f x acc = g x acc) :
    l.foldr f z = l.foldr g z := by
  induction l with | nil => rfl | cons a l ih => simp only [List.foldr_cons]; rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem foldr_range_packBytesLE (k m : ℕ) : ∀ (bs : Bytes), bs.length = k * m →
    (List.range k).foldr (fun i acc => packBytesLE ((bs.drop (m * i)).take m) + 256 ^ m * acc) 0 = packBytesLE bs := by
  induction k with
  | zero => intro bs hbs; simp only [Nat.zero_mul, List.length_eq_zero_iff] at hbs; subst hbs; simp [packBytesLE]
  | succ k ih =>
    intro bs hbs; rw [Nat.succ_mul] at hbs; rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    rw [foldr_congr_mem 0 (g := fun x acc => packBytesLE (((bs.drop m).drop (m * x)).take m) + 256 ^ m * acc) (fun x _ acc => by rw [show m * (x + 1) = m + m * x by ring, List.drop_drop])]
    rw [ih (bs.drop m) (by rw [List.length_drop]; omega)]; simp only [Nat.mul_zero, List.drop_zero]
    conv_rhs => rw [← List.take_append_drop m bs]
    rw [packBytesLE_append, show (bs.take m).length = m by rw [List.length_take]; omega]

private theorem eval_natListLitE {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} (ks : List ℕ) (ρ : Env Γ) :
    (natListLitE (O := O) ks).eval ρ = ks := by induction ks with | nil => rfl | cons k ks ih => simp only [natListLitE, Expr.eval, ih]

private theorem eval_byte1ToNatE {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 1)) (ρ : Env Γ) (b : BitVec 8) (he : e.eval ρ = [b]) :
    (byte1ToNatE e).eval ρ = b.toNat := by
  have hPre : ∀ b : BitVec 8, (match CryptoVerification.LibsignalSpqrV1.msgPreamble [b, 1#8, 0#8] with
      | .ok p => some (p.version, (p.epoch, (p.index, p.remaining.take [b, 1#8, 0#8].length))) | .error _ => none) = some (b, (1#64, (0, []))) := by decide
  have h1 : (adapterPureOp (decT := decT) (encT := encT) (.bytesLit 2 [1#8, 0#8]) (Γ := Γ) .unit).eval ρ = [1#8, 0#8] := eval_adapterPureOp _ _ _
  have h2 : (adapterPureOp (decT := decT) (encT := encT) (.bytesCat 1 2) (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit))).eval ρ = [b, 1#8, 0#8] :=
    (eval_adapterPureOp _ _ _).trans (by change e.eval ρ ++ _ = _; rw [he, h1]; rfl)
  have h3 : (adapterPureOp (decT := decT) (encT := encT) (.bytesWiden 3 29)
      (adapterPureOp (.bytesCat 1 2) (.pair e (adapterPureOp (.bytesLit 2 [1#8, 0#8]) .unit)))).eval ρ = [b, 1#8, 0#8] :=
    (eval_adapterPureOp _ _ _).trans (by dsimp only [E2EPureOp.eval]; exact h2)
  have h4 := (eval_adapterPureOp (decT := decT) (encT := encT) .spqrParsePreamble _ ρ).trans ((congrArg (E2EPureOp.eval ℓ .spqrParsePreamble) h3).trans (hPre b))
  unfold byte1ToNatE; rw [Expr.eval, h4]; rfl

private theorem eval_pack8BytesE {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 8)) (ρ : Env Γ) (bs : Bytes) (he : e.eval ρ = bs) (hbs : bs.length = 8) :
    (pack8BytesE e).eval ρ = packBytesLE bs := by
  unfold pack8BytesE; dsimp only [Expr.eval]; rw [he, eval_natListLitE, (by decide : (List.range 8).take 8 = List.range 8)]
  rw [foldr_congr_mem 0 (g := fun i acc => packBytesLE ((bs.drop (1 * i)).take 1) + 256 ^ 1 * acc)]
  · exact foldr_range_packBytesLE 8 1 bs (by omega)
  · intro i hi acc; rw [List.mem_range] at hi
    have hget : (bs.drop i).take 1 = [bs[i]'(by omega)] := by rw [List.take_one_drop_eq_of_lt_length (by omega)]; rfl
    have h2 : (adapterPureOp (decT := decT) (encT := encT) (.bytesTakeK 8 1) (Γ := Ty.nat :: Ty.nat :: B 8 :: Γ) (adapterPureOp (.bytesDrop 8) (.pair .v0 .v2))).eval (.cons i (.cons acc (.cons bs ρ))) = [bs[i]'(by omega)] := by
      rw [eval_adapterPureOp, eval_adapterPureOp]
      dsimp only [E2EPureOp.eval, Expr.eval, Expr.v0, Expr.v2, _root_.ReductionDsl.Env.get]
      exact hget
    change (byte1ToNatE _).eval _ + 256 * acc = _; rw [eval_byte1ToNatE _ _ _ h2]; simp only [Nat.one_mul, pow_one, hget, packBytesLE, Nat.mul_zero, Nat.add_zero]

private theorem eval_pack32PbytesE {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 32)) (ρ : Env Γ) (ub : SignalPqxdh.Bytes) (he : e.eval ρ = ub) (hub : ub.length = 32) :
    (pack32PbytesE e).eval ρ = packBytesLE (ofU8 ub) := by
  have hbs : (ofU8 ub).length = 32 := by simp [ofU8, hub]
  have hp : (adapterPureOp (decT := decT) (encT := encT) (.pbytesToBytes 32) e).eval ρ = ofU8 ub := (eval_adapterPureOp _ _ _).trans (congrArg ofU8 he)
  unfold pack32PbytesE; dsimp only [Expr.eval]; rw [hp, eval_natListLitE, (by decide : (List.range 4).take 4 = List.range 4)]
  rw [foldr_congr_mem 0 (g := fun i acc => packBytesLE (((ofU8 ub).drop (8 * i)).take 8) + 256 ^ 8 * acc)]
  · exact foldr_range_packBytesLE 4 8 (ofU8 ub) (by omega)
  · intro i hi acc; rw [List.mem_range] at hi
    have h2 : (adapterPureOp (decT := decT) (encT := encT) (.bytesTakeK 32 8) (Γ := Ty.nat :: Ty.nat :: B 32 :: Γ) (adapterPureOp (.bytesDrop 32) (.pair (.mulK 8 .v0) .v2))).eval (.cons i (.cons acc (.cons (ofU8 ub) ρ))) = ((ofU8 ub).drop (8 * i)).take 8 := by
      rw [eval_adapterPureOp, eval_adapterPureOp]; rfl
    change (pack8BytesE _).eval _ + 256 ^ 8 * acc = _; rw [eval_pack8BytesE _ _ _ h2 (by rw [List.length_take, List.length_drop]; omega)]

private theorem eval_pack56BytesE {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 56)) (ρ : Env Γ) (bs : Bytes) (he : e.eval ρ = bs) (hbs : bs.length = 56) :
    (pack56BytesE e).eval ρ = packBytesLE bs := by
  unfold pack56BytesE; dsimp only [Expr.eval]; rw [he, eval_natListLitE, (by decide : (List.range 7).take 7 = List.range 7)]
  rw [foldr_congr_mem 0 (g := fun i acc => packBytesLE ((bs.drop (8 * i)).take 8) + 256 ^ 8 * acc)]
  · exact foldr_range_packBytesLE 7 8 bs (by omega)
  · intro i hi acc; rw [List.mem_range] at hi
    have h2 : (adapterPureOp (decT := decT) (encT := encT) (.bytesTakeK 56 8) (Γ := Ty.nat :: Ty.nat :: B 56 :: Γ) (adapterPureOp (.bytesDrop 56) (.pair (.mulK 8 .v0) .v2))).eval (.cons i (.cons acc (.cons bs ρ))) = (bs.drop (8 * i)).take 8 := by
      rw [eval_adapterPureOp, eval_adapterPureOp]; rfl
    change (pack8BytesE _).eval _ + 256 ^ 8 * acc = _; rw [eval_pack8BytesE _ _ _ h2 (by rw [List.length_take, List.length_drop]; omega)]

private theorem eval_pack392BytesE {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (B 392)) (ρ : Env Γ) (bs : Bytes) (he : e.eval ρ = bs) (hbs : bs.length = 392) :
    (pack392BytesE e).eval ρ = packBytesLE bs := by
  unfold pack392BytesE; dsimp only [Expr.eval]; rw [he, eval_natListLitE, (by decide : (List.range 7).take 7 = List.range 7)]
  rw [foldr_congr_mem 0 (g := fun i acc => packBytesLE ((bs.drop (56 * i)).take 56) + 256 ^ 56 * acc)]
  · exact foldr_range_packBytesLE 7 56 bs (by omega)
  · intro i hi acc; rw [List.mem_range] at hi
    have h2 : (adapterPureOp (decT := decT) (encT := encT) (.bytesTakeK 392 56) (Γ := Ty.nat :: Ty.nat :: B 392 :: Γ) (adapterPureOp (.bytesDrop 392) (.pair (.mulK 56 .v0) .v2))).eval (.cons i (.cons acc (.cons bs ρ))) = (bs.drop (56 * i)).take 56 := by
      rw [eval_adapterPureOp, eval_adapterPureOp]; rfl
    change (pack56BytesE _).eval _ + 256 ^ 56 * acc = _; rw [eval_pack56BytesE _ _ _ h2 (by rw [List.length_take, List.length_drop]; omega)]

private theorem eval_pack1568Key4E {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (e : Expr (e2eAdapterOps ℓ decT encT) Γ (PB 1568)) (ρ : Env Γ) (ub : SignalPqxdh.Bytes) (he : e.eval ρ = ub) (hub : ub.length = 1568) :
    (pack1568Key4E e).eval ρ = pack1568Key4 ub := by
  have hbs : (ofU8 ub).length = 1568 := by simp [ofU8, hub]
  have hp : (adapterPureOp (decT := decT) (encT := encT) (.pbytesToBytes 1568) e).eval ρ = ofU8 ub := (eval_adapterPureOp _ _ _).trans (congrArg ofU8 he)
  have hlimb : ∀ off, off + 392 ≤ 1568 → (pack392BytesE (decT := decT) (encT := encT) (Γ := B 1568 :: Γ)
      (adapterPureOp (.bytesTakeK 1568 392) (adapterPureOp (.bytesDrop 1568) (.pair (.nat off) .v0)))).eval (.cons (ofU8 ub) ρ) = packBytesLE (((ofU8 ub).drop off).take 392) := fun off hoff =>
    eval_pack392BytesE _ _ _ ((eval_adapterPureOp _ _ _).trans (congrArg (fun x : Bytes => x.take 392) (eval_adapterPureOp (decT := decT) (encT := encT) (.bytesDrop 1568) (.pair (.nat off) .v0) (.cons (ofU8 ub) ρ)))) (by rw [List.length_take, List.length_drop]; omega)
  unfold pack1568Key4E pack1568Key4; dsimp only [Expr.eval]; rw [hp, hlimb 0 (by omega), hlimb 392 (by omega), hlimb 784 (by omega), hlimb 1176 (by omega)]

private theorem eval_tset2E {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (m : Expr O Γ (.tbl (.tbl t))) (k0 k1 : Expr O Γ .nat) (val : Expr O Γ t) (ρ : Env Γ) (i0 i1 : ℕ) :
    ((tset2E m k0 k1 val).eval ρ) i0 i1 = if i0 = k0.eval ρ ∧ i1 = k1.eval ρ then val.eval ρ else (m.eval ρ) i0 i1 := by
  by_cases h0 : i0 = k0.eval ρ <;> by_cases h1 : i1 = k1.eval ρ <;> simp [tset2E, Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get, h0, h1]

private theorem eval_tset3E {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (m : Expr O Γ (.tbl (.tbl (.tbl t)))) (k0 k1 k2 : Expr O Γ .nat) (val : Expr O Γ t) (ρ : Env Γ) (i0 i1 i2 : ℕ) :
    ((tset3E m k0 k1 k2 val).eval ρ) i0 i1 i2 = if i0 = k0.eval ρ ∧ i1 = k1.eval ρ ∧ i2 = k2.eval ρ then val.eval ρ else (m.eval ρ) i0 i1 i2 := by
  by_cases h0 : i0 = k0.eval ρ <;> by_cases h1 : i1 = k1.eval ρ <;> by_cases h2 : i2 = k2.eval ρ <;>
    simp [tset3E, Expr.eval, Expr.v0, Expr.v1, _root_.ReductionDsl.Env.get, h0, h1, h2]

private theorem eval_tset6E {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (m : Expr O Γ (.tbl (.tbl (.tbl (.tbl (.tbl (.tbl t))))))) (k0 k1 k2 k3 k4 k5 : Expr O Γ .nat) (val : Expr O Γ t) (ρ : Env Γ) (i0 i1 i2 i3 i4 i5 : ℕ) :
    ((tset6E m k0 k1 k2 k3 k4 k5 val).eval ρ) i0 i1 i2 i3 i4 i5 =
      if i0 = k0.eval ρ ∧ i1 = k1.eval ρ ∧ i2 = k2.eval ρ ∧ i3 = k3.eval ρ ∧ i4 = k4.eval ρ ∧ i5 = k5.eval ρ then val.eval ρ else (m.eval ρ) i0 i1 i2 i3 i4 i5 := by
  dsimp only [tset6E, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, _root_.ReductionDsl.Env.get]
  by_cases h0 : i0 = k0.eval ρ <;> by_cases h1 : i1 = k1.eval ρ <;> by_cases h2 : i2 = k2.eval ρ <;>
    by_cases h3 : i3 = k3.eval ρ ∧ i4 = k4.eval ρ ∧ i5 = k5.eval ρ <;>
    simp [h0, h1, h2, h3, eval_tset3E, Expr.eval, _root_.ReductionDsl.Env.get]

private theorem sendsOpkTblOfList_eq_find? {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (l : List (SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput × SignalPqxdh.HandshakeHdr)) (u : Fin S.N_id) (i : Fin S.N_send_opk) :
    sendsOpkTblOfList (ℓ := ℓ) l u.val i.val =
      (l.find? (fun (s, _, _) => s == .sendOPK u i)).map (fun (_, bnd, hdr) => (CryptoVerification.E2E.Costed.bundleV (ℓ := ℓ) bnd, CryptoVerification.E2E.Costed.hdrV (ℓ := ℓ) hdr)) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨s, bnd, hdr⟩; cases s with
    | sendOPK u' i' =>
      simp only [sendsOpkTblOfList, List.foldr_cons, List.find?_cons]
      by_cases h : u.val = u'.val ∧ i.val = i'.val
      · simp [h, show SignalPqxdh.SessionId.sendOPK u' i' = .sendOPK u i by rw [Fin.ext h.1.symm, Fin.ext h.2.symm]]
      · have hne : (SignalPqxdh.SessionId.sendOPK u' i' == .sendOPK u i) = false := beq_eq_false_iff_ne.mpr fun hc => by cases hc; exact h ⟨rfl, rfl⟩
        simp [h, hne, ← ih]; rfl
    | _ => simp [sendsOpkTblOfList, ← ih]

private theorem sendsNoOpkTblOfList_eq_find? {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (l : List (SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput × SignalPqxdh.HandshakeHdr)) (u : Fin S.N_id) (i : Fin S.N_send_no_opk) :
    sendsNoOpkTblOfList (ℓ := ℓ) l u.val i.val =
      (l.find? (fun (s, _, _) => s == .sendNoOPK u i)).map (fun (_, bnd, hdr) => (CryptoVerification.E2E.Costed.bundleV (ℓ := ℓ) bnd, CryptoVerification.E2E.Costed.hdrV (ℓ := ℓ) hdr)) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨s, bnd, hdr⟩; cases s with
    | sendNoOPK u' i' =>
      simp only [sendsNoOpkTblOfList, List.foldr_cons, List.find?_cons]
      by_cases h : u.val = u'.val ∧ i.val = i'.val
      · simp [h, show SignalPqxdh.SessionId.sendNoOPK u' i' = .sendNoOPK u i by rw [Fin.ext h.1.symm, Fin.ext h.2.symm]]
      · have hne : (SignalPqxdh.SessionId.sendNoOPK u' i' == .sendNoOPK u i) = false := beq_eq_false_iff_ne.mpr fun hc => by cases hc; exact h ⟨rfl, rfl⟩
        simp [h, hne, ← ih]; rfl
    | _ => simp [sendsNoOpkTblOfList, ← ih]

private theorem bundlesTblOfList_eq_find? {S : SignalPqxdh.Setup}
    (l : List ((Fin S.N_id × Fin S.N_recv) × SignalPqxdh.Bytes × SignalPqxdh.Bytes))
    (hSz : ∀ e ∈ l, e.2.1.length = 32 ∧ e.2.2.length = 1568)
    (bnd : SignalPqxdh.PreKeyBundleInput) (hdr : SignalPqxdh.HandshakeHdr)
    (hSpk : bnd.spkB.length = 32) (hPq : bnd.pqspkB.length = 1568) (hHdrId : hdr.spkId = hdr.pqspkId) :
    bundlesTblOfList l hdr.spkId.toNat (packBytesLE (ofU8 bnd.spkB))
      (pack1568Key4 bnd.pqspkB).1 (pack1568Key4 bnd.pqspkB).2.1 (pack1568Key4 bnd.pqspkB).2.2.1 (pack1568Key4 bnd.pqspkB).2.2.2 =
    (l.find? (fun ((_, j), (spkB, pqspkB)) => spkB == bnd.spkB && pqspkB == bnd.pqspkB && hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val)).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨⟨u, j⟩, spkB, pqspkB⟩; obtain ⟨heSpk, hePq⟩ := hSz _ (List.mem_cons_self ..)
    simp only [bundlesTblOfList, List.foldr_cons, List.find?_cons]
    have hEqSpk : (packBytesLE (ofU8 bnd.spkB) = packBytesLE (ofU8 spkB)) ↔ spkB = bnd.spkB :=
      ⟨fun hp => (ofU8_inj (packBytesLE_inj_of_length_eq (by simp [ofU8, hSpk, heSpk]) hp)).symm, fun h => h ▸ rfl⟩
    have hEqPq : ((pack1568Key4 bnd.pqspkB).1 = (pack1568Key4 pqspkB).1 ∧ (pack1568Key4 bnd.pqspkB).2.1 = (pack1568Key4 pqspkB).2.1 ∧
        (pack1568Key4 bnd.pqspkB).2.2.1 = (pack1568Key4 pqspkB).2.2.1 ∧ (pack1568Key4 bnd.pqspkB).2.2.2 = (pack1568Key4 pqspkB).2.2.2) ↔ pqspkB = bnd.pqspkB :=
      ⟨fun ⟨h0, h1, h2, h3⟩ => (pack1568Key4_inj hPq hePq (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))).symm, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩
    have hEqJ : hdr.spkId.toNat = (UInt32.ofNat j.val).toNat ↔ hdr.spkId = UInt32.ofNat j.val :=
      ⟨fun h => UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h), congrArg UInt32.toNat⟩
    by_cases hCond : hdr.spkId.toNat = (UInt32.ofNat j.val).toNat ∧ packBytesLE (ofU8 bnd.spkB) = packBytesLE (ofU8 spkB) ∧
        (pack1568Key4 bnd.pqspkB).1 = (pack1568Key4 pqspkB).1 ∧ (pack1568Key4 bnd.pqspkB).2.1 = (pack1568Key4 pqspkB).2.1 ∧
        (pack1568Key4 bnd.pqspkB).2.2.1 = (pack1568Key4 pqspkB).2.2.1 ∧ (pack1568Key4 bnd.pqspkB).2.2.2 = (pack1568Key4 pqspkB).2.2.2
    · obtain ⟨hj, hs, hp0, hp1, hp2, hp3⟩ := hCond
      have h3 := hEqJ.mp hj; simp [hs, hp0, hp1, hp2, hp3, hEqSpk.mp hs, hEqPq.mp ⟨hp0, hp1, hp2, hp3⟩, h3, hHdrId.symm.trans h3]
    · have hBool : (spkB == bnd.spkB && pqspkB == bnd.pqspkB && hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val) = false :=
        Bool.eq_false_iff.mpr fun hT => by simp only [Bool.and_eq_true, beq_iff_eq] at hT; exact hCond ⟨hEqJ.mpr hT.1.2, hEqSpk.mpr hT.1.1.1, hEqPq.mpr hT.1.1.2⟩
      simp only [hCond, ↓reduceIte, hBool]; exact ih fun x hx => hSz x (List.mem_cons_of_mem _ hx)

private theorem prinsTblOfList_eq_any {S : SignalPqxdh.Setup} (l : List (Fin S.N_id × SignalPqxdh.Bytes))
    (hNodup : (l.map Prod.fst).Nodup) (u : Fin S.N_id) (ikB : SignalPqxdh.Bytes) :
    (match prinsTblOfList l u.val with | none => false | some pk => pk == ikB) = l.any (fun (u', pk) => u' == u && pk == ikB) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u', pk'⟩; rw [List.map_cons, List.nodup_cons] at hNodup; simp only [prinsTblOfList, List.foldr_cons, List.any_cons]
    by_cases hu : u.val = u'.val
    · have huEq : u' = u := Fin.ext hu.symm
      have hNone : rest.any (fun (u'', pk) => u'' == u && pk == ikB) = false := List.any_eq_false.mpr fun ⟨u'', pk⟩ hmem => by
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]; exact fun hu'' _ => hNodup.1 (List.mem_map.mpr ⟨(u'', pk), hmem, hu''.trans huEq.symm⟩)
      rw [hNone]; simp [hu, huEq]
    · simp [hu, beq_eq_false_iff_ne.mpr fun hc => hu (congrArg Fin.val hc.symm), ← ih hNodup.2]; rfl

private theorem opksTblOfList_eq_any {S : SignalPqxdh.Setup} (l : List ((Fin S.N_id × Fin S.N_recv × Fin S.N_opk) × SignalPqxdh.Bytes))
    (hNodup : (l.map Prod.fst).Nodup) (u : Fin S.N_id) (j : Fin S.N_recv) (opkId : UInt32) (opkPk : SignalPqxdh.Bytes) :
    (match opksTblOfList l u.val j.val opkId.toNat with | none => false | some pk => pk == opkPk) =
      l.any (fun ((u', j', o), pk) => u' == u && j' == j && UInt32.ofNat o.val == opkId && o.val == opkId.toNat && pk == opkPk) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨⟨u', j', o⟩, pk'⟩; rw [List.map_cons, List.nodup_cons] at hNodup; simp only [opksTblOfList, List.foldr_cons, List.any_cons]
    by_cases hk : u.val = u'.val ∧ j.val = j'.val ∧ opkId.toNat = o.val
    · obtain ⟨hu, hj, ho⟩ := hk; have huEq : u' = u := Fin.ext hu.symm; have hjEq : j' = j := Fin.ext hj.symm
      have hRestFalse : rest.any (fun ((u'', j'', o''), pk) => u'' == u && j'' == j && UInt32.ofNat o''.val == opkId && o''.val == opkId.toNat && pk == opkPk) = false :=
        List.any_eq_false.mpr fun ⟨⟨u'', j'', o''⟩, pk⟩ hmem hT => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hT
          exact hNodup.1 (List.mem_map.mpr ⟨((u'', j'', o''), pk), hmem, by rw [hT.1.1.1.1, hT.1.1.1.2, huEq, hjEq, Fin.ext (hT.1.2.trans ho)]⟩)
      rw [hRestFalse]; simp [hu, hj, ho, huEq, hjEq, show UInt32.ofNat o.val = opkId by rw [← ho]; exact UInt32.ofNat_toNat]
    · have hHeadFalse : (u' == u && j' == j && UInt32.ofNat o.val == opkId && o.val == opkId.toNat && pk' == opkPk) = false :=
        Bool.eq_false_iff.mpr fun hT => by simp only [Bool.and_eq_true, beq_iff_eq] at hT; rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, ho⟩, _⟩; exact hk ⟨rfl, rfl, ho.symm⟩
      simp only [hk, ↓reduceIte, hHeadFalse, Bool.false_or]; exact ih hNodup.2

private theorem e2ePureOp_eval_finVal {ℓ n : ℕ} (k : Fin n) :
    E2EPureOp.eval ℓ (.finVal n) k = k.val := rfl
private theorem e2ePureOp_eval_pu32OfNat {ℓ : ℕ} (n : ℕ) :
    E2EPureOp.eval ℓ .pu32OfNat n = UInt32.ofNat n := rfl
private theorem e2ePureOp_eval_pu32ToNat {ℓ : ℕ} (k : UInt32) :
    E2EPureOp.eval ℓ .pu32ToNat k = k.toNat := rfl
private theorem e2ePureOp_eval_pu32Eq {ℓ : ℕ} (p : UInt32 × UInt32) :
    E2EPureOp.eval ℓ .pu32Eq p = (p.1 == p.2) := rfl
private theorem e2ePureOp_eval_pbytesLen {ℓ : ℕ} {w : ℕ+} (x : SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ (.pbytesLen w) x = x.length := rfl

private theorem eval_stepBaseMirrorTblExpr {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTblTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S)) (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT)
    (d : ModelDriverBase S) (ρ : Env Γ) (hdrv : drv.eval ρ = drvMirrorTblToV (ℓ := ℓ) d)
    (hBndLen : ∀ u j b, keyIndQdec (ℓ := ℓ) (kq.eval ρ) = .genSPK u j → keyIndRdec (ℓ := ℓ) (kr.eval ρ) = .bundleResp b → b.spkB.length = 32 ∧ b.pqspkB.length = 1568) :
    (stepBaseMirrorTblExpr drv kq kr).eval ρ =
      drvMirrorTblToV (ℓ := ℓ) (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))) := by
  unfold stepBaseMirrorTblExpr
  change Expr.eval _ (Env.cons (t := .prod (drvMirrorTblTy S ℓ) (.prod (keyIndQT S) keyIndRT)) (drv.eval ρ, (kq.eval ρ, kr.eval ρ)) ρ) = _
  rw [hdrv]; generalize kq.eval ρ = qv at *; generalize kr.eval ρ = rv at *
  rcases qv with u | (u | (⟨u, j⟩ | (⟨u, j, o⟩ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | rest)))))
  · rw [eval_caseSum_inl rfl]
    rcases rv with _ | (⟨ik, info⟩ | r)
    · rfl
    · rfl
    · exact congrArg (drvMirrorTblToV (ℓ := ℓ)) (bhBaseMirror_initPrin_inr2 d u r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    exact congrArg (drvMirrorTblToV (ℓ := ℓ)) (bhBaseMirror_corruptIK d u _).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with b | r
    · rw [eval_caseSum_inl rfl]
      rcases b with ⟨ikB, idSig, spkB, spkSig, opkB?, pqspk, pqspkB, pqspkSig⟩; have ⟨hSpk, hPq⟩ := hBndLen u j _ rfl rfl
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
        bhBaseMirror, keyIndQdec, keyIndRdec, CryptoVerification.E2E.Costed.bundleOfV, drvMirrorTblToV] at hSpk hPq ⊢
      congr 1; congr 1; funext i0 i1 i2 i3 i4 i5; rw [eval_tset6E]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v6, _root_.ReductionDsl.Env.get, eval_adapterPureOp,
        e2ePureOp_eval_pu32ToNat, e2ePureOp_eval_pu32OfNat, e2ePureOp_eval_finVal]
      rw [eval_pack1568Key4E _ _ pqspkB (by simp [Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get]) hPq,
        eval_pack32PbytesE _ _ spkB (by simp [Expr.eval, Expr.v0, Expr.v1, _root_.ReductionDsl.Env.get]) hSpk]
      simp only [Expr.eval, _root_.ReductionDsl.Env.get, bundlesTblOfList, List.foldr_cons]
    · rw [eval_caseSum_inr rfl]
      exact congrArg (drvMirrorTblToV (ℓ := ℓ)) (bhBaseMirror_genSPK_inr5 d u j r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with pk | r
    · rw [eval_caseSum_inl rfl]
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
        bhBaseMirror, keyIndQdec, keyIndRdec, drvMirrorTblToV]
      congr 1; congr 1; congr 1; funext i0 i1 i2; rw [eval_tset3E]
      simp only [Expr.eval, Expr.v0, Expr.v3, _root_.ReductionDsl.Env.get, eval_adapterPureOp]
      dsimp only [E2EPureOp.eval]
      simp [opksTblOfList]
      by_cases hcond : i0 = u.val ∧ i1 = j.val ∧ i2 = o.val <;> simp only [hcond, ↓reduceIte]
    · rw [eval_caseSum_inr rfl]
      exact congrArg (drvMirrorTblToV (ℓ := ℓ)) (bhBaseMirror_genOPK_inr3 d u j o r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl,
      eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with h | r
    · rw [eval_caseSum_inl rfl]
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
        bhBaseMirror, keyIndQdec, keyIndRdec, drvMirrorTblToV]
      congr 1; congr 1; congr 1; congr 1; funext i0 i1; rw [eval_tset2E]
      simp only [Expr.eval, Expr.v0, Expr.v6, _root_.ReductionDsl.Env.get, eval_adapterPureOp]
      dsimp only [E2EPureOp.eval]
      simp [sendsOpkTblOfList,
        Computational.Proofs.E2E.Dsl.TablesHonest.bundleV_bundleOfV, Computational.Proofs.E2E.Dsl.TablesHonest.hdrV_hdrOfV]
      by_cases hcond : i0 = u.val ∧ i1 = i.val <;> simp only [hcond, ↓reduceIte]
    · rw [eval_caseSum_inr rfl]
      exact congrArg (drvMirrorTblToV (ℓ := ℓ))
        (bhBaseMirror_initiateOPK_inr6 d u i (bundleOfV (ℓ := ℓ) bnd) r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl,
      eval_caseSum_inr rfl, eval_caseSum_inl rfl]
    rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with _ | rv; · rfl
    rw [eval_caseSum_inr rfl]; rcases rv with h | r
    · rw [eval_caseSum_inl rfl]
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, env_get_zero, env_get_succ,
        bhBaseMirror, keyIndQdec, keyIndRdec, drvMirrorTblToV]
      congr 1; congr 1; congr 1; congr 1; funext i0 i1; rw [eval_tset2E]
      simp only [Expr.eval, Expr.v0, Expr.v6, _root_.ReductionDsl.Env.get, eval_adapterPureOp]
      dsimp only [E2EPureOp.eval]
      simp [sendsNoOpkTblOfList,
        Computational.Proofs.E2E.Dsl.TablesHonest.bundleV_bundleOfV, Computational.Proofs.E2E.Dsl.TablesHonest.hdrV_hdrOfV]
      by_cases hcond : i0 = u.val ∧ i1 = i.val <;> simp only [hcond, ↓reduceIte]
    · rw [eval_caseSum_inr rfl]
      exact congrArg (drvMirrorTblToV (ℓ := ℓ))
        (bhBaseMirror_initiateNoOPK_inr6 d u i (bundleOfV (ℓ := ℓ) bnd) r).symm
  · rw [eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl, eval_caseSum_inr rfl,
      eval_caseSum_inr rfl, eval_caseSum_inr rfl]
    exact congrArg (drvMirrorTblToV (ℓ := ℓ)) (bhBaseMirror_other_q d rest _).symm

private theorem eval_guardPromoteTblExpr {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTblTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S)) (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorTblToV (ℓ := ℓ) d)
    (hSendsInit : ∀ x ∈ d.sends, (match x.1 with | .sendOPK _ _ | .sendNoOPK _ _ => true | _ => false) = true)
    (hBundlesSz : ∀ e ∈ d.bundles, e.2.1.length = 32 ∧ e.2.2.length = 1568)
    (hPrinsNodup : (d.prins.map Prod.fst).Nodup) (hOpksNodup : (d.opks.map Prod.fst).Nodup) :
    (guardPromoteTblExpr drv sid).eval ρ = ((bhShallowStepMirrorGuard (.inr (d, sidOfV (ℓ := ℓ) (sid.eval ρ)))).2).map (instMetaToV (ℓ := ℓ)) := by
  unfold guardPromoteTblExpr
  change Expr.eval _ (Env.cons (t := .prod (drvMirrorTblTy S ℓ) (sidT S)) (drv.eval ρ, sid.eval ρ) ρ) = _
  rw [hdrv]; generalize sid.eval ρ = sv at *
  let ρ0 := Env.cons (t := .prod (drvMirrorTblTy S ℓ) (sidT S)) (drvMirrorTblToV (ℓ := ℓ) d, sv) ρ
  let sendsLookupE : Expr (e2eAdapterOps ℓ decT encT) (.prod (drvMirrorTblTy S ℓ) (sidT S) :: Γ) (.opt (.prod bundleT hdrT)) :=
    .caseSum (.snd .v0) (.tget (.tget (.fst (.snd (.snd (.snd (.fst .v1))))) (adapterPureOp (.finVal S.N_id) (.fst .v0))) (adapterPureOp (.finVal S.N_send_opk) (.snd .v0)))
      (.caseSum .v0 (.tget (.tget (.snd (.snd (.snd (.snd (.fst .v2))))) (adapterPureOp (.finVal S.N_id) (.fst .v0))) (adapterPureOp (.finVal S.N_send_no_opk) (.snd .v0))) .none)
  have hSendsEq : sendsLookupE.eval ρ0 = (d.sends.find? (fun (s, _, _) => s == sidOfV (ℓ := ℓ) sv)).map (fun (_, bnd, hdr) => (bundleV (ℓ := ℓ) bnd, hdrV (ℓ := ℓ) hdr)) := by
    rcases sv with ⟨u, i⟩ | (⟨u, i⟩ | (⟨k, j, o⟩ | ⟨k, j, l⟩))
    · simp only [sendsLookupE, ρ0, Expr.eval, Expr.v0, Expr.v1, _root_.ReductionDsl.Env.get, eval_adapterPureOp, drvMirrorTblToV, sidOfV]; dsimp only [E2EPureOp.eval]; exact sendsOpkTblOfList_eq_find? d.sends u i
    · simp only [sendsLookupE, ρ0, Expr.eval, Expr.v0, Expr.v1, Expr.v2, _root_.ReductionDsl.Env.get, eval_adapterPureOp, drvMirrorTblToV, sidOfV]; dsimp only [E2EPureOp.eval]; exact sendsNoOpkTblOfList_eq_find? d.sends u i
    · simp only [sendsLookupE, ρ0, Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get, sidOfV]; symm; rw [Option.map_eq_none_iff, List.find?_eq_none]; rintro ⟨s, _, _⟩ hmem; have hInit := hSendsInit _ hmem; cases s <;> simp at hInit ⊢
    · simp only [sendsLookupE, ρ0, Expr.eval, Expr.v0, _root_.ReductionDsl.Env.get, sidOfV]; symm; rw [Option.map_eq_none_iff, List.find?_eq_none]; rintro ⟨s, _, _⟩ hmem; have hInit := hSendsInit _ hmem; cases s <;> simp at hInit ⊢
  dsimp only [bhShallowStepMirrorGuard]; rw [Expr.eval, hSendsEq]
  cases d.sends.find? (fun (s, _, _) => s == sidOfV (ℓ := ℓ) sv) with
  | none => rfl
  | some sbh =>
    rcases sbh with ⟨sFound, bnd, hdr⟩; dsimp only [Option.map]
    by_cases hPre : hdr.spkId = hdr.pqspkId ∧ bnd.spkB.length = 32 ∧ bnd.pqspkB.length = 1568
    · obtain ⟨hHdrId, hSpk, hPq⟩ := hPre
      have hPreTrue : (hdr.spkId == hdr.pqspkId && (decide (bnd.spkB.length = 32) && decide (bnd.pqspkB.length = 1568))) = true := by simp [hHdrId, hSpk, hPq]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, _root_.ReductionDsl.Env.get, eval_adapterPureOp,
        e2ePureOp_eval_pu32Eq, e2ePureOp_eval_pbytesLen, bundleV, hdrV, PNat.val_ofNat, hPreTrue, ↓reduceIte]
      rw [eval_pack1568Key4E _ _ bnd.pqspkB (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v2, ρ0, _root_.ReductionDsl.Env.get, bundleV]) hPq]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, ρ0, _root_.ReductionDsl.Env.get, eval_adapterPureOp, bundleV, hdrV, drvMirrorTblToV]
      dsimp only [E2EPureOp.eval]
      rw [eval_pack32PbytesE _ _ bnd.spkB (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v2, ρ0, _root_.ReductionDsl.Env.get, bundleV]) hSpk]
      rw [bundlesTblOfList_eq_find? d.bundles hBundlesSz bnd hdr hSpk hPq hHdrId]
      cases d.bundles.find? (fun ((_, j), (spkB, pqspkB)) => spkB == bnd.spkB && pqspkB == bnd.pqspkB && hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val) with
      | none => rfl
      | some ujSpk =>
        rcases ujSpk with ⟨⟨u_resp, j_resp⟩, _⟩; dsimp only [Option.map]
        have hPrins := prinsTblOfList_eq_any d.prins hPrinsNodup u_resp bnd.ikB
        cases hopk : bnd.opkB? with
        | none =>
          simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, ρ0, _root_.ReductionDsl.Env.get, eval_adapterPureOp, bundleV, hdrV, drvMirrorTblToV, hopk]
          conv_rhs => simp only [← hPrins, show bhBaseOpkOk d u_resp j_resp bnd = true by simp [bhBaseOpkOk, hopk]]
          cases prinsTblOfList d.prins u_resp.val with
          | none => simp
          | some pk =>
            by_cases h1 : pk = bnd.ikB
            · subst h1; simp [instMetaToV, hdrV, eval_initRegIdExpr, Expr.eval, _root_.ReductionDsl.Env.get, ρ0]
            · simp [h1]
        | some opkPair =>
          rcases opkPair with ⟨opkId, opkPk⟩; have hOpks := opksTblOfList_eq_any d.opks hOpksNodup u_resp j_resp opkId opkPk
          simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, ρ0, _root_.ReductionDsl.Env.get, eval_adapterPureOp, bundleV, hdrV, drvMirrorTblToV, hopk]
          conv_rhs => simp only [← hPrins, show bhBaseOpkOk d u_resp j_resp bnd = match opksTblOfList d.opks u_resp.val j_resp.val opkId.toNat with | none => false | some pk => pk == opkPk by simp [bhBaseOpkOk, hopk, ← hOpks]]
          cases prinsTblOfList d.prins u_resp.val with
          | none => simp
          | some pk => cases opksTblOfList d.opks u_resp.val j_resp.val opkId.toNat with
            | none => simp
            | some pk2 =>
              by_cases h1 : pk = bnd.ikB
              · subst h1; by_cases h2 : pk2 = opkPk
                · subst h2; simp [instMetaToV, hdrV, eval_initRegIdExpr, Expr.eval, _root_.ReductionDsl.Env.get, ρ0]
                · simp [h2]
              · simp [h1]
    · have hPreFalse : (hdr.spkId == hdr.pqspkId && (decide (bnd.spkB.length = 32) && decide (bnd.pqspkB.length = 1568))) = false :=
        Bool.eq_false_iff.mpr fun hT => by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hT; exact hPre ⟨hT.1, hT.2.1, hT.2.2⟩
      have hBndNone : d.bundles.find? (fun ((_, j), (spkB, pqspkB)) => spkB == bnd.spkB && pqspkB == bnd.pqspkB && hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val) = none :=
        List.find?_eq_none.mpr fun ⟨⟨_, j⟩, spkB, pqspkB⟩ hmem hT => by
          obtain ⟨heSpk, hePq⟩ := hBundlesSz _ hmem; simp only [Bool.and_eq_true, beq_iff_eq] at hT; rcases hT with ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩; exact hPre ⟨h1.trans h2.symm, heSpk, hePq⟩
      rw [hBndNone]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, _root_.ReductionDsl.Env.get, eval_adapterPureOp,
        e2ePureOp_eval_pu32Eq, e2ePureOp_eval_pbytesLen, bundleV, hdrV, PNat.val_ofNat, hPreFalse, Bool.false_eq_true, ↓reduceIte, Option.map]

end TblAdapterCouplingHelpers
attribute [local simp] env_get_zero env_get_succ

private theorem pqxdhKeyIndImpl1KeyReal_genSPK_bundleResp_lengths {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st st' : SignalPqxdh.KeyIndState S) (b : SignalPqxdh.PreKeyBundleInput)
    (h : (.bundleResp b, st') ∈ support ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P (.genSPK u j)).run st)) :
    b.spkB.length = 32 ∧ b.pqspkB.length = 1568 := by
  dsimp only [SignalPqxdh.pqxdhKeyIndImpl1KeyReal, SignalPqxdh.pqxdhKeyIndImpl] at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split_ifs at h; · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; nomatch h
  cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hFind] at h; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; nomatch h
  | some _ =>
    rw [hFind] at h; simp only [SignalPqxdh.sampleKemKeyGen, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨spkSk, _, _, _, seed, _, _, _, heq⟩; injection heq with hResp _; injection hResp with hb; subst hb
    exact ⟨hP.x25519Base_len spkSk, (hP.kemKeyGen_valid seed).1⟩

private def BundlesValidLen {S : SignalPqxdh.Setup} (d : ModelDriverBase S) : Prop :=
  ∀ e ∈ d.bundles, e.2.1.length = 32 ∧ e.2.2.length = 1568

private theorem bundlesValidLen_bhBaseMirror {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {d : ModelDriverBase S} {st st' : SignalPqxdh.KeyIndState S}
    (hBnd : BundlesValidLen d) (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse)
    (hStep : (kr, st') ∈ support ((SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P kq).run st)) :
    BundlesValidLen (bhBaseMirror d kq kr) := by
  cases kq with
  | genSPK u j =>
    cases kr with
    | bundleResp b =>
      have hLen := pqxdhKeyIndImpl1KeyReal_genSPK_bundleResp_lengths P hP u j st st' b hStep
      exact fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hLen) (hBnd e)
    | _ => exact hBnd
  | _ => cases kr <;> exact hBnd

private theorem env_get_zero_rfl {S0 : Sig} {Γ0 : List (Ty S0)} {t0 : Ty S0} (v : t0.denote) (ρ : Env Γ0) : (Env.cons v ρ).get Var.zero = v := rfl
private theorem env_get_succ_rfl {S0 : Sig} {Γ0 : List (Ty S0)} {t0 u0 : Ty S0} (v : u0.denote) (ρ : Env Γ0) (i : Var Γ0 t0) : (Env.cons v ρ).get (Var.succ i) = ρ.get i := rfl

private theorem MirrorKiInv.sends_init {S : SignalPqxdh.Setup} {d : ModelDriverBase S} {st : SignalPqxdh.KeyIndState S} (h : MirrorKiInv d st) :
    ∀ x ∈ d.sends, (match x.1 with | .sendOPK _ _ | .sendNoOPK _ _ => true | _ => false) = true := by
  rintro ⟨sid, b, hdr⟩ hx; have h1 := (h.sends_sub (sid, b, hdr) hx).1; cases sid <;> simp [initSidToSum?] at h1 ⊢

private def replaceDrv {ℓ : ℕ} {A B : Type} (b : B) (s : (ℕ → Option (adapterInstMetaT (ℓ := ℓ)).denote) × (ℕ → Bool) × A) :
    (ℕ → Option (adapterInstMetaT (ℓ := ℓ)).denote) × (ℕ → Bool) × B := (s.1, (s.2.1, b))

private structure TblListCouplingInv {S : SignalPqxdh.Setup} {ℓ : ℕ} (s_lst : (cliAdapterStateTy S ℓ).denote) (σ_e2e : BHE2EDrvState S ℓ) : Prop where
  mirror_ki : MirrorKiInv σ_e2e.toModelDriverBase σ_e2e.st
  bundles_sz : BundlesValidLen σ_e2e.toModelDriverBase
  drv_eq : s_lst.2.2 = drvMirrorToV (ℓ := ℓ) σ_e2e.toModelDriverBase

private def TblStepCoupledEq {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (c_tbl : ProbComp ((α × (cliAdapterTblStateTy S ℓ).denote) × DrvLogState S ℓ))
    (c_lst : ProbComp ((α × (cliAdapterStateTy S ℓ).denote) × DrvLogState S ℓ)) : Prop :=
  c_tbl = (fun p => ((p.1.1, replaceDrv (drvMirrorTblToV (ℓ := ℓ) p.2.1.toModelDriverBase) p.1.2), p.2)) <$> c_lst ∧
  ∀ out ∈ support c_lst, TblListCouplingInv out.1.2 out.2.1

private def cliHonestTblStepImplWith {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives) (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhGameSpec S ℓ (BitVec 512)) (StateT (cliAdapterTblStateTy S ℓ).denote (StateT (DrvLogState S ℓ) ProbComp)) :=
  QueryImpl.mk fun q => StateT.mk fun s => simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT)
    ((handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ) (cliAdapterHandleTbl decT encT S ℓ) q).run s)

private theorem probComp_map_congr_support {α β : Type} (oa : ProbComp α) {f g : α → β} (h : ∀ a ∈ support oa, f a = g a) :
    f <$> oa = g <$> oa := by
  simp only [map_eq_bind_pure_comp, Function.comp_def]; exact probComp_bind_congr_support oa fun a ha => congrArg pure (h a ha)

private theorem run_simulateQ_map {ι : Type} {T : OracleSpec ι} {S0 α β : Type} (impl : QueryImpl T (StateT S0 ProbComp))
    (f : α → β) (oa : OracleComp T α) (s : S0) :
    (simulateQ impl (f <$> oa)).run s = (fun p => (f p.1, p.2)) <$> (simulateQ impl oa).run s := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]

section TblCouplingCore
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (P : SignalPqxdh.Primitives) (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private def SmArmCoupled (dTbl : (drvMirrorTblTy S ℓ).denote) (dLst : (drvMirrorTy S ℓ).denote)
    (cTbl : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterTblStateTy S ℓ).denote))
    (cLst : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote)) : Prop :=
  cTbl = (fun p => (p.1, replaceDrv dTbl p.2)) <$> cLst ∧
  ∀ σ_e2e log out, out ∈ support ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) cLst).run (σ_e2e, log)) →
    out.1.2.2.2 = dLst ∧ out.2.1.toModelDriverBase = σ_e2e.toModelDriverBase ∧ out.2.1.st = σ_e2e.st

private theorem smArm_ret_pair {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))}
    {r1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 (e2eBhAdapterCodec S ℓ).R} {s1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 (cliAdapterTblStateTy S ℓ)}
    {r2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 (e2eBhAdapterCodec S ℓ).R} {s2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 (cliAdapterStateTy S ℓ)}
    {ρ1 : Env Γ1} {ρ2 : Env Γ2} (hr : r1.eval ρ1 = r2.eval ρ2) (hs : s1.eval ρ1 = replaceDrv dTbl (s2.eval ρ2)) (hd : (s2.eval ρ2).2.2 = dLst) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst ((Comp.ret (I := e2eBhAdapterIface S ℓ) (.pair r1 s1)).eval ρ1) ((Comp.ret (I := e2eBhAdapterIface S ℓ) (.pair r2 s2)).eval ρ2) :=
  ⟨by dsimp only [Comp.eval, Expr.eval]; rw [hr, hs, map_pure],
   fun _ _ out hout => by simp only [Comp.eval, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨hd, rfl, rfl⟩⟩

private theorem smArm_ret_bob {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))}
    {r1 : Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ1) (e2eBhAdapterCodec S ℓ).R}
    {r2 : Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ2) (e2eBhAdapterCodec S ℓ).R}
    {σ1 : Var (.opt recvResultT :: Γ1) (cliAdapterTblStateTy S ℓ)} {idx1 : Var (.opt recvResultT :: Γ1) .nat}
    {inst1 : Var (.opt recvResultT :: Γ1) adapterInstMetaT} {mReg1 : Var (.opt recvResultT :: Γ1) U32}
    {σ2 : Var (.opt recvResultT :: Γ2) (cliAdapterStateTy S ℓ)} {idx2 : Var (.opt recvResultT :: Γ2) .nat}
    {inst2 : Var (.opt recvResultT :: Γ2) adapterInstMetaT} {mReg2 : Var (.opt recvResultT :: Γ2) U32}
    {optRr : (Ty.opt (recvResultT (ℓ := ℓ))).denote} {ρ1 : Env Γ1} {ρ2 : Env Γ2}
    (hr : r1.eval (.cons optRr ρ1) = r2.eval (.cons optRr ρ2))
    (hσ : (Env.cons optRr ρ1).get σ1 = replaceDrv dTbl ((Env.cons optRr ρ2).get σ2)) (hd : ((Env.cons optRr ρ2).get σ2).2.2 = dLst)
    (hidx : (Env.cons optRr ρ1).get idx1 = (Env.cons optRr ρ2).get idx2) (hinst : (Env.cons optRr ρ1).get inst1 = (Env.cons optRr ρ2).get inst2)
    (hmReg : (Env.cons optRr ρ1).get mReg1 = (Env.cons optRr ρ2).get mReg2) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst
      ((Comp.ret (I := e2eBhAdapterIface S ℓ) (.pair r1 (cliBobUpdateStateTblExpr σ1 idx1 inst1 mReg1))).eval (.cons optRr ρ1))
      ((Comp.ret (I := e2eBhAdapterIface S ℓ) (.pair r2 (cliBobUpdateStateExpr σ2 idx2 inst2 mReg2))).eval (.cons optRr ρ2)) := by
  refine smArm_ret_pair P ki C K qep decT encT hr ?_ ?_
  · rcases optRr with _ | (_ | _) <;>
      dsimp only [cliBobUpdateStateTblExpr, cliBobUpdateStateExpr, Expr.eval, Expr.v0] <;>
      simp only [env_get_zero_rfl, env_get_succ_rfl, hσ, hidx, hinst, hmReg, replaceDrv]
    rfl
  · rcases optRr with _ | (_ | _) <;>
      dsimp only [cliBobUpdateStateTblExpr, cliBobUpdateStateExpr, Expr.eval, Expr.v0] <;>
      simp only [env_get_zero_rfl, env_get_succ_rfl, hd]

private theorem smArm_ret_alice {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))}
    {r1 : Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ1) (e2eBhAdapterCodec S ℓ).R}
    {r2 : Expr (e2eAdapterOps ℓ decT encT) (.opt recvResultT :: Γ2) (e2eBhAdapterCodec S ℓ).R}
    {σ1 : Var (.opt recvResultT :: Γ1) (cliAdapterTblStateTy S ℓ)} {idx1 : Var (.opt recvResultT :: Γ1) .nat}
    {σ2 : Var (.opt recvResultT :: Γ2) (cliAdapterStateTy S ℓ)} {idx2 : Var (.opt recvResultT :: Γ2) .nat}
    {optRr : (Ty.opt (recvResultT (ℓ := ℓ))).denote} {ρ1 : Env Γ1} {ρ2 : Env Γ2}
    (hr : r1.eval (.cons optRr ρ1) = r2.eval (.cons optRr ρ2))
    (hσ : (Env.cons optRr ρ1).get σ1 = replaceDrv dTbl ((Env.cons optRr ρ2).get σ2)) (hd : ((Env.cons optRr ρ2).get σ2).2.2 = dLst)
    (hidx : (Env.cons optRr ρ1).get idx1 = (Env.cons optRr ρ2).get idx2) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst
      ((Comp.ret (I := e2eBhAdapterIface S ℓ) (.pair r1 (cliAliceUpdateStateTblExpr σ1 idx1))).eval (.cons optRr ρ1))
      ((Comp.ret (I := e2eBhAdapterIface S ℓ) (.pair r2 (cliAliceUpdateStateExpr σ2 idx2))).eval (.cons optRr ρ2)) := by
  refine smArm_ret_pair P ki C K qep decT encT hr ?_ ?_
  · rcases optRr with _ | (_ | _) <;>
      dsimp only [cliAliceUpdateStateTblExpr, cliAliceUpdateStateExpr, Expr.eval, Expr.v0] <;>
      simp only [env_get_zero_rfl, env_get_succ_rfl, hσ, hidx, replaceDrv]
    rfl
  · rcases optRr with _ | (_ | _) <;>
      dsimp only [cliAliceUpdateStateTblExpr, cliAliceUpdateStateExpr, Expr.eval, Expr.v0] <;>
      simp only [env_get_zero_rfl, env_get_succ_rfl, hd]

private theorem smArm_ite {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))}
    {b1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 .bool} {b2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 .bool}
    {t1 f1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ1 (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {t2 f2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ2 (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {ρ1 : Env Γ1} {ρ2 : Env Γ2} (hb : b1.eval ρ1 = b2.eval ρ2)
    (ht : SmArmCoupled P ki C K qep decT encT dTbl dLst (t1.eval ρ1) (t2.eval ρ2))
    (hf : SmArmCoupled P ki C K qep decT encT dTbl dLst (f1.eval ρ1) (f2.eval ρ2)) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst ((Comp.ite b1 t1 f1).eval ρ1) ((Comp.ite b2 t2 f2).eval ρ2) := by
  dsimp only [Comp.eval]; rw [hb]; cases b2.eval ρ2; exact hf; exact ht

private theorem smArm_caseOpt {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 (.opt t)} {e2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 (.opt t)}
    {n1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ1 (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {n2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ2 (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {s1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (t :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {s2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (t :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {ρ1 : Env Γ1} {ρ2 : Env Γ2} (he : e1.eval ρ1 = e2.eval ρ2)
    (hn : SmArmCoupled P ki C K qep decT encT dTbl dLst (n1.eval ρ1) (n2.eval ρ2))
    (hs : ∀ v, SmArmCoupled P ki C K qep decT encT dTbl dLst (s1.eval (.cons v ρ1)) (s2.eval (.cons v ρ2))) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst ((Comp.caseOpt e1 n1 s1).eval ρ1) ((Comp.caseOpt e2 n2 s2).eval ρ2) := by
  dsimp only [Comp.eval]; rw [he]; cases e2.eval ρ2 with | none => exact hn | some v => exact hs v

private theorem smArm_caseSum {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {e1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 (.sum a b)} {e2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 (.sum a b)}
    {l1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (a :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {l2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (a :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {r1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (b :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {r2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (b :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {ρ1 : Env Γ1} {ρ2 : Env Γ2} (he : e1.eval ρ1 = e2.eval ρ2)
    (hl : ∀ u, SmArmCoupled P ki C K qep decT encT dTbl dLst (l1.eval (.cons u ρ1)) (l2.eval (.cons u ρ2)))
    (hr : ∀ v, SmArmCoupled P ki C K qep decT encT dTbl dLst (r1.eval (.cons v ρ1)) (r2.eval (.cons v ρ2))) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst ((Comp.caseSum e1 l1 r1).eval ρ1) ((Comp.caseSum e2 l2 r2).eval ρ2) := by
  dsimp only [Comp.eval]; rw [he]; cases e2.eval ρ2 with | inl u => exact hl u | inr v => exact hr v

private theorem smArm_bind_ret {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 t} {e2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 t}
    {k1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (t :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {k2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (t :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {ρ1 : Env Γ1} {ρ2 : Env Γ2} (he : e1.eval ρ1 = e2.eval ρ2)
    (hk : ∀ v, SmArmCoupled P ki C K qep decT encT dTbl dLst (k1.eval (.cons v ρ1)) (k2.eval (.cons v ρ2))) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst ((Comp.bind (.ret e1) k1).eval ρ1) ((Comp.bind (.ret e2) k2).eval ρ2) := by
  dsimp only [Comp.eval]; rw [he, pure_bind, pure_bind]; exact hk (e2.eval ρ2)

private theorem smArm_query {dTbl : (drvMirrorTblTy S ℓ).denote} {dLst : (drvMirrorTy S ℓ).denote} {Γ1 Γ2 : List (Ty (e2eSig ℓ))}
    (g : E2EAdapterTag) (hg : g ≠ .ki ∧ g ≠ .ctl)
    {e1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 ((e2eBhAdapterIface S ℓ).dom g)}
    {e2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 ((e2eBhAdapterIface S ℓ).dom g)}
    {k1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) ((e2eBhAdapterIface S ℓ).cod g :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
    {k2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) ((e2eBhAdapterIface S ℓ).cod g :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
    {ρ1 : Env Γ1} {ρ2 : Env Γ2} (he : e1.eval ρ1 = e2.eval ρ2)
    (hk : ∀ v, SmArmCoupled P ki C K qep decT encT dTbl dLst (k1.eval (.cons v ρ1)) (k2.eval (.cons v ρ2))) :
    SmArmCoupled P ki C K qep decT encT dTbl dLst
      ((Comp.bind (Comp.query (I := e2eBhAdapterIface S ℓ) g e1) k1).eval ρ1)
      ((Comp.bind (Comp.query (I := e2eBhAdapterIface S ℓ) g e2) k2).eval ρ2) := by
  have hSupp : ∀ (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
      (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range (.inr ⟨i, sq⟩) →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote))
      (σ_e2e : BHE2EDrvState S ℓ) (log : List (BitVec 512)) (out : ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote) × DrvLogState S ℓ),
      (∀ r σ' log' out', out' ∈ support ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (cont r)).run (σ', log')) → out'.1.2.2.2 = dLst ∧ out'.2.1.toModelDriverBase = σ'.toModelDriverBase ∧ out'.2.1.st = σ'.st) →
      out ∈ support ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))) >>= cont)).run (σ_e2e, log)) →
      out.1.2.2.2 = dLst ∧ out.2.1.toModelDriverBase = σ_e2e.toModelDriverBase ∧ out.2.1.st = σ_e2e.st := by
    intro i sq cont σ_e2e log out hCont hout
    simp only [simulateQ_bind, StateT.run_bind] at hout; rw [run_simulateQ_drv_sm] at hout
    simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hout
    rcases hout with ⟨⟨⟨_, σ_mid⟩, w⟩, hSm, hRest⟩
    have hMid := bhE2EStepLocalSm_base_st_eq C K qep decT encT i sq (mem_support_bhE2EStepLocalSm_of_coinLogged C K qep decT encT hSm)
    obtain ⟨hd, hb, hst⟩ := hCont _ σ_mid (log ++ w) out hRest; exact ⟨hd, hb.trans hMid.1, hst.trans hMid.2⟩
  refine ⟨by dsimp only [Comp.eval]; rw [he, map_bind]; congr 1; funext v; exact (hk v).1, fun σ_e2e log out hout => ?_⟩
  dsimp only [Comp.eval] at hout
  cases g with
  | ki => exact False.elim (hg.1 rfl)
  | ctl => exact False.elim (hg.2 rfl)
  | tr => generalize e2.eval ρ2 = x at hout; rcases x with ⟨i, p, m, r⟩; rw [bind_map_left] at hout; exact hSupp i _ _ σ_e2e log out (fun _ => (hk _).2) hout
  | ch => generalize e2.eval ρ2 = x at hout; rcases x with ⟨i, p, m0, m1, r⟩; rw [bind_map_left] at hout; exact hSupp i _ _ σ_e2e log out (fun _ => (hk _).2) hout
  | dl => generalize e2.eval ρ2 = x at hout; rcases x with ⟨i, p, c⟩; rw [bind_map_left] at hout; exact hSupp i _ _ σ_e2e log out (fun _ => (hk _).2) hout
  | ij => generalize e2.eval ρ2 = x at hout; rcases x with ⟨i, p, c⟩; rw [bind_map_left] at hout; exact hSupp i _ _ σ_e2e log out (fun _ => (hk _).2) hout
  | cr => generalize e2.eval ρ2 = x at hout; rcases x with ⟨i, p⟩; rw [bind_map_left] at hout; exact hSupp i _ _ σ_e2e log out (fun _ => (hk _).2) hout

private theorem step_eq_unif_tbl {s_lst : (cliAdapterStateTy S ℓ).denote} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : TblListCouplingInv s_lst σ_e2e) (n : ℕ) :
    TblStepCoupledEq
      (((cliHonestTblStepImplWith P ki C K qep decT encT (.inl n)).run (replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase) s_lst)).run (σ_e2e, log))
      (((cliHonestStepImplWith P ki C K qep decT encT (.inl n)).run s_lst).run (σ_e2e, log)) := by
  change TblStepCoupledEq ((do let x ← simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n)); pure (x, _)).run _)
    ((do let x ← simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n)); pure (x, s_lst)).run _)
  simp only [StateT.run_bind, StateT.run_pure]
  have hq : (simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n))).run (σ_e2e, log) =
      ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r => pure (r, (σ_e2e, log))) := by
    simp [cliE2EDrvImplWithLogState, StateT.run_monadLift, monadLift_self]
  rw [hq]; refine ⟨by simp only [bind_assoc, pure_bind, map_bind, map_pure], ?_⟩
  simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨a, -, rfl⟩; exact hInv

private theorem step_eq_ki_tbl (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    {s_lst : (cliAdapterStateTy S ℓ).denote} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : TblListCouplingInv s_lst σ_e2e) (kq : SignalPqxdh.KeyIndQuery S) :
    TblStepCoupledEq
      (((cliHonestTblStepImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT (.inr (.inl (.inl kq)))).run (replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase) s_lst)).run (σ_e2e, log))
      (((cliHonestStepImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT (.inr (.inl (.inl kq)))).run s_lst).run (σ_e2e, log)) := by
  let ki0 := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P; let s_tbl := replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase) s_lst
  dsimp only [cliHonestTblStepImplWith, cliHonestStepImplWith, handlerImpl, cliAdapterHandleTbl, cliAdapterHandle, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, e2eBhAdapterCodec, e2eAdapterCodec, StateT.run_mk]
  change TblStepCoupledEq ((simulateQ (cliE2EDrvImplWithLogState P ki0 C K qep decT encT) (((cliAdapterKiOrCtlArmTbl S ℓ decT encT).eval _) >>= _)).run _)
    ((simulateQ (cliE2EDrvImplWithLogState P ki0 C K qep decT encT) (((cliAdapterKiOrCtlArm S ℓ decT encT).eval _) >>= _)).run _)
  dsimp only [cliAdapterKiOrCtlArmTbl, cliAdapterKiOrCtlArm, cliQuery, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v2, Expr.v3, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec]
  rw [keyIndQdec_keyIndQenc]; simp only [bind_assoc, pure_bind, bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]; rw [run_simulateQ_drv_ki]
  have hMirLst : ∀ kr, (stepBaseMirrorExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)) (.var .zero)).eval
      (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq)) (.cons s_lst (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) = drvMirrorToV (ℓ := ℓ) (bhBaseMirror σ_e2e.toModelDriverBase kq kr) := fun kr => by
    rw [eval_stepBaseMirrorExpr _ _ _ σ_e2e.toModelDriverBase _ (by dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl]; exact hInv.drv_eq)]
    dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl]; rw [keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc]
  have hMirTbl : ∀ kr, (∀ u j b, kq = .genSPK u j → kr = .bundleResp b → b.spkB.length = 32 ∧ b.pqspkB.length = 1568) →
      (stepBaseMirrorTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)) (.var .zero)).eval
      (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq)) (.cons s_tbl (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) = drvMirrorTblToV (ℓ := ℓ) (bhBaseMirror σ_e2e.toModelDriverBase kq kr) := fun kr hLen => by
    rw [eval_stepBaseMirrorTblExpr _ _ _ σ_e2e.toModelDriverBase _ rfl]
    · dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl]; rw [keyIndQdec_keyIndQenc, keyIndRdec_keyIndRenc]
    · intro u j b hq hr; dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl] at hq hr; rw [keyIndQdec_keyIndQenc] at hq; rw [keyIndRdec_keyIndRenc] at hr; exact hLen u j b hq hr
  have hRefuse : TblStepCoupledEq
      (pure ((keyIndRdec (ℓ := ℓ) (keyIndRenc (ℓ := ℓ) .noneResp), (s_tbl.1, s_tbl.2.1, (stepBaseMirrorTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)) (.var .zero)).eval (.cons (keyIndRenc .noneResp) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq)) (.cons s_tbl (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) )), (σ_e2e, log)))
      (pure ((keyIndRdec (ℓ := ℓ) (keyIndRenc (ℓ := ℓ) .noneResp), (s_lst.1, s_lst.2.1, (stepBaseMirrorExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)) (.var .zero)).eval (.cons (keyIndRenc .noneResp) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq)) (.cons s_lst (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) )), (σ_e2e, log))) := by
    rw [hMirTbl .noneResp (fun _ _ _ _ hr => nomatch hr), hMirLst .noneResp, bhBaseMirror_noneResp]
    exact ⟨by simp only [map_pure]; rfl, fun out hout => by simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨hInv.mirror_ki, hInv.bundles_sz, rfl⟩⟩
  cases !CryptoVerification.E2E.bhDrvKiQueryOk P σ_e2e.toModelDriverBase kq
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases CryptoVerification.E2E.bhKiRefusedByInstMeta σ_e2e.instMeta kq
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine ⟨by simp only [map_bind, map_pure]; apply probComp_bind_congr_support; rintro ⟨kr, st'⟩ hStep; dsimp only
                 rw [hMirTbl kr (fun u j b hq hr => by subst hq; subst hr; exact pqxdhKeyIndImpl1KeyReal_genSPK_bundleResp_lengths P hP u j σ_e2e.st st' b hStep), hMirLst kr]; rfl, ?_⟩
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]; rintro _ ⟨⟨kr, st'⟩, hStep, rfl⟩
      exact ⟨mirrorKiInv_bhBaseMirror (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P) hInv.mirror_ki kq kr hStep,
        bundlesValidLen_bhBaseMirror P hP hInv.bundles_sz kq kr hStep, by dsimp only [CryptoVerification.E2E.bhE2EMirror]; exact hMirLst kr⟩
    · simp only [↓reduceIte, pure_bind]; exact hRefuse
  · simp only [↓reduceIte, pure_bind]; exact hRefuse

set_option linter.unusedSimpArgs false in
private theorem step_eq_ctl_tbl (hKi : KiFreshKeys S ki) {s_lst : (cliAdapterStateTy S ℓ).denote} {σ_e2e : BHE2EDrvState S ℓ}
    {log : List (BitVec 512)} (hInv : TblListCouplingInv s_lst σ_e2e) (sid : SignalPqxdh.SessionId S) :
    TblStepCoupledEq
      (((cliHonestTblStepImplWith P ki C K qep decT encT (.inr (.inl (.inr (.startDR sid))))).run (replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase) s_lst)).run (σ_e2e, log))
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inl (.inr (.startDR sid))))).run s_lst).run (σ_e2e, log)) := by
  let s_tbl := replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase) s_lst
  dsimp only [cliHonestTblStepImplWith, cliHonestStepImplWith, handlerImpl, cliAdapterHandleTbl, cliAdapterHandle, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, e2eBhAdapterCodec, e2eAdapterCodec, bhCtlUnStart, StateT.run_mk]
  change TblStepCoupledEq ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (((cliAdapterKiOrCtlArmTbl S ℓ decT encT).eval _) >>= _)).run _)
    ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (((cliAdapterKiOrCtlArm S ℓ decT encT).eval _) >>= _)).run _)
  dsimp only [cliAdapterKiOrCtlArmTbl, cliAdapterKiOrCtlArm, cliQuery, bhCtlUnStart, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, e2eBhAdapterIface, e2eAdapterIface, e2eBhAdapterCodec, e2eAdapterCodec]
  rw [sidOfV_sidV]; simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind]; rw [run_simulateQ_drv_ctl]; simp only [bind_assoc, pure_bind]
  have hGrdTbl : ∀ idx : ℕ, (guardPromoteTblExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterTblStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))).eval
      (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s_tbl (.cons (.inl (.inr (sidV sid))) .nil)))))) = ((bhShallowStepMirrorGuard (.inr (σ_e2e.toModelDriverBase, sid))).2).map (instMetaToV (ℓ := ℓ)) := fun idx => by
    rw [eval_guardPromoteTblExpr _ _ σ_e2e.toModelDriverBase _ rfl hInv.mirror_ki.sends_init hInv.bundles_sz hInv.mirror_ki.prins_nodup hInv.mirror_ki.opks_nodup]
    dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl]; rw [sidOfV_sidV]
  have hGrdLst : ∀ idx : ℕ, (guardPromoteExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))).eval
      (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid)) (.cons s_lst (.cons (.inl (.inr (sidV sid))) .nil)))))) = ((bhShallowStepMirrorGuard (.inr (σ_e2e.toModelDriverBase, sid))).2).map (instMetaToV (ℓ := ℓ)) := fun idx => by
    rw [eval_guardPromoteExpr _ _ σ_e2e.toModelDriverBase _ (by dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl]; exact hInv.drv_eq) hInv.mirror_ki.prins_length_le hInv.mirror_ki.bundles_length_le hInv.mirror_ki.opks_length_le hInv.mirror_ki.sends_length_le]
    dsimp only [Expr.eval, env_get_zero_rfl, env_get_succ_rfl]; rw [sidOfV_sidV]
  refine ⟨?_, ?_⟩
  · simp only [map_bind]; apply probComp_bind_congr_support; rintro ⟨optIdx, σ'⟩ hout
    obtain ⟨hBaseEq, _⟩ := compositionLocalStart_base_mirror hKi C K (some σ_e2e.b) rfl hInv.mirror_ki sid hout
    cases optIdx with
    | none => dsimp only [Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v3]; simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; dsimp only [s_tbl, replaceDrv]; rw [hBaseEq]
    | some idx =>
      dsimp only [Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v4, Expr.v5]; rw [hGrdTbl idx, hGrdLst idx]
      cases (bhShallowStepMirrorGuard (.inr (σ_e2e.toModelDriverBase, sid))).2 with
      | none =>
        dsimp only [Option.map, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v5]
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; dsimp only [s_tbl, replaceDrv]; dsimp only at hBaseEq; rw [hBaseEq]
      | some _ =>
        dsimp only [Option.map, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v5]
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]; dsimp only [s_tbl, replaceDrv]; dsimp only at hBaseEq; rw [hBaseEq]; rfl
  · simp only [mem_support_bind_iff]; rintro out ⟨⟨optIdx, σ'⟩, hout, hout2⟩
    obtain ⟨hBaseEq, hMir'⟩ := compositionLocalStart_base_mirror hKi C K (some σ_e2e.b) rfl hInv.mirror_ki sid hout
    have hInv' : TblListCouplingInv s_lst σ' := ⟨hBaseEq ▸ hMir', hBaseEq ▸ hInv.bundles_sz, hBaseEq ▸ hInv.drv_eq⟩
    cases optIdx with
    | none =>
      dsimp only [Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v3] at hout2
      simp only [pure_bind, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, mem_support_bind_iff] at hout2; rcases hout2 with ⟨_, rfl, rfl⟩; exact hInv'
    | some idx =>
      dsimp only [Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v4, Expr.v5] at hout2; rw [hGrdLst idx] at hout2
      cases hG : (bhShallowStepMirrorGuard (.inr (σ_e2e.toModelDriverBase, sid))).2 <;>
      · rw [hG] at hout2; dsimp only [Option.map, Comp.eval, Expr.eval, env_get_zero_rfl, env_get_succ_rfl, Expr.v0, Expr.v1, Expr.v5] at hout2
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, mem_support_bind_iff] at hout2
        rcases hout2 with ⟨_, rfl, rfl⟩; exact ⟨hInv'.mirror_ki, hInv'.bundles_sz, hInv'.drv_eq⟩

private theorem smArm_ij_tbl (dTbl : (drvMirrorTblTy S ℓ).denote) (s_lst : (cliAdapterStateTy S ℓ).denote)
    (ijArgs : (Ty.prod .bool (B 32)).denote)
    (s3 : (Ty.sum (Ty.prod .bool (B 32)) .bool).denote)
    (s2 : (Ty.sum (Ty.prod .bool (B 32)) (Ty.sum (Ty.prod .bool (B 32)) .bool)).denote)
    (s1 : (Ty.sum (Ty.prod .bool (Ty.prod PlainT (Ty.prod PlainT (Ty.opt BV512))))
      (Ty.sum (Ty.prod .bool (B 32)) (Ty.sum (Ty.prod .bool (B 32)) .bool))).denote)
    (iSmQ : (Ty.prod .nat (smQT (ℓ := ℓ))).denote) (qv : (e2eBhAdapterCodec S ℓ).Q.denote) :
    SmArmCoupled P ki C K qep decT encT dTbl s_lst.2.2
      ((cliAdapterIjArmTbl S ℓ decT encT).eval (.cons ijArgs (.cons s3 (.cons s2 (.cons s1 (.cons iSmQ (.cons (replaceDrv dTbl s_lst) (.cons qv .nil))))))))
      ((cliAdapterIjArm S ℓ decT encT).eval (.cons ijArgs (.cons s3 (.cons s2 (.cons s1 (.cons iSmQ (.cons s_lst (.cons qv .nil)))))))) := by
  dsimp only [cliAdapterIjArmTbl, cliAdapterIjArm, cliQuery]
  refine smArm_ite P ki C K qep decT encT rfl ?_ ?_
  · refine smArm_caseOpt P ki C K qep decT encT rfl ?_ fun _ => ?_
    · refine smArm_caseOpt P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
        smArm_ite P ki C K qep decT encT rfl
          (smArm_caseOpt P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
            smArm_ite P ki C K qep decT encT rfl
              (smArm_ite P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
                (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl))
              (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl))
          (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
    · exact smArm_ite P ki C K qep decT encT rfl
        (smArm_caseOpt P ki C K qep decT encT rfl
          (smArm_ite P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
            (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl))
          fun _ => smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
        (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
  · refine smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
      smArm_ite P ki C K qep decT encT rfl (smArm_caseOpt P ki C K qep decT encT rfl
        (smArm_ite P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
          (smArm_bind_ret P ki C K qep decT encT rfl fun _ => smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_alice P ki C K qep decT encT rfl rfl rfl rfl))
        fun _ => smArm_bind_ret P ki C K qep decT encT rfl fun _ => smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_alice P ki C K qep decT encT rfl rfl rfl rfl)
        (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)

private theorem step_eq_sm_tbl {s_lst : (cliAdapterStateTy S ℓ).denote} {σ_e2e : BHE2EDrvState S ℓ} {log : List (BitVec 512)}
    (hInv : TblListCouplingInv s_lst σ_e2e) (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    TblStepCoupledEq
      (((cliHonestTblStepImplWith P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run (replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase) s_lst)).run (σ_e2e, log))
      (((cliHonestStepImplWith P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run s_lst).run (σ_e2e, log)) := by
  let dTbl := drvMirrorTblToV (ℓ := ℓ) σ_e2e.toModelDriverBase
  let iSmQ : (Ty.prod .nat (smQT (ℓ := ℓ))).denote := (i, smQenc (ℓ := ℓ) sq)
  let qv : (e2eBhAdapterCodec S ℓ).Q.denote := (e2eBhAdapterCodec S ℓ).qenc (.inr ⟨i, sq⟩)
  have h_qenc : qv = .inr iSmQ := by rcases sq with ((((tr | ch) | dl) | ij) | cr) <;> rfl
  let cTbl := (cliAdapterHandleTbl decT encT S ℓ).eval (.cons (replaceDrv dTbl s_lst) (.cons qv .nil))
  let cLst := (cliAdapterHandle decT encT S ℓ).eval (.cons s_lst (.cons qv .nil))
  have hArm : SmArmCoupled P ki C K qep decT encT dTbl s_lst.2.2 cTbl cLst := by
    dsimp only [cTbl, cLst, cliAdapterHandleTbl, cliAdapterHandle]
    have hOut : ∀ {Γ1 Γ2 : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)} {v : b.denote}
        {e1 : Expr (e2eAdapterOps ℓ decT encT) Γ1 (.sum a b)} {e2 : Expr (e2eAdapterOps ℓ decT encT) Γ2 (.sum a b)}
        {l1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (a :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
        {l2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (a :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
        {r1 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (b :: Γ1) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterTblStateTy S ℓ))}
        {r2 : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) (b :: Γ2) (.prod (e2eBhAdapterCodec S ℓ).R (cliAdapterStateTy S ℓ))}
        {ρ1 : Env Γ1} {ρ2 : Env Γ2}, e1.eval ρ1 = .inr v → e2.eval ρ2 = .inr v →
        SmArmCoupled P ki C K qep decT encT dTbl s_lst.2.2 (r1.eval (.cons v ρ1)) (r2.eval (.cons v ρ2)) →
        SmArmCoupled P ki C K qep decT encT dTbl s_lst.2.2 ((Comp.caseSum e1 l1 r1).eval ρ1) ((Comp.caseSum e2 l2 r2).eval ρ2) :=
      fun h1 h2 hr => by rw [Comp.eval, Comp.eval, h1, h2]; exact hr
    refine hOut h_qenc h_qenc ?_
    refine smArm_caseSum P ki C K qep decT encT rfl (fun _ => ?_) fun s1 =>
      smArm_caseSum P ki C K qep decT encT rfl (fun _ => ?_) fun s2 =>
        smArm_caseSum P ki C K qep decT encT rfl (fun _ => ?_) fun s3 =>
          smArm_caseSum P ki C K qep decT encT rfl (fun ijArgs => smArm_ij_tbl P ki C K qep decT encT dTbl s_lst ijArgs s3 s2 s1 iSmQ qv) (fun _ => ?_)
    · dsimp only [cliAdapterTrArmTbl, cliAdapterTrArm, cliQuery]
      exact smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
        smArm_query P ki C K qep decT encT .tr ⟨by decide, by decide⟩ rfl fun _ =>
          smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl
    · dsimp only [cliAdapterChArmTbl, cliAdapterChArm, cliQuery]
      exact smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
        smArm_query P ki C K qep decT encT .ch ⟨by decide, by decide⟩ rfl fun _ =>
          smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl
    · dsimp only [cliAdapterDlArmTbl, cliAdapterDlArm, cliQuery]
      exact smArm_ite P ki C K qep decT encT rfl
        (smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
          smArm_caseOpt P ki C K qep decT encT rfl
            (smArm_caseOpt P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
              smArm_caseOpt P ki C K qep decT encT rfl
                (smArm_ite P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
                  (smArm_query P ki C K qep decT encT .dl ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl))
                fun _ => smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
            fun _ => smArm_ite P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .ij ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
              (smArm_bind_ret P ki C K qep decT encT rfl fun _ => smArm_bind_ret P ki C K qep decT encT rfl fun _ =>
                smArm_query P ki C K qep decT encT .dl ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_bob P ki C K qep decT encT rfl rfl rfl rfl rfl rfl))
        (smArm_caseOpt P ki C K qep decT encT rfl
          (smArm_ite P ki C K qep decT encT rfl (smArm_query P ki C K qep decT encT .dl ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
            (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl))
          fun _ => smArm_ite P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl)
            (smArm_bind_ret P ki C K qep decT encT rfl fun _ => smArm_query P ki C K qep decT encT .dl ⟨by decide, by decide⟩ rfl fun _ => smArm_ret_alice P ki C K qep decT encT rfl rfl rfl rfl))
    · dsimp only [adapterCrArm]
      exact smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ =>
        smArm_query P ki C K qep decT encT .cr ⟨by decide, by decide⟩ rfl fun _ =>
          smArm_caseOpt P ki C K qep decT encT rfl (smArm_ret_pair P ki C K qep decT encT rfl rfl rfl) fun _ => smArm_ret_pair P ki C K qep decT encT rfl rfl rfl
  change TblStepCoupledEq ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (cTbl >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) p.1, p.2))).run (σ_e2e, log))
    ((simulateQ (cliE2EDrvImplWithLogState P ki C K qep decT encT) (cLst >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) p.1, p.2))).run (σ_e2e, log))
  refine ⟨?_, ?_⟩
  · have hBindMap : (cTbl >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) p.1, p.2)) =
        (fun q => (q.1, replaceDrv dTbl q.2)) <$> (cLst >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) p.1, p.2)) := by
      rw [hArm.1, bind_map_left, map_bind]; simp only [map_pure]
    rw [hBindMap, run_simulateQ_map]; apply probComp_map_congr_support; intro out hout
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨⟨p, σ_log'⟩, hMem, rfl⟩; obtain ⟨_, hBaseEq, _⟩ := hArm.2 σ_e2e log (p, σ_log') hMem; dsimp only [dTbl]; rw [hBaseEq]
  · intro out hout
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨⟨p, σ_log'⟩, hMem, rfl⟩; obtain ⟨hdEq, hBaseEq, hStEq⟩ := hArm.2 σ_e2e log (p, σ_log') hMem
    exact ⟨by rw [hBaseEq, hStEq]; exact hInv.mirror_ki, by rw [hBaseEq]; exact hInv.bundles_sz, by rw [hdEq, hBaseEq]; exact hInv.drv_eq⟩

private theorem simulateQ_cliHonestTblStepImplWith_eq_map {α : Type} (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) α) {s_lst : (cliAdapterStateTy S ℓ).denote} {σ_log : DrvLogState S ℓ}
    (hInv : TblListCouplingInv s_lst σ_log.1) :
    (((simulateQ (cliHonestTblStepImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) oa).run
      (replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_log.1.toModelDriverBase) s_lst)).run σ_log) =
    (fun p => ((p.1.1, replaceDrv (drvMirrorTblToV (ℓ := ℓ) p.2.1.toModelDriverBase) p.1.2), p.2)) <$>
      (((simulateQ (cliHonestStepImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) oa).run s_lst).run σ_log) := by
  induction oa using OracleComp.inductionOn generalizing s_lst σ_log with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, StateT.run_bind, run_simulateQ_query_bind, StateT.run_bind]
    have ⟨hStepEq, hStepInv⟩ : TblStepCoupledEq
        (((cliHonestTblStepImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT q).run (replaceDrv (drvMirrorTblToV (ℓ := ℓ) σ_log.1.toModelDriverBase) s_lst)).run σ_log)
        (((cliHonestStepImplWith P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT q).run s_lst).run σ_log) := by
      rcases σ_log with ⟨σ_e2e, log⟩
      rcases q with n | ((kq | ctl) | ⟨i, sq⟩)
      · exact step_eq_unif_tbl P _ C K qep decT encT hInv n
      · exact step_eq_ki_tbl P C K qep decT encT hP hInv kq
      · cases ctl with | startDR sid => exact step_eq_ctl_tbl P _ C K qep decT encT (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P) hInv sid
      · exact step_eq_sm_tbl P _ C K qep decT encT hInv i sq
    rw [hStepEq, bind_map_left]; exact probComp_bind_eq_map_bind _ _ fun ⟨⟨u, s_lst'⟩, σ_log'⟩ hout => ih u (hStepInv _ hout)

end TblCouplingCore

theorem cliE2EExpWithKiCoinLogged_cliToModelAdapterProgTbl_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliE2EExpWithKiCoinLogged true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      cliE2EExpWithKiCoinLogged true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) := by
  let B := cliGameAdversaryReassoc A; let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
  have hTblEval : (cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) () =
      Prod.fst <$> ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ) (cliAdapterHandleTbl decT encT S ℓ)) B).run
        (replaceDrv (drvMirrorTblToV (ℓ := ℓ) ({} : ModelDriverBase S)) (cliAdapterStateToV (ℓ := ℓ) (cliAdapterInitState S)))) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliToModelAdapterProgTbl, Comp.eval, Expr.eval, Env.get, replaceDrv, cliAdapterInitState, cliAdapterStateToV, drvMirrorTblToV, prinsTblOfList, bundlesTblOfList, opksTblOfList, sendsOpkTblOfList, sendsNoOpkTblOfList]
    simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  have hHonEval : (cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) () =
      Prod.fst <$> ((simulateQ (handlerImpl (C := e2eBhAdapterCodec S ℓ) (I := e2eBhAdapterIface S ℓ) (cliAdapterHandle decT encT S ℓ)) B).run
        (cliAdapterStateToV (ℓ := ℓ) (cliAdapterInitState S))) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliToModelAdapterProg, Comp.eval, Expr.eval, Env.get, cliAdapterInitState, cliAdapterStateToV, drvMirrorToV]
    simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  have hEqHon : cliE2EExpWithKiCoinLogged true S P ki C K ℓ qep decT encT ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ()) =
      cliE2EExpWithKiCoinLogged true S P ki C K ℓ qep decT encT ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ()) := by
    have hSimEq : ∀ b : Bool,
        ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ())).run { b := b, st := SignalPqxdh.KeyIndState.empty S true }) =
        ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) ((cliToModelAdapterProg (S := S) (ℓ := ℓ) decT encT).eval (fun _ => B) ())).run { b := b, st := SignalPqxdh.KeyIndState.empty S true }) := fun b => by
      apply WriterT.ext; rw [run_simulateQ_cliE2EDrvImplWithCoinLogged_nil, run_simulateQ_cliE2EDrvImplWithCoinLogged_nil]
      congr 1; rw [hTblEval, hHonEval]
      simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]; dsimp only [ki]
      have hInitDrv : ({} : ModelDriverBase S) = (({ b := b, st := SignalPqxdh.KeyIndState.empty S true }, ([] : List (BitVec 512))) : DrvLogState S ℓ).1.toModelDriverBase := rfl
      rw [simulateQ_nested_run, simulateQ_nested_run]
      change (((simulateQ (cliHonestTblStepImplWith P _ C K qep decT encT) B).run _).run _ >>= _) =
        (((simulateQ (cliHonestStepImplWith P _ C K qep decT encT) B).run _).run _ >>= _)
      rw [hInitDrv, simulateQ_cliHonestTblStepImplWith_eq_map P C K qep decT encT hP B ⟨mirrorKiInv_empty _, fun _ h => False.elim (List.not_mem_nil h), rfl⟩]
      simp only [bind_map_left]
    unfold cliE2EExpWithKiCoinLogged; simp only [hSimEq]
  exact hEqHon.trans (cliE2EExpWithKiCoinLogged_cliToModelAdapterProg_eq_L_bh S P C K ℓ qep decT encT A)

theorem cliE2EExpWithKi_cliToModelAdapterProgTbl_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) := by
  rw [← cliE2EExpWithKiCoinLogged_fst, ← cliE2EExpWithKiCoinLogged_fst,
    cliE2EExpWithKiCoinLogged_cliToModelAdapterProgTbl_eq_L_bh S P hP C K ℓ qep decT encT A]

theorem evalDist_cliE2EExpWithKi_cliToModelAdapterProgTbl_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ())) =
      evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ())) :=
  congrArg evalDist (cliE2EExpWithKi_cliToModelAdapterProgTbl_eq_L_bh S P hP C K ℓ qep decT encT A)

/-- Exact `boolBias` equivalence between `cliToModelAdapterProgTbl` and `L_bh` inside
`cliE2EExpWithKi` under `WellFormedPrimitivesδ P`. -/
theorem boolBias_cliE2EExpWithKi_cliToModelAdapterProgTbl_eq_L_bh
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT
        ((cliToModelAdapterProgTbl (S := S) (ℓ := ℓ) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()))).boolBias =
      (evalDist (cliE2EExpWithKi true S P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P) C K ℓ qep
        decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()))).boolBias := by
  rw [evalDist_cliE2EExpWithKi_cliToModelAdapterProgTbl_eq_L_bh S P hP C K ℓ qep decT encT A]

end TightTblAdapter

end Computational.Proofs.E2E.Dsl.CliAdapterCosted
