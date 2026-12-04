/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.MacroLift

/-!
# Prep+Finish (FS start arm) Lower Bound on the Halted Handshake Handler Cost

* `finishStartSpkHaltedClampedCostAct`: the exact static cost `F_act` of
  `finishStartSpkHaltedClampedC` (excluding its six argument expressions), with
  `finishStartSpkHaltedClampedC_cost_act_eq` (equality) / `finishStartSpkHaltedClampedC_cost_act` (UB).
* `RedsHaltedHandleCostLBPrepFin.redsHalted_kindRed_handle_cost_ge_prepFin`:
  `Cprep + F_act ≤ (redsHalted …).kindRed.handle.cost`, by following the FS start arm of
  `kindHandleHalted` (prep, then the `some` branch, then finish).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin

open OracleSpec OracleComp
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedC finishStartSpkHaltedClampedE liftE2EExpr_cost liftLet1E wk1E snocAtomicE
  initKemFailSessionTrackE2EE initKemTrackE2EE initV1BraidStE2EE e2ePureE e2eSpqrE)
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp UniformSamplerTag bits
  partyToBool bytesToWordLE spqrMsgPayloadSuffix atomicSig atomicE2EOps
  e2eKeyIndTargetIface e2eSessionTargetIface
  AtomicPureOp AtomicCurveCheckOp AtomicSpqrKemOp B BV256 BV512 U32 U64 FinT
  sidT sidV sidOfV keyIndQT keyIndQenc keyIndQdec keyIndRT keyIndRenc keyIndRdec)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState ShaCompress)
open CryptoGames.Ratchet.LibsignalSim (simInitKemFailTrack)
open CryptoVerification.LibsignalSpqrV1 (MlKem V1State)
open CryptoVerification.E2E (Bytes BinState BHE2EDrvState SampledSessionKey bhE2EGuard
  bhE2EFinishStartSpk bhKeySOf bhBytesWord bhDrvKiQueryOk bhNoOpkRespPromoted
  bhE2EMirror bhE2EDrvWon)
open CryptoVerification.E2E.Costed (e2eSig e2eOps e2ePureOps e2eCurveCheckOps
  E2EPureOp E2ECurveCheckOp E2ECryptoOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (liftSort liftTy liftCtx liftVal liftVal_heq liftVar liftEnv liftEnv_get)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (KemFailTrackState KemFailSessionTrack initKemFailTrack initKemFailSessionTrack)
open Computational.Proofs.E2E.Dsl.M3Interfaces
  (e2eDrvStateTy e2eDrvStateEnc DrvMirrorBounded DrvQueryBounded DrvMetaAligned DrvSessionsBounded
   KeyIndReachBounded)

open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp cost_e2ePureOp e2eCryptoOp cost_e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext v cost_v eLet eCaseOpt eCaseSum eFind eAny optMapE
  bndIkB bndSpkB bndOpkB bndPqB hdrIkA hdrEkA hdrSpkId hdrOpkId hdrPqId)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (finishStartSpkGenE bhE2EGuardE e2eSidEqE guardFindBundleE
  guardCheckPrinOpkE guardOpkAvailableE bhBaseOpkOkE guardCorrOkE finishStartSlotE initFixedSpkGsE initFixedSpkAliceE
  initFixedSpkBobE extractDrKey32E extractSpkSk32E drvSetInstsAndMetaE listSnocE drvInsts drvInstMeta
  drvConsumedOpks drvRevAndConsumed drvBase drvCorrPrins mbSends mbBundles mbPrins mbOpks miSid miHdr
  imRespPrin imRespSpkIdx imOpkId)

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "AExpr" => Expr (atomicE2EOps ℓ P C K decT encT)

theorem liftLet1E_costPF {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : AExpr Γ (liftTy (Pt := Pt) argTy)) (bodyE : Expr (e2eOps ℓ P C K decT encT) [argTy] retTy) :
    (liftLet1E argE bodyE).cost = argE.cost + bodyE.cost + 1 := by
  simp only [liftLet1E, Expr.cost, Expr.wkTop1, _root_.ReductionDsl.Expr.renameM_cost, liftE2EExpr_cost]

/-- Exact (tight) static cost of the `finishStartSpkHaltedClampedC` start arm, excluding the six
argument expressions.  With `nI := min qStart (min q N_send_tot)`, `nS := min q N_send_tot`,
`nB := min q N_spk_tot`, `nO := min q N_opk_tot`, `q := b.q_total`:

  `F_act = 170·nI + 48·nS + 3256·nB + 144·nO + 153·q + 5038`. -/
@[expose] def finishStartSpkHaltedClampedCostAct (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) : ℕ :=
  170 * min qStart (min b.q_total S.N_send_tot) + 48 * min b.q_total S.N_send_tot +
    3256 * min b.q_total S.N_spk_tot + 144 * min b.q_total S.N_opk_tot + 153 * b.q_total + 5038

theorem finishSpkWithPqrClampedBodyE_cost_eq (b : SignalPqxdh.QueryBudget) (qStart : ℕ) :
    (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) b qStart).cost =
      169 * min qStart (min b.q_total S.N_send_tot) + 48 * min b.q_total S.N_send_tot +
        3256 * min b.q_total S.N_spk_tot + 144 * min b.q_total S.N_opk_tot + 153 * b.q_total + 1633 := by
  unfold finishSpkWithPqrClampedBodyE
    finishStartSpkGenE bhE2EGuardE e2eSidEqE guardFindBundleE guardCheckPrinOpkE guardOpkAvailableE bhBaseOpkOkE guardCorrOkE
    finishStartSlotE initFixedSpkGsE initFixedSpkAliceE initFixedSpkBobE extractDrKey32E extractSpkSk32E
  dsimp only [v, Ext.wk]
  simp only [Expr.cost,
    drvSetInstsAndMetaE, listSnocE, drvInsts, drvInstMeta, drvConsumedOpks, drvRevAndConsumed, drvBase, drvCorrPrins,
    mbSends, mbBundles, mbPrins, mbOpks, miSid, miHdr, imRespPrin, imRespSpkIdx, imOpkId, hdrEkA,
    bndSpkB, bndPqB, hdrSpkId, hdrPqId, bndIkB, bndOpkB, optMapE, hdrIkA, hdrOpkId,
    eLet, eCaseOpt, eCaseSum, eAny, eFind, cost_v, cost_e2ePureOp, E2EPureOp.cost,
    cost_e2eCryptoOp, E2ECryptoOp.cost,
    PNat.val_ofNat, bits, show Nat.log 2 0 = 0 from rfl, show Nat.log 2 32 = 5 from rfl]
  conv_lhs => norm_num [max_def]
  split_ifs <;> omega

theorem finishStartSpkHaltedClampedC_cost_act_eq (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bmE : AExpr Γ (.opt .bool)) (σHE : AExpr Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : AExpr Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (kr1E kr2E : AExpr Γ (keyIndRT (ℓ := ℓ) (Pt := Pt))) (acE : AExpr Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    (finishStartSpkHaltedClampedC (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      b qStart bmE σHE sidE kr1E kr2E acE).cost =
      bmE.cost + σHE.cost + sidE.cost + kr1E.cost + kr2E.cost + acE.cost +
        finishStartSpkHaltedClampedCostAct S b qStart := by
  have hb := finishSpkWithPqrClampedBodyE_cost_eq (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) b qStart
  unfold finishStartSpkHaltedClampedC finishStartSpkHaltedClampedE wk1E
  rw [Comp.cost]
  simp only [Expr.cost, liftLet1E_costPF, _root_.ReductionDsl.Expr.renameM_cost]
  unfold snocAtomicE initKemFailSessionTrackE2EE initKemTrackE2EE
    initV1BraidStE2EE e2ePureE e2eSpqrE
  simp only [Expr.cost,
    atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.atomicSpqrKemOps,
    Ops.sum, Sum.elim_inl, Sum.elim_inr, AtomicPureOp.cost, AtomicSpqrKemOp.cost, List.length_nil,
    PNat.val_ofNat, show bits 0 = 1 from rfl]
  rw [hb]
  unfold finishStartSpkHaltedClampedCostAct
  omega


/-- Upper bound form of `finishStartSpkHaltedClampedC_cost_act_eq` (drop-in replacement for
`finishStartSpkHaltedClampedC_cost`, with the tight `finishStartSpkHaltedClampedCostAct`). -/
theorem finishStartSpkHaltedClampedC_cost_act (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bmE : AExpr Γ (.opt .bool)) (σHE : AExpr Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : AExpr Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (kr1E kr2E : AExpr Γ (keyIndRT (ℓ := ℓ) (Pt := Pt))) (acE : AExpr Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    (finishStartSpkHaltedClampedC (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      b qStart bmE σHE sidE kr1E kr2E acE).cost ≤
      bmE.cost + σHE.cost + sidE.cost + kr1E.cost + kr2E.cost + acE.cost +
        finishStartSpkHaltedClampedCostAct S b qStart :=
  le_of_eq (finishStartSpkHaltedClampedC_cost_act_eq b qStart bmE σHE sidE kr1E kr2E acE)


open _root_.ReductionDsl (Ty Var Env Ops Iface Expr Comp sidT)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy prepStartSpkClampedE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)

section Generic
variable {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀} {ι : Type}
  {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀}
private theorem le_caseSum_left {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    l.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseSum_right {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    r.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega
private theorem le_bind_left {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : c.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega
private theorem le_bind_right {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : k.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseOpt_some {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ (.opt t))
    (n : Comp O₀ I₀ Γ u) (s : Comp O₀ I₀ (t :: Γ) u) :
    e.cost + s.cost ≤ (Comp.caseOpt e n s).cost := by
  simp only [Comp.cost]; omega
private theorem le_ite_then {Γ : List (Ty S₀)} {t : Ty S₀} (c : Expr O₀ Γ .bool)
    (a b : Comp O₀ I₀ Γ t) : a.cost ≤ (Comp.ite c a b).cost := by
  simp only [Comp.cost]; omega
end Generic

/-- The cost of the start-arm `prepStartSpkClampedE` call does not depend on the context tail. -/
theorem prepStartSpkClampedE_cost_ctx {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) {Γ₁ Γ₂ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} :
    (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) b qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ₁)
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost =
    (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) b qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ₂)
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost := by
  simp only [prepStartSpkClampedE, liftLet1E_costPF,
    Expr.cost]

/-- **Prep+Finish lower bound on the halted handshake handler cost** (FS start arm).
The start arm of `kindHandleHalted` runs `prepStartSpkClampedE (onlineClampedBudget b)` and, on its
`some` branch, `finishStartSpkHaltedClampedC (onlineClampedBudget b)`, whose exact static cost is
`finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart`
(`= 170·nI + 48·nS + 3256·nB + 144·nO + 153·q + 5038`, see its docstring).

`Cprep` is the cost of `prepStartSpkClampedE (onlineClampedBudget b) qStart (.fst (.fst .v0)) (.snd .v0)`
in any context whose head is the `(σH, sid)` pair (the cost does not depend on the tail `Γ₀`). -/
theorem redsHalted_kindRed_handle_cost_ge_prepFin {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst : ℕ) {Γ₀ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} :
    (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) (onlineClampedBudget b) qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ₀)
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost +
      finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart ≤
      (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b
        qStart qDR qInst).kindRed.handle.cost := by
  refine le_trans ?_ (le_caseSum_left _ _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_left _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (Nat.add_le_add_left (le_bind_right _ _) _)
  refine le_trans ?_ (Nat.add_le_add_left (le_ite_then _ _ _) _)
  refine le_trans ?_ (Nat.add_le_add_left (le_bind_right _ _) _)
  refine le_trans ?_ (Nat.add_le_add_left (le_bind_right _ _) _)
  refine Nat.add_le_add (le_of_eq (prepStartSpkClampedE_cost_ctx _ _)) ?_
  exact le_trans (Nat.le_add_left _ _)
    (le_of_eq (finishStartSpkHaltedClampedC_cost_act_eq (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (onlineClampedBudget b) qStart _ _ _ _ _ _).symm)

end Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin
