/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping

/-!
# Deliver-Arm Lower Bound on the Halted Handshake Handler Cost

Proves that the static cost of the `kindRed.handle` program of `redsHalted` is at least
`346 * qInst + 4275000`. The descent follows the local-SM receive-tail `deliver` arm into
`haltedDrDlArmC`, where `findRevHonestWireIdxAtomicE` (`≥ 92` per entry), `runLiftedDlCore` and
`kemOnDeliverPostAtomicE` (whose `listNthOptB` walk is `≥ 20` per entry) are bound in sequence.
Inside `drDlArmC`, the `e2eInTransitE` scrutinee (`≥ 82` per entry) is summed with the `some` arm,
which binds `drReceiveC` (`≥ 4275000`) before `e2eChallContainsE` (`≥ 34` per entry) and
`e2eAcceptE` (`≥ 118` per entry). All walks are bounded by `qInst`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl

open _root_.ReductionDsl (Ty Ops Var Expr Comp Iface Env bits iterM)
open CryptoGames.LibsignalSession (Crypto ShaCompress PublicKey)
open CryptoVerification.E2E.Costed (B U8 U32 U64 BV256 E2EPureOp e2eSig e2eOps spqrPrevEntryT spqrDirT spqrChainT)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp eval_e2ePureOp cost_e2ePureOp)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (spqrChainNextKeyC cost_spqrChainNextKeyC)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrDirKeyFwdComp spqrDirKeyComp spqrChainRecvKeyComp)
open CryptoVerification.E2E.Costed (E2ECryptoOp GhostStT)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp cost_e2eCryptoOp)

open CryptoGames.SM (posTy posSender posEpoch posIdx posEq boolEq pGet pSet maxAccGet maxAccSet
  maxN leN)
open CryptoVerification.E2E.Costed (PlainT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eInTransitE e2eChallContainsE
  e2eAcceptE e2eDeleteE e2eGsMk e2eRecPos e2eRecCt e2eGsSt e2eGsB e2eGsWin e2eGsEpoch e2eGsIdx
  e2eGsTL e2eGsTrans e2eGsChall e2eGsComp e2eGsMaxAcc e2eGsLeaks e2eGsCorrs cost_bytesEqE
  smRRecvE cost_smRRecvE recvResultAccE cost_recvResultAccE)
open _root_.ReductionDsl (atomicSig AtomicPureOp recvResultT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed
  honestWireEntryT kemTrackT findRevHonestWireIdxE kemOnDeliverPostE stepKemFailDeliverE
  listNthOptB boolEqE)

private theorem lb_keyAdv {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entries0 : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    1300000 ≤ (spqrKeyAdvanceComp I ctr0 next0 entries0 atIdx maxOoo).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  simp only [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, Comp.cost,
    cost_spqrChainNextKeyC, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hp32,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb32]
  omega

private theorem lb_gc {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (curKey maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    2000000 ≤ (spqrPrevGcExpr entries curKey maxOoo trimSize).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb4201 : bits 4201 = 13 := by decide
  simp only [spqrPrevGcExpr, spqrPrevGcFuelExpr, Expr.cost, cost_e2ePureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb4201]
  omega

private theorem lb_fwd {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (B 32))
    (entriesInit : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    3300000 ≤ (spqrDirKeyFwdComp I ctr0 next0 entriesInit atIdx maxOoo trimSize).cost := by
  let argsT : Ty (e2eSig ℓ) :=
    .prod (.prod U32 (B 32)) (.prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)))
  let advT : Ty (e2eSig ℓ) := .prod U32 (.prod (B 32) (.list spqrPrevEntryT))
  let Γ0 : List (Ty (e2eSig ℓ)) := argsT :: Γ
  let Γ2 : List (Ty (e2eSig ℓ)) := advT :: .opt advT :: Γ0
  have hcAdv := lb_keyAdv (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ0) I
    (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0))))
  have hcGc := lb_gc (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ2)
    (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
  have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
  dsimp only [Γ0, Γ2, argsT, advT] at hcAdv hcGc
  simp only [Expr.v0, Expr.v2] at hcAdv hcGc
  simp only [spqrDirKeyFwdComp, Comp.cost, cost_spqrChainNextKeyC, Expr.cost, cost_e2ePureOp,
    E2EPureOp.cost, hp35, List.length_nil, Expr.v0, Expr.v1, Expr.v2]
  omega

section Generic

variable {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀} {ι : Type}
  {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀}
private theorem le_bind_left {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : c.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega
private theorem le_bind_right {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : k.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega
private theorem le_ite_right {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O₀ Γ .bool)
    (c d : Comp O₀ I₀ Γ t) : d.cost ≤ (Comp.ite b c d).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseOpt_some {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ (.opt t))
    (n : Comp O₀ I₀ Γ u) (s : Comp O₀ I₀ (t :: Γ) u) : s.cost ≤ (Comp.caseOpt e n s).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseSum_left {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    l.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseSum_right {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    r.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega
end Generic

private theorem lb_dirKey {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (recvDir : Expr (e2eOps ℓ P C K decT encT) Γ spqrDirT)
    (atIdx maxJump maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    3300000 ≤ (spqrDirKeyComp I recvDir atIdx maxJump maxOoo trimSize).cost := by
  unfold spqrDirKeyComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  exact lb_fwd _ _ _ _ _ _ _

private theorem lb_chainRecvKey {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ch : Expr (e2eOps ℓ P C K decT encT) Γ spqrChainT)
    (epoch : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (index : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    3300000 ≤ (spqrChainRecvKeyComp I ch epoch index).cost := by
  unfold spqrChainRecvKeyComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  exact lb_dirKey _ _ _ _ _ _

open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRunRecvChainComp) in
open CryptoVerification.E2E.Costed (spqrVnT spqrStatePartsT) in
private theorem lb_runRecvChain {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (vn? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrVnT))
    (ch? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt spqrChainT))
    (epSec? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (.prod U64 BV256)))
    (msgEpoch : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (msgIdx : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    3300000 ≤ (spqrRunRecvChainComp I vn? ch? epSec? msgEpoch msgIdx).cost := by
  unfold spqrRunRecvChainComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  exact lb_chainRecvKey _ _ _ _

open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvV1BodyComp) in
open CryptoVerification.E2E.Costed (spqrVnT spqrStatePartsT) in
private theorem lb_v1Body {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (stateParts : Expr (e2eOps ℓ P C K decT encT) Γ spqrStatePartsT)
    (msgEp : Expr (e2eOps ℓ P C K decT encT) Γ U64)
    (msgIdx : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (msgRem : Expr (e2eOps ℓ P C K decT encT) Γ (B 32)) :
    3300000 ≤ (spqrRecvV1BodyComp I stateParts msgEp msgIdx msgRem).cost := by
  unfold spqrRecvV1BodyComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_left _ _)
  exact lb_runRecvChain _ _ _ _ _ _

open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp) in
private theorem lb_spqrRecv {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod (B 32) (B 32))) :
    3300000 ≤ (spqrRecvComp I e).cost := by
  unfold spqrRecvComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  exact lb_v1Body _ _ _ _ _

private theorem le_bind_sum {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀} {ι : Type}
  {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O₀ I₀ Γ t)
    (k : Comp O₀ I₀ (t :: Γ) u) : c.cost + k.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC) in
private theorem lb_adv {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ckInit : Expr (e2eOps ℓ P C K decT encT) Γ (.prod BV256 U32))
    (mksInit : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod BV256 U32)))
    (targetCtr : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    975000 ≤ (advanceSingleChainC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I ckInit mksInit targetCtr).cost := by
  simp only [advanceSingleChainC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    cost_e2ePureOp, cost_e2eCryptoOp, E2EPureOp.cost, E2ECryptoOp.cost]
  have hb : bits 2000 = 11 := by decide
  rw [hb]
  omega

open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC drRecvConsumeC) in
private theorem lb_drReceive {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ (.prod GhostStT (.prod (B 32) BV256))) :
    4275000 ≤ (drReceiveC (Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT)
      I e).cost := by
  unfold drReceiveC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  show 975000 + 3300000 ≤ _
  refine Nat.add_le_add ?_ ?_
  · unfold drRecvConsumeC
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_ite_right _ _ _)
    refine le_trans ?_ (le_ite_right _ _ _)
    refine le_trans ?_ (le_bind_left _ _)
    exact lb_adv _ _ _ _
  · refine le_trans ?_ (le_caseOpt_some _ _ _)
    refine le_trans ?_ (le_bind_left _ _)
    exact lb_spqrRecv _ _

section DlGeneric

variable {S₀ : _root_.ReductionDsl.Sig} {O₀ : _root_.ReductionDsl.Ops S₀} {ι : Type}
  {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀}
private theorem le_ret {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O₀ Γ t) :
    e.cost ≤ (Comp.ret (I := I₀) e).cost := by
  simp only [Comp.cost]; omega
private theorem le_caseOpt_sum {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ (.opt t))
    (n : Comp O₀ I₀ Γ u) (s : Comp O₀ I₀ (t :: Γ) u) :
    e.cost + s.cost ≤ (Comp.caseOpt e n s).cost := by
  simp only [Comp.cost]; omega
private theorem le_eLetE_body {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ t)
    (b : Expr O₀ (t :: Γ) u) : b.cost ≤ (Expr.letE e b).cost := by
  simp only [Expr.cost]; omega
private theorem le_eCaseOpt_scr {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ (.opt t))
    (n : Expr O₀ Γ u) (s : Expr O₀ (t :: Γ) u) : e.cost ≤ (Expr.caseOpt e n s).cost := by
  simp only [Expr.cost]; omega
private theorem le_eCaseOpt_some {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O₀ Γ (.opt t))
    (n : Expr O₀ Γ u) (s : Expr O₀ (t :: Γ) u) : s.cost ≤ (Expr.caseOpt e n s).cost := by
  simp only [Expr.cost]; omega
private theorem le_eCaseSum_right {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O₀ Γ (.sum t u))
    (l : Expr O₀ (t :: Γ) v) (r : Expr O₀ (u :: Γ) v) : r.cost ≤ (Expr.caseSum e l r).cost := by
  simp only [Expr.cost]; omega

private theorem le_ePair_left {Γ : List (Ty S₀)} {t u : Ty S₀} (a : Expr O₀ Γ t)
    (b : Expr O₀ Γ u) : a.cost ≤ (Expr.pair a b).cost := by
  simp only [Expr.cost]; omega
private theorem le_ePair_right {Γ : List (Ty S₀)} {t u : Ty S₀} (a : Expr O₀ Γ t)
    (b : Expr O₀ Γ u) : b.cost ≤ (Expr.pair a b).cost := by
  simp only [Expr.cost]; omega

end DlGeneric

section DlWalks

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem lb_inTransit {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (s : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (qParty : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (c : Expr (e2eOps ℓ P C K decT encT) Γ (B 32)) :
    82 * q ≤ (e2eInTransitE q s qParty c).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  simp only [e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq, cost_bytesEqE,
    Expr.cost, Expr.v0, Expr.v1, hm34]
  omega

private theorem lb_chall {O' : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy) :
    34 * q ≤ (e2eChallContainsE q s pos).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  simp only [e2eChallContainsE, e2eGsChall, posEq, posSender, posEpoch, posIdx, boolEq, Expr.cost,
    Expr.v0, Expr.v1, hm34]
  omega

private theorem lb_accept {O' : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool) (st' : Expr O' Γ GhostStT)
    (pos : Expr O' Γ posTy) :
    118 * q ≤ (e2eAcceptE q s p st' pos).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  have hm31 : max (1 + 1 + 1) 1 = 3 := rfl
  simp only [e2eAcceptE, e2eDeleteE, e2eGsMk, e2eRecPos, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
    e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    posEq, posSender, posEpoch, posIdx, boolEq, pSet, pGet, maxAccSet, maxAccGet, maxN, leN,
    Expr.cost, Expr.v0, Expr.v1, Expr.v2, hm34, hm31]
  omega

private theorem lb_accRet {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (t' i' : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (m' : Expr (e2eOps ℓ P C K decT encT) Γ PlainT)
    (gs4 : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (p4 : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (st' : Expr (e2eOps ℓ P C K decT encT) Γ GhostStT)
    (rPos : Expr (e2eOps ℓ P C K decT encT) Γ posTy) :
    152 * q ≤ (Comp.ret (I := I)
      (.pair (smRRecvE (stT := GhostStT)
          (.some (recvResultAccE t' i' (.ite (e2eChallContainsE q gs4 rPos) .none (.some m')))))
        (e2eAcceptE q gs4 p4 st' rPos))).cost := by
  have h1 := lb_chall q gs4 rPos
  have h2 := lb_accept q gs4 p4 st' rPos
  simp only [Comp.cost, Expr.cost, cost_smRRecvE, cost_recvResultAccE]
  omega

end DlWalks

section DlTrack

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem} {O : Ops (atomicSig ℓ Pt)}

private theorem lb_findRevG (emb : KemTrackOpEmbed ℓ Pt C K O) (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (hwE : Expr O Γ (.list (honestWireEntryT ℓ Pt)))
    (qBE : Expr O Γ .bool) (wE : Expr O Γ (_root_.ReductionDsl.B 32)) :
    92 * L ≤ (findRevHonestWireIdxE emb L hwE qBE wE).cost := by
  simp [findRevHonestWireIdxE, boolEqE, emb.cost_pureE, AtomicPureOp.cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem lb_listNth (L : ℕ) {t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (xsE : Expr O Γ (.list t)) (jE : Expr O Γ .nat) :
    20 * L ≤ (listNthOptB L xsE jE).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  simp [listNthOptB, Expr.cost, Expr.v0, Expr.v1, Expr.v2, hb0, hb1]
  omega

private theorem lb_postG (emb : KemTrackOpEmbed ℓ Pt C K O) (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qBE : Expr O Γ .bool) (jOptE : Expr O Γ (.opt .nat))
    (rrOptE : Expr O Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr O Γ (kemTrackT ℓ Pt)) :
    20 * L ≤ (kemOnDeliverPostE emb L qBE jOptE rrOptE trE).cost := by
  unfold kemOnDeliverPostE
  refine le_trans ?_ (le_eLetE_body _ _)
  refine le_trans ?_ (le_eCaseOpt_some _ _ _)
  refine le_trans ?_ (le_eCaseSum_right _ _ _)
  refine le_trans ?_ (le_eCaseOpt_some _ _ _)
  unfold stepKemFailDeliverE
  refine le_trans ?_ (le_eLetE_body _ _)
  refine le_trans ?_ (le_eCaseOpt_scr _ _ _)
  exact lb_listNth _ _ _

end DlTrack

open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC) in
private theorem lb_drDlArmDl {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (coins : _) (q : ℕ) {Γ : List (Ty (e2eSig ℓ))} (gsE dlArg) :
    234 * q + 4275000 ≤
      (drDlArmC (Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT)
        (I := I) coins q (Γ := Γ) gsE dlArg).cost := by
  unfold drDlArmC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_caseOpt_sum _ _ _)
  refine le_trans (le_of_eq (by omega : 234 * q + 4275000 = 82 * q + (4275000 + 152 * q))) ?_
  refine Nat.add_le_add (lb_inTransit _ _ _ _) ?_
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  refine Nat.add_le_add (lb_drReceive _ _) ?_
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  exact lb_accRet _ _ _ _ _ _ _ _

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (haltedDrDlArmC runLiftedDlCore
  dlCoreUnlifted) in
private theorem lb_haltedDlDl {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q : ℕ)
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} (gsE shE dlArgE) :
    346 * q + 4275000 ≤ (haltedDrDlArmC (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I hsmp q (Γ := Γ) gsE shE dlArgE).cost := by
  unfold haltedDrDlArmC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  refine le_trans
    (le_of_eq (by omega : 346 * q + 4275000 = 92 * q + (234 * q + 4275000 + 20 * q))) ?_
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (le_ret _)
    exact lb_findRevG _ _ _ _ _
  refine le_trans ?_ (le_bind_sum _ _)
  refine Nat.add_le_add ?_ ?_
  · unfold runLiftedDlCore
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_cost,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp_cost]
    unfold dlCoreUnlifted
    exact lb_drDlArmDl _ _ _ _
  · refine le_trans ?_ (le_ret _)
    refine le_trans ?_ (le_ePair_right _ _)
    refine le_trans ?_ (le_ePair_right _ _)
    refine le_trans ?_ (le_ePair_left _ _)
    exact lb_postG _ _ _ _ _ _

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (haltedDrRecvTailC) in
private theorem lb_recvTailDl {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} (gsE shE tailE) :
    346 * q + 4275000 ≤ (haltedDrRecvTailC (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) I hsmp q qep (Γ := Γ) gsE shE tailE).cost := by
  unfold haltedDrRecvTailC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseSum_left _ _ _)
  exact lb_haltedDlDl _ _ _ _ _ _

private theorem lb_stepGenDl {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} (σHE idxE sqE) :
    346 * qInst + 4275000 ≤
      (HaltedDrSessionSim.haltedStepLocalSmGenC (S := S)
        (CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b qStart
        qInst qep (Γ := Γ) σHE idxE sqE).cost := by
  unfold HaltedDrSessionSim.haltedStepLocalSmGenC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  exact lb_recvTailDl _ _ _ _ _ _ _

/-- Deliver-arm lower bound on the halted handshake handler cost: the Dl arm's `qInst`-bounded
walks (`findRevHonestWireIdx` 92, `e2eInTransit` 82, `e2eChallContains` 34, `e2eAccept` 118 and
`listNthOptB` inside `kemOnDeliverPost` 20 per entry) all sit on the summed bind path with
`drReceiveC` (`≥ 4275000`). -/
theorem redsHalted_kindRed_handle_cost_ge_dl {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst : ℕ) :
    346 * qInst + 4275000 ≤
      (CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR
        qInst).kindRed.handle.cost := by
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_left _ _)
  exact lb_stepGenDl _ _ _ _ _ _ _ _ _


/-! ### Joint form: shared Dr prep prefix plus the Dl arm (HC-LB) -/

private theorem lb_stepGenDl_prep {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (_root_.ReductionDsl.atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} (σHE idxE sqE) :
    (HaltedDrSessionSimDispatch.prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total).cost +
      (346 * qInst + 4275000) ≤
      (HaltedDrSessionSim.haltedStepLocalSmGenC (S := S)
        (CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b qStart
        qInst qep (Γ := Γ) σHE idxE sqE).cost := by
  unfold HaltedDrSessionSim.haltedStepLocalSmGenC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (le_ret _)
    simp only [CompositionHaltedReds.haltedDrStepOps, HaltedDrSessionSim.mkHaltedDrStepOps,
      HaltedDrSessionSimAux.appLiftE_cost]
    omega
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  exact lb_recvTailDl _ _ _ _ _ _ _

/-- **Joint Dr-prefix + Dl-arm lower bound** on the halted handshake handler cost: the shared Dr
prep prefix `prepLocalSmE2EE nInst m m` (run before the Tr/Ch/Rt split, `m = min q_on q_total`)
and the Dl arm's `346 * qInst + 4275000` sit on the same summed bind path of
`haltedStepLocalSmGenC`. -/
theorem redsHalted_kindRed_handle_cost_ge_dl_prep {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst : ℕ) :
    (HaltedDrSessionSimDispatch.prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)
        (min qStart (min (PrefixRedHaltedByKind.onlineClampedBudget b).q_total S.N_send_tot))
        (PrefixRedHaltedByKind.onlineClampedBudget b).q_total
        (PrefixRedHaltedByKind.onlineClampedBudget b).q_total).cost +
      (346 * qInst + 4275000) ≤
      (CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR
        qInst).kindRed.handle.cost := by
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_left _ _)
  exact lb_stepGenDl_prep _ _ _ _ _ _ _ _ _

end Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl
