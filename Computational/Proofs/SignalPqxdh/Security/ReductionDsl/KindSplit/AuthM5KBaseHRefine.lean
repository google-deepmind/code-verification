/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmul -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimUnderPhi -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# Refinement and Shadow-Invariant Lemmas for `AuthM5KBaseH`

Establishes both query-side (`Emul pow8Q`) and advantage-side (`primElim0 P` / `primElimL X P`)
refinements for all five hoisted Audit M5 building blocks in `AuthM5KBaseH`:

* `prepareAuthM5SendHC_crel` / `prepareAuthM5SendHC_celim` (`*_emul`, `*_elim`)
* `finishAuthM5SendNoPHC_elim` / `finishAuthM5SendNoPHC_emul`
* `finishNonIdealSendHC_elim` / `finishNonIdealSendHC_emul`
* `finishUnifSendHC_elim` / `finishUnifSendHC_emul`
* `prepareAuthM5RecvHC_crelP` / `prepareAuthM5RecvHC_celimP` (`*_emul`, `*_elim`)

Plus generic `AuthShadowWrapH` elimination-lifting combinators (`shadowArmC_elim_lift`,
`shadowFstC_elim_lift`, `shadowInitC_elim_lift`, `shadowBindC_elim_lift`,
`shadowBind2C_elim_lift`), `simulateQ_primElimL_liftPrimComp`, and `m5IdealS`-preservation lemmas
for all non-send M5 building blocks, reused across all six hoisted M5 reductions (`ckSend`,
`mkSend`, `ckRecv`, `mkRecv`, `cpa`, `int`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup PrimBaseSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface ChallengerOracle B PTag)
open _root_.ReductionDsl (Sig Ops Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bind_congr_support)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedVal projVal compRename compRename_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV findMV queryPrim liftPrimComp eval_liftPrimComp
  idealAuthSessionTy idealShadowTy msgKeysTy authStateTy authHybridStateTy sendQTy recvQTy
  recvFinishTagTy ahsBase ahsIdealSessions ahsUpd ahsMk
  peIkAPk pkbIkB pkbSpkB pkbOpkB? pkbPqspkB optSnd iasMk
  matchIdealHC matchIdealAuthHandshakeC)
open _root_.Computational.Proofs.ReductionDsl.QueryEmul (
  Emul CRel CElim CRelP CElimP Env.get_succ Env.get_zero)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (pow8Q)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine (
  findHonest_emul findHonest_elim koskBundleOk_crel koskBundleOk_celim
  resolveSigPk_emul resolveSigPk_elim
  checkBundleProvenanceExact_crel checkBundleProvenanceExact_celim
  checkBundleSpkHonIdeal_crel checkBundleSpkHonIdeal_celim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  p8e ShEmulInv ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  scanSeg_emul scanSeg_elim ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (
  pow8_elim' skipOnly_pow8' opkP8_elim optSnd_eval eh_bindL_opk shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primVal primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  swapShadowRen skipShadowRen shPreRen shPostRen
  shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Hyb m5Upd m5SetBase authM5AtomicTy authM5ShadowStTy
  preparedM5SendTy pmsSid pmsUEntry pmsFlags pmsIsIdeal pmsBundle pmsKeys7
  pmsEkAPk pmsKemCt pmsEphAPk pmsDrKey pmsRkCk pmsRk1 pmsCk1_0 pmsMsgPlain
  m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC preparedM5RecvTy prepareAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)

/-- Unfold the `AuthPrf` binder-style wrappers to raw `Comp` constructors. -/
local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-! ## Section 1: Ideal-Session Projections and `primElimL` Transfer -/

/-- The raw ideal-session list stored in `mst : authM5StateTy.denote`. -/
@[expose, reducible] def m5IdealS (m : authM5StateTy.denote) :
    List idealAuthSessionTy.denote :=
  m.1.2.2.2

/-- The raw ideal-session list stored in an atomic `authM5AtomicTy.denote`. -/
@[expose, reducible] def m5AtomicIdealS (m : authM5AtomicTy.denote) :
    List idealAuthSessionTy.denote :=
  m5IdealS (projVal authM5StateTy m)

/-- The raw ideal-session list stored in `authM5ShadowStTy.denote`. -/
@[expose, reducible] def m5ShadowIdealS (ms : authM5ShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5AtomicIdealS ms.1

private theorem embedPrim_query_bind' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : PrimBaseSpec.Domain) (k : PrimBaseSpec.Range q → OracleComp PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (liftM (OracleSpec.query q) >>= k) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (k u)) := rfl

/-- `primElimL` commutes with `FgGapDh.embedPrim`, reducing challenger-lifted eliminations to
    `primElim0`. -/
theorem simulateQ_primElimL_embedPrim {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (oa : OracleComp PrimBaseSpec α) :
    simulateQ (primElimL X P) (_root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := X) oa) =
      _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := X) (simulateQ (primElim0 P) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [embedPrim_query_bind']
    rcases t with n | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL, primElim0, ih]
      rfl
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL, primElim0, pure_bind, ih]

/-- `primElimL` on `liftPrimComp` reduces directly to `primElim0` on the underlying computation. -/
theorem simulateQ_primElimL_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (P : Primitives) (c : Comp pqxdhOps pqPrimIface Γ t) (env : Env Γ) :
    simulateQ (primElimL C.spec P) ((liftPrimComp (C := C) c).eval env) =
      _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := C.spec)
        (simulateQ (primElim0 P) (c.eval env)) := by
  rw [eval_liftPrimComp, simulateQ_primElimL_embedPrim]

/-! ## Section 2: `prepareAuthM5SendHC` Refinement -/

section PrepareSend
attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encKEM
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq

theorem prepareAuthM5SendHC_crel (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q
      (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x)
      (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5SendHC prepareAuthM5SendKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | with_reducible exact CRel.refl _
    | exact CRel.atom fun ρ => findHonest_emul S K_on _ _ ρ
    | exact koskBundleOk_crel S K_on _ _
    | exact CRel.atom fun ρ => resolveSigPk_emul S K_on _ _ ρ
    | exact checkBundleProvenanceExact_crel S K_on _ _
    | exact checkBundleSpkHonIdeal_crel S K_on _ _
    | apply CRel.bind
    | apply CRel.ite
    | apply CRel.caseOpt)

theorem prepareAuthM5SendHC_celim (P : Primitives) (checkAuth : Bool) (S : Setup)
    (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P)
      (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x)
      (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5SendHC prepareAuthM5SendKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | with_reducible exact CElim.refl _
    | with_reducible exact CElim.atom fun ρ => findHonest_elim S K_on P _ _ ρ
    | with_reducible exact koskBundleOk_celim S K_on P _ _
    | with_reducible exact CElim.atom fun ρ => resolveSigPk_elim S K_on P _ _ ρ
    | with_reducible exact checkBundleProvenanceExact_celim S K_on P _ _
    | with_reducible exact checkBundleSpkHonIdeal_celim S K_on P _ _
    | apply CElim.bind
    | apply CElim.ite
    | apply CElim.caseOpt)

end PrepareSend

theorem prepareAuthM5SendHC_emul (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    Emul pow8Q (· = ·)
      ((prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env)
      ((prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env) :=
  (prepareAuthM5SendHC_crel checkAuth S K_on K_ro opk idealFreshAead mst x).eval env

theorem prepareAuthM5SendHC_elim (P : Primitives) (checkAuth : Bool) (S : Setup)
    (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    simulateQ (primElim0 P)
      ((prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env) =
    simulateQ (primElim0 P)
      ((prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env) :=
  (prepareAuthM5SendHC_celim P checkAuth S K_on K_ro opk idealFreshAead mst x).eval env

/-! ## Section 3: `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`, and `finishUnifSendHC` -/

section FinishSend

private theorem m5IdealS_finishAuthM5SendNoPE {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) (env : Env Γ) :
    m5IdealS ((finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env).2 =
      if (pmsIsIdeal p).eval env then
        (iasMk (pmsSid p) (peIkAPk (pmsUEntry p)) (pkbIkB (pmsBundle p)) (pkbSpkB (pmsBundle p))
          (optSnd (pkbOpkB? (pmsBundle p))) (pmsEkAPk p) (pkbPqspkB (pmsBundle p)) (pmsKemCt p)
          (pmsEphAPk p) spqrSalt? pqMsg ad aeadCt msgPlain (pmsDrKey p) (pmsRk1 p) (pmsCk1_0 p)
          mkSeed ck1_1 mk).eval env :: m5IdealS (mst.eval env)
      else
        m5IdealS (mst.eval env) := by
  simp only [m5IdealS, finishAuthM5SendNoPE, m5Hyb, m5Upd, ahsUpd, ahsMk, ahsIdealSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    pmsSid, pmsUEntry, pmsFlags, pmsIsIdeal, pmsBundle, pmsKeys7, pmsEkAPk, pmsKemCt, pmsEphAPk,
    pmsDrKey, pmsRkCk, pmsRk1, pmsCk1_0,
    peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, optSnd_eval, iasMk,
    v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]

private abbrev finishArgsTupTy : PT :=
  .prod preparedM5SendTy (.prod authM5StateTy (.prod idealShadowTy (.prod (B 32) (.prod (B 32)
    (.prod (.opt (B 32)) (.prod (B authMaxWireLen) (.prod msgKeysTy (.prod (B 8318)
      (.prod (B authMaxWireLen) (B authMaxMsgLen))))))))))

private theorem finishAuthM5SendNoPE_eval_unpack {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) (env : Env Γ) :
    (finishAuthM5SendNoPE
        (Γ := B authMaxMsgLen :: B authMaxWireLen :: B 8318 :: msgKeysTy :: B authMaxWireLen ::
          .opt (B 32) :: B 32 :: B 32 :: idealShadowTy :: authM5StateTy :: preparedM5SendTy ::
          finishArgsTupTy :: Γ)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))
        (.var (.succ (.succ .zero)))
        (.var (.succ .zero))
        (.var .zero)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))).eval
      (.cons (msgPlain.eval env) (.cons (aeadCt.eval env) (.cons (ad.eval env)
        (.cons (mk.eval env) (.cons (pqMsg.eval env) (.cons (spqrSalt?.eval env)
          (.cons (ck1_1.eval env) (.cons (mkSeed.eval env) (.cons (sh.eval env)
            (.cons (mst.eval env) (.cons (p.eval env)
              (.cons (t := finishArgsTupTy)
                (p.eval env, mst.eval env, sh.eval env, mkSeed.eval env, ck1_1.eval env,
                  spqrSalt?.eval env, pqMsg.eval env, mk.eval env, ad.eval env, aeadCt.eval env,
                  msgPlain.eval env) env)))))))))))) =
      (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env := by
  simp only [finishAuthM5SendNoPE, m5Hyb, m5Upd, ahsUpd, ahsMk, ahsBase, ahsIdealSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pmMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.seMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedSendSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedKyberTriples,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentNoOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdNoOPKEvents,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asAdvKeys,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optFst,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5Irc,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5Mkc,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsPeer?,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsM01,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsSpkHon,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsOpkHon,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsPqspkHon,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsEkASk,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsEphASk,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsIsFresh,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsSs,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRoCache,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRootRoCache,
    pmsSid, pmsUEntry, pmsFlags, pmsIsIdeal, pmsBundle, pmsKeys7, pmsEkAPk, pmsKemCt, pmsEphAPk,
    pmsDrKey, pmsRkCk, pmsRk1, pmsCk1_0,
    peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, optSnd_eval, iasMk,
    v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]

attribute [local irreducible] finishAuthM5SendNoPE

theorem finishAuthM5SendNoPHC_elim (P : Primitives) {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) (env : Env Γ)
    (hSh : ShElimInv P (sh.eval env) (m5IdealS (mst.eval env))) :
    simulateQ (primElim0 P)
      ((finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).eval env) =
      let rsm := (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env
      pure (rsm, shOf P (m5IdealS rsm.2)) := by
  have hId := m5IdealS_finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst env
  have hShEq : sh.eval env = shOf P (m5IdealS (mst.eval env)) := hSh
  unfold finishAuthM5SendNoPHC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind, v, Expr.eval, ext_step_wk, ext_refl_wk,
    get_cons_zero, get_cons_succ]
  cases hB : (p.eval env).2.2.2.1.2.1
  · simp only [Expr.eval, hB, Bool.false_eq_true, ↓reduceIte] at hId
    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, hId, ← hShEq]
    rw [finishAuthM5SendNoPE_eval_unpack p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh env]
  · simp only [Expr.eval, hB, ↓reduceIte] at hId
    simp only [↓reduceIte, simulateQ_bind]
    rw [pow8_elim', pure_bind, pow8_elim', pure_bind]
    cases hO : (pkbOpkB? (pmsBundle p)).eval env with
    | none =>
      have hO' : (p.eval env).2.2.2.2.1.2.2.2.2.1 = none := by
        simpa only [pkbOpkB?, pmsBundle, Expr.eval] using hO
      rw [finishAuthM5SendNoPE_eval_unpack p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh env]
      simp only [hO', simulateQ_pure, pure_bind, hId, shOf, List.map_cons, hShEq,
        p8e, optSnd_eval, pmsUEntry, pmsBundle, peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB,
        Expr.eval, get_cons_succ, get_cons_zero, Option.map_none]
    | some o =>
      have hO' : (p.eval env).2.2.2.2.1.2.2.2.2.1 = some o := by
        simpa only [pkbOpkB?, pmsBundle, Expr.eval] using hO
      simp only [hO', pkbOpkB?, Expr.eval, get_cons_succ, get_cons_zero, simulateQ_bind]
      rw [pow8_elim', pure_bind]
      rw [finishAuthM5SendNoPE_eval_unpack p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh env]
      simp only [simulateQ_pure, pure_bind, hId, shOf, List.map_cons, hShEq,
        p8e, optSnd_eval, pmsUEntry, pmsBundle, peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB,
        Expr.eval, get_cons_succ, get_cons_zero, hO', Option.map_some]

theorem finishAuthM5SendNoPHC_emul {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) (env : Env Γ)
    (hSh : ShEmulInv (sh.eval env) (m5IdealS (mst.eval env))) :
    Emul pow8Q (fun a b => a.1 = b ∧ ShEmulInv a.2 (m5IdealS b.2))
      ((finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).eval env)
      (pure ((finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env)) := by
  have hId := m5IdealS_finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst env
  unfold finishAuthM5SendNoPHC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind, v, Expr.eval, ext_step_wk, ext_refl_wk,
    get_cons_zero, get_cons_succ]
  cases hB : (p.eval env).2.2.2.1.2.1
  · simp only [Expr.eval, hB, Bool.false_eq_true, ↓reduceIte] at hId
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Emul.pure ⟨finishAuthM5SendNoPE_eval_unpack p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt
      msgPlain mst sh env, hId ▸ hSh⟩
  · simp only [Expr.eval, hB, ↓reduceIte] at hId
    simp only [↓reduceIte]
    refine Emul.left_bind (skipOnly_pow8' _ _) fun pIk => ?_
    refine Emul.left_bind (skipOnly_pow8' _ _) fun pSpk => ?_
    cases hO : (pkbOpkB? (pmsBundle p)).eval env with
    | none =>
      have hO' : (p.eval env).2.2.2.2.1.2.2.2.2.1 = none := by
        simpa only [pkbOpkB?, pmsBundle, Expr.eval] using hO
      simp only [hO', pkbOpkB?, Expr.eval, get_cons_succ, get_cons_zero, pure_bind]
      refine Emul.pure ⟨finishAuthM5SendNoPE_eval_unpack p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt
        msgPlain mst sh env, ?_⟩
      rw [hId]
      refine List.Forall₂.cons ⟨?_, ?_⟩ hSh
      · simp only [optSnd_eval, pmsUEntry, pmsBundle, peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?,
          pkbPqspkB, Expr.eval, get_cons_succ, get_cons_zero, hO', Option.map_none]
      · simp only [optSnd_eval, pkbOpkB?, pmsBundle, Expr.eval, hO', Option.map_none,
          Option.isSome_none]
    | some o =>
      have hO' : (p.eval env).2.2.2.2.1.2.2.2.2.1 = some o := by
        simpa only [pkbOpkB?, pmsBundle, Expr.eval] using hO
      simp only [hO', pkbOpkB?, Expr.eval, get_cons_succ, get_cons_zero, bind_assoc]
      refine Emul.left_bind (skipOnly_pow8' _ _) fun pOpk => ?_
      simp only [pure_bind]
      refine Emul.pure ⟨finishAuthM5SendNoPE_eval_unpack p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt
        msgPlain mst sh env, ?_⟩
      rw [hId]
      refine List.Forall₂.cons ⟨?_, ?_⟩ hSh
      · simp only [optSnd_eval, pmsUEntry, pmsBundle, peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?,
          pkbPqspkB, Expr.eval, get_cons_succ, get_cons_zero, hO', Option.map_some]
      · simp only [optSnd_eval, pkbOpkB?, pmsBundle, Expr.eval, hO', Option.map_some,
          Option.isSome_some]

end FinishSend

theorem m5IdealS_m5PersistPreparedSendE {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) (env : Env Γ) :
    m5IdealS ((m5PersistPreparedSendE mst p).eval env) = m5IdealS (mst.eval env) := rfl

theorem finishNonIdealSendHC_elim (P : Primitives) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShElimInv P ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P) ((finishNonIdealSendHC p mst sh (Δ := Δ)).eval env) =
      (fun rsm => (rsm, shOf P (m5IdealS rsm.2))) <$>
        simulateQ (primElim0 P) ((finishNonIdealSendKC p mst (Δ := Δ)).eval env) := by
  unfold finishNonIdealSendHC finishNonIdealSendKC
  unfold_vhelpers
  simp only [Comp.eval, simulateQ_bind, map_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun _ => ?_
  refine bind_congr fun sp? => ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    simp only [simulateQ_pure, map_pure]
    exact congrArg pure (Prod.ext rfl (by simpa only [ShElimInv, shOf,
      m5IdealS_m5PersistPreparedSendE, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero] using hSh))
  | some sp =>
    simp only [pure_bind, simulateQ_bind, map_bind]
    refine bind_congr fun _ => ?_
    refine bind_congr fun _ => ?_
    rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [simulateQ_pure, map_pure]

theorem finishNonIdealSendHC_emul {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShEmulInv ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    Emul pow8Q (fun a b => a.1 = b ∧ ShEmulInv a.2 (m5IdealS b.2))
      ((finishNonIdealSendHC p mst sh (Δ := Δ)).eval env)
      ((finishNonIdealSendKC p mst (Δ := Δ)).eval env) := by
  unfold finishNonIdealSendHC finishNonIdealSendKC
  unfold_vhelpers
  simp only [Comp.eval]
  refine (Emul.rfl' _).bind fun _ _ h1 => h1 ▸ ?_
  refine (Emul.rfl' _).bind fun _ _ h2 => h2 ▸ ?_
  refine (Emul.rfl' _).bind fun sp? _ h3 => h3 ▸ ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    exact Emul.pure ⟨rfl, by simpa only [m5IdealS_m5PersistPreparedSendE,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh⟩
  | some sp =>
    simp only [pure_bind]
    refine (Emul.rfl' _).bind fun _ _ h4 => h4 ▸ ?_
    refine (Emul.rfl' _).bind fun _ _ h5 => h5 ▸ ?_
    exact finishAuthM5SendNoPHC_emul _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)

theorem finishUnifSendHC_elim (P : Primitives) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hSh : ShElimInv P ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P) ((finishUnifSendHC p mst nonB2 sh (Δ := Δ)).eval env) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((finishUnifSendKC p mst nonB2 (Δ := Δ)).eval env) := by
  unfold finishUnifSendHC finishUnifSendKC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind, simulateQ_bind, map_bind]
  generalize (Expr.ite (pmsIsIdeal (v p)) (v nonB2) (.cons (.fst (pmsDrKey (v p))) (v nonB2))).eval env = nb'
  refine bind_congr fun _ => ?_
  refine bind_congr fun sp? => ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    simp only [simulateQ_pure, map_pure]
    exact congrArg pure (Prod.ext rfl (by simpa only [ShElimInv, shOf,
      m5IdealS_m5PersistPreparedSendE, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero] using hSh))
  | some sp =>
    dsimp only
    split
    · rw [simulateQ_bind, simulateQ_bind, map_bind]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, simulateQ_bind, map_bind]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, simulateQ_bind, map_bind]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
      rw [pure_bind, simulateQ_pure, simulateQ_pure, map_pure]
      rfl
    · rw [simulateQ_bind, simulateQ_bind, map_bind]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, simulateQ_bind, map_bind]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
      rw [pure_bind, simulateQ_pure, simulateQ_pure, map_pure]
      rfl

private theorem emul_bind_pure_right {ι : Type} {S : OracleSpec ι} {Q : ι → Prop}
    {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    {mx : OracleComp S α} {b : β} {f : α → OracleComp S γ} {g : β → OracleComp S δ}
    (h1 : Emul Q R mx (pure b)) (h2 : ∀ a b', R a b' → Emul Q R' (f a) (g b')) :
    Emul Q R' (mx >>= f) (g b) := by
  simpa only [pure_bind] using h1.bind h2

theorem finishUnifSendHC_emul {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hSh : ShEmulInv ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    Emul pow8Q (fun a b => a.1 = b ∧ ShEmulInv a.2 (m5IdealS b.1.2))
      ((finishUnifSendHC p mst nonB2 sh (Δ := Δ)).eval env)
      ((finishUnifSendKC p mst nonB2 (Δ := Δ)).eval env) := by
  unfold finishUnifSendHC finishUnifSendKC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind]
  generalize (Expr.ite (pmsIsIdeal (v p)) (v nonB2) (.cons (.fst (pmsDrKey (v p))) (v nonB2))).eval env = nb'
  refine (Emul.rfl' _).bind fun _ _ h1 => h1 ▸ ?_
  refine (Emul.rfl' _).bind fun sp? _ h2 => h2 ▸ ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    exact Emul.pure ⟨rfl, by simpa only [m5IdealS_m5PersistPreparedSendE,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh⟩
  | some sp =>
    dsimp only
    split
    · refine (Emul.rfl' _).bind fun _ _ h3 => h3 ▸ ?_
      refine (Emul.rfl' _).bind fun _ _ h4 => h4 ▸ ?_
      refine (Emul.rfl' _).bind fun _ _ h5 => h5 ▸ ?_
      refine emul_bind_pure_right (g := fun r => pure (r, nb'))
        (finishAuthM5SendNoPHC_emul _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
        fun a b hab => Emul.pure ⟨by rw [hab.1]; rfl, hab.2⟩
    · refine (Emul.rfl' _).bind fun _ _ h3 => h3 ▸ ?_
      refine (Emul.rfl' _).bind fun _ _ h4 => h4 ▸ ?_
      refine emul_bind_pure_right (g := fun r => pure (r, nb'))
        (finishAuthM5SendNoPHC_emul _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
        fun a b hab => Emul.pure ⟨by rw [hab.1]; rfl, hab.2⟩

/-! ## Section 4: `prepareAuthM5RecvHC` Refinement -/

set_option maxHeartbeats 600000 in
theorem prepareAuthM5RecvHC_crelP (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (Pre : Env Δ → Prop)
    (hPre : ∀ ρ, Pre ρ → ShEmulInv ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    CRelP pow8Q Pre
      (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh)
      (prepareAuthM5RecvKC checkAuth S K_on opk mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5RecvHC prepareAuthM5RecvKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | exact CRelP.refl _
    | apply CRelP.letRet (t := authHybridStateTy)
    | apply CRelP.bind
    | apply CRelP.ite
    | apply CRelP.caseOpt)
  all_goals
    refine CRelP.atom fun ρ hρ => ?_
    obtain ⟨⟨h0, hhyb⟩, hdec⟩ := hρ
    refine scanSeg_emul _ _ _ _ _ _ _ _ _ _ ρ ?_ (fun _ _ => rfl)
    have h1 := hPre _ h0
    simp only [m5IdealS, v, Expr.eval, ahsIdealSessions,
      ext_step_wk, ext_refl_wk, Env.get_succ, Env.get_zero] at hhyb hdec h1 ⊢
    rw [hdec, hhyb]
    exact h1

set_option maxHeartbeats 600000 in
theorem prepareAuthM5RecvHC_celimP (P : Primitives) (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (Pre : Env Δ → Prop)
    (hPre : ∀ ρ, Pre ρ → ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    CElimP (primElim0 P) Pre
      (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh)
      (prepareAuthM5RecvKC checkAuth S K_on opk mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5RecvHC prepareAuthM5RecvKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | exact CElimP.refl _
    | apply CElimP.letRet (t := authHybridStateTy)
    | apply CElimP.bind
    | apply CElimP.ite
    | apply CElimP.caseOpt)
  all_goals
    refine CElimP.atom fun ρ hρ => ?_
    obtain ⟨⟨h0, hhyb⟩, hdec⟩ := hρ
    refine scanSeg_elim P _ _ _ _ _ _ _ _ _ _ ρ ?_ (fun _ _ => rfl)
    have h1 := hPre _ h0
    simp only [m5IdealS, v, Expr.eval, ahsIdealSessions,
      ext_step_wk, ext_refl_wk, Env.get_succ, Env.get_zero] at hhyb hdec h1 ⊢
    rw [hdec, hhyb]
    exact h1

theorem prepareAuthM5RecvHC_emul (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShEmulInv ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    Emul pow8Q (· = ·)
      ((prepareAuthM5RecvHC checkAuth S K_on opk mst x sh).eval env)
      ((prepareAuthM5RecvKC checkAuth S K_on opk mst x).eval env) :=
  (prepareAuthM5RecvHC_crelP checkAuth S K_on opk mst x sh
    (fun ρ => ShEmulInv ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) (fun _ h => h)).eval env hSh

theorem prepareAuthM5RecvHC_elim (P : Primitives) (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShElimInv P ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P)
      ((prepareAuthM5RecvHC checkAuth S K_on opk mst x sh).eval env) =
    simulateQ (primElim0 P)
      ((prepareAuthM5RecvKC checkAuth S K_on opk mst x).eval env) :=
  (prepareAuthM5RecvHC_celimP P checkAuth S K_on opk mst x sh
    (fun ρ => ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) (fun _ h => h)).eval env hSh

/-! ## Section 5: Generic `AuthShadowWrapH` Elimination-Lifting Combinators -/

section ShadowWrapLift

variable {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}

theorem shadowInitC_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {u σR : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (c : Comp pqAtomicOps I Γ (.prod u σR)) (ρ : Env Γ)
    (hEmpty : ∀ p ∈ support (simulateQ φ (c.eval ρ)), idealS p.2 = []) :
    simulateQ φ ((shadowInitC (sh := shA) c .nil).eval ρ) =
      Prod.map id (fun s => (s, embedVal idealShadowTy (shOf P (idealS s)))) <$>
        simulateQ φ (c.eval ρ) := by
  simp only [shadowInitC, Comp.eval, Expr.eval, Env.get, simulateQ_bind, simulateQ_pure,
    map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_support _ _ _ fun p hp => ?_
  rw [hEmpty p hp]
  rfl

theorem shadowFstC_elim_lift (φ : QueryImpl T (OracleComp T))
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    simulateQ φ ((shadowFstC c).eval (.cons (sR, shv) ρ)) =
      simulateQ φ (c.eval (.cons sR ρ)) := by
  simp only [shadowFstC, Comp.eval, Expr.eval, Env.get, pure_bind]
  rw [compRename_eval c (skipShadowRen (σH := .prod σR sh)) (.cons sR ρ)
    (.cons sR (.cons (sR, shv) ρ)) (fun i => by rcases i with _ | i <;> rfl)]

theorem shadowArmC_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hPres : ∀ p ∈ support (simulateQ φ (arm.eval (.cons xv (.cons sR ρ)))),
      idealS p.2 = idealS sR) :
    simulateQ φ
      ((shadowArmC (sh := shA) arm).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ (arm.eval (.cons xv (.cons sR ρ))) := by
  simp only [shadowArmC, Comp.eval, Expr.eval, Env.get, pure_bind, simulateQ_bind, simulateQ_pure,
    map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  rw [compRename_eval arm (swapShadowRen (σH := .prod σR shA)) (.cons xv (.cons sR ρ))
    (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ)))
    (fun i => by rcases i with _ | _ | i <;> rfl)]
  refine bind_congr_support _ _ _ fun p hp => ?_
  rw [hPres p hp]

theorem shadowBindC_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (preH : Comp pqAtomicOps I (a :: σR :: shA :: Γ) (.prod t shA))
    (preO : Comp pqAtomicOps I (a :: σR :: Γ) t)
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (idealT : t.denote → List idealAuthSessionTy.denote)
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hPre : simulateQ φ
        (preH.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ)))) =
      (fun u => (u, embedVal idealShadowTy (shOf P (idealT u)))) <$>
        simulateQ φ (preO.eval (.cons xv (.cons sR ρ))))
    (hPost : ∀ u ∈ support (simulateQ φ (preO.eval (.cons xv (.cons sR ρ)))),
      ∀ q ∈ support (simulateQ φ (post.eval (.cons u (.cons xv (.cons sR ρ))))),
        idealS q.2 = idealT u) :
    simulateQ φ
      ((shadowBindC preH post).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind preO post).eval (.cons xv (.cons sR ρ))) := by
  simp only [shadowBindC, Comp.eval, Expr.eval, Env.get, pure_bind, simulateQ_bind, simulateQ_pure]
  rw [compRename_eval preH (shPreRen (σH := .prod σR shA))
    (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ)))
    (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
      (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))))
    (fun i => by rcases i with _ | _ | _ | i <;> rfl)]
  rw [hPre, bind_map_left]
  simp only [map_bind]
  refine bind_congr_support _ _ _ fun u hu => ?_
  rw [compRename_eval post (shPostRen (p := .prod t shA) (σH := .prod σR shA))
    (.cons u (.cons xv (.cons sR ρ)))
    (.cons u (.cons (u, embedVal idealShadowTy (shOf P (idealT u)))
      (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
        (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))))))
    (fun i => by rcases i with _ | _ | _ | i <;> rfl)]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_support _ _ _ fun q hq => ?_
  rw [hPost u hu q hq]

theorem shadowBind2C_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (preH : Comp pqAtomicOps I (a :: σR :: shA :: Γ) (.prod t shA))
    (preO : Comp pqAtomicOps I (a :: σR :: Γ) t)
    (post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR))
    (idealT : t.denote → List idealAuthSessionTy.denote)
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hPre : simulateQ φ
        (preH.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ)))) =
      (fun u => (u, embedVal idealShadowTy (shOf P (idealT u)))) <$>
        simulateQ φ (preO.eval (.cons xv (.cons sR ρ))))
    (hPost : ∀ u ∈ support (simulateQ φ (preO.eval (.cons xv (.cons sR ρ)))),
      ∀ v₁ ∈ support (simulateQ φ (post1.eval (.cons u (.cons xv (.cons sR ρ))))),
      ∀ q ∈ support (simulateQ φ (post2.eval (.cons v₁ (.cons xv (.cons sR ρ))))),
        idealS q.2 = idealT u) :
    simulateQ φ
      ((shadowBind2C preH post1 post2).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind (Comp.bind preO post1) post2).eval (.cons xv (.cons sR ρ))) := by
  simp only [shadowBind2C, Comp.eval, Expr.eval, Env.get, pure_bind, simulateQ_bind, simulateQ_pure,
    bind_assoc]
  rw [compRename_eval preH (shPreRen (σH := .prod σR shA))
    (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ)))
    (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
      (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))))
    (fun i => by rcases i with _ | _ | _ | i <;> rfl)]
  rw [hPre, bind_map_left]
  simp only [map_bind]
  refine bind_congr_support _ _ _ fun u hu => ?_
  rw [compRename_eval post1 (shPostRen (p := .prod t shA) (σH := .prod σR shA))
    (.cons u (.cons xv (.cons sR ρ)))
    (.cons u (.cons (u, embedVal idealShadowTy (shOf P (idealT u)))
      (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
        (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))))))
    (fun i => by rcases i with _ | _ | _ | i <;> rfl)]
  refine bind_congr_support _ _ _ fun v₁ hv₁ => ?_
  rw [compRename_eval post2 (shPostRen (p := .prod t shA) (σH := .prod σR shA))
    (.cons v₁ (.cons xv (.cons sR ρ)))
    (.cons v₁ (.cons (u, embedVal idealShadowTy (shOf P (idealT u)))
      (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
        (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))))))
    (fun i => by rcases i with _ | _ | _ | i <;> rfl)]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_support _ _ _ fun q hq => ?_
  rw [hPost u hu v₁ hv₁ q hq]

end ShadowWrapLift

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine
