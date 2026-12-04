/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DlArmKCOK`, `ArmShpIn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`DrReceiveKCOK`, `bLen` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`shpOf` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
-- proof-setup: allow-public-import (`GsWFW` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK
-- proof-setup: allow-public-import (`DlRecOK`, `dlCBw`, `DlGateOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK

/-!
# Deliver arm `KCOK` (`HaltedKindDlArmKCOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK KCOK.ite
  KCOK.caseOpt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.ret KCOK.bind
  KCOK.renComp KCOK.conseq KEOK.conseq KCOK.sample_bv256)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf noTbl
  KEOK.pure_aExpr_cost_dep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (DlArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC
  dlCoreUnlifted runLiftedDlCore wk5Ren e2eTTop e2eR1T e2eR2T e2eDlArgT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eInTransitE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK (dlAcc_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (DlRecOK dlCBw
  DlGateOK dlGateOK_of_fits inTransit_mem keok_liftPure_aExpr_cost_dep keok_liftPure_aExpr_dyn
  loopX_le_of_mem blobEq_rec_le_w ghostSnap_pGet)

section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- The five-slot frame of the lifted deliver core. -/
abbrev dlCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

/-- Abstract environment of the core frame: symbolic `gsShpK k` on the two game-state copies,
exact shapes on every other (table-free) slot. -/
@[expose] def dlEps5 (k : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) : AEnv (dlCtx ℓ Pt) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ5))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ5)))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ5))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ5)))).2)
          (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl ρ5))))).2)
            .nil))))

/-- Pre of the core frame: both game-state copies have shape `gsShpK k`, the first is `GsWFW k`
with in-transit ciphertexts of at most `R` bytes, and the deliver ciphertext has at most `Wc`
bits. -/
@[expose] def DlCorePre (k Wc R : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ5)))).1 ∧
    GsWFW k (envHd (envTl (envTl (envTl ρ5)))).1 ∧ bLen ℓ Pt (envHd ρ5).2 ≤ Wc ∧
    DlRecOK R (envHd (envTl (envTl (envTl ρ5)))).1) ∧
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ5))))).1

omit [DecidableEq Pt] [Zero Pt] in
theorem envSat_dlEps5 (k Wc R : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) (h : DlCorePre k Wc R ρ5) :
    EnvSat (aEnc ℓ Pt) (dlEps5 k ρ5) ρ5 := by
  match ρ5, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), ⟨⟨h3, _, _⟩, h4⟩ =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨h3, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩,
      ⟨h4, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

/-- **Deliver core `KCOK`**, generic in the gate cap `L` and the record ciphertext cap `R`: the
in-transit walk is charged dynamically (`dlCBw w R` per record), everything else is op-free. -/
theorem dlCore_kcok (k q Wc L R : ℕ) (Bdr : ℕ → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) (hk : k + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 64)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    KCOK S ℓ w cap MP hWin qc Q_dom (DlCorePre k Wc R)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ _ => True) (q * dlCBw w R + Bdr Wc + 6) := by
  have hw64 : 64 ≤ w := (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD.ramWordWindow_ge64 hWin).1
  have hFk : Fits w (k + 1) := by simp only [Fits] at hFq ⊢; omega
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KCOK.conseq (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧
          bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
      (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
        match ρ, h with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), ⟨⟨h3, hW, hc⟩, _⟩ =>
          exact ⟨h3, hW, hc⟩))
      (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.caseOpt (Q := fun _ _ => True) (Be := q * dlCBw w R)
          (Qe := fun _ (o : Option (liftTy (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ)).denote) =>
            ∀ r, o = some r → r.1.2.1 ≤ k + 2 ^ 32 ∧ r.1.2.2 ≤ k + 2 ^ 32)
          ?intr
          (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
          (KCOK.bind (KCOK.sample_bv256 hWin)
            (KCOK.bind (Bc := Bdr Wc)
              (Qa := fun _ (y : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
                (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
                ∀ v, y = some v → GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
              ?drc
              (KCOK.caseOpt (Q := fun _ _ => True)
                (Qe := fun _ (y : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
                  (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
                  ∀ v, y = some v → GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
                (KEOK.struct (B := 0) _ rfl fun ρ hp => ?dlv)
                (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
                (KCOK.ret (B := 0) ?acc)))))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) ?hB
  case intr =>
    refine keok_liftPure_aExpr_dyn L 0 3839 0
      (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
      (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
      (Γ := [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (fun ρ => .cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (dlEps5 k (envTl ρ)))
      (e2eInTransitE q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
      ?hpI ?ein ?okin ?dynin ?postin
    case hpI =>
      simp only [ExprOps, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.IsInlE2EOp, CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
        Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, and_self]
    case ein =>
      intro ρ hp _
      match ρ, hp with
      | .cons _ ρ5, ⟨⟨h, hg, _⟩, _⟩ => exact ⟨⟨hg, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, envSat_dlEps5 k Wc R ρ5 h⟩
    case okin =>
      intro ρ hp _
      dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
      dsimp only [aExpr, AEnv.get, dlEps5, gsShpK,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy]
      refine ⟨⟨trivial, trivial, trivial⟩, by simp only [Fits] at hFq ⊢; omega, trivial,
        ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
      simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks]
      match ρ, hp with
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨_, _, _, hc, _⟩, _⟩ =>
      simp only [AEnv.get_zero, AEnv.get_succ]
      dsimp only [envHd, envTl, shpOf]
      exact hgate _ hc
    case dynin =>
      intro ρ hp _
      match ρ, hp with
      | .cons x ρ5, ⟨⟨_, _, _, _, hR⟩, _⟩ =>
      dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicExpr, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Nat.zero_add, Nat.add_zero]
      dsimp only [Expr.eval, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Env.get]
      refine loopX_le_of_mem q (dlCBw w R) _ _ fun r hr => ?_
      have hb := blobEq_rec_le_w (w := w) R r.2.2.1 x.2.2 (hR r hr)
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.rkPureOpW]
      rw [max_self, Nat.zero_add]
      exact hb
    case postin =>
      intro ρ hp _ _ r hr
      rw [env_eta_cons ρ] at hr
      have hmem := inTransit_mem (Γ := [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) q (.fst .v0)
          (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)) _ hr
      have hrec := hp.1.2.1.2.2.2.2.2.2.1.2 r hmem
      exact ⟨hrec.1.2.1, hrec.1.2.2⟩
  case acc =>
    refine dlAcc_keok k q hPt hFq fun ρ hp => ?_
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨⟨_, hg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => exact hg
  case dlv =>
    intro v h
    rw [env_eta_cons ρ] at h
    exact hp.2 v h
  case drc =>
    refine KCOK.conseq (hDr k Wc hFk hk hFc
      [CryptoVerification.E2E.Costed.BV256,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ,
        .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ] _
      (.pair (CryptoGames.SM.pGet (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt
          (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0)) 0
      (KEOK.struct _ rfl fun ρ hp => ?darg)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, _, hW, hc, _⟩, _⟩, _⟩, _⟩ =>
      exact ⟨ghostSnap_pGet _ _ hW, hc⟩
  case hB => omega


omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- Variable lookup through `wk5Ren` reads the five-entry prefix. -/
theorem get_wk5Ren {S₀ : _root_.ReductionDsl.Sig} {a b c d e : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote)
    (ρ : Env Γ) :
    ∀ ⦃u⦄ (v : _root_.ReductionDsl.Var [a, b, c, d, e] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve ρ))))).get (wk5Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve .nil))))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl
  | _, .succ (.succ (.succ .zero)) => rfl
  | _, .succ (.succ (.succ (.succ .zero))) => rfl

/-- `runLiftedDlCore`: the dummy-frame `ret` chain, then the `wk5Ren` transport of
`dlCore_kcok`. -/
theorem runLiftedDlCore_kcok (k q Wc L R : ℕ) (Bdr : ℕ → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) (hk : k + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 64)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {dlArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE dlArgE)
      (fun _ x => Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧
        bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (runLiftedDlCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE dlArgE)
      (fun _ _ => True) (B0 + (q * dlCBw w R + Bdr Wc + 6)) := by
  unfold runLiftedDlCore
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧
        bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
    (KCOK.ret hgs) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.le_refl _)
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod .bool (B 32)).denote) => bLen ℓ Pt x.2 ≤ Wc)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨_, ho⟩, _⟩, _⟩, _⟩, _⟩ =>
      exact ho.2.2.1
  refine KCOK.renComp wk5Ren
    (dlCore_kcok k q Wc L R Bdr hPt hFq hk hFc hgate hDr) fun ρ' h hf => ?_
  match ρ', h, hf with
  | .cons b (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _))))),
      ⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, _⟩, _⟩, hb⟩, hf =>
    refine ⟨.cons b (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil)))),
      ⟨⟨h2.1, h2.2.1, hb, h2.2.2⟩, h1.1⟩, ?_, get_wk5Ren b r2 r1 a2 a1 _, fun _ hy => hy⟩
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, trivial⟩

end Core

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK
