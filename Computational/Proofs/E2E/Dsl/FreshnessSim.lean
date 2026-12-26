/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.E2EStateRepr -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Reductions.Pqxdh.StatementPqReds  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers

/-!
# Session Freshness and End-of-Game Win Decisions in `ReductionDsl`

Defines bounded `ReductionDsl` expressions and computations for `bhE2EDrvWon`,
`allTestedSessionsFresh`, `finishKind`, and `bhShallowFinishPrefix`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.FreshnessSim

open _root_.Computational.Proofs.E2E.Dsl.E2EStateRepr
  (drvB drvInsts drvPaused drvSt e2eDrvStateEnc e2eDrvStateTy e2eModelInstEnc miGs)
open _root_.Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsEnc e2eGsTy)
open _root_.Computational.Proofs.E2E.Dsl.PqxdhSimTypes
  (Ext KeyIndSetupBounded beRev beSpkPk e2eInitiatorEntryToVal e2eInitiatorEntryTy
   e2eKeyIndStateToVal e2eKeyIndStateTy e2ePrincipalEntryToVal e2ePrincipalEntryTy e2eRespEntryToVal
   e2eRespEntryTy e2eSpkBundleEntryToVal e2eSpkBundleEntryTy eAny eCaseOpt eFind eLet
   eval_e2eCryptoOp_pow8 eval_isNoneE eval_orE hdrEkA hdrIkA hdrKemCt ieFresh ieHdr ieOpkHon
   iePeerIk iePeerOpk iePeerPq iePeerSpk ieRev ieSpkHon ieTested isNoneE liftP_bind liftP_pure orE
   peCorr peIkPk reHdr reIk reOpk rePq reRev reSendHon reSpk reTested stPrin stResp stSess stSpk
   stepAIface take_map_le v)
open _root_.Computational.Proofs.E2E.Dsl.TablesHonest
  (cost_e2eCryptoOp cost_e2ePureOp e2eCryptoOp e2ePureOp eval_e2ePureOp size_e2eCryptoOp
   size_e2ePureOp)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.SM (GameState)
open _root_.CryptoVerification.E2E
  (BHE2EDrvState Bytes allTestedSessionsFresh bhE2EDrvWon bhShallowFinishPrefix)
open _root_.CryptoVerification.E2E.Costed (E2ECryptoOp E2EPureOp PB e2eOps e2eSig hdrV)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Ty UniformSamplerTag)

section GenericHelpers

variable {ℓ : ℕ} {O : Ops (e2eSig ℓ)}

@[expose] def boolEqE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) : Expr O Γ .bool :=
  .ite a b (.not b)

@[simp] theorem eval_boolEqE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) (ρ : Env Γ) :
    (boolEqE a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  simp only [boolEqE, Expr.eval]
  cases a.eval ρ <;> cases b.eval ρ <;> rfl

@[simp] theorem cost_boolEqE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) :
    (boolEqE a b).cost = a.cost + b.cost + 2 := by
  simp only [boolEqE, Expr.cost]; omega

@[expose] def boolXorE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) : Expr O Γ .bool :=
  .ite a (.not b) b

@[simp] theorem eval_boolXorE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) (ρ : Env Γ) :
    (boolXorE a b).eval ρ = (a.eval ρ ^^ b.eval ρ) := by
  simp only [boolXorE, Expr.eval]
  cases a.eval ρ <;> cases b.eval ρ <;> rfl

@[simp] theorem cost_boolXorE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) :
    (boolXorE a b).cost = a.cost + b.cost + 2 := by
  simp only [boolXorE, Expr.cost]; omega

@[simp] theorem cost_orE {Γ : List (Ty (e2eSig ℓ))} (a b : Expr O Γ .bool) :
    (orE a b).cost = a.cost + b.cost + 4 := by
  simp only [orE, Expr.cost]; omega

@[simp] theorem cost_isNoneE {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    (e : Expr O Γ (.opt τ)) : (isNoneE e).cost = e.cost + 2 := by
  simp only [isNoneE, Expr.cost]; omega

@[expose] def gsB {Γ : List (Ty (e2eSig ℓ))} (gs : Expr O Γ (e2eGsTy ℓ)) : Expr O Γ .bool :=
  .fst (.snd gs)

@[expose] def gsWin {Γ : List (Ty (e2eSig ℓ))} (gs : Expr O Γ (e2eGsTy ℓ)) : Expr O Γ .bool :=
  .fst (.snd (.snd gs))

@[simp] theorem eval_gsB {Γ : List (Ty (e2eSig ℓ))} (gsE : Expr O Γ (e2eGsTy ℓ)) (ρ : Env Γ)
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs : gsE.eval ρ = e2eGsEnc gs) :
    (gsB gsE).eval ρ = gs.b := by
  simp [gsB, e2eGsEnc, Expr.eval, hgs]

@[simp] theorem eval_gsWin {Γ : List (Ty (e2eSig ℓ))} (gsE : Expr O Γ (e2eGsTy ℓ)) (ρ : Env Γ)
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs : gsE.eval ρ = e2eGsEnc gs) :
    (gsWin gsE).eval ρ = gs.win := by
  simp [gsWin, e2eGsEnc, Expr.eval, hgs]

private theorem list_all_eq_not_any_not {α : Type} (l : List α) (p : α → Bool) :
    l.all p = !(l.any (fun x => !(p x))) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, List.any_cons, ih]

end GenericHelpers

section FreshnessAndWin

variable {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)
local notation "ePure" => e2ePureOp (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "eCrypt" =>
  e2eCryptoOp (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)

@[expose] def drvWonCost (qStart : ℕ) : ℕ := 24 * qStart + 12

/-- Bounded local-instance win predicate `bhE2EDrvWon σ b`. -/
@[expose] def drvWonE (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool) : E2EExpr Γ .bool :=
  eLet (.pair σE bE) fun sb =>
    eAny qStart (drvInsts (.fst (v sb))) fun d =>
      eCaseOpt (miGs (v d)) (.bool false) fun gs =>
        .and (boolEqE (gsB (v gs)) (.snd (v sb))) (gsWin (v gs))

theorem eval_drvWonE (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) :
    (drvWonE qStart σE bE).eval ρ = bhE2EDrvWon σ (bE.eval ρ) := by
  simp only [drvWonE, bhE2EDrvWon, drvInsts, e2eDrvStateEnc, eLet, eAny, v, Ext.wk,
    Expr.eval, Env.get, hσ, take_map_le _ hInsts, List.any_map]
  apply List.any_congr rfl
  intro d
  cases hgs : d.gs with
  | none =>
    simp only [Function.comp_apply, eCaseOpt, miGs, e2eModelInstEnc, Expr.eval, Env.get,
      hgs, Option.map]
  | some gs =>
    simp only [Function.comp_apply, eCaseOpt, miGs, gsB, gsWin, e2eModelInstEnc, e2eGsEnc,
      eval_boolEqE, Expr.eval, Env.get, hgs, Option.map]

theorem cost_drvWonE (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool) :
    (drvWonE qStart σE bE).cost ≤ σE.cost + bE.cost + drvWonCost qStart := by
  simp only [drvWonE, drvWonCost, drvInsts, miGs, gsB, gsWin, cost_boolEqE,
    eLet, eAny, eCaseOpt, v, Ext.wk, Expr.cost, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte,
    Nat.reduceAdd]
  omega

@[expose] def drvWonC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  .ret (drvWonE qStart σE bE)

theorem eval_drvWonC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) :
    (drvWonC I₀ qStart σE bE).eval ρ = pure (bhE2EDrvWon σ (bE.eval ρ)) := by
  simp only [drvWonC, Comp.eval, eval_drvWonE qStart σE bE ρ hσ hInsts]

theorem cost_drvWonC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool) :
    (drvWonC I₀ qStart σE bE).cost ≤ σE.cost + bE.cost + drvWonCost qStart + 1 := by
  have h := cost_drvWonE qStart σE bE
  simp only [drvWonC, Comp.cost]
  omega

@[simp] theorem queries_drvWonC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (bE : E2EExpr Γ .bool)
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (drvWonC I₀ qStart σE bE).queries w (fun _ => 0) = 0 := rfl

attribute [local irreducible] drvWonE drvWonC

@[expose] def finishKindCost (qStart : ℕ) : ℕ := drvWonCost qStart + 32

/-- End-of-game bit decision `b' == σ.b || bhE2EDrvWon σ σ.b` for `kindRed`. -/
@[expose] def finishKindE (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool) : E2EExpr Γ .bool :=
  eLet (.pair σE b'E) fun sb =>
    orE (boolEqE (.snd (v sb)) (drvB (.fst (v sb))))
        (drvWonE qStart (.fst (v sb)) (drvB (.fst (v sb))))

theorem eval_finishKindE (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) :
    (finishKindE qStart σE b'E).eval ρ = (b'E.eval ρ == σ.b || bhE2EDrvWon σ σ.b) := by
  simp only [finishKindE, eLet, v, Ext.wk, Expr.eval, eval_orE, eval_boolEqE, hσ]
  rw [eval_drvWonE (σ := σ) qStart _ _ _ rfl hInsts]
  rfl

theorem cost_finishKindE (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool) :
    (finishKindE qStart σE b'E).cost ≤ σE.cost + b'E.cost + finishKindCost qStart := by
  have hw := cost_drvWonE qStart
    (.fst (.var .zero) : E2EExpr ((e2eDrvStateTy S ℓ).prod .bool :: Γ) _)
    (drvB (.fst (.var .zero)))
  simp only [finishKindE, finishKindCost, drvB, cost_orE, cost_boolEqE,
    eLet, v, Ext.wk, Expr.cost] at hw ⊢
  omega

@[expose] def finishKindC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  .ret (finishKindE qStart σE b'E)

theorem eval_finishKindC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) :
    (finishKindC I₀ qStart σE b'E).eval ρ =
      pure (b'E.eval ρ == σ.b || bhE2EDrvWon σ σ.b) := by
  simp only [finishKindC, Comp.eval, eval_finishKindE qStart σE b'E ρ hσ hInsts]

theorem cost_finishKindC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool) :
    (finishKindC I₀ qStart σE b'E).cost ≤ σE.cost + b'E.cost + finishKindCost qStart + 1 := by
  have h := cost_finishKindE qStart σE b'E
  simp only [finishKindC, Comp.cost]
  omega

@[simp] theorem queries_finishKindC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E : E2EExpr Γ .bool)
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (finishKindC I₀ qStart σE b'E).queries w (fun _ => 0) = 0 := rfl

attribute [local irreducible] finishKindE finishKindC

@[expose] def isHonestUncorruptedPeerSomeE (nId : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (pkE : E2EExpr Γ (PB 32)) : E2EExpr Γ .bool :=
  eLet (.pair principalsE (eCrypt .pow8 pkE)) fun pp =>
    eCaseOpt
      (eFind nId (.fst (v pp)) fun pe =>
        ePure (.pbytesEq 32 32)
          (.pair (.snd (v pp)) (eCrypt .pow8 (peIkPk (.snd (v pe))))))
      (.bool false)
      (fun pe => .not (peCorr (.snd (v pe))))

private theorem e2ePureOp_eval_pbytesEq {ℓ : ℕ} {m n : ℕ+}
    (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ (.pbytesEq m n) p = (p.1 == p.2) := rfl

theorem eval_isHonestUncorruptedPeerSomeE (nId : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (pkE : E2EExpr Γ (PB 32)) (ρ : Env Γ)
    {principals : List (ℕ × SignalPqxdh.PrincipalEntry)} {pk : SignalPqxdh.Bytes}
    (hp : principalsE.eval ρ = principals.map (Prod.map id e2ePrincipalEntryToVal))
    (hpk : pkE.eval ρ = pk) (hlen : principals.length ≤ nId) :
    (isHonestUncorruptedPeerSomeE nId principalsE pkE).eval ρ =
      (SignalPqxdh.isHonestUncorruptedPeer P principals pk).isSome := by
  simp only [isHonestUncorruptedPeerSomeE, SignalPqxdh.isHonestUncorruptedPeer,
    SignalPqxdh.findHonestPrincipal, eLet, eCaseOpt, eFind, peIkPk, peCorr,
    v, Ext.wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_pbytesEq,
    eval_e2eCryptoOp_pow8 hP, Env.get, hp, hpk, take_map_le _ hlen, List.find?_map]
  have hfind :
      principals.find? ((fun x => P.pow8 pk == P.pow8 x.2.2.1) ∘
        Prod.map id (e2ePrincipalEntryToVal (ℓ := ℓ))) =
      principals.find? (fun x => P.pow8 pk == P.pow8 x.2.ikAPk) := by
    apply List.find?_congr rfl
    intro x _
    rfl
  rw [hfind]
  cases principals.find? (fun x => P.pow8 pk == P.pow8 x.2.ikAPk) with
  | none => rfl
  | some p =>
    rcases p with ⟨k, entry⟩
    simp only [Option.map, Prod.map, id, e2ePrincipalEntryToVal]
    cases entry.corrupted with
    | false => rfl
    | true => rfl

theorem cost_isHonestUncorruptedPeerSomeE (nId : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (pkE : E2EExpr Γ (PB 32)) :
    (isHonestUncorruptedPeerSomeE nId principalsE pkE).cost ≤
      principalsE.cost + pkE.cost + 96 * nId + 32 := by
  simp only [isHonestUncorruptedPeerSomeE, peIkPk, peCorr, eLet, eCaseOpt, eFind,
    v, Ext.wk, Expr.cost,
    cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, PNat.val_ofNat]
  omega

attribute [local irreducible] isHonestUncorruptedPeerSomeE

@[expose] def isSpkRevealedE (nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (pkE : E2EExpr Γ (PB 32)) : E2EExpr Γ .bool :=
  eLet (.pair spkBundlesE (eCrypt .pow8 pkE)) fun bp =>
    eAny nSpk (.fst (v bp)) fun be =>
      .and (beRev (.snd (v be)))
        (ePure (.pbytesEq 32 32)
          (.pair (eCrypt .pow8 (beSpkPk (.snd (v be)))) (.snd (v bp))))

theorem eval_isSpkRevealedE (nSpk : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (pkE : E2EExpr Γ (PB 32)) (ρ : Env Γ)
    {spkBundles : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)} {pk : SignalPqxdh.Bytes}
    (hb : spkBundlesE.eval ρ = spkBundles.map (Prod.map id e2eSpkBundleEntryToVal))
    (hpk : pkE.eval ρ = pk) (hlen : spkBundles.length ≤ nSpk) :
    (isSpkRevealedE nSpk spkBundlesE pkE).eval ρ =
      SignalPqxdh.isSpkRevealed P spkBundles pk := by
  simp only [isSpkRevealedE, SignalPqxdh.isSpkRevealed, eLet, eAny, beRev, beSpkPk,
    v, Ext.wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_pbytesEq,
    eval_e2eCryptoOp_pow8 hP, Env.get, hb, hpk, take_map_le _ hlen, List.any_map]
  apply List.any_congr rfl
  rintro ⟨_, _⟩
  rfl

theorem cost_isSpkRevealedE (nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (pkE : E2EExpr Γ (PB 32)) :
    (isSpkRevealedE nSpk spkBundlesE pkE).cost ≤
      spkBundlesE.cost + pkE.cost + 104 * nSpk + 24 := by
  simp only [isSpkRevealedE, beRev, beSpkPk, eLet, eAny,
    v, Ext.wk, Expr.cost,
    cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, PNat.val_ofNat]
  omega

attribute [local irreducible] isSpkRevealedE

@[expose] def keyIndInitCorrClauseE (nId nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) : E2EExpr Γ .bool :=
  eLet (.pair principalsE (.pair spkBundlesE sE)) fun p =>
    .and (ieFresh (.snd (.snd (v p))))
      (orE
        (orE
          (isHonestUncorruptedPeerSomeE nId (.fst (v p)) (iePeerIk (.snd (.snd (v p)))))
          (.and (ieSpkHon (.snd (.snd (v p))))
            (.not (isSpkRevealedE nSpk (.fst (.snd (v p))) (iePeerSpk (.snd (.snd (v p))))))))
        (ieOpkHon (.snd (.snd (v p)))))

theorem eval_keyIndInitCorrClauseE (nId nSpk : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) (ρ : Env Γ)
    {principals : List (ℕ × SignalPqxdh.PrincipalEntry)}
    {spkBundles : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    {s : SignalPqxdh.KeyIndInitiatorEntry S}
    (hp : principalsE.eval ρ = principals.map (Prod.map id e2ePrincipalEntryToVal))
    (hb : spkBundlesE.eval ρ = spkBundles.map (Prod.map id e2eSpkBundleEntryToVal))
    (hs : sE.eval ρ = e2eInitiatorEntryToVal s)
    (hId : principals.length ≤ nId) (hSpk : spkBundles.length ≤ nSpk) :
    (keyIndInitCorrClauseE nId nSpk principalsE spkBundlesE sE).eval ρ =
      SignalPqxdh.keyIndInitCorruptionClause P true principals spkBundles s := by
  simp only [keyIndInitCorrClauseE, SignalPqxdh.keyIndInitCorruptionClause, ↓reduceIte,
    eLet, v, Ext.wk, Expr.eval, eval_orE, hp, hb, hs]
  rw [eval_isHonestUncorruptedPeerSomeE (principals := principals) (pk := s.peerIkPk)
      nId hP _ _ _ rfl rfl hId,
    eval_isSpkRevealedE (spkBundles := spkBundles) (pk := s.peerSpkPk)
      nSpk hP _ _ _ rfl rfl hSpk]
  rfl

theorem cost_keyIndInitCorrClauseE (nId nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) :
    (keyIndInitCorrClauseE nId nSpk principalsE spkBundlesE sE).cost ≤
      principalsE.cost + spkBundlesE.cost + sE.cost + 96 * nId + 104 * nSpk + 160 := by
  let Δ0 :=
    (Ty.list (.prod .nat e2ePrincipalEntryTy)).prod
      ((Ty.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)).prod
        (e2eInitiatorEntryTy ℓ S)) :: Γ
  have h1 := cost_isHonestUncorruptedPeerSomeE nId
    (.fst (.var .zero) : E2EExpr Δ0 _) (iePeerIk (.snd (.snd (.var .zero))))
  have h2 := cost_isSpkRevealedE nSpk
    (.fst (.snd (.var .zero)) : E2EExpr Δ0 _) (iePeerSpk (.snd (.snd (.var .zero))))
  simp only [keyIndInitCorrClauseE, ieFresh, iePeerIk, iePeerSpk, ieSpkHon, ieOpkHon,
    cost_orE, eLet, v, Ext.wk, Expr.cost] at h1 h2 ⊢
  omega

attribute [local irreducible] keyIndInitCorrClauseE

@[expose] def optPow8EqE {Γ : List (Ty (e2eSig ℓ))}
    (aE bE : E2EExpr Γ (.opt (PB 32))) : E2EExpr Γ .bool :=
  eLet (.pair aE bE) fun ab =>
    eCaseOpt (.fst (v ab))
      (isNoneE (.snd (v ab)))
      (fun a => eCaseOpt (.snd (v ab))
        (.bool false)
        (fun b => ePure (.pbytesEq 32 32) (.pair (eCrypt .pow8 (v a)) (eCrypt .pow8 (v b)))))

theorem eval_optPow8EqE (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (aE bE : E2EExpr Γ (.opt (PB 32))) (ρ : Env Γ) :
    (optPow8EqE aE bE).eval ρ =
      ((aE.eval ρ).map P.pow8 == (bE.eval ρ).map P.pow8) := by
  simp only [optPow8EqE, eLet, eCaseOpt, v, Ext.wk,
    Expr.eval, eval_isNoneE, eval_e2ePureOp, e2ePureOp_eval_pbytesEq, eval_e2eCryptoOp_pow8 hP,
    Env.get]
  cases aE.eval ρ with
  | none =>
    cases bE.eval ρ with
    | none => rfl
    | some _ => rfl
  | some _ =>
    cases bE.eval ρ with
    | none => rfl
    | some _ => rfl

theorem cost_optPow8EqE {Γ : List (Ty (e2eSig ℓ))}
    (aE bE : E2EExpr Γ (.opt (PB 32))) :
    (optPow8EqE aE bE).cost ≤ aE.cost + bE.cost + 96 := by
  simp only [optPow8EqE, cost_isNoneE, eLet, eCaseOpt, v, Ext.wk,
    Expr.cost, cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, PNat.val_ofNat]
  omega

attribute [local irreducible] optPow8EqE

@[expose] def keyIndPartnerE {Γ : List (Ty (e2eSig ℓ))}
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) : E2EExpr Γ .bool :=
  eLet (.pair sE rE) fun sr =>
    .and
      (.and
        (.and
          (.and
            (.and
              (.and
                (ePure (.pbytesEq 32 32)
                  (.pair (eCrypt .pow8 (hdrIkA (ieHdr (.fst (v sr)))))
                         (eCrypt .pow8 (hdrIkA (reHdr (.snd (v sr)))))))
                (ePure (.pbytesEq 32 32)
                  (.pair (eCrypt .pow8 (iePeerIk (.fst (v sr))))
                         (eCrypt .pow8 (reIk (.snd (v sr)))))))
              (ePure (.pbytesEq 32 32)
                (.pair (eCrypt .pow8 (iePeerSpk (.fst (v sr))))
                       (eCrypt .pow8 (reSpk (.snd (v sr)))))))
            (optPow8EqE (iePeerOpk (.fst (v sr))) (reOpk (.snd (v sr)))))
          (ePure (.pbytesEq 32 32)
            (.pair (hdrEkA (ieHdr (.fst (v sr)))) (hdrEkA (reHdr (.snd (v sr)))))))
        (ePure (.pbytesEq 1568 1568)
          (.pair (iePeerPq (.fst (v sr))) (rePq (.snd (v sr))))))
      (ePure (.pbytesEq 1568 1568)
        (.pair (hdrKemCt (ieHdr (.fst (v sr)))) (hdrKemCt (reHdr (.snd (v sr))))))

theorem eval_keyIndPartnerE (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    {Γ : List (Ty (e2eSig ℓ))}
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) (ρ : Env Γ)
    {s : SignalPqxdh.KeyIndInitiatorEntry S} {r : SignalPqxdh.KeyIndRespEntry S}
    (hs : sE.eval ρ = e2eInitiatorEntryToVal s)
    (hr : rE.eval ρ = e2eRespEntryToVal r) :
    (keyIndPartnerE sE rE).eval ρ = SignalPqxdh.keyIndPartner P s r := by
  simp only [keyIndPartnerE, SignalPqxdh.keyIndPartner, eLet,
    ieHdr, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
    reHdr, reIk, reSpk, reOpk, rePq, hdrIkA, hdrEkA, hdrKemCt, hdrV,
    e2eInitiatorEntryToVal, e2eRespEntryToVal,
    v, Ext.wk, Expr.eval, eval_optPow8EqE hP,
    eval_e2ePureOp, e2ePureOp_eval_pbytesEq, eval_e2eCryptoOp_pow8 hP, Env.get, hs, hr]

theorem cost_keyIndPartnerE {Γ : List (Ty (e2eSig ℓ))}
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) :
    (keyIndPartnerE sE rE).cost ≤ sE.cost + rE.cost + 6900 := by
  let Δ0 := (e2eInitiatorEntryTy ℓ S).prod (e2eRespEntryTy ℓ S) :: Γ
  have hopk := cost_optPow8EqE
    (iePeerOpk (.fst (.var .zero)) : E2EExpr Δ0 _) (reOpk (.snd (.var .zero)))
  simp only [keyIndPartnerE, ieHdr, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
    reHdr, reIk, reSpk, reOpk, rePq, hdrIkA, hdrEkA, hdrKemCt,
    eLet, v, Ext.wk, Expr.cost,
    cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, PNat.val_ofNat] at hopk ⊢
  omega

attribute [local irreducible] keyIndPartnerE

@[expose] def isKeyIndInitStillFreshE (nId nSpk nResp : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) : E2EExpr Γ .bool :=
  eLet (.pair principalsE (.pair spkBundlesE (.pair respE sE))) fun p =>
    .and
      (.and
        (keyIndInitCorrClauseE nId nSpk
          (.fst (v p)) (.fst (.snd (v p))) (.snd (.snd (.snd (v p)))))
        (.not (ieRev (.snd (.snd (.snd (v p)))))))
      (.not (eAny nResp (.fst (.snd (.snd (v p)))) fun r =>
        .not (orE
          (.not (keyIndPartnerE (.snd (.snd (.snd (v p)))) (v r)))
          (.and (reSendHon (v r)) (.not (reRev (v r)))))))

theorem eval_isKeyIndInitStillFreshE (nId nSpk nResp : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) (ρ : Env Γ)
    {principals : List (ℕ × SignalPqxdh.PrincipalEntry)}
    {spkBundles : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    {respSessions : List (SignalPqxdh.KeyIndRespEntry S)}
    {s : SignalPqxdh.KeyIndInitiatorEntry S}
    (hp : principalsE.eval ρ = principals.map (Prod.map id e2ePrincipalEntryToVal))
    (hb : spkBundlesE.eval ρ = spkBundles.map (Prod.map id e2eSpkBundleEntryToVal))
    (hr : respE.eval ρ = respSessions.map e2eRespEntryToVal)
    (hs : sE.eval ρ = e2eInitiatorEntryToVal s)
    (hId : principals.length ≤ nId) (hSpk : spkBundles.length ≤ nSpk)
    (hResp : respSessions.length ≤ nResp) :
    (isKeyIndInitStillFreshE nId nSpk nResp principalsE spkBundlesE respE sE).eval ρ =
      SignalPqxdh.isKeyIndInitStillFresh P true principals spkBundles respSessions s := by
  simp only [isKeyIndInitStillFreshE, SignalPqxdh.isKeyIndInitStillFresh, list_all_eq_not_any_not,
    eLet, eAny, v, Ext.wk, Expr.eval, Env.get, hp, hb, hr, hs, take_map_le _ hResp, List.any_map]
  rw [eval_keyIndInitCorrClauseE (principals := principals) (spkBundles := spkBundles) (s := s)
      nId nSpk hP _ _ _ _ rfl rfl rfl hId hSpk]
  congr 1
  congr 1
  apply List.any_congr rfl
  intro r
  simp only [Function.comp_apply, Expr.eval, eval_orE]
  rw [eval_keyIndPartnerE (s := s) (r := r) hP _ _ _ rfl rfl]
  rfl

theorem cost_isKeyIndInitStillFreshE (nId nSpk nResp : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) :
    (isKeyIndInitStillFreshE nId nSpk nResp principalsE spkBundlesE respE sE).cost ≤
      principalsE.cost + spkBundlesE.cost + respE.cost + sE.cost +
        96 * nId + 104 * nSpk + 7000 * nResp + 240 := by
  let Δ0 :=
    (Ty.list (.prod .nat e2ePrincipalEntryTy)).prod
      ((Ty.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)).prod
        ((Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S))) :: Γ
  have hc := cost_keyIndInitCorrClauseE nId nSpk
    (.fst (.var .zero) : E2EExpr Δ0 _) (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero))))
  have hp := cost_keyIndPartnerE
    (.snd (.snd (.snd (.var (.succ .zero)))) : E2EExpr (e2eRespEntryTy ℓ S :: Δ0) _) (.var .zero)
  simp only [Expr.cost] at hc hp
  unfold isKeyIndInitStillFreshE
  simp only [ieRev, reSendHon, reRev, cost_orE, eLet, eAny, v, Ext.wk, Expr.cost, Nat.mul_add]
  have hpM := Nat.mul_le_mul_left nResp hp
  omega

attribute [local irreducible] isKeyIndInitStillFreshE

@[expose] def respPartnerStepE {Γ : List (Ty (e2eSig ℓ))} :
    E2EExpr (e2eInitiatorEntryTy ℓ S :: .prod .bool .bool ::
      .prod (.list (e2eInitiatorEntryTy ℓ S)) (.prod (e2eRespEntryTy ℓ S) (.prod .bool .bool)) :: Γ)
      (.prod .bool .bool) :=
  .letE (keyIndPartnerE (.var .zero) (.fst (.snd (.var (.succ (.succ .zero))))))
    (.pair
      (orE (.var .zero) (.fst (.var (.succ (.succ .zero)))))
      (.and
        (orE (.not (.var .zero))
          (.and (.not (ieRev (.var (.succ .zero))))
            (.and (ieFresh (.var (.succ .zero)))
              (orE
                (orE (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                  (.and (ieSpkHon (.var (.succ .zero)))
                    (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))))
                (ieOpkHon (.var (.succ .zero)))))))
        (.snd (.var (.succ (.succ .zero))))))

private theorem foldr_respPartnerStepE (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    {Γ : List (Ty (e2eSig ℓ))}
    (ρ' : Env (.prod (.list (e2eInitiatorEntryTy ℓ S))
      (.prod (e2eRespEntryTy ℓ S) (.prod .bool .bool)) :: Γ))
    {r : SignalPqxdh.KeyIndRespEntry S} {a b : Bool}
    (hr : (ρ'.get .zero).2.1 = e2eRespEntryToVal r) (ha : (ρ'.get .zero).2.2.1 = a)
    (hb : (ρ'.get .zero).2.2.2 = b) :
    ∀ ss : List (SignalPqxdh.KeyIndInitiatorEntry S),
      (ss.map e2eInitiatorEntryToVal).foldr
        (fun x acc => (respPartnerStepE (P := P) (C := C) (K := K) (decT := decT)
          (encT := encT)).eval (.cons x (.cons (t := .prod .bool .bool) acc ρ'))) (false, true) =
      (ss.any (fun s => SignalPqxdh.keyIndPartner P s r),
       ss.all (fun s => !SignalPqxdh.keyIndPartner P s r ||
         (!s.revealed && (s.fresh && ((a || (s.spkHonest && b)) || s.opkHonest)))))
  | [] => rfl
  | s :: ss => by
    rw [List.map_cons, List.foldr_cons, foldr_respPartnerStepE hP ρ' hr ha hb ss]
    simp only [respPartnerStepE, Expr.eval, eval_orE]
    rw [eval_keyIndPartnerE (s := s) (r := r) hP _ _ _ rfl (by simp only [Expr.eval, Env.get, hr])]
    simp only [ieRev, ieFresh, ieSpkHon, ieOpkHon, Expr.eval, Env.get,
      e2eInitiatorEntryToVal, ha, hb, List.any_cons, List.all_cons]

theorem cost_respPartnerStepE {Γ : List (Ty (e2eSig ℓ))} :
    (respPartnerStepE (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := Γ)).cost ≤ 7090 := by
  let Δ := e2eInitiatorEntryTy ℓ S :: .prod .bool .bool ::
    .prod (.list (e2eInitiatorEntryTy ℓ S)) (.prod (e2eRespEntryTy ℓ S) (.prod .bool .bool)) :: Γ
  have hp := cost_keyIndPartnerE
    (.var .zero : E2EExpr Δ _) (.fst (.snd (.var (.succ (.succ .zero)))))
  simp only [respPartnerStepE, ieRev, ieFresh, ieSpkHon, ieOpkHon, cost_orE, Expr.cost] at hp ⊢
  omega

@[expose] def respPartnerFoldE (nInit : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (initE : E2EExpr Γ (.list (e2eInitiatorEntryTy ℓ S)))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) (aE bE : E2EExpr Γ .bool) :
    E2EExpr Γ (.prod .bool .bool) :=
  .letE (.pair initE (.pair rE (.pair aE bE)))
    (.foldrB nInit (.fst (.var .zero)) (.pair (.bool false) (.bool true)) respPartnerStepE)

theorem eval_respPartnerFoldE (nInit : ℕ) (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    {Γ : List (Ty (e2eSig ℓ))}
    (initE : E2EExpr Γ (.list (e2eInitiatorEntryTy ℓ S)))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) (aE bE : E2EExpr Γ .bool) (ρ : Env Γ)
    {sessions : List (SignalPqxdh.KeyIndInitiatorEntry S)} {r : SignalPqxdh.KeyIndRespEntry S}
    {a b : Bool}
    (hi : initE.eval ρ = sessions.map e2eInitiatorEntryToVal)
    (hr : rE.eval ρ = e2eRespEntryToVal r) (ha : aE.eval ρ = a) (hb : bE.eval ρ = b)
    (hInit : sessions.length ≤ nInit) :
    (respPartnerFoldE nInit initE rE aE bE).eval ρ =
      (sessions.any (fun s => SignalPqxdh.keyIndPartner P s r),
       sessions.all (fun s => !SignalPqxdh.keyIndPartner P s r ||
         (!s.revealed && (s.fresh && ((a || (s.spkHonest && b)) || s.opkHonest))))) := by
  simp only [respPartnerFoldE, Expr.eval, Env.get, hi, take_map_le _ hInit]
  exact foldr_respPartnerStepE hP _ (by simp only [Env.get, hr]) (by simp only [Env.get, ha])
    (by simp only [Env.get, hb]) sessions

theorem cost_respPartnerFoldE (nInit : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (initE : E2EExpr Γ (.list (e2eInitiatorEntryTy ℓ S)))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) (aE bE : E2EExpr Γ .bool) :
    (respPartnerFoldE nInit initE rE aE bE).cost ≤
      initE.cost + rE.cost + aE.cost + bE.cost + 7100 * nInit + 20 := by
  have hs := cost_respPartnerStepE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ)
  have hM := Nat.mul_le_mul_left nInit (Nat.add_le_add_right hs 1)
  simp only [respPartnerFoldE, Expr.cost] at hM ⊢
  omega

attribute [local irreducible] respPartnerFoldE

/-- Checks `isKeyIndRespStillFresh`, evaluating peer-key corruption lookups once against `r` up to `pow8`. -/
@[expose] def isKeyIndRespStillFreshE (nId nSpk nInit : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (initE : E2EExpr Γ (.list (e2eInitiatorEntryTy ℓ S)))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) : E2EExpr Γ .bool :=
  eLet (.pair principalsE (.pair spkBundlesE (.pair initE rE))) fun p =>
    .and
      (.and (.not (reRev (.snd (.snd (.snd (v p)))))) (reSendHon (.snd (.snd (.snd (v p))))))
      (.letE
        (.pair
          (isHonestUncorruptedPeerSomeE nId (.fst (v p)) (reIk (.snd (.snd (.snd (v p))))))
          (.pair
            (.not (isSpkRevealedE nSpk (.fst (.snd (v p))) (reSpk (.snd (.snd (.snd (v p)))))))
            (isHonestUncorruptedPeerSomeE nId (.fst (v p))
              (hdrIkA (reHdr (.snd (.snd (.snd (v p)))))))))
        (.letE
          (respPartnerFoldE nInit (.fst (.snd (.snd (.var (.succ .zero)))))
            (.snd (.snd (.snd (.var (.succ .zero))))) (.fst (.var .zero))
            (.fst (.snd (.var .zero))))
          (.ite (.fst (.var .zero)) (.snd (.var .zero))
            (.and (.snd (.snd (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero))))))))

theorem eval_isKeyIndRespStillFreshE (nId nSpk nInit : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (initE : E2EExpr Γ (.list (e2eInitiatorEntryTy ℓ S)))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) (ρ : Env Γ)
    {principals : List (ℕ × SignalPqxdh.PrincipalEntry)}
    {spkBundles : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    {sessions : List (SignalPqxdh.KeyIndInitiatorEntry S)}
    {r : SignalPqxdh.KeyIndRespEntry S}
    (hp : principalsE.eval ρ = principals.map (Prod.map id e2ePrincipalEntryToVal))
    (hb : spkBundlesE.eval ρ = spkBundles.map (Prod.map id e2eSpkBundleEntryToVal))
    (hi : initE.eval ρ = sessions.map e2eInitiatorEntryToVal)
    (hr : rE.eval ρ = e2eRespEntryToVal r)
    (hId : principals.length ≤ nId) (hSpk : spkBundles.length ≤ nSpk)
    (hInit : sessions.length ≤ nInit) :
    (isKeyIndRespStillFreshE nId nSpk nInit principalsE spkBundlesE initE rE).eval ρ =
      SignalPqxdh.isKeyIndRespStillFresh P true principals spkBundles sessions r := by
  simp only [isKeyIndRespStillFreshE, SignalPqxdh.isKeyIndRespStillFresh, Bool.true_and,
    eLet, v, Ext.wk, Expr.eval, hp, hb, hi, hr]
  rw [eval_isHonestUncorruptedPeerSomeE (principals := principals) (pk := r.respIkPk)
      nId hP _ _ _ rfl rfl hId,
    eval_isHonestUncorruptedPeerSomeE (principals := principals) (pk := r.hdr.ikAPk)
      nId hP _ _ _ rfl rfl hId,
    eval_isSpkRevealedE (spkBundles := spkBundles) (pk := r.spkPk)
      nSpk hP _ _ _ rfl rfl hSpk,
    eval_respPartnerFoldE (sessions := sessions) (r := r)
      (a := (SignalPqxdh.isHonestUncorruptedPeer P principals r.respIkPk).isSome)
      (b := !SignalPqxdh.isSpkRevealed P spkBundles r.spkPk)
      nInit hP _ _ _ _ _ rfl rfl rfl rfl hInit]
  have hall :
      sessions.all (fun s => !SignalPqxdh.keyIndPartner P s r ||
        (!s.revealed && (s.fresh &&
          (((SignalPqxdh.isHonestUncorruptedPeer P principals r.respIkPk).isSome ||
            (s.spkHonest && !SignalPqxdh.isSpkRevealed P spkBundles r.spkPk)) ||
            s.opkHonest)))) =
      sessions.all (fun s => !SignalPqxdh.keyIndPartner P s r ||
        (!s.revealed && SignalPqxdh.keyIndInitCorruptionClause P true principals spkBundles s)) := by
    apply List.all_congr rfl
    intro s
    cases hps : SignalPqxdh.keyIndPartner P s r with
    | false => rfl
    | true =>
      simp only [SignalPqxdh.keyIndPartner, Bool.and_eq_true, beq_iff_eq] at hps
      simp only [SignalPqxdh.keyIndInitCorruptionClause, ↓reduceIte,
        SignalPqxdh.isHonestUncorruptedPeer, SignalPqxdh.findHonestPrincipal,
        SignalPqxdh.isSpkRevealed, hps.1.1.1.1.1.2, hps.1.1.1.1.2]
  rw [hall]
  rfl

theorem cost_isKeyIndRespStillFreshE (nId nSpk nInit : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExpr Γ (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExpr Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)))
    (initE : E2EExpr Γ (.list (e2eInitiatorEntryTy ℓ S)))
    (rE : E2EExpr Γ (e2eRespEntryTy ℓ S)) :
    (isKeyIndRespStillFreshE nId nSpk nInit principalsE spkBundlesE initE rE).cost ≤
      principalsE.cost + spkBundlesE.cost + initE.cost + rE.cost +
        7100 * nInit + 192 * nId + 104 * nSpk + 400 := by
  let Δ0 :=
    (Ty.list (.prod .nat e2ePrincipalEntryTy)).prod
      ((Ty.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)).prod
        ((Ty.list (e2eInitiatorEntryTy ℓ S)).prod (e2eRespEntryTy ℓ S))) :: Γ
  let Δ1 := ((Ty.bool : Ty (e2eSig ℓ)).prod (Ty.prod .bool .bool)) :: Δ0
  have hh1 := cost_isHonestUncorruptedPeerSomeE nId
    (.fst (.var .zero) : E2EExpr Δ0 _) (reIk (.snd (.snd (.snd (.var .zero)))))
  have hh2 := cost_isHonestUncorruptedPeerSomeE nId
    (.fst (.var .zero) : E2EExpr Δ0 _) (hdrIkA (reHdr (.snd (.snd (.snd (.var .zero))))))
  have hspk := cost_isSpkRevealedE nSpk
    (.fst (.snd (.var .zero)) : E2EExpr Δ0 _) (reSpk (.snd (.snd (.snd (.var .zero)))))
  have hf := cost_respPartnerFoldE nInit
    (.fst (.snd (.snd (.var (.succ .zero)))) : E2EExpr Δ1 _)
    (.snd (.snd (.snd (.var (.succ .zero))))) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
  unfold isKeyIndRespStillFreshE
  simp only [reRev, reSendHon, reHdr, hdrIkA, reSpk, reIk,
    eLet, v, Ext.wk, Expr.cost] at hh1 hh2 hspk hf ⊢
  omega

attribute [local irreducible] isKeyIndRespStillFreshE

@[expose] def initStillFreshStepCost (nId nSpk nResp : ℕ) : ℕ :=
  96 * nId + 104 * nSpk + 7000 * nResp + 300

@[expose] def respStillFreshStepCost (nId nSpk nInit : ℕ) : ℕ :=
  7100 * nInit + 192 * nId + 104 * nSpk + 460

@[expose] def allTestedSessionsFreshBoundedCost (nInit nResp nId nSpk : ℕ) : ℕ :=
  nInit * initStillFreshStepCost nId nSpk nResp +
    nResp * respStillFreshStepCost nId nSpk nInit + 32

/-- Bounded scan for `allTestedSessionsFresh P st`. -/
@[expose] def allTestedSessionsFreshBoundedE (nInit nResp nId nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) : E2EExpr Γ .bool :=
  eLet stE fun st =>
    .and
      (.not (eAny nInit (stSess (v st)) fun s =>
        .not (orE
          (.not (ieTested (v s)))
          (isKeyIndInitStillFreshE nId nSpk nResp
            (stPrin (v st)) (stSpk (v st)) (stResp (v st)) (v s)))))
      (.not (eAny nResp (stResp (v st)) fun r =>
        .not (orE
          (.not (reTested (v r)))
          (isKeyIndRespStillFreshE nId nSpk nInit
            (stPrin (v st)) (stSpk (v st)) (stSess (v st)) (v r)))))

theorem eval_allTestedSessionsFreshBoundedE (nInit nResp nId nSpk : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : SignalPqxdh.KeyIndState S}
    (hst : stE.eval ρ = e2eKeyIndStateToVal st)
    (hInit : st.sessions.length ≤ nInit) (hResp : st.respSessions.length ≤ nResp)
    (hId : st.principals.length ≤ nId) (hSpk : st.spkBundles.length ≤ nSpk) :
    (allTestedSessionsFreshBoundedE nInit nResp nId nSpk stE).eval ρ =
      allTestedSessionsFresh P st := by
  simp only [allTestedSessionsFreshBoundedE, allTestedSessionsFresh, list_all_eq_not_any_not,
    stSess, stResp, e2eKeyIndStateToVal, eLet, eAny, v, Ext.wk, Expr.eval, Env.get, hst,
    take_map_le _ hInit, take_map_le _ hResp, List.any_map]
  congr 1
  · congr 1
    apply List.any_congr rfl
    intro s
    simp only [Function.comp_apply, Expr.eval, eval_orE]
    rw [eval_isKeyIndInitStillFreshE (principals := st.principals) (spkBundles := st.spkBundles)
      (respSessions := st.respSessions) (s := s) nId nSpk nResp hP _ _ _ _ _
      rfl rfl rfl rfl hId hSpk hResp]
    rfl
  · congr 1
    apply List.any_congr rfl
    intro r
    simp only [Function.comp_apply, Expr.eval, eval_orE]
    rw [eval_isKeyIndRespStillFreshE (principals := st.principals) (spkBundles := st.spkBundles)
      (sessions := st.sessions) (r := r) nId nSpk nInit hP _ _ _ _ _
      rfl rfl rfl rfl hId hSpk hInit]
    rfl

theorem cost_allTestedSessionsFreshBoundedE (nInit nResp nId nSpk : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (allTestedSessionsFreshBoundedE nInit nResp nId nSpk stE).cost ≤
      stE.cost + allTestedSessionsFreshBoundedCost nInit nResp nId nSpk := by
  let Δ0 := e2eKeyIndStateTy ℓ S :: Γ
  have hs := cost_isKeyIndInitStillFreshE nId nSpk nResp
    (stPrin (.var (.succ .zero)) : E2EExpr (e2eInitiatorEntryTy ℓ S :: Δ0) _)
    (stSpk (.var (.succ .zero))) (stResp (.var (.succ .zero))) (.var .zero)
  have hr := cost_isKeyIndRespStillFreshE nId nSpk nInit
    (stPrin (.var (.succ .zero)) : E2EExpr (e2eRespEntryTy ℓ S :: Δ0) _)
    (stSpk (.var (.succ .zero))) (stSess (.var (.succ .zero))) (.var .zero)
  unfold allTestedSessionsFreshBoundedE allTestedSessionsFreshBoundedCost
    initStillFreshStepCost respStillFreshStepCost
  simp only [stSess, stResp, stPrin, stSpk, ieTested, reTested, cost_orE,
    eLet, eAny, v, Ext.wk, Expr.cost, Nat.mul_add] at hs hr ⊢
  have hsM := Nat.mul_le_mul_left nInit hs
  have hrM := Nat.mul_le_mul_left nResp hr
  simp only [Nat.mul_add] at hsM hrM
  omega

attribute [local irreducible] allTestedSessionsFreshBoundedE

@[expose] def allTestedSessionsFreshCost (S : SignalPqxdh.Setup) : ℕ :=
  allTestedSessionsFreshBoundedCost S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot

@[expose] def allTestedSessionsFreshE {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) : E2EExpr Γ .bool :=
  allTestedSessionsFreshBoundedE S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot stE

theorem eval_allTestedSessionsFreshE (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : SignalPqxdh.KeyIndState S}
    (hst : stE.eval ρ = e2eKeyIndStateToVal st) (hSetup : KeyIndSetupBounded S st) :
    (allTestedSessionsFreshE stE).eval ρ = allTestedSessionsFresh P st :=
  eval_allTestedSessionsFreshBoundedE S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot hP stE ρ hst
    hSetup.sessions_le hSetup.respSessions_le hSetup.principals_le hSetup.spkBundles_le

theorem cost_allTestedSessionsFreshE {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (allTestedSessionsFreshE stE).cost ≤ stE.cost + allTestedSessionsFreshCost S :=
  cost_allTestedSessionsFreshBoundedE S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot stE

@[expose] def allTestedSessionsFreshC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  .ret (allTestedSessionsFreshE stE)

theorem eval_allTestedSessionsFreshC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : SignalPqxdh.KeyIndState S}
    (hst : stE.eval ρ = e2eKeyIndStateToVal st) (hSetup : KeyIndSetupBounded S st) :
    (allTestedSessionsFreshC I₀ stE).eval ρ = pure (allTestedSessionsFresh P st) := by
  simp only [allTestedSessionsFreshC, Comp.eval, eval_allTestedSessionsFreshE hP stE ρ hst hSetup]

theorem cost_allTestedSessionsFreshC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (allTestedSessionsFreshC I₀ stE).cost ≤ stE.cost + allTestedSessionsFreshCost S + 1 := by
  have h := cost_allTestedSessionsFreshE stE
  simp only [allTestedSessionsFreshC, Comp.cost]
  omega

@[simp] theorem queries_allTestedSessionsFreshC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S))
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (allTestedSessionsFreshC I₀ stE).queries w (fun _ => 0) = 0 := rfl

attribute [local irreducible] allTestedSessionsFreshE allTestedSessionsFreshC

@[expose] def finishPrefixBoundedCost (qStart nInit nResp nId nSpk : ℕ) : ℕ :=
  allTestedSessionsFreshBoundedCost nInit nResp nId nSpk + 2 * drvWonCost qStart + 64

@[expose] def finishPrefixBoundedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nInit nResp nId nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  .bind (.ret (.pair σE (.pair b'E flipE)))
    (.ite (.not (drvPaused (.fst .v0)))
      (.ret (.bool false))
      (.ite (.not (allTestedSessionsFreshBoundedE nInit nResp nId nSpk (drvSt (.fst .v0))))
        (.bind (.sample (I := stepAIface ℓ I₀) UniformSamplerTag.bool .unit)
          (.ret (boolXorE .v0 (.snd (.snd .v1)))))
        (.ret (boolXorE
          (.ite (drvWonE qStart (.fst .v0) (.bool true))
            (.bool true)
            (.ite (drvWonE qStart (.fst .v0) (.bool false))
              (.bool false)
              (.fst (.snd .v0))))
          (.snd (.snd .v0))))))

private theorem eval_finishPrefix_core {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (nWon : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E flipE : E2EExpr Γ .bool)
    (freshE : E2EExpr ((e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ) .bool)
    (ρ : Env Γ) (σ : BHE2EDrvState S ℓ)
    (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ nWon)
    (hFresh : freshE.eval (.cons (e2eDrvStateEnc σ, (b'E.eval ρ, flipE.eval ρ)) ρ) =
      allTestedSessionsFresh P σ.st) :
    (Comp.bind (.ret (.pair σE (.pair b'E flipE)))
      (.ite (.not (drvPaused (.fst .v0)))
        (.ret (.bool false))
        (.ite (.not freshE)
          (.bind (.sample (I := stepAIface ℓ I₀) UniformSamplerTag.bool .unit)
            (.ret (boolXorE .v0 (.snd (.snd .v1)))))
          (.ret (boolXorE
            (.ite (drvWonE nWon (.fst .v0) (.bool true))
              (.bool true)
              (.ite (drvWonE nWon (.fst .v0) (.bool false))
                (.bool false)
                (.fst (.snd .v0))))
            (.snd (.snd .v0))))))).eval ρ =
      (stepAIface ℓ I₀).liftP (bhShallowFinishPrefix P σ (b'E.eval ρ) (flipE.eval ρ)) := by
  simp only [Comp.eval, Expr.eval, pure_bind, hσ, bhShallowFinishPrefix]
  cases hp : σ.paused with
  | false =>
    simp only [drvPaused, e2eDrvStateEnc, Expr.v0, Expr.eval, Env.get, hp,
      Bool.not_false, ↓reduceIte, liftP_pure]
  | true =>
    have hp' :
        (drvPaused (O := e2eOps ℓ P C K decT encT) (.fst .v0)).eval
          (.cons (t := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool))
            (e2eDrvStateEnc σ, (b'E.eval ρ, flipE.eval ρ)) ρ) = true := by
      simp only [drvPaused, e2eDrvStateEnc, Expr.v0, Expr.eval, Env.get, hp]
    simp only [hp', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFresh]
    cases hf : allTestedSessionsFresh P σ.st with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Expr.v0, Expr.v1, Expr.eval, Env.get,
        eval_boolXorE, liftP_bind, liftP_pure]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, liftP_pure,
        eval_boolXorE, Expr.v0, Expr.eval, Env.get]
      rw [eval_drvWonE (σ := σ) nWon _ _ _ rfl hInsts,
        eval_drvWonE (σ := σ) nWon _ _ _ rfl hInsts]
      rfl

private theorem cost_finishPrefix_core {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (nWon freshBound : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E flipE : E2EExpr Γ .bool)
    (freshE : E2EExpr ((e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ) .bool)
    (hFresh : freshE.cost ≤ freshBound) :
    (Comp.bind (.ret (.pair σE (.pair b'E flipE)))
      (.ite (.not (drvPaused (.fst .v0)))
        (.ret (.bool false))
        (.ite (.not freshE)
          (.bind (.sample (I := stepAIface ℓ I₀) UniformSamplerTag.bool .unit)
            (.ret (boolXorE .v0 (.snd (.snd .v1)))))
          (.ret (boolXorE
            (.ite (drvWonE nWon (.fst .v0) (.bool true))
              (.bool true)
              (.ite (drvWonE nWon (.fst .v0) (.bool false))
                (.bool false)
                (.fst (.snd .v0))))
            (.snd (.snd .v0))))))).cost ≤
      σE.cost + b'E.cost + flipE.cost + freshBound + 2 * drvWonCost nWon + 50 := by
  let Δ0 := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ
  have hwT := cost_drvWonE nWon (.fst .v0 : E2EExpr Δ0 _) (.bool true)
  have hwF := cost_drvWonE nWon (.fst .v0 : E2EExpr Δ0 _) (.bool false)
  simp only [drvPaused, cost_boolXorE, Expr.v0, Expr.v1, Comp.cost, Expr.cost] at hwT hwF ⊢
  omega

theorem eval_finishPrefixBoundedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nInit nResp nId nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) (ρ : Env Γ)
    (σ : BHE2EDrvState S ℓ)
    (_ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (_qep : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart)
    (hInit : σ.st.sessions.length ≤ nInit)
    (hResp : σ.st.respSessions.length ≤ nResp)
    (hId : σ.st.principals.length ≤ nId)
    (hSpk : σ.st.spkBundles.length ≤ nSpk) :
    (finishPrefixBoundedC I₀ qStart nInit nResp nId nSpk σE b'E flipE).eval ρ =
      (stepAIface ℓ I₀).liftP
        (bhShallowFinishPrefix P σ (b'E.eval ρ) (flipE.eval ρ)) :=
  eval_finishPrefix_core I₀ qStart σE b'E flipE _ ρ σ hσ hInsts
    (eval_allTestedSessionsFreshBoundedE nInit nResp nId nSpk hP _ _ rfl hInit hResp hId hSpk)

theorem cost_finishPrefixBoundedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nInit nResp nId nSpk : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    (finishPrefixBoundedC I₀ qStart nInit nResp nId nSpk σE b'E flipE).cost ≤
      σE.cost + b'E.cost + flipE.cost + finishPrefixBoundedCost qStart nInit nResp nId nSpk := by
  let Δ0 := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ
  have hst : (drvSt (.fst .v0) : E2EExpr Δ0 _).cost ≤ 14 := by
    simp [drvSt, Expr.v0, Expr.cost]
  have hf :
      (allTestedSessionsFreshBoundedE nInit nResp nId nSpk (drvSt (.fst .v0) : E2EExpr Δ0 _)).cost ≤
        allTestedSessionsFreshBoundedCost nInit nResp nId nSpk + 14 := by
    have h0 := cost_allTestedSessionsFreshBoundedE nInit nResp nId nSpk
      (drvSt (.fst .v0) : E2EExpr Δ0 _)
    omega
  have hc := cost_finishPrefix_core I₀ qStart _ σE b'E flipE _ hf
  unfold finishPrefixBoundedC finishPrefixBoundedCost
  omega

@[simp] theorem queries_finishPrefixBoundedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nInit nResp nId nSpk : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool)
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (finishPrefixBoundedC I₀ qStart nInit nResp nId nSpk σE b'E flipE).queries w (fun _ => 0) =
      0 := by
  simp [finishPrefixBoundedC, Comp.queries]

attribute [local irreducible] finishPrefixBoundedC

@[expose] def finishPrefixCost (S : SignalPqxdh.Setup) (qStart _nAdv : ℕ) : ℕ :=
  finishPrefixBoundedCost qStart S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot

/-- End-of-game freshness check and bit decision `bhShallowFinishPrefix`. -/
@[expose] def finishPrefixC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart _nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  finishPrefixBoundedC I₀ qStart S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot σE b'E flipE

theorem eval_finishPrefixC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) (ρ : Env Γ)
    (σ : BHE2EDrvState S ℓ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart)
    (hSetup : KeyIndSetupBounded S σ.st) :
    (finishPrefixC I₀ qStart nAdv σE b'E flipE).eval ρ =
      (stepAIface ℓ I₀).liftP
        (bhShallowFinishPrefix P σ (b'E.eval ρ) (flipE.eval ρ)) :=
  eval_finishPrefixBoundedC I₀ qStart S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot
    σE b'E flipE ρ σ ki qep hP hσ hInsts
    hSetup.sessions_le hSetup.respSessions_le hSetup.principals_le hSetup.spkBundles_le

theorem cost_finishPrefixC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    (finishPrefixC I₀ qStart nAdv σE b'E flipE).cost ≤
      σE.cost + b'E.cost + flipE.cost + finishPrefixCost S qStart nAdv :=
  cost_finishPrefixBoundedC I₀ qStart S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot σE b'E flipE

@[simp] theorem queries_finishPrefixC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool)
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (finishPrefixC I₀ qStart nAdv σE b'E flipE).queries w (fun _ => 0) = 0 :=
  queries_finishPrefixBoundedC I₀ qStart S.N_send_tot S.N_recv_tot S.N_id S.N_spk_tot
    σE b'E flipE w

attribute [local irreducible] finishPrefixC

@[expose] def testedInitSessionsFreshE (nInst nSend nId nSpk nRecv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) : E2EExpr Γ .bool :=
  eLet stE fun st =>
    let testedListE : E2EExpr (e2eKeyIndStateTy ℓ S :: Γ) (.list (e2eInitiatorEntryTy ℓ S)) :=
      .foldrB nSend (stSess (v st)) .nil (.ite (ieTested .v0) (.cons .v0 .v1) .v1)
    .not (eAny nInst testedListE fun s =>
      .not (isKeyIndInitStillFreshE nId nSpk nRecv
        (stPrin (v st)) (stSpk (v st)) (stResp (v st)) (v s)))

@[expose] def finishPrefixClampedCost (S : SignalPqxdh.Setup) (qStart nAdv : ℕ) : ℕ :=
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  24 * nSend + nInst * initStillFreshStepCost nId nSpk nRecv + 2 * drvWonCost nInst + 160

@[expose] def finishPrefixClampedSize (S : SignalPqxdh.Setup) (qStart nAdv : ℕ) : ℕ :=
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  4 * ReductionDsl.bits nInst + 2 * ReductionDsl.bits nSend + 2 * ReductionDsl.bits nRecv +
    3 * ReductionDsl.bits nId + 2 * ReductionDsl.bits nSpk + 1900

/-- Clamped end-of-game freshness check and bit decision `bhShallowFinishPrefix`. -/
@[expose] def finishPrefixClampedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  .bind (.ret (.pair σE (.pair b'E flipE)))
    (.ite (.not (drvPaused (.fst .v0)))
      (.ret (.bool false))
      (.ite (.not (testedInitSessionsFreshE nInst nSend nId nSpk nRecv (drvSt (.fst .v0))))
        (.bind (.sample (I := stepAIface ℓ I₀) UniformSamplerTag.bool .unit)
          (.ret (boolXorE .v0 (.snd (.snd .v1)))))
        (.ret (boolXorE
          (.ite (drvWonE nInst (.fst .v0) (.bool true))
            (.bool true)
            (.ite (drvWonE nInst (.fst .v0) (.bool false))
              (.bool false)
              (.fst (.snd .v0))))
          (.snd (.snd .v0))))))

@[simp] theorem queries_finishPrefixClampedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool)
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (finishPrefixClampedC I₀ qStart nAdv σE b'E flipE).queries w (fun _ => 0) = 0 := by
  simp [finishPrefixClampedC, Comp.queries]

private theorem foldr_ieTested_filter {Γ : List (Ty (e2eSig ℓ))}
    (ρ0 : Env (e2eKeyIndStateTy ℓ S :: Γ)) :
    ∀ xs : List (SignalPqxdh.KeyIndInitiatorEntry S),
      (xs.map (e2eInitiatorEntryToVal (ℓ := ℓ))).foldr
        (fun x (acc : (Ty.list (e2eInitiatorEntryTy ℓ S)).denote) =>
          if (ieTested (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval
              (.cons x (.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)) = true then
            x :: acc
          else acc)
        [] =
      (xs.filter (·.tested)).map (e2eInitiatorEntryToVal (ℓ := ℓ))
  | [] => rfl
  | s :: rest => by
    rw [List.map_cons, List.foldr_cons, foldr_ieTested_filter ρ0 rest]
    simp only [Expr.eval, ieTested, Env.get, e2eInitiatorEntryToVal, List.filter_cons]
    cases h : s.tested with
    | false => rfl
    | true => simp [e2eInitiatorEntryToVal, h]

private theorem filter_tested_any_not_eq {α : Type} (t : α → Bool) (Q : α → Bool) :
    ∀ xs : List α,
      (xs.filter t).any (fun s => !(Q s)) = xs.any (fun s => !(!(t s) || Q s))
  | [] => rfl
  | s :: rest => by
    simp only [List.filter_cons, List.any_cons]
    cases t s with
    | false =>
      simp [filter_tested_any_not_eq t Q rest]
    | true =>
      simp [filter_tested_any_not_eq t Q rest]

theorem eval_testedInitSessionsFreshE (nInst nSend nId nSpk nRecv : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : SignalPqxdh.KeyIndState S}
    (hst : stE.eval ρ = e2eKeyIndStateToVal st)
    (hTested : (st.sessions.filter (·.tested)).length ≤ nInst)
    (hInit : st.sessions.length ≤ nSend) (hResp : st.respSessions.length ≤ nRecv)
    (hId : st.principals.length ≤ nId) (hSpk : st.spkBundles.length ≤ nSpk)
    (hRespUntested : ∀ r ∈ st.respSessions, r.tested = false) :
    (testedInitSessionsFreshE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nId nSpk nRecv stE).eval ρ =
      allTestedSessionsFresh P st := by
  simp only [testedInitSessionsFreshE, allTestedSessionsFresh, list_all_eq_not_any_not,
    eLet, eAny, v, Ext.wk, Expr.eval, Expr.v0, Expr.v1, Env.get, hst]
  have hSess0 :
      (stSess (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval
        (.cons (e2eKeyIndStateToVal st) ρ) =
      st.sessions.map e2eInitiatorEntryToVal := rfl
  rw [hSess0, take_map_le _ hInit, foldr_ieTested_filter, take_map_le _ hTested, List.any_map]
  have hanyInit :
      (st.sessions.filter (·.tested)).any ((fun x =>
        !((isKeyIndInitStillFreshE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
            nId nSpk nRecv
            (stPrin (.var (.succ .zero))) (stSpk (.var (.succ .zero)))
            (stResp (.var (.succ .zero))) (.var .zero)).eval
              (.cons x (.cons (e2eKeyIndStateToVal st) ρ)))) ∘
        e2eInitiatorEntryToVal) =
      (st.sessions.filter (·.tested)).any (fun s =>
        !(SignalPqxdh.isKeyIndInitStillFresh P true st.principals st.spkBundles
            st.respSessions s)) := by
    apply List.any_congr rfl
    intro s
    simp only [Function.comp_apply]
    rw [eval_isKeyIndInitStillFreshE (principals := st.principals) (spkBundles := st.spkBundles)
      (respSessions := st.respSessions) (s := s) nId nSpk nRecv hP _ _ _ _ _
      rfl rfl rfl rfl hId hSpk hResp]
  have hanyResp :
      st.respSessions.any (fun r =>
        !(!r.tested ||
          SignalPqxdh.isKeyIndRespStillFresh P true st.principals st.spkBundles
            st.sessions r)) = false := by
    rw [List.any_eq_false]
    intro r hr
    simp [hRespUntested r hr]
  rw [hanyInit,
    filter_tested_any_not_eq (fun x : SignalPqxdh.KeyIndInitiatorEntry S => x.tested),
    hanyResp]
  simp

theorem cost_testedInitSessionsFreshE (nInst nSend nId nSpk nRecv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (testedInitSessionsFreshE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nId nSpk nRecv stE).cost ≤
      stE.cost + 24 * nSend + nInst * initStillFreshStepCost nId nSpk nRecv + 32 := by
  let Δs := e2eInitiatorEntryTy ℓ S :: e2eKeyIndStateTy ℓ S :: Γ
  have hs := cost_isKeyIndInitStillFreshE nId nSpk nRecv
    (stPrin (.var (.succ .zero)) : E2EExpr Δs _) (stSpk (.var (.succ .zero)))
    (stResp (.var (.succ .zero))) (.var .zero)
  unfold testedInitSessionsFreshE initStillFreshStepCost
  simp only [stSess, stPrin, stSpk, stResp, ieTested, eLet, eAny, v, Ext.wk, Expr.v0, Expr.v1,
    Expr.cost, Nat.mul_add, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd] at hs ⊢
  have hsM := Nat.mul_le_mul_left nInst hs
  simp only [Nat.mul_add] at hsM
  omega

theorem size_testedInitSessionsFreshE (nInst nSend nId nSpk nRecv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (testedInitSessionsFreshE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nId nSpk nRecv stE).size ≤
      stE.size + ReductionDsl.bits nInst + ReductionDsl.bits nSend +
        ReductionDsl.bits nId + ReductionDsl.bits nSpk + ReductionDsl.bits nRecv + 600 := by
  unfold testedInitSessionsFreshE isKeyIndInitStillFreshE keyIndInitCorrClauseE
    isHonestUncorruptedPeerSomeE isSpkRevealedE keyIndPartnerE optPow8EqE
  simp only [stSess, stPrin, stSpk, stResp, ieTested, ieRev, ieFresh, ieSpkHon, ieOpkHon,
    ieHdr, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, peIkPk, peCorr, beRev, beSpkPk,
    reSendHon, reRev, reHdr, reIk, reSpk, reOpk, rePq, hdrIkA, hdrEkA, hdrKemCt,
    orE, isNoneE, eLet, eAny, eCaseOpt, eFind, v, Ext.wk,
    Expr.v0, Expr.v1, Expr.size, size_e2ePureOp, E2EPureOp.opSize, size_e2eCryptoOp]
  omega

theorem size_finishPrefixClampedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    (finishPrefixClampedC (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I₀ qStart nAdv σE b'E flipE).size ≤
      σE.size + b'E.size + flipE.size + finishPrefixClampedSize S qStart nAdv := by
  let Δ0 := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  have hf := size_testedInitSessionsFreshE nInst nSend nId nSpk nRecv
    (drvSt (.fst .v0) : E2EExpr Δ0 _)
  unfold finishPrefixClampedC finishPrefixClampedSize drvWonE
  dsimp only [nId, nSpk, nSend, nRecv, nInst] at hf ⊢
  simp only [drvPaused, drvSt, drvInsts, miGs, gsB, gsWin, boolEqE, boolXorE,
    eLet, eAny, eCaseOpt, v, Ext.wk, Expr.v0, Expr.v1,
    Comp.size, Expr.size] at hf ⊢
  omega

theorem cost_finishPrefixClampedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    (finishPrefixClampedC I₀ qStart nAdv σE b'E flipE).cost ≤
      σE.cost + b'E.cost + flipE.cost + finishPrefixClampedCost S qStart nAdv := by
  let Δ0 := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  have hst : (drvSt (.fst .v0) : E2EExpr Δ0 _).cost ≤ 14 := by
    simp [drvSt, Expr.v0, Expr.cost]
  have hf :
      (testedInitSessionsFreshE nInst nSend nId nSpk nRecv (drvSt (.fst .v0) : E2EExpr Δ0 _)).cost ≤
        24 * nSend + nInst * initStillFreshStepCost nId nSpk nRecv + 46 := by
    have h0 := cost_testedInitSessionsFreshE nInst nSend nId nSpk nRecv
      (drvSt (.fst .v0) : E2EExpr Δ0 _)
    omega
  have hc := cost_finishPrefix_core I₀ nInst _ σE b'E flipE _ hf
  unfold finishPrefixClampedC finishPrefixClampedCost
  dsimp only [nId, nSpk, nSend, nRecv, nInst] at hc ⊢
  omega

theorem eval_finishPrefixClampedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) (ρ : Env Γ)
    (σ : BHE2EDrvState S ℓ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ min qStart (min nAdv S.N_send_tot))
    (hTested : (σ.st.sessions.filter (·.tested)).length ≤ min qStart (min nAdv S.N_send_tot))
    (hInit : σ.st.sessions.length ≤ min nAdv S.N_send_tot)
    (hResp : σ.st.respSessions.length ≤ min nAdv S.N_recv_tot)
    (hId : σ.st.principals.length ≤ min nAdv S.N_id)
    (hSpk : σ.st.spkBundles.length ≤ min nAdv S.N_spk_tot)
    (hRespUntested : ∀ r ∈ σ.st.respSessions, r.tested = false) :
    (finishPrefixClampedC I₀ qStart nAdv σE b'E flipE).eval ρ =
      (stepAIface ℓ I₀).liftP
        (bhShallowFinishPrefix P σ (b'E.eval ρ) (flipE.eval ρ)) :=
  eval_finishPrefix_core I₀ (min qStart (min nAdv S.N_send_tot)) σE b'E flipE _ ρ σ hσ hInsts
    (eval_testedInitSessionsFreshE _ _ _ _ _ hP _ _ rfl hTested hInit hResp hId hSpk
      hRespUntested)

end FreshnessAndWin

end Computational.Proofs.E2E.Dsl.FreshnessSim
