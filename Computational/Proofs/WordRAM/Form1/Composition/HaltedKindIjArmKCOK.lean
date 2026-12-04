/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`ArmShpIn`, `gsShpK` in exported statements)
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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
-- proof-setup: allow-public-import (`DlRecOK`, `dlCB`, `DlGateOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK
import Computational.Proofs.ReductionDsl.CostAlg.Work

/-!
# Inject arm `KCOK` (`HaltedKindIjArmKCOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only.

The inject core `ijCoreUnlifted q qep` (`drIjArmC` at `Δ = 3`) is certified compositionally:

* the refusal guard `refuseCond` is **not** `qFree` (its last disjunct `ratchetKeyAdmissibleE`
  is the tabled curve op `checkRatchetKeyOnCurve`), so it is split with `KEOK.not` / `KEOK.and`
  into the structural `e2eGsWin`, the `isSomeE` in-transit lookup, the pure `e2eSafeInjE` walk,
  and the tabled curve query (`ijRk_keok`, `KEOK.tabledOp`, query budget `hqRk`);
* the receive is `DrReceiveKCOK` (`hDr`), the accept / win-set leaves follow.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig B e2eKeyIndTargetIface atomicE2EOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK KCOK.ite
  KCOK.caseOpt KEOK.caseOpt KEOK.tabledOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.conseq KCOK.renComp KCOK.ret KCOK.sample_bv256 KEOK.conseq isPure_liftE2E liftPureAtomicExpr
  pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf noTbl
  KEOK.pure_aExpr_cost_dep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drOO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrIjArmC
  ijCoreUnlifted runLiftedIjCore wk6Ren e2eTTop e2eR1T e2eR2T e2eR3T e2eDlArgT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eInTransitE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (DlGateOK DlRecOK
  blobEq_rec_le dlCB dlGateOK_of_fits ghostSnap_pGet inTransit_mem keok_liftPure_aExpr_dyn
  loopX_le_of_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK (ijTriv_keok ijAcc_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (IjArmKCOK)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (rkPureOpW)

/-! ## The tabled curve check `checkRatchetKeyOnCurve` -/

section Rk

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

/-- `checkRatchetKeyOnCurve` is a tabled op of `modelRawTbl`. -/
theorem rk_isSome (MP : ModelPrimArgs ℓ Pt) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP
      (Sum.inl (Sum.inr _root_.ReductionDsl.AtomicCurveCheckOp.checkRatchetKeyOnCurve) :
        (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)).isSome = true := rfl

end Rk

section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

omit [DecidableEq Pt] in
/-- **Curve-check leaf.** The lifted `ratchetKeyAdmissibleE c` (one tabled `checkRatchetKeyOnCurve`
query, identity post-op) on a ciphertext of at most `Wc` bits costs the argument plus the query
budget `BRk Wc` (`hqRk`). -/
theorem ijRk_keok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (Wc BRk : ℕ)
    (hqRk : ∀ x : (B 32).denote, (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (c : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (CryptoVerification.E2E.Costed.B 32)) {Bc : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) c)
      (fun _ x => (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc) Bc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.ratchetKeyAdmissibleE c))
      (fun _ _ => True) (Bc + BRk + 0) := by
  have : Inhabited Pt := ⟨0⟩
  exact KEOK.tabledOp hWin hℓ hcap _ (rk_isSome MP) rfl (liftE2EExpr (Pt := Pt) c) hc
    (fun _ x _ hx => hqRk x hx)
    (fun ρ x y _ _ _ _ hy _ => ⟨hy, trivial, Nat.zero_le _⟩)

/-- The six-slot frame of the lifted inject core. -/
abbrev ijCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

/-- Pre of the core frame: both game-state copies (slots 4, 5) have shape `gsShpK k`, the first is
`GsWFW k`, and the inject ciphertext has at most `Wc` bits. -/
@[expose] def IjCorePre (k Wc R : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
    GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧ bLen ℓ Pt (envHd ρ6).2 ≤ Wc ∧
    DlRecOK R (envHd (envTl (envTl (envTl (envTl ρ6))))).1) ∧
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1

/-- Abstract environment of the core frame: symbolic `gsShpK k` on the two game-state copies,
exact shapes on every other (table-free) slot. -/
@[expose] def ijEps6 (k : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) : AEnv (ijCtx ℓ Pt) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ6))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ6)))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ6))))
        (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ6)))))
          (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl ρ6))))).2)
            (.cons (gsShpK ℓ Pt k,
                shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2)
              .nil)))))

omit [DecidableEq Pt] [Zero Pt] in
theorem envSat_ijEps6 (k Wc R : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) (h : IjCorePre k Wc R ρ6) :
    EnvSat (aEnc ℓ Pt) (ijEps6 k ρ6) ρ6 := by
  match ρ6, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨h4, _, _⟩, h5⟩ =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      ⟨h4, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, ⟨h5, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] in
/-- `orE` of two lifted boolean leaves (`orE a b = ¬(¬a ∧ ¬b)`). -/
theorem keok_orE {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (a b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ .bool) {Qa Qb : Env (liftCtx (Pt := Pt) Γ) → Bool → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) a) Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) b) Qb Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (CryptoGames.SM.orE a b))
      (fun _ _ => True) (Ba + Bb) := by
  simp only [CryptoGames.SM.orE, liftE2EExpr]
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.KEOK.ite
    (Qa := fun _ _ => True) (Q := fun _ _ => True) ha (KEOK.struct _ rfl fun _ _ => trivial) hb
    fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩

omit [DecidableEq Pt] [Zero Pt] in
/-- `KEOK.pure` for a lifted inline-pure expression, stated on `liftPureAtomicExpr`. -/
private theorem keok_pure_lift {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ t) (hp : ExprOps IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (liftPureAtomicExpr (Pt := Pt) e hp) ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (rkPureOpW ℓ Pt w) (liftPureAtomicExpr (Pt := Pt) e hp) ρ ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ hp'
    (fun ρ h0 hρ => by rw [heq]; exact hfits ρ h0 hρ) hq
    (fun ρ h0 hρ => by rw [heq]; exact hdyn ρ h0 hρ)

/-- The seven-slot frame of the refusal guard. -/
abbrev ijRefCtx (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
    e2eTTop ℓ]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem opt_elim_zero {α : Type} (o : Option α) : o.elim (0 : ℕ) (fun _ => 0) = 0 := by
  cases o <;> rfl

/-- **Inject core `KCOK`.** The lifted `ijCoreUnlifted q qep` under `IjCorePre k Wc R`. -/
theorem ijCore_kcok (k q qep Wc L R : ℕ) (Bdr : ℕ → ℕ) (BRk : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hqRk : ∀ x : (B 32).denote, (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + k + 2 ^ 33)) (hk : k + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    KCOK S ℓ w cap MP hWin qc Q_dom (IjCorePre k Wc R)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ _ => True) (q * dlCB R + BRk + 6 + Bdr Wc) := by
  have hw64 : 64 ≤ w :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD.ramWordWindow_ge64 hWin).1
  have hFk : Fits w (k + 1) := by simp only [Fits] at hFq ⊢; omega
  have hFc64 : Fits w (16 * w * (Wc + 64)) := by
    simp only [Fits] at hFc ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hFc
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KCOK.conseq (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧
          bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
      (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
        match ρ, h with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨h4, hW, hc, hR⟩, _⟩ =>
          exact ⟨h4, hW, hc, hR⟩))
      (KCOK.ite (Bb := 0 + (q * dlCB R + 0 + (0 + (0 + BRk + 0)))) (Qb := fun _ _ => True) (Q := fun _ _ => True)
        ?rfc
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
              (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
                ?ltc
                (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
                (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
                  ?triv
                  (KCOK.ret (B := 0) ?acc)
                  (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)))))))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) ?hB
  case dlv =>
    intro v h
    rw [env_eta_cons ρ] at h
    exact hp.2 v h
  case drc =>
    refine KCOK.conseq (hDr k Wc hFk hk hFc64
      [CryptoVerification.E2E.Costed.BV256,
        .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
        e2eTTop ℓ] _
      (.pair (CryptoGames.SM.pGet (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt
          (.fst .v1)) (.fst (.snd .v1))) (.pair (.snd (.snd .v1)) .v0)) 0
      (KEOK.struct _ rfl fun ρ hp => ?darg)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
    match ρ, hp with
    | .cons _ (.cons _ _), ⟨⟨⟨_, _, hW, hc, _⟩, _⟩, _⟩ =>
      exact ⟨ghostSnap_pGet _ _ hW, hc⟩
  case rfc =>
    have hF33 : Fits w (k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
    refine keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Ba := 0) _ _ ?gwin
      (keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _ ?intr
        (keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _ ?sinj ?rkc))
    case gwin => exact KEOK.struct _ rfl fun _ _ => trivial
    case sinj =>
      refine HaltedKindSimExprNqAnd.KEOK.not (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_
        fun _ _ _ _ => trivial
      refine keok_liftPure_aExpr_dyn (Q := fun _ _ => True) (B := 0) L 0 3839 0
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
        (Γ := ijRefCtx ℓ)
        (fun ρ => .cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (ijEps6 k (envTl ρ)))
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE (2 + 1) (.fst .v0))
        ?hpS ?eS ?okS ?dynS (fun _ _ _ _ => trivial)
      case hpS =>
        simp only [ExprOps, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE,
          CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, Expr.v1, and_self]
      case eS =>
        intro ρ hp _
        match ρ, hp with
        | .cons _ ρ6, ⟨h, hg, _⟩ =>
          exact ⟨⟨hg, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, envSat_ijEps6 k Wc R ρ6 h⟩
      case okS =>
        intro ρ hp _
        dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE,
          CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, Expr.v1]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        dsimp only [aExpr, AEnv.get, ijEps6, gsShpK,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy]
        simp only [AEnv.get_zero]
        simp only [Fits] at hF33 ⊢
        and_intros <;> first | trivial | omega
      case dynS =>
        intro ρ _ _
        dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE,
          CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, Expr.v1]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        simp only [exprWork, Nat.add_zero, max_self, opt_elim_zero, le_refl]
    case rkc =>
      refine HaltedKindSimExprNqAnd.KEOK.not (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_
        fun _ _ _ _ => trivial
      refine ijRk_keok (Γ := ijRefCtx ℓ) hℓ hcap Wc BRk hqRk _
        (KEOK.struct (Γ := liftCtx (Pt := Pt) (ijRefCtx ℓ)) _ rfl fun ρ h => ?_)
      match ρ, h with
      | .cons _ _, h => exact h.2.2.2.1
    case intr =>
      simp only [CryptoGames.SM.isSomeE, liftE2EExpr]
      refine KEOK.caseOpt (Qe := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) ?inT
        (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial)
      refine keok_liftPure_aExpr_dyn L 0 3839 0
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
        (Γ := ijRefCtx ℓ)
        (fun ρ => .cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (ijEps6 k (envTl ρ)))
        (e2eInTransitE q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
        ?hpI ?ein ?okin ?dynin (fun _ _ _ _ => trivial)
      case hpI =>
        simp only [ExprOps, IsInlE2EOp, CryptoGames.SM.boolEq, CryptoGames.SM.otherE,
          CryptoGames.SM.posSender,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, and_self]
      case ein =>
        intro ρ hp _
        match ρ, hp with
        | .cons _ ρ6, ⟨h, hg, _⟩ =>
          exact ⟨⟨hg, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, envSat_ijEps6 k Wc R ρ6 h⟩
      case okin =>
        intro ρ hp _
        dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        dsimp only [aExpr, AEnv.get, ijEps6, gsShpK,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy]
        refine ⟨⟨trivial, trivial, trivial⟩, by simp only [Fits] at hFq ⊢; omega, trivial,
          ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
        simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks]
        match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))),
            ⟨_, _, _, hc, _⟩ =>
        simp only [AEnv.get_zero, AEnv.get_succ]
        dsimp only [envHd, envTl, shpOf]
        exact hgate _ hc
      case dynin =>
        intro ρ hp _
        match ρ, hp with
        | .cons x ρ6, ⟨_, _, _, _, hR⟩ =>
        dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eInTransitE,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        simp only [exprWork, Nat.zero_add, Nat.add_zero]
        dsimp only [Expr.eval, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
          Env.get]
        refine loopX_le_of_mem q (dlCB R) _ _ fun r hr => ?_
        have hb := blobEq_rec_le R hw64 r.2.2.1 x.2.2 (hR r hr)
        dsimp only [rkPureOpW]
        rw [max_self, Nat.zero_add]
        exact hb
  case ltc =>
    refine keok_pure_lift (Q := fun _ _ => True) (B := 0)
      (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)),
        .opt (.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))),
        CryptoVerification.E2E.Costed.BV256,
        .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
        e2eTTop ℓ]) _ ?hpl ?_ (fun _ _ _ => trivial) ?_
    case hpl => simp only [ExprOps, Expr.v0, and_self]
    · intro ρ _ _
      simp only [liftPureAtomicExpr, Expr.v0, exprFitsW]
      refine ⟨?_, trivial⟩
      simp only [Fits] at hFq ⊢; omega
    · intro ρ _ _
      simp only [liftPureAtomicExpr, Expr.v0, exprWork]
      omega
  case triv =>
    refine ijTriv_keok k q qep hPt hFq fun ρ h => ?_
    have hs := h.1.1.1.1.1.2.1
    have h0 := h.1.2
    exact ⟨hs, (h0 _ rfl).2.1, (h0 _ rfl).2.2⟩
  case acc =>
    refine ijAcc_keok k q qep hPt hk hFq fun ρ h => ?_
    have hs := h.1.1.1.1.1.1.2.1
    have h0 := h.1.1.2
    exact ⟨hs, h0 _ rfl⟩
  case hB => omega

/-- `runLiftedIjCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`ijCore_kcok`. -/
theorem runLiftedIjCore_kcok (k q qep Wc L R : ℕ) (Bdr : ℕ → ℕ) (BRk : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hqRk : ∀ x : (B 32).denote, (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + k + 2 ^ 33)) (hk : k + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (gsAtomicTy ℓ Pt)}
    {ijArgE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE ijArgE)
      (fun _ x => (Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧
        DlRecOK R x.1) ∧ bLen ℓ Pt x.2.2 ≤ Wc) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (runLiftedIjCore (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE ijArgE)
      (fun _ _ => True) (B0 + (q * dlCB R + BRk + 6 + Bdr Wc)) := by
  unfold runLiftedIjCore
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      (Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧
        DlRecOK R x.1) ∧ bLen ℓ Pt x.2.2 ≤ Wc)
    (KCOK.ret hgs) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.le_refl _)
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx.1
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
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod .bool (B 32)).denote) => bLen ℓ Pt x.2 ≤ Wc)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))),
        ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => exact hx.2
  refine KCOK.renComp wk6Ren (ijCore_kcok k q qep Wc L R Bdr BRk hℓ hcap hqRk hPt hFq hk hFc
    hgate hDr) fun ρ' h hf => ?_
  match ρ', h, hf with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, hb⟩, hf =>
    refine ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))),
      ⟨⟨h3.1, h3.2.1, hb, h3.2.2⟩, h2.1⟩, ?_,
      HaltedKindDrRecvTailSem.get_wk6Ren b r3 r2 r1 a2 a1 _,
      fun _ hy => hy⟩
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, trivial⟩

/-- **Inject arm `KCOK`**, conditional on the DR-receive `KCOK` `hDr` and the per-tag
`checkRatchetKeyOnCurve` query premise `hqRk`. The glue discharges `hqRk` from `KCfg.Sound` (hqry/hqd)
at `BRk`; neither premise surfaces on a leaf or headline. Record cap `R := 2ℓ + 130000`
(`GsTransWF`), gate cap `L := 2ℓ + 2^22` (`dlGateOK_of_fits`). -/
theorem ijArmKCOK_of (Bdr BRk : ℕ → ℕ) (hℓ : ℓ < 10 ^ 6)
    (hqRk : ∀ Wc (x : (B 32).denote), (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk Wc ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    IjArmKCOK S ℓ Pt MP w hWin cap qc Q_dom
      (fun ℓ' q _ Wc => q * dlCB (2 * ℓ' + 130000) + BRk Wc + 6 + Bdr Wc) := by
  intro k q qep Wc hcap hk hFq hFc Γ P gsE shE argE Bin hin
  have hFc2 : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)) := by
    simp only [Fits] at hFc ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hFc
  unfold haltedDrIjArmC
  refine KCOK.conseq (KCOK.bind (Qb := fun _ _ => True)
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))).denote) =>
      ArmShpIn ℓ k x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧ GsTransWF ℓ x.1)
    (KCOK.ret hin)
    (KCOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (runLiftedIjCore_kcok k q qep Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr (BRk Wc) hℓ
        (by omega) (hqRk Wc) hPt hFq hk hFc2 (dlGateOK_of_fits (ℓ := ℓ) (Pt := Pt) w Wc hFc) hDr
        (B0 := 0) (KEOK.struct _ rfl fun ρ h => ?_))
      (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => trivial))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by dsimp only; omega)
  match ρ, h with
  | .cons _ _, ⟨_, hx⟩ => exact ⟨⟨hx.1.1.1, hx.1.1.2, hx.2.2⟩, hx.2.1⟩

end Core

/-! ## Witnesses -/

section Witness

/-- `hPt` from the headline's fixed-width premise. -/
private theorem ijHPt_of_hPtW {Pt : Type} [BitCodec Pt]
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
  obtain ⟨k, hk, h⟩ := hPtW
  intro p
  rw [h p]
  omega

/-- Witness: `hPt` holds at `Pt := X25519Pt`. -/
theorem ijArm_hPt_x25519_witness :
    ∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768 :=
  ijHPt_of_hPtW Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.x25519Pt_fixed_width_le_512

/-- **Regime A witness** for `ijArmKCOK_of` (`w = 64`, `n = 2^20`, `ℓ = 999999`): `hPt` at
`X25519Pt`, `hℓ`, `hFq` (`q, qep, k ≤ 2^20`), and the arm's ciphertext gate premise
(via `dlGateOK_of_fits`; both at `ℓ = 999999 ≤ 2^20`). -/
theorem ijArm_regimeA_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (999999 : ℕ) < 10 ^ 6 ∧
    Fits 64 (2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 33) ∧
    Fits 64 (16 * 64 * (2 ^ 20 + 4 * 2 ^ 20 + 2 ^ 23)) ∧
    Fits 64 (16 * 64 * (2 ^ 20 + 4 * 999999 + 2 ^ 23)) :=
  ⟨ijArm_hPt_x25519_witness, by decide, by unfold Fits; decide,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK.dlGate_fits_regimeA,
    by unfold Fits; decide⟩

/-- **Regime B witness** for `ijArmKCOK_of` (`w = 192`, `n = 2^130`, `k + 1 ≤ 2^144`,
`ℓ = 999999`): `hPt` at `X25519Pt`, `hℓ`, `hFq`, and the ciphertext gate premise. -/
theorem ijArm_regimeB_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (999999 : ℕ) < 10 ^ 6 ∧
    Fits 192 (2 ^ 130 + 2 ^ 130 + (2 ^ 144 - 1) + 2 ^ 33) ∧
    Fits 192 (16 * 192 * (2 ^ 130 + 4 * 999999 + 2 ^ 23)) :=
  ⟨ijArm_hPt_x25519_witness, by decide, by unfold Fits; decide,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK.dlGate_fits_regimeB⟩

end Witness

#print axioms ijArm_regimeA_witness
#print axioms ijArm_regimeB_witness

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK
