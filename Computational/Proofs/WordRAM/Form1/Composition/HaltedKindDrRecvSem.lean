/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`lowerKindC`, `lowerKindE`, `compKindIface`, `compKindAnsPred`, `GhostSnapWFW` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KSupp` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`drReceiveC` and its stages in exported signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
-- proof-setup: allow-public-import (`spqrRecvComp` in exported signatures)
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv
-- proof-setup: allow-public-import (`spqrDslHooks` in exported signatures)
public import Computational.Proofs.E2E.Dsl.SpqrSim
-- proof-setup: allow-public-import (`liftE2ECoinComp`, `liftE2EExpr`, `emptyTargetE2EIface` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr

/-!
# Semantic (support) facts for the DR receive (`HaltedKindDrRecvSem`, P3b-3, `#66` Track B)

Untrusted, proofs only. Defines the `KSuppNF` stage specifications for `drReceiveC`,
`drRecvJoin_wfW`, and shared `KSuppNF` / `noOpE` helpers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open _root_.ReductionDsl (Env Expr Comp Ops Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface
  ghostJoinEval)
open WordRAM.Compile.Interface (AnsPred)
open WordRAM.Compile.NatRange (Sat Shp Shp.sub Shp.zero)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open WordRAM.Compile.MacroWordAtomic (pk_len)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Session.Fig8LiftSOK (envTl)
open WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinEval_wfW_and_fits ghostSnapPartsShpW)
open ReductionDsl.OpQuery (qFree)
open ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open E2E.Dsl.PqxdhSimTypes (stepAIface)
open E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp liftE2EExpr)
open E2E.Dsl.SpqrSim (spqrDslHooks)
open E2E.Dsl.SpqrSimRecv (spqrRecvComp)
open E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC drRecvChainSetupE
  drRecvConsumeC drRecvFinishE drRecvPreE)
open HaltedKindKSupp (KESuppNF KESuppNF.and KESuppNF.conseq KESuppNF.true_post KSupp KSupp.bind
  KSuppNF KSuppNF.and KSuppNF.bind KSuppNF.conseq KSuppNF.true_post)
open HaltedKindKSuppCong (KESuppNF.caseOpt KESuppNF.ite KESuppNF.pair KSuppNF.caseOpt
  KSuppNF.ite KSuppNF.ret)
open HaltedKindKSuppExpr (KESuppNF.fst KESuppNF.letE KESuppNF.none KESuppNF.snd KESuppNF.some)
open Inst1 (compKindIface)

/-- Copy of `SpkDrSimDrSend.drRcShp`. -/
@[expose, reducible] def drRcShpK (ℓ : ℕ) (Pt : Type) :
    Shp (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))

/-- Copy of `SpkDrSimDrRecv.DrMidWF`. -/
@[expose] def DrMidWFK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax1 : ℕ)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) mid.2.2.2.1 ∧
  mid.2.2.2.2.1 ≤ epMax1 ∧ mid.2.2.2.2.2.1 ≤ epMax1 ∧
  Sat (aEnc ℓ Pt) (.list .nat) (5, epMax1) mid.2.2.2.2.2.2

abbrev drIe (ℓ : ℕ) := stepAIface ℓ (emptyTargetE2EIface ℓ)

abbrev drOO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

abbrev drHooks (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  spqrDslHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

abbrev liftDrC (S : Setup) (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : Comp (drOO ℓ MP) (drIe ℓ) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c

abbrev bLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote) : ℕ :=
  (aEnc ℓ Pt (.bytes 32) x).length

/-- Tight SPQR-state shape (`≤ 11000` blocks) required by `ghostJoinEval_wfW_and_fits`. -/
@[expose] def PqTightK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.base (.bytes 32 : (atomicSig ℓ Pt).Base)) (11000, 9 * 352000 + 1) x

section Stmts

open CryptoVerification.E2E.Costed (B BV256 GhostStT IdKey PK U32 drRecvChainT ghostPartsT)

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))

set_option hygiene false in
local notation "KSNF" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KESNF" => KESuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "ET" => Ty (e2eSig ℓ)
set_option hygiene false in
local notation "RC" => _root_.ReductionDsl.drRecvChainT
set_option hygiene false in
local notation "GP" => _root_.ReductionDsl.ghostPartsT

@[expose] def DrReceiveSemNF : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod GhostStT (.prod (B 32) BV256))),
    KESNF P (liftE2EExpr e) (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2.1 ≤ W_c) →
    KSNF P (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

@[expose] def DrRecvPreSemNF : Prop :=
  ∀ (epMax W_c : ℕ), epMax ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (gE : Expr (drOO ℓ MP) Γ GhostStT) (cE : Expr (drOO ℓ MP) Γ (B 32)),
    KESNF P (liftE2EExpr gE) (fun _ g => GhostSnapWFW epMax g) →
    KESNF P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KESNF P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) GP (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)

@[expose] def DrRecvChainSetupSemNF : Prop :=
  ∀ (epMax : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (partsE : Expr (drOO ℓ MP) Γ ghostPartsT) (theirE : Expr (drOO ℓ MP) Γ PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ BV256),
    KESNF P (liftE2EExpr partsE) (fun _ p => Sat (aEnc ℓ Pt) GP (ghostSnapPartsShpW epMax) p) →
    KESNF P (liftE2EExpr theirE) (fun _ _ => True) →
    KESNF P (liftE2EExpr rcCoinsE) (fun _ _ => True) →
    KESNF P (liftE2EExpr (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)

@[expose] def DrRecvConsumeSemNF : Prop :=
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (theirE : Expr (drOO ℓ MP) Γ PK) (msgCtrE : Expr (drOO ℓ MP) Γ U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)),
    KESNF P (liftE2EExpr theirE) (fun _ _ => True) →
    KESNF P (liftE2EExpr msgCtrE) (fun _ _ => True) →
    KESNF P (liftE2EExpr rcs1E) (fun _ rcs => Sat (aEnc ℓ Pt) (.list RC) (5, drRcShpK ℓ Pt) rcs) →
    KESNF P (liftE2EExpr activeE) (fun _ act => act.2.length ≤ 2000) →
    KSNF P (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list RC) (5, drRcShpK ℓ Pt) p.2)

@[expose] def DrSpqrRecvSemNF : Prop :=
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod (B 32) (B 32))),
    KESNF P (liftE2EExpr e) (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) →
    KSNF P (liftDrC S ℓ MP (spqrRecvComp (drIe ℓ) e)) (fun _ y => ∀ v, y = some v → PqTightK ℓ Pt v.1)

@[expose] def DrRecvFinishSemNF : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (cE : Expr (drOO ℓ MP) Γ (B 32)) (partsE : Expr (drOO ℓ MP) Γ ghostPartsT)
    (remIdE : Expr (drOO ℓ MP) Γ IdKey) (msgCtrE : Expr (drOO ℓ MP) Γ U32)
    (msgCtE : Expr (drOO ℓ MP) Γ (B 32)) (midE : Expr (drOO ℓ MP) Γ (drRatchetMidT ℓ))
    (consOutE : Expr (drOO ℓ MP) Γ (.prod (.prod BV256 U32) (.list drRecvChainT)))
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (B 32) (.opt BV256))),
    KESNF P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KESNF P (liftE2EExpr partsE) (fun _ p => Sat (aEnc ℓ Pt) GP (ghostSnapPartsShpW epMax) p) →
    KESNF P (liftE2EExpr msgCtE) (fun _ ct => bLen ℓ Pt ct ≤ W_c) →
    KESNF P (liftE2EExpr midE) (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) →
    KESNF P (liftE2EExpr consOutE) (fun _ co => Sat (aEnc ℓ Pt) (.list RC) (5, drRcShpK ℓ Pt) co.2) →
    KESNF P (liftE2EExpr pqOutE) (fun _ pq => PqTightK ℓ Pt pq.1) →
    KESNF P (liftE2EExpr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

end Stmts

section Cores

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sat_bv256_anyK (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [encode_bv_length]⟩

theorem sat_u32_anyK (x : BitVec 32) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)) (1, 32) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 32; rw [encode_bv_length]⟩

/-- **Receive join core** (`ghostStateJoin` in `drRecvFinishE`). -/
theorem drRecvJoin_wfW {epMax : ℕ} (hep : epMax + 1 ≤ 2 ^ 144)
    (p : (_root_.ReductionDsl.ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp : Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) (hmid : DrMidWFK ℓ Pt (epMax + 1) mid)
    (rcs : (Ty.list (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrcs : Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) rcs)
    (pq : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote)
    (hpq : PqTightK ℓ Pt pq) :
    GhostSnapWFW (epMax + 1) (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, mid.1, mid.2.1, false, mid.2.2.2.2.1,
        mid.2.2.2.2.2.2, mid.2.2.1, rcs, pq)) := by
  refine (ghostJoinEval_wfW_and_fits (w := 64) le_rfl (by decide) hep ?_).1
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, sat_bv256_anyK _, sat_u32_anyK _, trivial,
    hmid.2.1, hmid.2.2.2,
    by cases mid.2.2.1 with
      | none => exact trivial
      | some sc => exact ⟨⟨⟨le_rfl, by change (BitCodec.encode sc.1.1).length ≤ 256; rw [pk_len]⟩,
          sat_bv256_anyK _⟩, sat_bv256_anyK _, sat_u32_anyK _⟩,
    hrcs, hpq⟩

/-- Decidable op-freedom check on an expression (fast `rfl` on unlifted bookkeeping expressions). -/
@[expose] def noOpE {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpE a && noOpE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpE a && noOpE b && noOpE c

theorem noOpE_exprOps {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : noOpE e = true) : ExprOps P e := by
  induction e with
  | op _ _ => cases h
  | _ => simp_all [noOpE, ExprOps]

theorem qFree_lift_noOp {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (drOO ℓ MP) Γ t) (h : noOpE e = true) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) e) = true := by
  induction e with
  | op _ _ => cases h
  | _ => simp_all [noOpE, liftE2EExpr, qFree]

theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀} (x : u.denote) (ρ : Env Γ)
    (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem ite_some {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) : a = some x ∨ b = some x := by
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at h
  · exact Or.inr h
  · exact Or.inl h

theorem eval_lift_letE_pair {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b c : Ty (e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b)
    (body : Expr (drOO ℓ MP) (.prod a b :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE (.pair ea eb) body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) (.prod a b))
          ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) ρ) := rfl

end Cores

section KSuppHelpers

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "KS" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KES" => KESuppNF S ℓ MP w hw A

theorem ksBindT {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ a}
    {k : Comp KO KI (a :: Γ) b} {R : Env Γ → b.denote → Prop}
    (hk : KS (fun ρ' => P (envTl ρ')) k (fun ρ' y => R (envTl ρ') y)) :
    KS P (.bind c k) R :=
  KSuppNF.bind (KSuppNF.true_post c) (hk.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem ksIteT {Γ : List AT} {t : AT} {P : Env Γ → Prop} {b : Expr KO Γ .bool}
    {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop} (hc : KS P c R) (hd : KS P d R) :
    KS P (.ite b c d) R :=
  KSuppNF.ite (KESuppNF.true_post b) (hc.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem ksCaseOptT {Γ : List AT} {a t : AT} {P : Env Γ → Prop} {e : Expr KO Γ (.opt a)}
    {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : KS P n R) (hs : KS (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    KS P (.caseOpt e n s) R :=
  KSuppNF.caseOpt (KESuppNF.true_post e) (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem ksRetNone {Γ : List AT} {a : AT} {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} :
    KS P (.ret (.none : Expr KO Γ (.opt a))) (fun ρ o => ∀ v, o = some v → R ρ v) :=
  KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)

theorem kePairL {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Ra : Env Γ → a.denote → Prop} (ha : KES P ea Ra) :
    KES P (.pair ea eb) (fun ρ z => Ra ρ z.1) :=
  KESuppNF.pair ha (KESuppNF.true_post eb) fun _ _ _ _ h _ => h

theorem kePairR {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Rb : Env Γ → b.denote → Prop} (hb : KES P eb Rb) :
    KES P (.pair ea eb) (fun ρ z => Rb ρ z.2) :=
  KESuppNF.pair (KESuppNF.true_post ea) hb fun _ _ _ _ _ h => h

theorem kePairAnd {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    (ha : KES P ea Ra) (hb : KES P eb Rb) :
    KES P (.pair ea eb) (fun ρ z => Ra ρ z.1 ∧ Rb ρ z.2) :=
  KESuppNF.pair ha hb fun _ _ _ _ h1 h2 => ⟨h1, h2⟩

theorem keCaseOptT {Γ : List AT} {a t : AT} {P : Env Γ → Prop} {ee : Expr KO Γ (.opt a)}
    {en : Expr KO Γ t} {es : Expr KO (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : KES P en R) (hs : KES (fun ρ' => P (envTl ρ')) es (fun ρ' y => R (envTl ρ') y)) :
    KES P (.caseOpt ee en es) R :=
  KESuppNF.caseOpt (KESuppNF.true_post ee) (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

end KSuppHelpers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
