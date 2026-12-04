/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`finishStartCtx` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
-- proof-setup: allow-public-import (`KCfg`, `kWalkC` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
-- proof-setup: allow-public-import (`codecShp` in exported `ε_fs`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindPrepStart signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
-- proof-setup: allow-public-import (`kindReachShp` in exported `ε_fs`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (`KSupp`, `compKindAnsPred` in exported `hsem_c_fs`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase

/-!
# Generic `FinishStartCert` bridge via `kWalkC` (`HaltedKindFinishStartCert`, #66/#67 P3a/KIT-R)

Untrusted, proofs only (`Computational/Proofs/`).

Closes the `FinishStartCert` `KEOK` obligation for any sound walker configuration `cfg : KCfg`
whose `kWalkC` obligation `hokFS` holds on the closed 5-slot context `finishStartCtx S ℓ Pt []` at
step cap `qTot`:

* `e_fs` / `c_fs`: closed `finishStartSpkHaltedClampedE` expression and `.ret e_fs` computation on
  `finishStartCtx S ℓ Pt []` (`ac :: kr2 :: kr1 :: (idx, rcv) :: ((σ, sess), sid) :: []`).
* `ε_fs`: closed `AEnv (finishStartCtx S ℓ Pt [])` with `.pbytes` block counts tightened via
  `tightShp` (matching `HaltedKindPrepStartSpkSOKD`) and `kindReachShp` instantiated at `qTot`.
* `finishStart_keok_of_cfg`: combines `kWalkC_sound` on `c_fs` with `finishStart_shp_le_closed` +
  `finishStart_sem` (`KindReach` post via `kindReach_iff`), converts `KCOK (.ret e_fs)` to `KEOK`
  via `lowerKindC_ret`, and lifts to arbitrary context tails `Γ'` via `lowerKindE_renameM` +
  `KindOK.renameM` without changing the static cost `B := (kWalkC … cfg ε_fs c_fs).cost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup SetupFits32)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E.Costed (e2eOps e2eSig)
open _root_.CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (BV256 Comp Env Expr FinT Ops Sig Ty Var atomicE2EOps atomicSig
  e2eKeyIndTargetIface keyIndRdec keyIndRT liftRen sidT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy e2ePureE e2eSpqrE
  finishSpkWithPqrClampedBodyE finishStartSpkHaltedClampedE initKemFailSessionTrackE2EE
  initKemTrackE2EE initV1BraidStE2EE liftLet1E sessHTy snocAtomicE wk1E)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (finishStartCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (codecShp sat_fin
  sat_keyIndR_of_encode_le sat_sid)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart (sat_tightShp
  tightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem
  kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSupp KSuppNF kSupp_of_nf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC_ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KindReach
  kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq
  KEOK.conseq lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF (finishStart_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartShp (
  finishStart_shp_le_closed kindDrvShpK_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (KCfg KindOK.post_and
  kWalkC kWalkC_sound)

/-! ## §1. Closed `finishStart` expression, computation, and abstract environment -/

/-- Closed `finishStartSpkHaltedClampedE` expression on `finishStartCtx S ℓ Pt []`. -/
@[expose] def e_fs (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (finishStartCtx S ℓ Pt [])
      (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))) :=
  finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
    (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0

/-- Closed `.ret e_fs` computation fed to `kWalkC`. -/
@[expose] def c_fs (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt)
      (finishStartCtx S ℓ Pt [])
      (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))) :=
  .ret (e_fs S ℓ Pt MP b qStart)

/-- Closed abstract environment for `finishStartCtx S ℓ Pt []` at step bound `qTot`:
* slot 0 (`BV256`): `(1, 256)`;
* slots 1 & 2 (`keyIndRT`): `tightShp _ (codecShp (2 ^ 17) _)`;
* slot 3 (`FinT S.N_id × FinT S.N_recv`): `codecShp 0 _`;
* slot 4 (`((σ, sess), sid)`): `(tightShp _ (kindReachShp S ℓ nIO qTot), codecShp 0 _)`. -/
@[expose] def ε_fs (S : Setup) (ℓ : ℕ) {Pt : Type} (nIO qTot : ℕ) :
    AEnv (finishStartCtx S ℓ Pt []) :=
  .cons (1, 256)
    (.cons (tightShp _ (codecShp (2 ^ 17) _))
      (.cons (tightShp _ (codecShp (2 ^ 17) _))
        (.cons (codecShp 0 _)
          (.cons (tightShp _ (kindReachShp S ℓ nIO qTot), codecShp 0 _) .nil))))

/-! ## §2. Environment satisfaction on `finishStartCtx S ℓ Pt []` -/

section EnvSatFS

private theorem sat_bv256_exact {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 256) :
    Sat (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) v := by
  refine ⟨le_rfl, ?_⟩
  change (BitCodec.encode v).length ≤ 256
  rw [encode_bv_length]

private theorem kindReachShp_le_local (S : Setup) (ℓ nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {Pt : Type} :
    Shp.Le (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
      (kindReachShp S ℓ nIO k₁) (kindReachShp S ℓ nIO k₂) :=
  ⟨kindDrvShpK_le (S := S) (ℓ := ℓ) (Pt := Pt) nIO hk, hk, kindSessHShp_le ℓ hk⟩

/-- Precondition on `finishStartCtx S ℓ Pt Γ'` matching `FinishStartCert`. -/
@[expose] def fsPre (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b : QueryBudget) (nIO qStart qTot m : ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (finishStartCtx S ℓ Pt Γ')) : Prop :=
  m < qTot ∧
    KindReach S ℓ nIO b qStart qTot (m + 1)
      (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
      (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
      (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17

theorem envSat_ε_fs {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hS : SetupFits32 S) {b : QueryBudget} {nIO qStart qTot m : ℕ}
    (ρ : Env (finishStartCtx S ℓ Pt []))
    (hP : fsPre S ℓ Pt b nIO qStart qTot m ρ) :
    EnvSat (aEnc ℓ Pt) (ε_fs S ℓ (Pt := Pt) nIO qTot) ρ := by
  rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨⟨idx, rcv⟩, _ | ⟨⟨σH, sid⟩, ρ_nil⟩⟩⟩⟩⟩
  cases ρ_nil
  obtain ⟨_, hReach, hkr2, hkr1⟩ := hP
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  have hS' : SetupFits32 S := ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  have h12 : (2 ^ 12 : ℕ) ≤ 2 ^ 17 := by norm_num
  have hShpM : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - (m + 1))) σH :=
    ((kindReach_iff S ℓ nIO b qStart qTot (m + 1) σH).1 hReach).1
  have hShpQ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO qTot) σH :=
    sat_mono (aEnc ℓ Pt) _ _ _ σH (kindReachShp_le_local S ℓ nIO (Nat.sub_le qTot (m + 1))) hShpM
  exact ⟨sat_bv256_exact ac,
    sat_tightShp _ _ kr2 (sat_keyIndR_of_encode_le h12 kr2 hkr2),
    sat_tightShp _ _ kr1 (sat_keyIndR_of_encode_le h12 kr1 hkr1),
    ⟨sat_fin 0 hId idx, sat_fin 0 hRecv rcv⟩,
    ⟨sat_tightShp _ _ σH hShpQ, sat_sid hS' 0 sid⟩,
    trivial⟩

end EnvSatFS

/-! ## §3. Generic context-prefix renaming on `Expr.renameM` -/

section PrefixRename

private theorem expr_renameM_congr {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      {f g : ∀ ⦃_⦄, Var Γ _ → Var Δ _},
      (∀ ⦃u⦄ (v : Var Γ u), f v = g v) → e.renameM f = e.renameM g := by
  intro Γ Δ t e f g hfg
  have h : f = g := by funext u v; exact hfg v
  subst h; rfl

private theorem liftRen_comp_local {S₀ : Sig} {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (g : ∀ ⦃_⦄, Var Δ _ → Var Ξ _) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by
  funext u v
  cases v <;> rfl

private theorem expr_renameM_renameM_local {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (g : ∀ ⦃_⦄, Var Δ _ → Var Ξ _),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | mulK k a iha => intro f g; exact congrArg (Expr.mulK k) (iha f g)
  | divK k a iha => intro f g; exact congrArg (Expr.divK k) (iha f g)
  | modK k a iha => intro f g; exact congrArg (Expr.modK k) (iha f g)
  | not a iha => intro f g; exact congrArg Expr.not (iha f g)
  | fst a iha => intro f g; exact congrArg Expr.fst (iha f g)
  | snd a iha => intro f g; exact congrArg Expr.snd (iha f g)
  | inl a iha => intro f g; exact congrArg Expr.inl (iha f g)
  | inr a iha => intro f g; exact congrArg Expr.inr (iha f g)
  | some a iha => intro f g; exact congrArg Expr.some (iha f g)
  | op o a iha => intro f g; exact congrArg (Expr.op o) (iha f g)
  | len a iha => intro f g; exact congrArg Expr.len (iha f g)
  | tconst a iha => intro f g; exact congrArg Expr.tconst (iha f g)
  | add a b iha ihb => intro f g; exact congrArg₂ Expr.add (iha f g) (ihb f g)
  | sub a b iha ihb => intro f g; exact congrArg₂ Expr.sub (iha f g) (ihb f g)
  | lt a b iha ihb => intro f g; exact congrArg₂ Expr.lt (iha f g) (ihb f g)
  | eqN a b iha ihb => intro f g; exact congrArg₂ Expr.eqN (iha f g) (ihb f g)
  | and a b iha ihb => intro f g; exact congrArg₂ Expr.and (iha f g) (ihb f g)
  | pair a b iha ihb => intro f g; exact congrArg₂ Expr.pair (iha f g) (ihb f g)
  | cons a b iha ihb => intro f g; exact congrArg₂ Expr.cons (iha f g) (ihb f g)
  | take a b iha ihb => intro f g; exact congrArg₂ Expr.take (iha f g) (ihb f g)
  | appendL K a b iha ihb => intro f g; exact congrArg₂ (Expr.appendL K) (iha f g) (ihb f g)
  | tget a b iha ihb => intro f g; exact congrArg₂ Expr.tget (iha f g) (ihb f g)
  | ite a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.ite x _ _) (iha f g)).trans
        (congrArg₂ (Expr.ite _) (ihb f g) (ihc f g))
  | tset a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.tset x _ _) (iha f g)).trans
        (congrArg₂ (Expr.tset _) (ihb f g) (ihc f g))
  | letE a b iha ihb =>
      intro f g
      exact congrArg₂ Expr.letE (iha f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local]))
  | findB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.findB K) (iha f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local]))
  | anyB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.anyB K) (iha f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local]))
  | mapB K a b iha ihb =>
      intro f g
      exact congrArg₂ (Expr.mapB K) (iha f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local]))
  | caseOpt a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.caseOpt x _ _) (iha f g)).trans
        (congrArg₂ (Expr.caseOpt _) (ihb f g)
          ((ihc (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local])))
  | caseSum a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.caseSum x _ _) (iha f g)).trans
        (congrArg₂ (Expr.caseSum _)
          ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local]))
          ((ihc (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_local])))
  | foldrB K a b c iha ihb ihc =>
      intro f g
      exact (congrArg (fun x => Expr.foldrB K x _ _) (iha f g)).trans
        (congrArg₂ (Expr.foldrB K _) (ihb f g)
          ((ihc (liftRen (liftRen f)) (liftRen (liftRen g))).trans
            (by rw [liftRen_comp_local, liftRen_comp_local])))

private theorem renameM_wkTop1 {S₀ : Sig} {O : Ops S₀}
    {Γ Δ : List (Ty S₀)} {a t : Ty S₀}
    (g : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (e : Expr O [a] t) :
    (Expr.wkTop1 e).renameM (liftRen g) = Expr.wkTop1 e := by
  dsimp only [Expr.wkTop1]
  rw [expr_renameM_renameM_local]
  refine expr_renameM_congr e fun _ v => ?_
  rcases v with _ | v
  · rfl
  · exact nomatch v

private theorem renameM_wk1E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (g : ∀ ⦃_⦄, Var Γ _ → Var Δ _)
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) :
    (wk1E (P := P) (C := C) (K := K) (decT := decT) (encT := encT) e).renameM
      (liftRen g : ∀ ⦃_⦄, Var (a :: Γ) _ → Var (a :: Δ) _) =
    wk1E (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (e.renameM g) := by
  dsimp only [wk1E]
  rw [expr_renameM_renameM_local, expr_renameM_renameM_local]
  exact expr_renameM_congr e fun _ _ => rfl

private theorem renameM_liftLet1E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {argTy retTy : Ty (e2eSig ℓ)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (g : ∀ ⦃_⦄, Var Γ _ → Var Δ _)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) argTy))
    (bodyE : Expr (e2eOps ℓ P C K decT encT) [argTy] retTy) :
    (liftLet1E (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      argE bodyE).renameM g =
    liftLet1E (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (argE.renameM g) bodyE := by
  dsimp only [liftLet1E, Expr.renameM]
  exact congrArg (Expr.letE (argE.renameM g)) (renameM_wkTop1 g _)

/-- Polymorphic prefix embedding `Γ₁ → Γ₁ ++ Γ₂` (specialised at `Γ₁ := finishStartCtx S ℓ Pt []`,
where `finishStartCtx S ℓ Pt [] ++ Γ' = finishStartCtx S ℓ Pt Γ'` definitionally). -/
@[expose] def prefixRen {S₀ : Sig} :
    {Γ₁ : List (Ty S₀)} → (Γ₂ : List (Ty S₀)) →
    ∀ ⦃u⦄, Var Γ₁ u → Var (Γ₁ ++ Γ₂) u
  | _ :: _, _, _, .zero => .zero
  | _ :: _, Γ₂, _, .succ v => .succ (prefixRen Γ₂ v)

theorem renameM_e_fs (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    (e_fs S ℓ Pt MP b qStart).renameM
      (prefixRen (Γ₁ := finishStartCtx S ℓ Pt []) Γ') =
    finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
      (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0 := by
  dsimp only [e_fs, finishStartSpkHaltedClampedE]
  dsimp only [Expr.renameM]
  rw [renameM_liftLet1E]
  dsimp only [Expr.renameM]
  rw [renameM_wk1E, renameM_wk1E, renameM_wk1E, renameM_wk1E, renameM_wk1E]
  rfl

end PrefixRename

/-! ## §4. Closed `KindReach` support triple & main `KEOK` bridge -/

/-- Support post `KindReach m y.2` on `c_fs` over `finishStartCtx S ℓ Pt []`, combining
`finishStart_shp_le_closed` (P3b-1) and `finishStart_sem` (P3a) via `kindReach_iff` without
unfolding `lowerKindC`. -/
theorem hsem_c_fs {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {b : QueryBudget} {nIO qStart qTot m : ℕ}
    (hq144 : qTot ≤ 2 ^ 144) (hcap : 2 ^ 17 ≤ cap) :
    KSupp S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (c_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) := by
  have hShp : KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (c_fs S ℓ Pt MP b qStart)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) :=
    KSuppNF.conseq
      (finishStart_shp_le_closed (S := S) (ℓ := ℓ) (w := w) (cap := cap) (Pt := Pt) (MP := MP)
        hWin hS nIO b (onlineClampedBudget b) qStart qTot m [])
      (fun _ ⟨hm, hR, h1, h2⟩ => ⟨hm, hR, h1.trans hcap, h2.trans hcap⟩)
      (fun _ _ _ h => h)
  have hSem : KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (c_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) :=
    KSuppNF.conseq
      (finishStart_sem (S := S) (ℓ := ℓ) (w := w) (cap := cap) (Pt := Pt) (MP := MP)
        hWin hq144 (le_rfl : (onlineClampedBudget b).q_total ≤ min b.q_on b.q_total) [])
      (fun _ ⟨hm, hR, h1, h2⟩ =>
        ⟨hm, ((kindReach_iff S ℓ nIO b qStart qTot (m + 1) _).1 hR).2,
          h1.trans hcap, h2.trans hcap⟩)
      (fun _ _ _ h => h)
  exact kSupp_of_nf (KSuppNF.conseq (KSuppNF.and hShp hSem) (fun _ h => h)
    (fun _ y _ h => (kindReach_iff S ℓ nIO b qStart qTot m y.2).2 h))

/-- **Generic `FinishStartCert` body (`KEOK` form):** any sound walker configuration `cfg` whose
`kWalkC` obligation `hokFS` holds on `(ε_fs S ℓ nIO qTot, c_fs S ℓ Pt MP b qStart)` discharges the
exact `∀ m Γ', KEOK …` body of `HaltedKindHandleKindOK.FinishStartCert` at static cost
`(kWalkC S ℓ MP w (hwPos hWin) cfg (ε_fs S ℓ nIO qTot) (c_fs S ℓ Pt MP b qStart)).cost`. -/
theorem finishStart_keok_of_cfg {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {nIO qStart qTot : ℕ}
    (hS : SetupFits32 S)
    (hq144 : qTot ≤ 2 ^ 144)
    (hcap : 2 ^ 17 ≤ cap)
    (cfg : KCfg S ℓ Pt MP w (hwPos hWin))
    (hcfg : cfg.Sound cap qc Q_dom)
    (hokFS : (kWalkC S ℓ MP w (hwPos hWin) cfg
      (ε_fs S ℓ (Pt := Pt) nIO qTot) (c_fs S ℓ Pt MP b qStart)).ok) :
    ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
      KEOK S ℓ w cap MP hWin qc Q_dom (Γ := finishStartCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReach S ℓ nIO b qStart qTot (m + 1)
            (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2)
        (kWalkC S ℓ MP w (hwPos hWin) cfg
          (ε_fs S ℓ (Pt := Pt) nIO qTot) (c_fs S ℓ Pt MP b qStart)).cost := by
  intro m Γ'
  have hKcok0 : KCOK S ℓ w cap MP hWin qc Q_dom
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (c_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2)
      (kWalkC S ℓ MP w (hwPos hWin) cfg
        (ε_fs S ℓ (Pt := Pt) nIO qTot) (c_fs S ℓ Pt MP b qStart)).cost := by
    have hRaw := kWalkC_sound (S := S) (ℓ := ℓ) (w := w) (cap := cap) (Pt := Pt)
      (MP := MP) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
      cfg hcfg
      (P := fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (ε_fs S ℓ (Pt := Pt) nIO qTot)
      (c_fs S ℓ Pt MP b qStart)
      (fun ρ hP _ => envSat_ε_fs hS ρ hP)
      hokFS
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2)
      (hsem_c_fs hWin hS hq144 hcap)
    exact KCOK.conseq hRaw (fun _ hP _ => hP) (fun _ _ _ _ hQ => hQ.2) le_rfl
  have hKeok0 : KEOK S ℓ w cap MP hWin qc Q_dom
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (e_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2)
      (kWalkC S ℓ MP w (hwPos hWin) cfg
        (ε_fs S ℓ (Pt := Pt) nIO qTot) (c_fs S ℓ Pt MP b qStart)).cost := by
    unfold KCOK c_fs at hKcok0
    rw [lowerKindC_ret] at hKcok0
    exact hKcok0
  unfold KEOK
  rw [← renameM_e_fs S ℓ Pt MP b qStart Γ', lowerKindE_renameM]
  exact hKeok0.renameM (prefixRen (Γ₁ := finishStartCtx S ℓ Pt []) Γ')
    (fun ρ' hP' hρ' => by
      rcases ρ' with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _⟩⟩⟩⟩⟩
      refine ⟨.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))),
        hP',
        ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, trivial⟩,
        ?_,
        fun _ hy => hy⟩
      intro u v
      rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch v)

/-! ## §5. Cut-walker variant `finishStart_keok_of_hwalk` (`KEOK` on `e_fs` directly) -/

/-- Strengthen any `KEOK` with an independent `KSupp` support post on `Comp.ret e`
(since `lowerKindC (.ret e) = lowerKindE e` definitionally, `KSupp … (.ret e)` is `KindOK.post_and`'s
exact support premise on `lowerKindE e`). -/
theorem KEOK.post_and_ksupp {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q Rsem : Env Γ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hsem : KSupp S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) Rsem) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => Q ρ y ∧ Rsem ρ y) B :=
  KindOK.post_and he Rsem hsem

/-- **Cut-walker `FinishStartCert` bridge (`hWalk` variant):** given ANY `KEOK` certificate `hwalk`
for `e_fs S ℓ Pt MP b qStart` under `EnvSat (aEnc ℓ Pt) (ε_fs S ℓ nIO qTot)` at static cost `B`
(for example from `HaltedKindFinishStartCut.hWalk_sound`, with arbitrary post `Qwalk` such as
`Sat shp`), attaches the `KindReach m` post via `KEOK.post_and_ksupp` + `hsem_c_fs` and lifts to
every context tail `Γ'` at the same static cost `B`. -/
theorem finishStart_keok_of_hwalk {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {nIO qStart qTot B : ℕ}
    {Qwalk : Env (finishStartCtx S ℓ Pt []) →
      (Ty.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote → Prop}
    (hS : SetupFits32 S)
    (hq144 : qTot ≤ 2 ^ 144)
    (hcap : 2 ^ 17 ≤ cap)
    (hwalk : KEOK S ℓ w cap MP hWin qc Q_dom
      (EnvSat (aEnc ℓ Pt) (ε_fs S ℓ (Pt := Pt) nIO qTot))
      (e_fs S ℓ Pt MP b qStart) Qwalk B) :
    ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
      KEOK S ℓ w cap MP hWin qc Q_dom (Γ := finishStartCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReach S ℓ nIO b qStart qTot (m + 1)
            (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B := by
  intro m Γ'
  have hPre : KEOK S ℓ w cap MP hWin qc Q_dom
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (e_fs S ℓ Pt MP b qStart) Qwalk B :=
    KEOK.conseq hwalk (fun ρ hP _ => envSat_ε_fs hS ρ hP) (fun _ _ _ _ hQ => hQ) le_rfl
  have hKeok0 : KEOK S ℓ w cap MP hWin qc Q_dom
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (e_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B :=
    KEOK.conseq (KEOK.post_and_ksupp hPre (hsem_c_fs hWin hS hq144 hcap))
      (fun _ hP _ => hP) (fun _ _ _ _ hQ => hQ.2) le_rfl
  unfold KEOK
  rw [← renameM_e_fs S ℓ Pt MP b qStart Γ', lowerKindE_renameM]
  exact hKeok0.renameM (prefixRen (Γ₁ := finishStartCtx S ℓ Pt []) Γ')
    (fun ρ' hP' hρ' => by
      rcases ρ' with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _⟩⟩⟩⟩⟩
      refine ⟨.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))),
        hP',
        ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, trivial⟩,
        ?_,
        fun _ hy => hy⟩
      intro u v
      rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch v)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert
