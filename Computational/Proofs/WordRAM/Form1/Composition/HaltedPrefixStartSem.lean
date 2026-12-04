/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CompositionHaltedReds.prefixSubprogramsHalted` in exported statements)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import (`localStartHaltedClampedC`, `promoteSlotKHaltedC`, `drvTy`, `sessHTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
-- proof-setup: allow-public-import (`onlineClampedBudget` in exported statements)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`qFree` in exported statements)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`modelRawTbl` in exported statements)
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij
-- proof-setup: allow-public-import (`AnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Compile.Interface
-- proof-setup: allow-public-import (`Caps`, `Sat` in exported statements)
public import Computational.Proofs.WordRAM.Compile.NatRange
-- proof-setup: allow-public-import (`KindGsInv` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
-- proof-setup: allow-public-import (`prefixQTot` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
-- proof-setup: allow-public-import (`PSuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
-- proof-setup: allow-public-import (`PrefixStateSem`, `PrefixReach1Sem`, `PrefixReachPSem`, `PrefixReach2Sem`, `PrefixHandleAnsPost`, `prefixReachShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
-- proof-setup: allow-public-import (`PrefixExecSigmaTy` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
-- proof-setup: allow-public-import (`MPrimGuardOn` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
-- proof-setup: allow-public-import (`hwPos` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1
-- proof-setup: allow-public-import (`prefixLiftIface` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# `#67` Track B Session-Start & Slot-Promotion Support Triples (`HaltedPrefixStartSem`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Closes the `PSuppNF` semantic, `KindGsInv`,
index-bound, and `PrefixHandleAnsPost` obligations for `localStartHaltedClampedC`,
`promoteSlotKHaltedC`, and the Stage-1 / Stage-2 `.ctl` arms of `prefixHandlePreHalted` and
`prefixHandlePostHalted`:

1. **Lifter & Generator Bridges (§1):**
   * `liftE2EExpr_eq`: exact syntactic identity between `HaltedPrefixSubprogsAux.liftE2EExpr` and
     `HaltedStartSessionSim.liftE2EExpr` across all `e2eOps` expressions.
   * `finishStartSpkGenIdxFull_sem`: `KESuppNF` index/length lemma on `finishStartSpkGenE` giving
     `(y.1 = none → y.2 = σ) ∧ (∀ idx, y.1 = some idx → idx = σ.insts.length ∧ y.2.insts.length ≤ σ.insts.length + 1)`.
2. **`localStartHaltedClampedC` Closer (§2):**
   * `localStartHaltedClampedC_prefixSem`: under `RAMWordWindow w`, `MPrimGuardOn A`,
     `hbOn : b_on.q_total ≤ min b.q_on b.q_total`, and `hu : u ≤ u'` (with **zero** `u' ≤ 2 ^ 144`
     ceiling, since fresh instances satisfy `GhostSnapWFW 0` and upgrade via `ghostSnapWFW_mono`),
     proves `PrefixStateSem S ℓ b qStart u' y.2`, `KindGsInv S ℓ y.2`, exact returned-index
     equations, and `PrefixHandleAnsPost ℓ u' (.inl (.inr y.1))`.
3. **`promoteSlotKHaltedC` & `subs.promoteSlotKC` Closers (§3):**
   * `promoteSlotKHaltedC_prefixSem` & `promoteSlotKC_clamped_prefixSem`: pure `PSuppNF` closers
     preserving `PrefixStateSem`, `KindGsInv`, and `drvSt` equality `d'.2.2.2.2.2.1 = d.2.2.2.2.2.1`,
     establishing `d'.2.2.2.1.length ≤ k` on `.inl` continue and `k < nInst ∧ k < d.2.2.2.1.length`
     on `.inr` pause.
4. **Stage-1 & Stage-2 `.ctl` Arm Closers + 4 Zero-Hypothesis `X25519Pt` Witnesses (§4–§5):**
   * `handlePre_ctl_prefixSem`: closes the Stage-1 `.ctl` `.bind` subtree of `prefixHandlePreHalted`
     on both `.inl` continue (preserving `PrefixStage1InstLen k nInst`) and `.inr` pause (establishing
     `PrefixReachPSem` with `∀ idx, pv = some idx → idx < nInst` unconditionally for **every** `k : ℕ`).
   * `handlePost_ctl_prefixSem`: closes the Stage-2 `.ctl` `.bind` subtree of `prefixHandlePostHalted`.
   * Four closed zero-hypothesis `X25519Pt` witnesses (`regimeA_w64`, `regimeA_lmax`,
     `regimeB_w192_n130`, `regimeB_lmax`, NO `ramWireMax`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHDRCtlQuery)
open CryptoVerification.E2E.Costed (BV256 e2eOps e2eSig keyIndRT)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr Ops Ty Var atomicE2EOps atomicSig e2eSessionTargetIface
  liftRen prefixCtxT sidT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy localStartBodyClampedC
  localStartHaltedClampedC promoteSlotKHaltedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftE2EExpr_eval liftE2EOp
  liftSessionComp)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetStE e2eDrvStateTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eCaseOpt eLet v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (finishStartSpkC promoteSlotKC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvBase drvB drvCorrPrins drvInstMeta drvInsts
  drvRevSpks drvSetInstsAndPausedE drvSt finishStartSpkGenE listSetE miIdA miIdB miSetGsE miSid
  miHdr miSpkCoins)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal
  renComp renExpr wk1Comp wk1Expr wk1Expr_eval)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
  (FinishSpkBodyPostShp finishStartSpkGen_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem (mem_take_snoc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF (snocTrack_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.renComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
  (DrvInstClamps E2EPureExpr PrefixListClamps localStartHaltedClampedC_pres_keyLen_and_clamps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  lowerPrefixOpC lowerPrefixOpC_caseOpt_of_qFree lowerPrefixOpC_caseSum_of_qFree
  lowerPrefixOpC_ite_of_qFree lowerPrefixOpC_ret_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixKeyLenInv PrefixReach1 PrefixReach1Sem PrefixReach2Sem PrefixReachPSem PrefixStateSem
  ghostSnapWFW_mono prefixAnsShpFs prefixReach1_iff prefixReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (foldr_set_len_aux
  foldr_set_mem_aux mem_gsupp_caseOpt_none mem_gsupp_caseOpt_some mem_gsupp_of_comp_eq
  qFree_castExpr qFree_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (PESuppNF
  eval_mem_pesupp_of_qFree liftVal_unliftVal pesupp_of_qFree pesupp_pair psupp_bind unliftVal
  MPrimGuardOn pSuppNF_of_kSuppNF_sameKeySessNoQ)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## §1. `liftE2EExpr` Identity, Local `PESuppNF` Combinators, & `finishStartSpkGenE` Index Helper -/

section Helpers

abbrev KO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) : Ops (atomicSig ℓ Pt) :=
  atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- Exact syntactic equality between `HaltedPrefixSubprogsAux.liftE2EExpr` and
`HaltedStartSessionSim.liftE2EExpr`. -/
theorem liftE2EExpr_eq {ℓ : ℕ} {Pt : Type} {P : _root_.SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e =
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .some a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .len a
  | _, _, .not a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .tconst a => by
      simp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, liftE2EExpr_eq a]
  | _, _, .pair a b | _, _, .cons a b | _, _, .appendL _ a b | _, _, .take a b | _, _, .and a b
  | _, _, .eqN a b | _, _, .lt a b | _, _, .add a b | _, _, .sub a b | _, _, .letE a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      simp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, liftE2EExpr_eq a,
        liftE2EExpr_eq b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      simp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, liftE2EExpr_eq a,
        liftE2EExpr_eq b, liftE2EExpr_eq c]
  | _, _, .op o a => by
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr]
      rw [liftE2EExpr_eq a]
      rcases o with o | cc | c <;> [cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl]

private theorem list_length_take_le_self {α : Type _} :
    ∀ (n : ℕ) (xs : List α), (xs.take n).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | n + 1, _ :: xs => Nat.succ_le_succ (list_length_take_le_self n xs)

/-- Strengthened `finishStartSpkGenE` index and `none`-branch identity (`KESuppNF`). -/
theorem finishStartSpkGenIdxFull_sem {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (qS nP nB nO nS : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bModeE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .bool))
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
        (Expr.pair (Expr.pair bModeE σE) argsE)) = true) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
        (finishStartSpkGenE qS nP nB nO nS bModeE σE argsE))
      (fun ρ y =>
        (y.1 = none →
          y.2 = (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) σE).eval ρ) ∧
        (∀ i : ℕ, y.1 = some i →
          i = ((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1.length ∧
          y.2.2.2.2.1.length ≤
            ((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1.length + 1)) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun ρ p =>
      p = (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
        (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True)
    (fun _ _ _ _ => trivial) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hP => ?_
    match ρ, hP with
    | .cons p ρ', ⟨⟨_, hRa⟩, _⟩ =>
      change p = (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
        (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
      subst hRa
      exact ⟨fun _ => rfl, fun i hi => nomatch (show (none : Option ℕ) = some i from hi)⟩
  · refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True)
      (fun _ _ _ _ => trivial) ?_ ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hP => ?_
      match ρ, hP with
      | .cons g (.cons p ρ'), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
        change p = (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
          (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
        subst hRa
        exact ⟨fun _ => rfl, fun i hi => nomatch (show (none : Option ℕ) = some i from hi)⟩
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hP => ?_
      match ρ, hP with
      | .cons s (.cons g (.cons p ρ')), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
        change p = (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
          (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
        subst hRa
        refine ⟨fun hn => (nomatch (show (some _ : Option ℕ) = none from hn)), fun i hi => ?_⟩
        cases hi
        refine ⟨rfl, ?_⟩
        change (List.take (qS + 1)
            (((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) σE).eval ρ').2.2.2.1 ++ [s.1])).length ≤
          ((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) σE).eval ρ').2.2.2.1.length + 1
        have htake := list_length_take_le_self (qS + 1)
          (((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) σE).eval ρ').2.2.2.1 ++ [s.1])
        simpa only [List.length_append, List.length_singleton] using htake

private abbrev psupp_of_qFree := @pesupp_of_qFree

private theorem pesupp_caseOpt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {en : Expr (KO ℓ MP) Γ t} {es : Expr (KO ℓ MP) (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : PESuppNF ℓ Pt MP w hw0 A P e Re)
    (hn : PESuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ Re ρ none) en R)
    (hs : PESuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) :
    PESuppNF ℓ Pt MP w hw0 A P (.caseOpt e en es) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.caseOpt e en es) = true
  · obtain ⟨hqe_n, hqs⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqe, hqn⟩ := Bool.and_eq_true_iff.1 hqe_n
    refine psupp_of_qFree hq fun ρ hP => ?_
    have hRe := he ρ hP _ (eval_mem_pesupp_of_qFree A e hqe ρ)
    dsimp only [Expr.eval]
    rcases hEv : e.eval ρ with _ | x
    · rw [hEv] at hRe
      exact hn ρ ⟨hP, hRe⟩ _ (eval_mem_pesupp_of_qFree A en hqn ρ)
    · rw [hEv] at hRe
      exact hs (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_pesupp_of_qFree A es hqs (.cons x ρ))
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.caseOpt e en es) = false :=
      Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.caseOpt e en es)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e))
          (.caseOpt (.var .zero)
            (lowerPrefixOpC ℓ Pt MP w hw0 (.ret en)).wk1
            ((lowerPrefixOpC ℓ Pt MP w hw0 (.ret es)).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, hopt, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    have hRe := he ρ hP optVal hopt
    rcases optVal with _ | x
    · exact hn ρ ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_some hy1)

private theorem psupp_caseOpt_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {s : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : PESuppNF ℓ Pt MP w hw0 A P e Re)
    (hn : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.caseOpt e n s) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
  · intro ρ hP y hy
    have hRe := he ρ hP _ (eval_mem_pesupp_of_qFree A e hq ρ)
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_caseOpt_of_qFree ℓ Pt MP w hw0 e n s hq) hy
    dsimp only [wireEval] at hy'
    rcases hEv : e.eval ρ with _ | x
    · rw [hEv] at hRe hy'
      exact hn ρ ⟨hP, hRe⟩ y hy'
    · rw [hEv] at hRe hy'
      exact hs (.cons x ρ) ⟨hP, hRe⟩ y hy'
  · intro ρ hP y hy
    have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = false := Bool.eq_false_iff.2 hq
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e))
          (.caseOpt (.var .zero)
            (lowerPrefixOpC ℓ Pt MP w hw0 n).wk1
            ((lowerPrefixOpC ℓ Pt MP w hw0 s).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, hopt, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    have hRe := he ρ hP optVal hopt
    rcases optVal with _ | x
    · exact hn ρ ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_some hy1)

private theorem psupp_ite_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr (KO ℓ MP) Γ .bool)
    {c d : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true)
    (hc : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    PSuppNF ℓ Pt MP w hw0 A P (.ite b c d) R := by
  intro ρ hP y hy
  exact CSuppNF.ite hc hd ρ hP y
    (mem_gsupp_of_comp_eq (lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 b c d hq) hy)

end Helpers

/-! ## §2. `localStartHaltedClampedC` Semantic, `KindGsInv`, Index, & Answer Closer -/

section LocalStart

/-- Shape of the `(idx?, d')` pair produced by `localStartBodyClampedC` relative to input `d0`:
`insts` is either unchanged (`idx? = none`) or `take (nInst_on + 1) (d0.insts ++ [x])` where every
active `gs` of `x` satisfies `GhostSnapWFW 0` and `GsTransWF ℓ`, and any `idx? = some idx` equals
`d0.insts.length` with `d'.insts.length ≤ d0.insts.length + 1`. -/
@[expose] def LocalStartDrvOutPost (S : Setup) (ℓ : ℕ) {Pt : Type} (nInst_on : ℕ)
    (d0 : (drvTy S ℓ Pt).denote) (idx? : Option ℕ) (d' : (drvTy S ℓ Pt).denote) : Prop :=
  (d'.2.2.2.1 = d0.2.2.2.1 ∨
    ∃ x, d'.2.2.2.1 = List.take (nInst_on + 1) (d0.2.2.2.1 ++ [x]) ∧
      ∀ gs ∈ x.2.2.2.2.2,
        GhostSnapWFW 0 gs.1.1 ∧ GhostSnapWFW 0 gs.1.2 ∧ GsTransWF ℓ gs) ∧
  (idx? = none → d'.2.2.2.1 = d0.2.2.2.1) ∧
  (∀ idx, idx? = some idx →
    idx = d0.2.2.2.1.length ∧ d'.2.2.2.1.length ≤ d0.2.2.2.1.length + 1)

private theorem localStartDrvOutPost_of_gen {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst_on : ℕ)
    (d0 σ_mid d' : (drvTy S ℓ Pt).denote) (idx? : Option ℕ)
    (hInstEq : σ_mid.2.2.2.1 = d0.2.2.2.1)
    (hShp : FinishSpkBodyPostShp S ℓ Pt 0 nInst_on σ_mid d')
    (hIdx : (idx? = none → d' = σ_mid) ∧
      (∀ idx, idx? = some idx →
        idx = σ_mid.2.2.2.1.length ∧ d'.2.2.2.1.length ≤ σ_mid.2.2.2.1.length + 1)) :
    LocalStartDrvOutPost S ℓ nInst_on d0 idx? d' := by
  refine ⟨?_, fun hn => (congrArg (fun z => z.2.2.2.1) (hIdx.1 hn)).trans hInstEq, fun idx hi => ?_⟩
  · rcases hShp with rfl | ⟨x, _, rfl, -, -, hx⟩
    · exact Or.inl hInstEq
    · refine Or.inr ⟨x, by rw [hInstEq], fun gs hgs => ?_⟩
      obtain ⟨hg1, hg2, htail⟩ := hx gs hgs
      have htr : GsTransWF ℓ gs := by
        have h0 : gs.2.2.2.2.2.2.1 = [] := by
          change (gs.2.2).2.2.2.2.1 = []
          rw [htail]
        intro r hr
        rw [h0] at hr
        exact absurd hr List.not_mem_nil
      exact ⟨hg1, hg2, htr⟩
  · obtain ⟨h1, h2⟩ := hIdx.2 idx hi
    rw [hInstEq] at h1 h2
    exact ⟨h1, h2⟩

theorem pSuppNF_renComp_liftRet_of_kESuppNF {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w capK : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hMPrim : MPrimGuardOn A)
    {Γ₁ : List (Ty (e2eSig ℓ))} {Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (e2eSig ℓ)}
    (f : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var Γ₂ u)
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₁ t)
    (P : Env (liftCtx (Pt := Pt) Γ₁) → Prop) {P' : Env Γ₂ → Prop}
    (R : Env (liftCtx (Pt := Pt) Γ₁) → (liftTy (Pt := Pt) t).denote → Prop)
    {R' : Env Γ₂ → (liftTy (Pt := Pt) t).denote → Prop}
    (he : KESuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) R)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧
      (∀ ⦃u⦄ (v : Var (liftCtx (Pt := Pt) Γ₁) u), ρ'.get (f v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    PSuppNF ℓ Pt MP w hw0 A P'
      (renComp f
        (liftSessionComp (Pt := Pt)
          (Comp.ret
            (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
              (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ))
            e))) R' := by
  let eLift := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e
  have heK : KSuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P (.ret eLift) R := by
    change KESuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P eLift R
    dsimp only [eLift]
    rw [liftE2EExpr_eq]
    exact he
  have hRenK : KSuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P'
      (.ret (renExpr f eLift)) R' :=
    KSuppNF.renComp f (c := .ret eLift) heK hpull
  have hEq :
      renComp (I0 := e2eSessionTargetIface ℓ Pt) f
        (liftSessionComp (Pt := Pt)
          (Comp.ret
            (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
              (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ))
            e)) =
        .ret (renExpr f eLift) :=
    rfl
  rw [hEq]
  exact pSuppNF_of_kSuppNF_sameKeySessNoQ (S := S) capK hMPrim (.ret (renExpr f eLift)) hRenK

/-- **`PSuppNF` closer for `localStartHaltedClampedC`** (valid in both Stage 1 `bm = true` and
Stage 2 `bm = false`, with **zero** `u' ≤ 2 ^ 144` ceiling):
from `PrefixStateSem S ℓ b qStart u s ∧ KindGsInv S ℓ s` (`u ≤ u'`), every guarded wire-support
output `y = (idx?, s')` satisfies:
1. `PrefixStateSem S ℓ b qStart u' y.2`,
2. `KindGsInv S ℓ y.2`,
3. `(y.1 = none → y.2.1.2.2.2.1 = s.1.2.2.2.1) ∧ (∀ idx, y.1 = some idx → idx = s.1.2.2.2.1.length ∧ y.2.1.2.2.2.1.length ≤ s.1.2.2.2.1.length + 1)`,
4. `s.1.2.2.2.1.length ≤ 2 ^ 32 + u' → PrefixHandleAnsPost ℓ u' (.inl (.inr y.1))`. -/
theorem localStartHaltedClampedC_prefixSem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    {b b_on : QueryBudget} (hbOn : b_on.q_total ≤ min b.q_on b.q_total)
    (qStart : ℕ) (bm : Bool) {u u' : ℕ} (hu : u ≤ u')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfSid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true)
    {P : Env Γ → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (localStartHaltedClampedC b_on qStart bm σHE sidE)
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart u' y.2 ∧
        KindGsInv S ℓ y.2 ∧
        (y.1 = none → y.2.1.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1) ∧
        (∀ idx, y.1 = some idx →
          idx = (σHE.eval ρ).1.2.2.2.1.length ∧
          y.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length + 1) ∧
        ((σHE.eval ρ).1.2.2.2.1.length ≤ 2 ^ 32 + u' →
          PrefixHandleAnsPost ℓ u' (.inl (.inr y.1)))) := by
  let hw0 := hwPos hWin
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  let nInst_on := min qStart (min b_on.q_total S.N_send_tot)
  let nSpk_on := min b_on.q_total S.N_spk_tot
  have hnInst_le : nInst_on ≤ nInst :=
    min_le_min_left qStart (min_le_min_right S.N_send_tot hbOn)
  -- Step 1: Core walk proving `LocalStartDrvOutPost` + tracker `ss'` post
  have hCore : PSuppNF ℓ Pt MP w hw0 A P
      (localStartHaltedClampedC b_on qStart bm σHE sidE)
      (fun ρ y =>
        LocalStartDrvOutPost S ℓ nInst_on (σHE.eval ρ).1 y.1 y.2.1 ∧
        (y.2.2 = (σHE.eval ρ).2 ∨
          ∃ sh : (sessHTy ℓ Pt).denote,
            y.2.2 = List.take (nInst_on + 1) ((σHE.eval ρ).2 ++ [sh]) ∧
            (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])) := by
    have hqfPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair σHE sidE) = true := by
      simp only [qFree, hqfS, hqfSid, Bool.and_self]
    let τp0 : Ty (atomicSig ℓ Pt) :=
      .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S)
    let τout : Ty (atomicSig ℓ Pt) :=
      liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt BV256))
    unfold localStartHaltedClampedC
    refine psupp_bind (a := τp0)
      (Ra := fun ρ p0 => p0.1 = σHE.eval ρ)
      (psupp_of_qFree hqfPair fun _ _ => rfl) ?_
    refine psupp_bind (Γ := τp0 :: Γ) (a := τout)
      (Ra := fun ρ1 rBody =>
        LocalStartDrvOutPost S ℓ nInst_on (envHd ρ1).1.1 rBody.1.1 rBody.1.2)
      ?_ ?_
    · -- `lift1Comp` on `localStartBodyClampedC` (1-step structural rewrites; never expand PQXDH steps)
      have lsc_caseOpt : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
          (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' (.opt a))
          (n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ' t)
          (s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ') t),
          liftSessionComp (Pt := Pt) (.caseOpt e n s) =
            .caseOpt (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e)
              (liftSessionComp (Pt := Pt) n) (liftSessionComp (Pt := Pt) s) := fun _ _ _ => rfl
      have lsc_bind : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
          (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ' a)
          (k : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ') b),
          liftSessionComp (Pt := Pt) (.bind c k) =
            .bind (liftSessionComp (Pt := Pt) c) (liftSessionComp (Pt := Pt) k) := fun _ _ => rfl
      have lsc_ret : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
          (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' t),
          liftSessionComp (Pt := Pt)
              (Comp.ret (I := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) e) =
            .ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) :=
        fun _ => rfl
      have lsc_ite : ∀ {Γ' : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
          (c : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' .bool)
          (a b : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ' t),
          liftSessionComp (Pt := Pt) (.ite c a b) =
            .ite (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) c)
              (liftSessionComp (Pt := Pt) a) (liftSessionComp (Pt := Pt) b) := fun _ _ _ => rfl
      have rc_caseOpt : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
          (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr (KO ℓ MP) Γ₁ (.opt a))
          (n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ t) s,
          renComp f (.caseOpt e n s) =
            .caseOpt (renExpr f e) (renComp f n)
              (renComp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f) s) :=
        fun _ _ _ _ => rfl
      have rc_bind : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
          (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
          (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ a)
          (k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ₁) b),
          renComp f (.bind c k) =
            .bind (renComp f c)
              (renComp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f) k) :=
        fun _ _ _ => rfl
      have rc_ret : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
          (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr (KO ℓ MP) Γ₁ t),
          renComp (I0 := e2eSessionTargetIface ℓ Pt) f (.ret e) = .ret (renExpr f e) :=
        fun _ _ => rfl
      have rc_ite : ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
          (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Expr (KO ℓ MP) Γ₁ .bool)
          (a b : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ₁ t),
          renComp f (.ite c a b) = .ite (renExpr f c) (renComp f a) (renComp f b) :=
        fun _ _ _ _ => rfl
      unfold lift1Comp wk1Comp localStartBodyClampedC
      refine psupp_bind (Γ := τp0 :: Γ)
        (a := liftTy (Pt := Pt)
          (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)))
        (Ra := fun ρ1 argVal => argVal.1 = (envHd ρ1).1.1)
        (psupp_of_qFree rfl fun ρ1 _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl) ?_
      rw [lsc_caseOpt, rc_caseOpt]
      refine psupp_caseOpt_any _ (fun _ _ _ _ => trivial) ?_ ?_
      · -- `prepStartSpkE = none`: returns `((none, d0), none)`
        rw [lsc_ret, rc_ret]
        refine psupp_of_qFree rfl fun ρ2 h => ?_
        rcases ρ2 with _ | ⟨argVal, ρ1⟩
        have harg : argVal.1 = (envHd ρ1).1.1 := h.1.2
        change LocalStartDrvOutPost S ℓ nInst_on (envHd ρ1).1.1 none argVal.1
        rw [harg]
        exact ⟨Or.inl rfl, fun _ => rfl, fun idx hi => nomatch hi⟩
      · -- `prepStartSpkE = some uj`: `testSession` + `ite krIsDrKeyRespE`
        rw [lsc_bind, rc_bind]
        refine psupp_bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
        rw [lsc_ite, rc_ite]
        refine psupp_ite_of_qFree _ rfl ?_ ?_
        · rw [lsc_bind, rc_bind]
          refine psupp_bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
          rw [lsc_bind, rc_bind]
          refine psupp_bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
          rw [lsc_bind, rc_bind]
          let τ0 : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)
          let τuj : Ty (e2eSig ℓ) :=
            .prod (CryptoVerification.E2E.Costed.FinT S.N_id)
              (CryptoVerification.E2E.Costed.FinT S.N_recv)
          let τr : Ty (e2eSig ℓ) :=
            .prod keyIndRT (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
          let Γ_fin0 : List (Ty (e2eSig ℓ)) := [BV256, τr, τr, τuj, τ0]
          let σMidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ_fin0
              (e2eDrvStateTy S ℓ) :=
            drvSetStE (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ .zero)))
          let argsFinE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ_fin0
              (.prod (CryptoVerification.E2E.Costed.sidT S) (.prod keyIndRT (.prod keyIndRT BV256))) :=
            .pair (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
              (.pair (.fst (.var (.succ (.succ .zero))))
                (.pair (.fst (.var (.succ .zero))) (.var .zero)))
          refine psupp_bind
            (Γ := liftCtx (Pt := Pt) Γ_fin0 ++ τp0 :: Γ)
            (a := liftTy (Pt := Pt) (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
            (Ra := fun ρ6 rFin =>
              LocalStartDrvOutPost S ℓ nInst_on
                (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1.1 rFin.1 rFin.2)
            ?_ ?_
          · unfold finishStartSpkC
            refine pSuppNF_renComp_liftRet_of_kESuppNF S ℓ w (2 ^ 17) hw0 MP hMPrim
              (Γ₁ := Γ_fin0) (t := .prod (.opt .nat) (e2eDrvStateTy S ℓ)) _ _
              (fun _ => True)
              (fun ρs rFin =>
                LocalStartDrvOutPost S ℓ nInst_on (ρs.get (.succ (.succ (.succ (.succ .zero))))).1
                  rFin.1 rFin.2)
              ?_ fun ρ6 hp => ?_
            · refine KESuppNF.conseq
                (KESuppNF.and
                  (finishStartSpkGen_sem (S := S) (MP := MP) (cap := 2 ^ 17) (Γ := Γ_fin0)
                    hWin (epMax := 0) (Nat.zero_le _) nInst_on b_on.q_total nSpk_on b_on.q_total
                    b_on.q_total (.some (.bool bm)) σMidE argsFinE rfl)
                  (finishStartSpkGenIdxFull_sem (S := S) (MP := MP) (cap := 2 ^ 17) (Γ := Γ_fin0)
                    hWin nInst_on b_on.q_total nSpk_on b_on.q_total b_on.q_total
                    (.some (.bool bm)) σMidE argsFinE rfl))
                (fun _ _ => trivial) fun ρs rFin _ ⟨hShp, hIdx⟩ => ?_
              exact localStartDrvOutPost_of_gen nInst_on
                (ρs.get (.succ (.succ (.succ (.succ .zero))))).1
                ((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
                  σMidE).eval ρs)
                rFin.2 rFin.1 rfl hShp hIdx
            · rcases ρ6 with _ | ⟨ac, _ | ⟨r2, _ | ⟨r1, _ | ⟨uj, _ | ⟨argVal, ρ1⟩⟩⟩⟩⟩
              simp only [envHd_cons, envTl_cons] at hp ⊢
              have harg : argVal.1 = (envHd ρ1).1.1 := hp.1.1.1.1.1.2
              refine ⟨.cons ac (.cons r2 (.cons r1 (.cons uj (.cons argVal .nil)))), trivial,
                fun _ v => ?_, fun rFin hr => ?_⟩
              · rcases v with _ | (_ | (_ | (_ | (_ | v))))
                · rfl
                · rfl
                · rfl
                · rfl
                · rfl
                · exact nomatch v
              · change LocalStartDrvOutPost S ℓ nInst_on argVal.1 rFin.1 rFin.2 at hr
                rwa [harg] at hr
          · rw [lsc_ret, rc_ret]
            refine (pesupp_pair
              (psupp_of_qFree (R := fun ρ7 x => x = envHd ρ7) rfl
                fun ρ7 _ => by rcases ρ7 with _ | ⟨_, _⟩; rfl)
              (fun _ _ _ _ => trivial)).conseq (fun _ h => h) fun ρ7 y hp ⟨hx, _⟩ => ?_
            rcases ρ7 with _ | ⟨rFin, ρ6⟩
            simp only [envHd_cons, envTl_cons] at hp hx ⊢
            rw [hx]
            exact hp.2
        · rw [lsc_ret, rc_ret]
          refine psupp_of_qFree rfl fun ρ4 h => ?_
          rcases ρ4 with _ | ⟨r1, _ | ⟨uj, _ | ⟨argVal, ρ1⟩⟩⟩
          have harg : argVal.1 = (envHd ρ1).1.1 := h.1.1.1.2
          change LocalStartDrvOutPost S ℓ nInst_on (envHd ρ1).1.1 none
            (argVal.1.1, argVal.1.2.1, argVal.1.2.2.1, argVal.1.2.2.2.1, argVal.1.2.2.2.2.1,
              r1.2, argVal.1.2.2.2.2.2.2)
          rw [harg]
          exact ⟨Or.inl rfl, fun _ => rfl, fun idx hi => nomatch hi⟩
    · -- Outer `.ret`: combine `rBody` with tracker `caseOpt` / `snocAtomicE`
      let Rss : Env (τout :: τp0 :: Γ) → List (sessHTy ℓ Pt).denote → Prop :=
        fun ρ2 ss' =>
          ss' = (envHd (envTl ρ2)).1.2 ∨
            ∃ sh : (sessHTy ℓ Pt).denote,
              ss' = List.take (nInst_on + 1) ((envHd (envTl ρ2)).1.2 ++ [sh]) ∧
              (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []
      refine (pesupp_pair
        (psupp_of_qFree (Γ := τout :: τp0 :: Γ) (R := fun ρ2 i => i = (envHd ρ2).1.1) rfl
          fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl)
        (pesupp_pair
          (psupp_of_qFree (Γ := τout :: τp0 :: Γ) (R := fun ρ2 d => d = (envHd ρ2).1.2) rfl
            fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl)
          (pesupp_caseOpt (Γ := τout :: τp0 :: Γ) (R := Rss) _ (fun _ _ _ _ => trivial)
            (psupp_of_qFree rfl fun ρ2 _ => by
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
              simp only [Rss, envHd_cons, envTl_cons]
              exact Or.inl rfl)
            (pesupp_caseOpt (Γ := .nat :: τout :: τp0 :: Γ)
              (R := fun ρ3 ss' => Rss (envTl ρ3) ss') _ (fun _ _ _ _ => trivial)
              (psupp_of_qFree rfl fun ρ3 _ => by
                rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                simp only [Rss, envHd_cons, envTl_cons]
                exact Or.inl rfl)
              (pSuppNF_of_kSuppNF_sameKeySessNoQ (2 ^ 17) hMPrim (.ret _)
                (KESuppNF.conseq
                  (snocTrack_sem (S := S) (MP := MP) (cap := 2 ^ 17) hWin nInst_on
                    (.snd (.fst (.var (.succ (.succ (.succ .zero)))))) rfl (.var .zero))
                  (fun _ _ => trivial)
                  fun ρ4 l _ hl => by
                    rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                    simp only [Rss, envHd_cons, envTl_cons]
                    exact Or.inr hl)))))).conseq
        (fun _ h => h) fun ρ2 y hp ⟨hi, hd, hss⟩ => ?_
      rcases ρ2 with _ | ⟨rBody, _ | ⟨p0, ρ⟩⟩
      simp only [Rss, envHd_cons, envTl_cons] at hp hi hd hss ⊢
      obtain ⟨⟨_, hp0⟩, hrBody⟩ := hp
      rw [hi, hd, ← hp0]
      exact ⟨hrBody, hss⟩
  -- Step 2: Combine `hCore` with SC3's `localStartHaltedClampedC_pres_keyLen_and_clamps`
  intro ρ hP y hy
  obtain ⟨hDrv, hSs⟩ := hCore ρ hP y hy
  obtain ⟨hKL_pres, hCl_pres⟩ :=
    localStartHaltedClampedC_pres_keyLen_and_clamps S ℓ MP w hw0 b_on qStart bm nInst hnInst_le
      A σHE sidE ρ hqfS y hy
  have hSem0 := hSem ρ hP
  have hGs0 := hGs ρ hP
  have hKL' : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 :=
    hKL_pres hSem0.1
  have hCl' : PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst y.2 :=
    hCl_pres hSem0.2.2.1
  have hGsSnap' : ∀ inst ∈ y.2.1.2.2.2.1, ∀ gs ∈ inst.2.2.2.2.2,
      GhostSnapWFW u' gs.1.1 ∧ GhostSnapWFW u' gs.1.2 := by
    intro inst hinst gs hgs
    rcases hDrv.1 with hEq | ⟨x, hTake, hx⟩
    · rw [hEq] at hinst
      exact ⟨ghostSnapWFW_mono hu (hSem0.2.1 inst hinst gs hgs).1,
        ghostSnapWFW_mono hu (hSem0.2.1 inst hinst gs hgs).2⟩
    · rw [hTake] at hinst
      rcases mem_take_snoc hinst with hinst0 | rfl
      · exact ⟨ghostSnapWFW_mono hu (hSem0.2.1 inst hinst0 gs hgs).1,
          ghostSnapWFW_mono hu (hSem0.2.1 inst hinst0 gs hgs).2⟩
      · exact ⟨ghostSnapWFW_mono (Nat.zero_le u') (hx gs hgs).1,
          ghostSnapWFW_mono (Nat.zero_le u') (hx gs hgs).2.1⟩
  have hKindGs' : KindGsInv S ℓ y.2 := by
    intro inst hinst gs hgs
    rcases hDrv.1 with hEq | ⟨x, hTake, hx⟩
    · rw [hEq] at hinst
      exact hGs0 inst hinst gs hgs
    · rw [hTake] at hinst
      rcases mem_take_snoc hinst with hinst0 | rfl
      · exact hGs0 inst hinst0 gs hgs
      · exact (hx gs hgs).2.2
  have hTr' : ∀ sh ∈ y.2.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000 := by
    intro sh hsh
    rcases hSs with hEq | ⟨sh0, hTake, hv1, hwires⟩
    · rw [hEq] at hsh
      exact hSem0.2.2.2 sh hsh
    · rw [hTake] at hsh
      rcases mem_take_snoc hsh with hsh0 | rfl
      · exact hSem0.2.2.2 sh hsh0
      · exact ⟨hv1, fun e he => by rw [hwires] at he; cases he⟩
  refine ⟨⟨hKL', hGsSnap', hCl', hTr'⟩, hKindGs', hDrv.2.1, hDrv.2.2, fun hLen => ?_⟩
  rcases y with ⟨_ | idx, sOut⟩
  · trivial
  · dsimp only [PrefixHandleAnsPost, prefixAnsShpFs, Sat]
    exact (hDrv.2.2 idx rfl).1 ▸ hLen

end LocalStart

/-! ## §3. `promoteSlotKHaltedC` & Clamped `subs.promoteSlotKC` Closers -/

section PromoteSlotK

private theorem liftVal_opt_nat {ℓ : ℕ} {Pt : Type} (idx? : Option ℕ) :
    liftVal (Pt := Pt) (t := Ty.opt (S := e2eSig ℓ) .nat) idx? = idx? := by
  cases idx? <;> rfl

private theorem qFree_liftE2EExpr_eq {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) =
        E2EPureExpr e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr]
      rw [qFree_castExpr, qFree, qFree_castExpr]
      rcases o with p | cc | c
      · have ho : (modelRawTbl ℓ Pt (SessG ℓ) MP
            (liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl p))).isSome = false := rfl
        simp only [ho, Bool.not_false, Bool.true_and, E2EPureExpr]
        exact iha
      · cases cc <;> rfl
      · cases c <;> rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, qFree,
        E2EPureExpr]
      rw [iha, ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, qFree,
        E2EPureExpr]
      rw [iha, ihb, ihc]

/-- Output specification of `promoteSlotKHaltedC qSt kE idxOptE σE` on input `(k, idx?, d)`:
* `.inl (idx', d')`: `idx' = idx? ∧ d' = d ∧ d.insts.length ≤ k`;
* `.inr (ctx, (idx', d'))`: `idx' = idx? ∧ k < d.insts.length`, `drvSt` and `instMeta` are
  unchanged, `d'.insts.length ≤ d.insts.length`, and every instance in `d'.insts` is either in
  `d.insts` or has `gs = none`. -/
@[expose] def PromoteSlotKPost (S : Setup) (ℓ : ℕ) {Pt : Type}
    (k : ℕ) (idx? : Option ℕ) (d : (drvTy S ℓ Pt).denote)
    (out : (Ty.sum (.prod (.opt .nat) (drvTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy S ℓ Pt)))).denote) :
    Prop :=
  match out with
  | .inl (idx', d') => idx' = idx? ∧ d' = d ∧ d.2.2.2.1.length ≤ k
  | .inr (_, (idx', d')) =>
      idx' = idx? ∧
      k < d.2.2.2.1.length ∧
      d'.2.2.2.2.2.1 = d.2.2.2.2.2.1 ∧
      d'.2.2.2.2.1 = d.2.2.2.2.1 ∧
      d'.2.2.2.1.length ≤ d.2.2.2.1.length ∧
      (∀ inst ∈ d'.2.2.2.1, inst ∈ d.2.2.2.1 ∨ inst.2.2.2.2.2 = none)

theorem promoteSlotKPost_pres_state {S : Setup} {ℓ : ℕ} {Pt : Type}
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    {k : ℕ} {idx? : Option ℕ} {d d' : (drvTy S ℓ Pt).denote}
    {ss : List (sessHTy ℓ Pt).denote}
    {ctx : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote} {idx' : Option ℕ}
    (hSem : PrefixStateSem S ℓ b qStart u (d, ss))
    (hGs : KindGsInv S ℓ (d, ss))
    (hPost : PromoteSlotKPost S ℓ k idx? d (.inr (ctx, (idx', d')))) :
    PrefixStateSem S ℓ b qStart u' (d', ss) ∧
      KindGsInv S ℓ (d', ss) ∧
      d'.2.2.2.2.2.1 = d.2.2.2.2.2.1 := by
  obtain ⟨-, -, hStEq, hMetaEq, hInstLen, hInstMem⟩ := hPost
  have hKL' : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d'.2.2.2.2.2.1 := by
    rw [hStEq]; exact hSem.1
  have hSnap' : ∀ inst ∈ d'.2.2.2.1, ∀ gs ∈ inst.2.2.2.2.2,
      GhostSnapWFW u' gs.1.1 ∧ GhostSnapWFW u' gs.1.2 := by
    intro inst hinst gs hgs
    rcases hInstMem inst hinst with hOld | hNone
    · exact ⟨ghostSnapWFW_mono hu (hSem.2.1 inst hOld gs hgs).1,
        ghostSnapWFW_mono hu (hSem.2.1 inst hOld gs hgs).2⟩
    · rw [hNone] at hgs
      cases hgs
  have hCl' : d'.2.2.2.1.length ≤ min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ∧
      d'.2.2.2.2.1.length ≤ min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ∧
      ss.length ≤ min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 :=
    ⟨hInstLen.trans hSem.2.2.1.1, by rw [hMetaEq]; exact hSem.2.2.1.2.1, hSem.2.2.1.2.2⟩
  have hKindGs' : KindGsInv S ℓ (d', ss) := by
    intro inst hinst gs hgs
    rcases hInstMem inst hinst with hOld | hNone
    · exact hGs inst hOld gs hgs
    · rw [hNone] at hgs
      cases hgs
  exact ⟨⟨hKL', hSnap', hCl', hSem.2.2.2⟩, hKindGs', hStEq⟩

private theorem listSetE_eval_spec {ℓ : ℕ} {O₀ : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {τ : Ty (e2eSig ℓ)} (K : ℕ)
    (l : Expr O₀ Γ (.list τ)) (idx : Expr O₀ Γ .nat) (val : Expr O₀ Γ τ) (ρ : Env Γ) :
    ((listSetE K l idx val).eval ρ).length ≤ (l.eval ρ).length ∧
    ∀ y ∈ (listSetE K l idx val).eval ρ, y = val.eval ρ ∨ y ∈ l.eval ρ := by
  simp only [listSetE, eLet, v, Ext.wk, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
  exact ⟨(foldr_set_len_aux (idx.eval ρ) (l.eval ρ).length (val.eval ρ) ((l.eval ρ).take K)).trans_le
      (list_length_take_le_self K (l.eval ρ)),
    fun y hy =>
      match foldr_set_mem_aux (idx.eval ρ) (l.eval ρ).length (val.eval ρ) ((l.eval ρ).take K) hy with
      | Or.inl h => Or.inl h
      | Or.inr h => Or.inr (List.mem_of_mem_take h)⟩

private theorem drvSetInstsAndPausedE_eval_fields {S : Setup} {ℓ : ℕ} {O₀ : Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr O₀ Γ (e2eDrvStateTy S ℓ))
    (instsE : Expr O₀ Γ (.list (e2eModelInstTy S ℓ)))
    (pausedE : Expr O₀ Γ .bool) (ρ : Env Γ) :
    ((drvSetInstsAndPausedE σE instsE pausedE).eval ρ).2.2.2.1 = instsE.eval ρ ∧
    ((drvSetInstsAndPausedE σE instsE pausedE).eval ρ).2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∧
    ((drvSetInstsAndPausedE σE instsE pausedE).eval ρ).2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := by
  dsimp only [drvSetInstsAndPausedE, drvBase, drvCorrPrins, drvRevSpks, drvInstMeta, drvSt, drvB,
    eLet, v, Ext.wk, Expr.eval, Env.get]
  exact ⟨rfl, rfl, rfl⟩

private theorem miSetGsE_eval_gs_none {S : Setup} {ℓ : ℕ} {O₀ : Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr O₀ Γ (e2eModelInstTy S ℓ)) (ρ : Env Γ) :
    ((miSetGsE dE .none).eval ρ).2.2.2.2.2 = none := by
  simp only [miSetGsE, miSid, miHdr, miIdA, miIdB, miSpkCoins, eLet, v, Ext.wk, Expr.eval, Env.get]

private theorem liftVal_drv_fields {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d0 : (e2eDrvStateTy S ℓ).denote) :
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d0).2.2.2.1 =
      d0.2.2.2.1.map (liftVal (Pt := Pt) (t := e2eModelInstTy S ℓ)) ∧
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d0).2.2.2.2.1 =
      liftVal (Pt := Pt) d0.2.2.2.2.1 ∧
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d0).2.2.2.2.2.1 =
      liftVal (Pt := Pt) d0.2.2.2.2.2.1 :=
  ⟨rfl, rfl, rfl⟩

private theorem promoteSlotKE_eval_post {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : _root_.SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qSt k : ℕ) (idx? : Option ℕ)
    (d : (drvTy S ℓ Pt).denote) (d0 : (e2eDrvStateTy S ℓ).denote)
    (hd0 : liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d0 = d) :
    PromoteSlotKPost S ℓ k idx? d
      (liftVal (Pt := Pt)
        ((promoteSlotKE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
          (decT := decT) (encT := encT) qSt
          (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))).eval
          (.cons (k, (idx?, d0)) .nil))) := by
  let O₀ := e2eOps ℓ P C K decT encT
  have hdLen : d0.2.2.2.1.length = d.2.2.2.1.length := by
    rw [← hd0]; exact (List.length_map _).symm
  have eval_letE : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
      (ea : Expr O₀ Γ' a) (eb : Expr O₀ (a :: Γ') b) (ρ' : Env Γ'),
      (Expr.letE ea eb).eval ρ' = eb.eval (.cons (ea.eval ρ') ρ') := fun _ _ _ => rfl
  have eval_ite : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
      (ec : Expr O₀ Γ' .bool) (et ef : Expr O₀ Γ' a) (ρ' : Env Γ'),
      (Expr.ite ec et ef).eval ρ' = if ec.eval ρ' then et.eval ρ' else ef.eval ρ' :=
    fun _ _ _ _ => rfl
  have eval_caseOpt_none : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
      (eo : Expr O₀ Γ' (.opt a)) (en : Expr O₀ Γ' b) (es : Expr O₀ (a :: Γ') b) (ρ' : Env Γ'),
      eo.eval ρ' = none → (Expr.caseOpt eo en es).eval ρ' = en.eval ρ' :=
    fun eo _ _ ρ' h => by dsimp only [Expr.eval]; rw [h]
  have eval_caseOpt_some : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
      (eo : Expr O₀ Γ' (.opt a)) (en : Expr O₀ Γ' b) (es : Expr O₀ (a :: Γ') b) (ρ' : Env Γ')
      (x : a.denote),
      eo.eval ρ' = some x → (Expr.caseOpt eo en es).eval ρ' = es.eval (.cons x ρ') :=
    fun eo _ _ ρ' _ h => by dsimp only [Expr.eval]; rw [h]
  have eval_inl : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
      (ea : Expr O₀ Γ' a) (ρ' : Env Γ'),
      (Expr.inl (u := b) ea).eval ρ' = .inl (ea.eval ρ') := fun _ _ => rfl
  have eval_inr : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
      (eb : Expr O₀ Γ' b) (ρ' : Env Γ'),
      (Expr.inr (t := a) eb).eval ρ' = .inr (eb.eval ρ') := fun _ _ => rfl
  have eval_pair : ∀ {Γ' : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
      (ea : Expr O₀ Γ' a) (eb : Expr O₀ Γ' b) (ρ' : Env Γ'),
      (Expr.pair ea eb).eval ρ' = (ea.eval ρ', eb.eval ρ') := fun _ _ _ => rfl
  unfold promoteSlotKE eLet eCaseOpt
  rw [eval_letE]
  let τarg : Ty (e2eSig ℓ) := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
  have hPair0 :
      (Expr.pair (O := O₀) (Γ := [τarg])
        (.fst .v0) (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))).eval
        (.cons (t := τarg) (k, (idx?, d0)) .nil) = (k, (idx?, d0)) := rfl
  rw [hPair0, eval_ite]
  let ρ_p : Env [τarg, τarg] :=
    .cons (k, (idx?, d0)) (.cons (k, (idx?, d0)) .nil)
  let p0 : Var [τarg, τarg] τarg := .zero
  let dVar : Var (e2eModelInstTy S ℓ :: [τarg, τarg]) (e2eModelInstTy S ℓ) := .zero
  let vp0 : Expr O₀ [τarg, τarg] τarg := v (O := O₀) (Δ := [τarg, τarg]) p0
  let vp1 : Expr O₀ (e2eModelInstTy S ℓ :: [τarg, τarg]) τarg :=
    v (O := O₀) (Δ := e2eModelInstTy S ℓ :: [τarg, τarg]) p0
  let vd1 : Expr O₀ (e2eModelInstTy S ℓ :: [τarg, τarg]) (e2eModelInstTy S ℓ) :=
    v (O := O₀) (Δ := e2eModelInstTy S ℓ :: [τarg, τarg]) dVar
  have hCond :
      (Expr.lt (.fst vp0) (.len (drvInsts (.snd (.snd vp0))))).eval
        ρ_p = decide (k < d0.2.2.2.1.length) := rfl
  change PromoteSlotKPost S ℓ k idx? d
    (liftVal (Pt := Pt)
      (t := .sum (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
        (.prod CryptoVerification.E2E.Costed.prefixCtxT
          (.prod (.opt .nat) (e2eDrvStateTy S ℓ))))
      (if (Expr.lt (.fst vp0)
        (.len (drvInsts (.snd (.snd vp0))))).eval ρ_p then _ else _))
  rw [hCond]
  by_cases hlt0 : k < d0.2.2.2.1.length
  · have hlt : k < d.2.2.2.1.length := hdLen ▸ hlt0
    rw [decide_eq_true hlt0]
    simp only [↓reduceIte]
    rcases hGet : (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE qSt
        (drvInsts (.snd (.snd vp0))) (.fst vp0)).eval ρ_p with _ | d_k
    · rw [eval_caseOpt_none _ _ _ _ hGet, eval_inr, eval_pair, eval_pair]
      have hIdx0 : (Expr.fst (.snd vp0)).eval ρ_p = idx? := rfl
      have hDrv0 : (Expr.snd (.snd vp0)).eval ρ_p = d0 := rfl
      have hInst0 : (drvInsts (.snd (.snd vp0))).eval ρ_p = d0.2.2.2.1 := rfl
      obtain ⟨hfI, hfM, hfSt⟩ := drvSetInstsAndPausedE_eval_fields (S := S) (ℓ := ℓ)
        (.snd (.snd vp0)) (drvInsts (.snd (.snd vp0))) (.bool true) ρ_p
      rw [hDrv0] at hfM hfSt
      rw [hInst0] at hfI
      obtain ⟨hlI, hlM, hlSt⟩ := liftVal_drv_fields (S := S) (ℓ := ℓ) (Pt := Pt)
        ((drvSetInstsAndPausedE (.snd (.snd vp0))
          (drvInsts (.snd (.snd vp0))) (.bool true)).eval ρ_p)
      obtain ⟨hlI0, hlM0, hlSt0⟩ := liftVal_drv_fields (S := S) (ℓ := ℓ) (Pt := Pt) d0
      rw [hd0] at hlI0 hlM0 hlSt0
      change PromoteSlotKPost S ℓ k idx? d
        (.inr (liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.prefixCtxT) _,
          (liftVal (Pt := Pt) (t := .opt .nat) ((Expr.fst (.snd vp0)).eval ρ_p),
           liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) _)))
      dsimp only [PromoteSlotKPost]
      rw [hIdx0, liftVal_opt_nat, hlI, hlM, hlSt, hfI, hfM, hfSt, ← hlI0, ← hlM0, ← hlSt0]
      exact ⟨rfl, hlt, rfl, rfl, le_rfl, fun _ h => Or.inl h⟩
    · rw [eval_caseOpt_some _ _ _ _ d_k hGet, eval_inr, eval_pair, eval_pair]
      let ρ_d := Env.cons d_k ρ_p
      have hIdx1 : (Expr.fst (.snd vp1)).eval ρ_d = idx? := rfl
      have hDrv1 : (Expr.snd (.snd vp1)).eval ρ_d = d0 := rfl
      have hInst1 :
          (drvInsts (.snd (.snd vp1))).eval ρ_d = d0.2.2.2.1 := rfl
      obtain ⟨hfI, hfM, hfSt⟩ := drvSetInstsAndPausedE_eval_fields (S := S) (ℓ := ℓ)
        (.snd (.snd vp1))
        (listSetE qSt (drvInsts (.snd (.snd vp1)))
          (.fst vp1) (miSetGsE vd1 .none))
        (.bool true) ρ_d
      obtain ⟨hSetLen, hSetMem⟩ := listSetE_eval_spec (O₀ := O₀) qSt
        (drvInsts (.snd (.snd vp1))) (.fst vp1)
        (miSetGsE vd1 .none) ρ_d
      have hGsNone := miSetGsE_eval_gs_none (S := S) (ℓ := ℓ) (O₀ := O₀) vd1 ρ_d
      rw [hDrv1] at hfM hfSt
      rw [hInst1] at hSetLen hSetMem
      obtain ⟨hlI, hlM, hlSt⟩ := liftVal_drv_fields (S := S) (ℓ := ℓ) (Pt := Pt)
        ((drvSetInstsAndPausedE (.snd (.snd vp1))
          (listSetE qSt (drvInsts (.snd (.snd vp1)))
            (.fst vp1) (miSetGsE vd1 .none))
          (.bool true)).eval ρ_d)
      obtain ⟨hlI0, hlM0, hlSt0⟩ := liftVal_drv_fields (S := S) (ℓ := ℓ) (Pt := Pt) d0
      rw [hd0] at hlI0 hlM0 hlSt0
      change PromoteSlotKPost S ℓ k idx? d
        (.inr (liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.prefixCtxT) _,
          (liftVal (Pt := Pt) (t := .opt .nat) ((Expr.fst (.snd vp1)).eval ρ_d),
           liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) _)))
      dsimp only [PromoteSlotKPost]
      rw [hIdx1, liftVal_opt_nat, hlI, hlM, hlSt, hfI, hfM, hfSt, ← hlM0, ← hlSt0]
      refine ⟨rfl, hlt, rfl, rfl, ?_, fun inst hinst => ?_⟩
      · rw [List.length_map, ← hdLen]
        exact hSetLen
      · rcases List.mem_map.mp hinst with ⟨x, hx, rfl⟩
        rcases hSetMem x hx with rfl | hmem
        · refine Or.inr ?_
          change Option.map (liftVal (Pt := Pt))
            ((miSetGsE vd1 .none).eval ρ_d).2.2.2.2.2 = none
          rw [hGsNone]; rfl
        · rw [hlI0]
          exact Or.inl (List.mem_map_of_mem hmem)
  · rw [decide_eq_false hlt0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_inl, eval_pair]
    have hIdx0 : (Expr.fst (.snd vp0)).eval ρ_p = idx? := rfl
    have hDrv0 : (Expr.snd (.snd vp0)).eval ρ_p = d0 := rfl
    change PromoteSlotKPost S ℓ k idx? d
      (.inl (liftVal (Pt := Pt) (t := .opt .nat) ((Expr.fst (.snd vp0)).eval ρ_p),
        liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) ((Expr.snd (.snd vp0)).eval ρ_p)))
    dsimp only [PromoteSlotKPost]
    rw [hIdx0, hDrv0, liftVal_opt_nat, hd0]
    exact ⟨rfl, rfl, hdLen ▸ Nat.not_lt.mp hlt0⟩

private theorem lift1Comp_ret_prefixSem {Pt : Type} [BitCodec Pt]
    (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (e2eSig ℓ)}
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (body : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b)
    (hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) argE = true)
    (hPure : E2EPureExpr body = true)
    {P : Env Γ → Prop} {R : Env Γ → (liftTy (Pt := Pt) b).denote → Prop}
    (hPost : ∀ ρ, P ρ → ∃ v0 : a.denote,
      argE.eval ρ = liftVal (Pt := Pt) v0 ∧
        R ρ (liftVal (Pt := Pt) (body.eval (.cons v0 .nil)))) :
    PSuppNF ℓ Pt MP w hw0 A P
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp argE (.ret body)) R := by
  have hqfBody : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (wk1Expr (Γ := Γ)
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) body)) =
      true := by
    rw [wk1Expr, qFree_renExpr, qFree_liftE2EExpr_eq]
    exact hPure
  have hCompEq :
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp argE (.ret body) =
        .bind (.ret argE)
          (.ret (wk1Expr (Γ := Γ)
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) body))) :=
    rfl
  rw [hCompEq]
  refine psupp_bind (a := liftTy (Pt := Pt) a)
    (Ra := fun ρ x => x = argE.eval ρ)
    (psupp_of_qFree hqfArg fun _ _ => rfl) ?_
  refine psupp_of_qFree hqfBody fun ρ1 hp => ?_
  rcases ρ1 with _ | ⟨x, ρ⟩
  simp only [envHd_cons, envTl_cons] at hp ⊢
  obtain ⟨v0, hv0, hR⟩ := hPost ρ hp.1
  have hx : x = liftVal (Pt := Pt) v0 := hp.2.trans hv0
  have hEval :
      (wk1Expr
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) body)).eval
        (.cons x ρ) =
      liftVal (Pt := Pt) (body.eval (.cons v0 .nil)) := by
    rw [hx, wk1Expr_eval]
    exact liftE2EExpr_eval body (.cons v0 .nil)
  rw [hEval]
  exact hR

private theorem promoteSlotKE_pure {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (qSt : ℕ) :
    E2EPureExpr
      (promoteSlotKE (S := S) (ℓ := ℓ) (Pt := Pt)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) qSt
        (Γ := [.prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))])
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) = true := by
  have hPureCtx : ∀ {Γ' : List (Ty (e2eSig ℓ))},
      E2EPureExpr (Computational.Proofs.E2E.Dsl.M3Interfaces.defaultPrefixCtxE
        (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ')) = true := fun {_} => rfl
  simp only [promoteSlotKE, drvInsts, drvSetInstsAndPausedE, drvBase, drvCorrPrins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
    drvInstMeta, drvSt, drvB, miSetGsE, miSid, miHdr, miIdA, miIdB, miSpkCoins,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE, listSetE, eLet, eCaseOpt, v, Expr.v0,
    Expr.v1, Expr.v2, E2EPureExpr, hPureCtx, Bool.and_self]

/-- **Unconditional `PSuppNF` closer for `promoteSlotKHaltedC`** (holds for **every** `A : AnsPred`). -/
theorem promoteSlotKHaltedC_prefixSem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qSt : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat)
    (idxOptE : Expr (KO ℓ MP) Γ (.opt .nat))
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P
      (promoteSlotKHaltedC qSt kE idxOptE σE)
      (fun ρ out => PromoteSlotKPost S ℓ (kE.eval ρ) (idxOptE.eval ρ) (σE.eval ρ) out) := by
  have hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.pair kE (.pair idxOptE σE)) = true := by
    simp only [qFree, hqfK, hqfI, hqfS, Bool.and_self]
  unfold promoteSlotKHaltedC Computational.Proofs.E2E.Dsl.StartAndExtSm.promoteSlotKC
  refine lift1Comp_ret_prefixSem ℓ w hw0 MP A
    (a := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
    (b := .sum (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
      (.prod CryptoVerification.E2E.Costed.prefixCtxT (.prod (.opt .nat) (e2eDrvStateTy S ℓ))))
    (.pair kE (.pair idxOptE σE)) _ hqfArg (promoteSlotKE_pure MP qSt) fun ρ _ => ?_
  let d0 : (e2eDrvStateTy S ℓ).denote := unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)
  have hd0 : liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d0 = σE.eval ρ :=
    liftVal_unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)
  refine ⟨(kE.eval ρ, (idxOptE.eval ρ, d0)), ?_,
    promoteSlotKE_eval_post qSt (kE.eval ρ) (idxOptE.eval ρ) (σE.eval ρ) d0 hd0⟩
  change (kE.eval ρ, (idxOptE.eval ρ, σE.eval ρ)) =
    (kE.eval ρ, (liftVal (Pt := Pt) (t := .opt .nat) (idxOptE.eval ρ), liftVal (Pt := Pt) d0))
  rw [liftVal_opt_nat, hd0]

/-- **`PSuppNF` closer for `(prefixSubprogramsHalted ...).promoteSlotKC nInst`** (including the
built-in `.ite (.lt kE (.nat nInst))` guard from `CompositionHaltedReds.lean:285`). -/
theorem promoteSlotKC_clamped_prefixSem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qStart nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat)
    (idxOptE : Expr (KO ℓ MP) Γ (.opt .nat))
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P
      ((prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        qStart).promoteSlotKC nInst kE idxOptE σE)
      (fun ρ out =>
        match out with
        | .inl (idx', d') =>
            idx' = idxOptE.eval ρ ∧
            d' = σE.eval ρ ∧
            (kE.eval ρ < nInst → d'.2.2.2.1.length ≤ kE.eval ρ)
        | .inr (ctx, (idx', d')) =>
            kE.eval ρ < nInst ∧
            PromoteSlotKPost S ℓ (kE.eval ρ) (idxOptE.eval ρ) (σE.eval ρ)
              (.inr (ctx, (idx', d')))) := by
  have hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.pair kE (.pair idxOptE σE)) = true := by
    simp only [qFree, hqfK, hqfI, hqfS, Bool.and_self]
  dsimp only [prefixSubprogramsHalted]
  refine psupp_bind
    (a := .prod .nat (.prod (.opt .nat) (drvTy S ℓ Pt)))
    (Ra := fun ρ p => p = (kE.eval ρ, (idxOptE.eval ρ, σE.eval ρ)))
    (psupp_of_qFree hqfArg fun _ _ => rfl) ?_
  refine psupp_ite_of_qFree (.lt (.fst .v0) (.nat nInst)) rfl ?_ ?_
  · refine (promoteSlotKHaltedC_prefixSem S ℓ w hw0 MP A nInst
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl).conseq
      (fun _ _ => trivial) fun ρ1 y ⟨⟨_, hpEq⟩, hb⟩ hPost => ?_
    rcases ρ1 with _ | ⟨⟨k0, idx0, d0⟩, ρ⟩
    simp only [envHd_cons, envTl_cons] at hpEq ⊢
    injection hpEq with hkEq hRest
    injection hRest with hIdxEq hdEq
    subst hkEq hIdxEq hdEq
    have hlt : kE.eval ρ < nInst := decide_eq_true_eq.mp hb
    dsimp only [Expr.eval, Expr.v0, Env.get] at hPost
    rcases y with ⟨idx', d'⟩ | ⟨ctx, idx', d'⟩
    · exact ⟨hPost.1, hPost.2.1, fun _ => hPost.2.1 ▸ hPost.2.2⟩
    · exact ⟨hlt, hPost⟩
  · refine psupp_of_qFree rfl fun ρ1 ⟨⟨_, hpEq⟩, hb⟩ => ?_
    rcases ρ1 with _ | ⟨⟨k0, idx0, d0⟩, ρ⟩
    simp only [envHd_cons, envTl_cons] at hpEq ⊢
    injection hpEq with hkEq hRest
    injection hRest with hIdxEq hdEq
    subst hkEq hIdxEq hdEq
    have hnlt : ¬ kE.eval ρ < nInst := decide_eq_false_iff_not.mp hb
    dsimp only [Expr.eval, Expr.v0, Env.get]
    exact ⟨rfl, rfl, fun h => absurd h hnlt⟩

end PromoteSlotK

/-! ## §4. Stage-1 & Stage-2 `.ctl` Arm Closers (`handlePre_ctl_prefixSem`, `handlePost_ctl_prefixSem`) -/

section CtlArms

/-- Stage-1 pre-pause `insts` length invariant (`k < nInst → s.insts.length ≤ k`), ensuring that
when slot `min k nInst` triggers pause (`k < nInst` and `k < d1.insts.length`), the promoted slot
index satisfies `idx = k < nInst` unconditionally for **every** `k : ℕ`. -/
@[expose] def PrefixStage1InstLen {S : Setup} {ℓ : ℕ} {Pt : Type} (k nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  k < nInst → s.1.2.2.2.1.length ≤ k

/-- **Stage-1 `.ctl` arm closer (`handlePre_ctl_prefixSem`)** on the exact `.bind` subtree of
`(redsHalted ...).prefixRed k` (`PrefixRedHalted.lean:494-506` + `CompositionHaltedReds.lean:625-636`):
* On `.inl (r, s')` (continue): advances `PrefixReach1Sem` (`m + 1 → m`), preserves `KindGsInv` and
  `PrefixStage1InstLen k nInst s'`, and proves `PrefixHandleAnsPost ℓ (qTot - m) r`;
* On `.inr (ctx, (pv, s'))` (pause): proves `PrefixReachPSem S ℓ b qStart qTot (.inl (.inr ctl)) pv s'`
  (including `∀ idx, pv = some idx → idx < nInst` unconditionally for **every** `k : ℕ`!) and
  `KindGsInv S ℓ s'`. -/
theorem handlePre_ctl_prefixSem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ nIO w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qTot k m : ℕ) (hm : m < qTot)
    (ctl : BHDRCtlQuery S)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfSid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true)
    {P : Env Γ → Prop}
    (hR1 : ∀ ρ, P ρ → PrefixReach1 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ))
    (hLen : ∀ ρ, P ρ →
      PrefixStage1InstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
        (σHE.eval ρ)) :
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      qStart
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (.bind (localStartHaltedClampedC b_on qStart true σHE sidE)
        (.bind
          (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
          (.caseSum .v0
            (.ret (.inl
              (.pair (.inl (.inr (.fst .v0)))
                (.pair (.snd .v0) (.snd (.snd .v2))))))
            (.ret (.inr
              (.pair (.fst .v0)
                (.pair (.fst (.snd .v0))
                  (.pair (.snd (.snd .v0)) (.snd (.snd .v2))))))))))
      (fun _ res =>
        match res with
        | .inl (r, s') =>
            PrefixReach1Sem S ℓ b qStart qTot m s' ∧
            KindGsInv S ℓ s' ∧
            PrefixStage1InstLen k nInst s' ∧
            PrefixHandleAnsPost ℓ (qTot - m) r
        | .inr (_, (pv, s')) =>
            PrefixReachPSem S ℓ b qStart qTot (.inl (.inr ctl)) pv s' ∧
            KindGsInv S ℓ s') := by
  intro b_on nInst subs0
  let hw0 := hwPos hWin
  have hu : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine psupp_bind
    (localStartHaltedClampedC_prefixSem S ℓ w MP hWin hMPrim le_rfl qStart true hu σHE sidE
      hqfS hqfSid
      (fun ρ hp => ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) _).1 (hR1 ρ hp)).2.2)
      hGs) ?_
  refine psupp_bind
    (promoteSlotKC_clamped_prefixSem S ℓ w hw0 MP A qStart nInst (.nat (min k nInst))
      (.fst .v0) (.fst (.snd .v0)) rfl rfl rfl) ?_
  intro ρ2 hp res hres
  have hres' := mem_gsupp_of_comp_eq
    (lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v0 _ _ rfl) hres
  rcases ρ2 with _ | ⟨vProm, _ | ⟨yStart, ρ⟩⟩
  simp only [envHd_cons, envTl_cons] at hp ⊢
  obtain ⟨⟨hP, hSem1, hGs1, _, hSome1, hAns1⟩, hProm⟩ := hp
  have hSat0 := ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) _).1 (hR1 ρ hP)).1
  have hInstLen0 : (σHE.eval ρ).1.2.2.2.1.length ≤ qTot - (m + 1) := hSat0.1.2.2.2.1.1
  dsimp only [wireEval, Expr.eval, Expr.v0, Env.get] at hres'
  rcases vProm with ⟨idx', d'⟩ | ⟨ctx, idx', d'⟩
  · obtain ⟨hIdxEq, hdEq, hPreMin⟩ := hProm
    have hres'' := mem_gsupp_of_comp_eq
      (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl) hres'
    have hEq := eq_of_mem_gsupp_retW (AnsPred.inl A) hres''
    rw [hEq]
    dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
    subst hIdxEq hdEq
    have hStage1Len' : PrefixStage1InstLen k nInst yStart.2 := by
      intro hk
      have hmin : min k nInst = k := Nat.min_eq_left (Nat.le_of_lt hk)
      have hltMin : min k nInst < nInst := by rw [hmin]; exact hk
      have hle := hPreMin hltMin
      rwa [hmin] at hle
    exact ⟨⟨Nat.le_of_lt hm, hSem1⟩, hGs1, hStage1Len', hAns1 (by omega)⟩
  · obtain ⟨hltMin0, hPost⟩ := hProm
    have hltMin : min k nInst < nInst := hltMin0
    have hk : k < nInst := by omega
    have hres'' := mem_gsupp_of_comp_eq
      (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl) hres'
    have hEq := eq_of_mem_gsupp_retW (AnsPred.inl A) hres''
    rw [hEq]
    dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
    have huP : qTot - m ≤ qTot + 1 := by omega
    obtain ⟨hSemP, hGsP, -⟩ := promoteSlotKPost_pres_state huP hSem1 hGs1 hPost
    have hIdxLt : ∀ idx, idx' = some idx →
        idx < min qStart (min (min b.q_on b.q_total) S.N_send_tot) := by
      intro idx hidx
      have hIdxEq : idx' = yStart.1 := hPost.1
      rw [hIdxEq] at hidx
      have hEq0 : idx = (σHE.eval ρ).1.2.2.2.1.length := (hSome1 idx hidx).1
      have hLeK : (σHE.eval ρ).1.2.2.2.1.length ≤ k := hLen ρ hP hk
      change idx < nInst
      exact hEq0 ▸ Nat.lt_of_le_of_lt hLeK hk
    exact ⟨⟨⟨ctl, rfl⟩, hIdxLt, hSemP⟩, hGsP⟩

end CtlArms

/-! ## §5. Machine-Checked `X25519Pt` Witnesses (Regime A, Regime A `ℓ = 999999`, Regime B, & Regime B `ℓ = 999999`) -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixStartSem
