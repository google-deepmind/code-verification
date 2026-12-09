/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth

/-!
# Static Node, Tight-Length, Macro-Free Op, and Query-Tag Bounds for `aeadCpaM5_1KeyKindProgH`

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Discharges all static compilation predicates for the hoisted Audit-M5 AEAD-CPA 2-stage reduction
`aeadCpaM5_1KeyKindProgH S b`:
- `compNB` bounds matching `PqMFNodesAuth2.cpaH_*_nb`
- `authPhaseB` bounds matching `PqMFTightAuth.cpaH_*_pb`
- `redOps2B pqAuthMFOpB` (`cpaM5H_pqAuthMFOpB`)
- `RedQueriesIn2 TightAuthPTag`, `RedQueriesIn2 (AuthPTagInRange tightWidths)`, and
  `RedQueriesIn2 (TagSmall w pqAuthPrimTC.enc)` (`cpaM5H_tight`, `cpaM5H_inRange`, `cpaM5H_tagSmall`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats

open OracleSpec
open _root_.ReductionDsl (Comp Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
   cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC
   cpaM5SendPreArmHC cpaM5WrapInlH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_caseSum)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (authPhaseB_liftM5Comp1
  compNB_liftM5Comp1 compOpsB_liftM5Comp1 qin_roM5ShadowArmC qin_roRootM5ShadowArmC
  qin_syncM5ShadowRespC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC
  compNB_shadowBindC compNB_shadowFstC compNB_shadowInitC)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNB_bind)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_bind
  authPhaseB_dispatchAuthQ authPhaseB_shadowArmC authPhaseB_shadowBindC
  authPhaseB_shadowFstC authPhaseB_shadowInitC)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC
  compOpsB_shadowBindC compOpsB_shadowFstC compOpsB_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOps2B_of_sites)

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)

/-! ## §1. Generic Decidable `QueriesIn` Checker (`compQueriesB`) -/

/-- Decidable syntactic check that every query tag in `c` satisfies boolean predicate `p`. -/
@[expose] def compQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (p : I.Tag → Bool) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQueriesB p c && compQueriesB p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueriesB p b

theorem queriesIn_of_compQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Comp O I Γ t} (h : compQueriesB p c = true) :
    QueriesIn (fun g => p g = true) c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesB, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem compQueriesB_rename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (p : I.Tag → Bool) {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {a}, _root_.ReductionDsl.Var Γ a → _root_.ReductionDsl.Var Δ a) (c : Comp O I Γ t) :
    compQueriesB p (compRename f c) = compQueriesB p c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compQueriesB, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compQueriesB, ih]

theorem compQueriesB_bind {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    (hc : compQueriesB p c = true) (hk : compQueriesB p k = true) :
    compQueriesB p (.bind c k) = true := by
  simp only [compQueriesB, hc, hk, Bool.and_self]

theorem compQueriesB_caseSum {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {Γ : List (Ty S₀)} {a b r : Ty S₀}
    {e : _root_.ReductionDsl.Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) r} {d : Comp O I (b :: Γ) r}
    (hl : compQueriesB p l = true) (hd : compQueriesB p d = true) :
    compQueriesB p (.caseSum e l d) = true := by
  simp only [compQueriesB, hl, hd, Bool.and_self]

theorem compQueriesB_shadowArmC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {a σR sh r : Ty S₀} {Γ : List (Ty S₀)}
    {arm : Comp O I (a :: σR :: Γ) (.prod r σR)} (h : compQueriesB p arm = true) :
    compQueriesB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowArmC
      (sh := sh) arm) = true := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowArmC,
    compQueriesB, compQueriesB_rename, h, Bool.and_self]

theorem compQueriesB_shadowFstC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {σR sh r : Ty S₀} {Γ : List (Ty S₀)}
    {c : Comp O I (σR :: Γ) r} (h : compQueriesB p c = true) :
    compQueriesB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC
      (sh := sh) c) = true := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC,
    compQueriesB, compQueriesB_rename, h, Bool.and_self]

theorem compQueriesB_shadowInitC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {u σR sh : Ty S₀} {Γ : List (Ty S₀)}
    {c : Comp O I Γ (.prod u σR)} {sh0 : _root_.ReductionDsl.Expr O (.prod u σR :: Γ) sh}
    (h : compQueriesB p c = true) :
    compQueriesB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC
      c sh0) = true := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC,
    compQueriesB, h, Bool.and_self]

theorem compQueriesB_shadowBindC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {a σR sh t r : Ty S₀} {Γ : List (Ty S₀)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : compQueriesB p pre = true) (h2 : compQueriesB p post = true) :
    compQueriesB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowBindC
      pre post) = true := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowBindC,
    compQueriesB, compQueriesB_rename, h1, h2, Bool.and_self]

theorem compQueriesB_mapSampH {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T)
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (p : A.toIface.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    compQueriesB p
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH A hsmp (Γ := Γ) s) = true := by
  revert hsmp s
  rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩
  intro hsmp
  dsimp only at hsmp ⊢
  cases hsmp
  intro s
  cases s <;> rfl

theorem compQueriesB_mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift I A)
    (p : A.toIface.Tag → Bool) (q : I.Tag → Bool)
    (hq : ∀ g {Γ} e, q g = true → compQueriesB p (tl.mapQuery (Γ := Γ) g e) = true) :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
      (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t),
      compQueriesB q c = true →
      compQueriesB p (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tl c) = true
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => compQueriesB_mapSampH A tl.hsmp p s
  | _, _, .query g e, h => hq g _ h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      simp only [compQueriesB, Bool.and_eq_true] at h
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapComp, compQueriesB,
        compQueriesB_mapComp tl p q hq c h.1, compQueriesB_mapComp tl p q hq k h.2,
        Bool.and_self]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQueriesB_mapComp tl p q hq b h

@[expose] def legPrimExactB : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .kemKeyGen | .kemEncaps | .kemDecaps => true
  | .sigSign m => decide (m.val ≤ tightWidths.sig.val)
  | .sigVerify m => decide (m.val ≤ tightWidths.sig.val)
  | .hkdfDerive96 m => decide (m.val ≤ tightWidths.hkdf.val)
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext => true
  | .spqrInitSend p c => decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val)
  | .spqrInitRecv p c =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ 1000 ≤ c.val ∧ c.val ≤ tightWidths.spqrRecvC.val)
  | .deriveMsgKeys s => decide (s.val ≤ tightWidths.dmk.val)
  | .aeadEnc a m c =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | .aeadDec a c m =>
      decide (a.val ≤ tightWidths.decA.val ∧ 1000 ≤ c.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val)

theorem compQueriesB_tlAuthPrim_exact {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (h : compQueriesB legPrimExactB c = true) :
    compQueriesB auPTagHmExactB
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim c) = true :=
  compQueriesB_mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
    auPTagHmExactB legPrimExactB
    (fun g {_} e hg => by
      cases g <;>
        simp only [Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim,
          Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
          compQueriesB, auPTagHmExactB, legPrimExactB] at hg ⊢ <;>
        exact hg)
    c h

theorem compQueriesB_liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift I A)
    (p : A.toIface.Tag → Bool) {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I [a] r}
    {Γ : List (Ty pqAtomicSig)}
    {e : _root_.ReductionDsl.Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)}
    (hc : compQueriesB p (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tl c) = true) :
    compQueriesB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
      tl c e) = true := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1,
    compQueriesB, compQueriesB_rename, hc, Bool.and_self]

theorem compQueriesB_dispatchAuthQ {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {p : I.Tag → Bool} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : _root_.ReductionDsl.Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy}
    {a1 : Comp pqAtomicOps I _ out} {a2 : Comp pqAtomicOps I _ out}
    {a3 : Comp pqAtomicOps I _ out} {a4 : Comp pqAtomicOps I _ out}
    {a5 : Comp pqAtomicOps I _ out} {a6 : Comp pqAtomicOps I _ out}
    {a7 : Comp pqAtomicOps I _ out} {a8 : Comp pqAtomicOps I _ out}
    {a9 : Comp pqAtomicOps I _ out} {a10 : Comp pqAtomicOps I _ out}
    {a11 : Comp pqAtomicOps I _ out} {a12 : Comp pqAtomicOps I _ out}
    (h1 : compQueriesB p a1 = true) (h2 : compQueriesB p a2 = true)
    (h3 : compQueriesB p a3 = true) (h4 : compQueriesB p a4 = true)
    (h5 : compQueriesB p a5 = true) (h6 : compQueriesB p a6 = true)
    (h7 : compQueriesB p a7 = true) (h8 : compQueriesB p a8 = true)
    (h9 : compQueriesB p a9 = true) (h10 : compQueriesB p a10 = true)
    (h11 : compQueriesB p a11 = true) (h12 : compQueriesB p a12 = true) :
    compQueriesB p
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ
        qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ,
    compQueriesB, compQueriesB_rename, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    Bool.and_self]

theorem auPTagHmExactB_inRange {t : AuthPTag} (h : auPTagHmExactB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;>
    simp_all [auPTagHmExactB, AuthPTagInRange]

theorem queriesIn_mono {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t} (h : QueriesIn U c) :
    QueriesIn V c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hUV _ h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem redQueriesIn2_mono {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : _root_.ReductionDsl.TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    (h : RedQueriesIn2 U R) : RedQueriesIn2 V R :=
  ⟨queriesIn_mono hUV h.init, queriesIn_mono hUV h.handlePre, queriesIn_mono hUV h.chDone,
   queriesIn_mono hUV h.resume, queriesIn_mono hUV h.handlePost, queriesIn_mono hUV h.finish⟩

/-! ## §2. `compNB` Node Bounds (matching `PqMFNodesAuth2.cpaH_*_nb`) -/

local macro "nb_arm_pre" : tactic => `(tactic|
  exact compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (by k_rfl)) (by k_rfl))

local macro "nb_send_pre" : tactic => `(tactic| (
  unfold cpaM5SendPreArmHC
  exact compNB_bind (K1 := 30999) (K2 := 5000)
    (compNB_liftM5Comp1 _ (K := 30964) (Ke := 30) (by k_rfl) (by k_rfl)) (by k_rfl)))

local macro "nb_recv_pre" : tactic => `(tactic| (
  unfold cpaM5WrapInlH cpaM5RecvArmHC
  refine compNB_bind (K1 := 35989) (K2 := 10) ?_ (by k_rfl)
  refine compNB_shadowBindC (K1 := 31959) (K2 := 4000) ?_ (by k_rfl)
  exact compNB_bind (K1 := 31948) (K2 := 10)
    (compNB_liftM5Comp1 _ (K := 31913) (Ke := 30) (by k_rfl) (by k_rfl)) (by k_rfl)))

local macro "nb_send_post" : tactic => `(tactic| (
  unfold cpaM5SendPostArmHC
  exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
    (compNB_liftM5Comp1 _ (K := 31935) (Ke := 30) (by k_rfl) (by k_rfl)) (by k_rfl)))

local macro "nb_recv_post" : tactic => `(tactic| (
  unfold cpaM5RecvArmHC
  refine compNB_shadowBindC (K1 := 31970) (K2 := 4000) ?_ (by k_rfl)
  exact compNB_bind (K1 := 31959) (K2 := 10)
    (compNB_liftM5Comp1 _ (K := 31924) (Ke := 30) (by k_rfl) (by k_rfl)) (by k_rfl)))

theorem cpaM5H_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]
  exact compNB_shadowInitC (by k_rfl) rfl

theorem cpaM5H_chDone_nb (S : Setup) (b : QueryBudget) :
    compNB (500 + 10) (aeadCpaM5_1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
  exact compNB_shadowFstC (by k_rfl)

theorem cpaM5H_resume_nb (S : Setup) (b : QueryBudget) :
    compNB 5000 (aeadCpaM5_1KeyKindProgH S b).resume = true := by
  k_rfl

theorem cpaM5H_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10) (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
  exact compNB_shadowFstC (by k_rfl)

theorem cpaM5H_handlePre_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (by nb_arm_pre) (by nb_arm_pre) (by nb_arm_pre) (by nb_arm_pre)
    (by nb_send_pre) (by nb_send_pre) (by nb_recv_pre) (by nb_recv_pre)
    (by nb_arm_pre) (by nb_arm_pre) (by k_rfl) (by nb_arm_pre)

theorem cpaM5H_handlePost_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl
    (compNB_shadowArmC (K := 5980) (by k_rfl)) (compNB_shadowArmC (K := 5980) (by k_rfl))
    (compNB_shadowArmC (K := 5980) (by k_rfl)) (compNB_shadowArmC (K := 5980) (by k_rfl))
    (by nb_send_post) (by nb_send_post) (by nb_recv_post) (by nb_recv_post)
    (compNB_shadowArmC (K := 5980) (by k_rfl)) (compNB_shadowArmC (K := 5980) (by k_rfl))
    (by k_rfl) (compNB_shadowArmC (K := 5980) (by k_rfl))

/-! ## §3. `authPhaseB` Tight-Length, Sample, and Query Bounds (matching `PqMFTightAuth.cpaH_*_pb`) -/

local macro "pb_arm_pre" : tactic => `(tactic| (
  unfold cpaM5WrapInlH
  refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
    (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ (by k_rfl)
  exact authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) (by k_rfl)))

local macro "pb_send_pre" : tactic => `(tactic| (
  unfold cpaM5SendPreArmHC
  exact authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105)
    (L2 := 59684) (S2 := 12) (Q2 := 15)
    (authPhaseB_liftM5Comp1 _ (L := 420000) (S := 48) (Q := 105) (Le := 300) (by k_rfl) (by k_rfl))
    (by k_rfl)))

local macro "pb_recv_pre" : tactic => `(tactic| (
  unfold cpaM5WrapInlH cpaM5RecvArmHC
  refine authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 119)
    (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ (by k_rfl)
  refine authPhaseB_shadowBindC (L1 := 421310) (S1 := 49) (Q1 := 106)
    (L2 := 57524) (S2 := 10) (Q2 := 13) ?_ (by k_rfl)
  exact authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105)
    (L2 := 994) (S2 := 1) (Q2 := 1)
    (authPhaseB_liftM5Comp1 _ (L := 420000) (S := 48) (Q := 105) (Le := 300) (by k_rfl) (by k_rfl))
    (by k_rfl)))

local macro "pb_send_post" : tactic => `(tactic| (
  unfold cpaM5SendPostArmHC
  exact authPhaseB_shadowBindC (L1 := 420310) (S1 := 48) (Q1 := 105)
    (L2 := 59530) (S2 := 12) (Q2 := 15)
    (authPhaseB_liftM5Comp1 _ (L := 420000) (S := 48) (Q := 105) (Le := 300) (by k_rfl) (by k_rfl))
    (by k_rfl)))

local macro "pb_recv_post" : tactic => `(tactic| (
  unfold cpaM5RecvArmHC
  refine authPhaseB_shadowBindC (L1 := 421310) (S1 := 49) (Q1 := 106)
    (L2 := 58530) (S2 := 11) (Q2 := 14) ?_ (by k_rfl)
  exact authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105)
    (L2 := 994) (S2 := 1) (Q2 := 1)
    (authPhaseB_liftM5Comp1 _ (L := 420000) (S := 48) (Q := 105) (Le := 300) (by k_rfl) (by k_rfl))
    (by k_rfl)))

theorem cpaM5H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]
  exact authPhaseB_shadowInitC (by k_rfl) rfl

theorem cpaM5H_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (10000 + 25) 5 5 (aeadCpaM5_1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
  exact authPhaseB_shadowFstC (by k_rfl)

theorem cpaM5H_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 60000 30 30 (aeadCpaM5_1KeyKindProgH S b).resume = true := by
  k_rfl

theorem cpaM5H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 5 5 (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
  exact authPhaseB_shadowFstC (by k_rfl)

theorem cpaM5H_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550)
      (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120)
      (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl
    (by pb_arm_pre) (by pb_arm_pre) (by pb_arm_pre) (by pb_arm_pre)
    (by pb_send_pre) (by pb_send_pre) (by pb_recv_pre) (by pb_recv_pre)
    (by pb_arm_pre) (by pb_arm_pre) (by k_rfl) (by pb_arm_pre)

theorem cpaM5H_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550)
      (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120)
      (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (by pb_send_post) (by pb_send_post) (by pb_recv_post) (by pb_recv_post)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))
    (by k_rfl)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl))

/-! ## §4. Macro-Free Op Filter `redOps2B pqAuthMFOpB` -/

theorem cpaM5H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqAuthMFOpB (aeadCpaM5_1KeyKindProgH S b) = true := by
  refine redOps2B_of_sites ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]
    exact compOpsB_shadowInitC (by k_rfl) rfl
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    refine compOpsB_dispatchAuthQ rfl
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
      ?_ ?_ ?_ ?_
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
      (by k_rfl)
      (compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl)
    · unfold cpaM5SendPreArmHC
      exact compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl))
        (compOpsB_caseSum rfl (by k_rfl) rfl)
    · unfold cpaM5SendPreArmHC
      exact compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl))
        (compOpsB_caseSum rfl (by k_rfl) rfl)
    · unfold cpaM5WrapInlH cpaM5RecvArmHC
      exact compOpsB_bind (compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)) rfl
    · unfold cpaM5WrapInlH cpaM5RecvArmHC
      exact compOpsB_bind (compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)) rfl
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
    exact compOpsB_shadowFstC (by k_rfl)
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]
    exact compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    refine compOpsB_dispatchAuthQ rfl
      (compOpsB_shadowArmC (by k_rfl)) (compOpsB_shadowArmC (by k_rfl))
      (compOpsB_shadowArmC (by k_rfl)) (compOpsB_shadowArmC (by k_rfl))
      ?_ ?_ ?_ ?_
      (compOpsB_shadowArmC (by k_rfl)) (compOpsB_shadowArmC (by k_rfl))
      (by k_rfl)
      (compOpsB_shadowArmC (by k_rfl))
    · unfold cpaM5SendPostArmHC
      exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (by k_rfl)
    · unfold cpaM5SendPostArmHC
      exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (by k_rfl)
    · unfold cpaM5RecvArmHC
      exact compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)
    · unfold cpaM5RecvArmHC
      exact compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
    exact compOpsB_shadowFstC (by k_rfl)

theorem compQueriesB_of_queriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {p : I.Tag → Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t}
    (h : QueriesIn (fun g => p g = true) c) : compQueriesB p c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesB, ih1 h.1, ih2 h.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem compQueriesB_syncM5ShadowRespC {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {p : I.Tag → Bool} (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : _root_.ReductionDsl.Expr pqAtomicOps Γ
      (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5AtomicTy))
    (roBothE : _root_.ReductionDsl.Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy) :
    compQueriesB p
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.syncM5ShadowRespC
        (I := I) cap rsmE roBothE) = true :=
  compQueriesB_of_queriesIn (qin_syncM5ShadowRespC cap rsmE roBothE)

theorem compQueriesB_roM5ShadowArmC {ι : Type} {T : OracleSpec ι}
    (A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T)
    {p : A.toIface.Tag → Bool} (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : _root_.ReductionDsl.Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5ShadowStTy)
    (secE : _root_.ReductionDsl.Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192)) :
    compQueriesB p
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roM5ShadowArmC
        A checkAuth cap msE secE) = true :=
  compQueriesB_of_queriesIn (qin_roM5ShadowArmC A checkAuth cap msE secE)

theorem compQueriesB_roRootM5ShadowArmC {ι : Type} {T : OracleSpec ι}
    (A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T)
    {p : A.toIface.Tag → Bool} (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : _root_.ReductionDsl.Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5ShadowStTy)
    (inpE : _root_.ReductionDsl.Expr pqAtomicOps Γ
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32))) :
    compQueriesB p
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roRootM5ShadowArmC
        A checkAuth cap msE inpE) = true :=
  compQueriesB_of_queriesIn (qin_roRootM5ShadowArmC A checkAuth cap msE inpE)

@[expose] def auPTagCpa45B : AuthPTag → Bool
  | .inr (.aeadEnc a m c) =>
      decide (1000 ≤ a.val ∧ a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | t => auPTagHmExactB t

@[expose] def legPrimCpa45B : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Bool
  | .aeadEnc a m c =>
      decide (1000 ≤ a.val ∧ a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | t => legPrimExactB t

theorem auPTagCpa45B_imp_hmExact {t : AuthPTag} (h : auPTagCpa45B t = true) :
    auPTagHmExactB t = true := by
  rcases t with t | t <;> cases t <;> simp_all [auPTagCpa45B, auPTagHmExactB]

theorem compQueriesB_tlAuthPrim_cpa45 {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (h : compQueriesB legPrimCpa45B c = true) :
    compQueriesB auPTagCpa45B
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim c) = true :=
  compQueriesB_mapComp Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
    auPTagCpa45B legPrimCpa45B
    (fun g {_} e hg => by
      cases g <;>
        simp only [Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim,
          Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
          compQueriesB, auPTagCpa45B, auPTagHmExactB, legPrimCpa45B, legPrimExactB] at hg ⊢ <;>
        exact hg)
    c h

private theorem compQueriesB_liftM5Cpa45 {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)}
    (e : _root_.ReductionDsl.Expr pqAtomicOps Γ
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    (hc : compQueriesB legPrimCpa45B c = true) :
    compQueriesB auPTagCpa45B
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim c e) = true :=
  compQueriesB_liftM5Comp1 Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim auPTagCpa45B
    (compQueriesB_tlAuthPrim_cpa45 c hc)

/-! ## §5. `RedQueriesIn2` (`auPTagCpa45B`, `auPTagHmExactB`, `AuthPTagInRange tightWidths`) -/

private theorem m5CpaInit_cpa45 (S : Setup) (b : QueryBudget) :
    compQueriesB auPTagCpa45B (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]
  refine compQueriesB_shadowInitC ?_; k_rfl

private theorem m5CpaBaseArm_cpa45 (S : Setup) {arg : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      _root_.ReductionDsl.Var Γ₂ arg →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5}
    (hs : compQueriesB legPrimCpa45B
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
        (Γ := [.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy arg])
        (.fst (.var .zero)) fun mst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       step mst x) = true) :
    compQueriesB auPTagCpa45B
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5BaseArmC
        (Γ := [(authCodec S).Q]) step) = true := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5BaseArmC
  exact compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ hs) rfl

private theorem m5CpaSendPre_cpa45 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB auPTagCpa45B
      (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5SendPreArmHC
  refine compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ ?_)
    (compQueriesB_caseSum (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl) rfl)
  cases opk <;> k_rfl

private theorem m5CpaSendPost_cpa45 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB auPTagCpa45B
      (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5SendPostArmHC
  refine compQueriesB_shadowBindC (compQueriesB_liftM5Cpa45 _ _ ?_)
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)
  cases opk <;> k_rfl

private theorem m5CpaRecv_cpa45 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB auPTagCpa45B
      (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5RecvArmHC
  refine compQueriesB_shadowBindC
    (compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ ?_) rfl)
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)
  cases opk <;> k_rfl

private theorem m5CpaRo_cpa45 (S : Setup) (cap : ℕ) :
    compQueriesB auPTagCpa45B
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5RoArmC
        cap (Γ := [(authCodec S).Q])) = true := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5RoArmC
  exact compQueriesB_bind
    (compQueriesB_roM5ShadowArmC Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim
      (p := auPTagCpa45B) false cap _ _) rfl

private theorem m5CpaRoRoot_cpa45 (S : Setup) (cap : ℕ) :
    compQueriesB auPTagCpa45B
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5RoRootArmC
        cap (Γ := [(authCodec S).Q])) = true := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5RoRootArmC
  exact compQueriesB_bind
    (compQueriesB_roRootM5ShadowArmC Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim
      (p := auPTagCpa45B) false cap _ _) rfl

private theorem m5CpaResume_cpa45 (S : Setup) :
    compQueriesB auPTagCpa45B (cpaM5KindResumeHC S) = true := by
  unfold cpaM5KindResumeHC
  exact compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ (by k_rfl)) rfl

private theorem m5CpaFinish_cpa45 (S : Setup) (F : AuthKindFuels) :
    compQueriesB auPTagCpa45B (cpaM5KindFinishHC S F) = true := by
  unfold cpaM5KindFinishHC
  refine compQueriesB_shadowFstC ?_
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.cpaM5KindFinishC
  exact compQueriesB_liftM5Cpa45 _ _ (by k_rfl)

theorem cpaM5H_cpa45 (S : Setup) (b : QueryBudget) :
    RedQueriesIn2 (fun t => auPTagCpa45B t = true) (aeadCpaM5_1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  refine ⟨queriesIn_of_compQueriesB (m5CpaInit_cpa45 S b),
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB (m5CpaResume_cpa45 S),
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB (m5CpaFinish_cpa45 S F)⟩
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    refine compQueriesB_dispatchAuthQ
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))) rfl)
      (m5CpaSendPre_cpa45 S F true) (m5CpaSendPre_cpa45 S F false)
      (compQueriesB_bind (m5CpaRecv_cpa45 S F true) rfl)
      (compQueriesB_bind (m5CpaRecv_cpa45 S F false) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaRo_cpa45 S F.K_cap)) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaRoRoot_cpa45 S F.K_cap)) rfl)
      rfl
      (compQueriesB_bind (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))) rfl)
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
    refine compQueriesB_shadowFstC ?_; k_rfl
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    refine compQueriesB_dispatchAuthQ
      (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl)))
      (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl)))
      (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl)))
      (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl)))
      (m5CpaSendPost_cpa45 S F true) (m5CpaSendPost_cpa45 S F false)
      (m5CpaRecv_cpa45 S F true) (m5CpaRecv_cpa45 S F false)
      (compQueriesB_shadowArmC (m5CpaRo_cpa45 S F.K_cap))
      (compQueriesB_shadowArmC (m5CpaRoRoot_cpa45 S F.K_cap))
      rfl
      (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl)))

theorem cpaM5H_exact (S : Setup) (b : QueryBudget) :
    RedQueriesIn2 (fun t => auPTagHmExactB t = true) (aeadCpaM5_1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => auPTagCpa45B_imp_hmExact) (cpaM5H_cpa45 S b)

theorem cpaM5H_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn2 (AuthPTagInRange tightWidths) (aeadCpaM5_1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => auPTagHmExactB_inRange) (cpaM5H_exact S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
