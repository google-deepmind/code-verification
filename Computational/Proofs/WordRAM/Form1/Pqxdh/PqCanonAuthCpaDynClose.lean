/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynPre -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Closed `costAtS` & `CompXB` (`exactX`) Closers (`PqCanonAuthCpaDynClose`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only; zero `sorry`/`admit`,
zero heartbeats/recDepth raises, zero file/section-wide linter suppressions).

Re-exports `PqCanonAuthCpaDynPre` and provides:
1. **Tight `55×` online (`1925 * cpa.cOn`) and `1×` offline (`35 * cpa.cOff`) `costAtS` bounds**;
2. **Certificate-extracted `cOff` and `cOn` lower bounds** (`4420 * bits K_cap ≤ cpa.cOff` and, on
   reachable `send`/`recv` steps with `1 ≤ K_on`, `100 * K_ro + 8840 * bits K_cap ≤ cpa.cOn`);
3. **Closed `CompXB` (`exactX`) upper bounds across all 6 phases** matching `canonAuthNatFuels` and
   `pqCanonDelta`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynClose

open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PTag Ty Var atomicPureOps bits
  bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup
  authMaxMsgLen)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaPayloadTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (ahsBase ahsfHybrid asPrincipals
  asUsedRecvNoOPK asUsedSendSessions bindV caseOptV caseSumV eAny eFind findHonestC findHonestHC
  hdrEkAPk hdrIkAPk hdrOpkId? hdrPqspkId hdrSpkId hkdfRoC koskSenderOkC letV natEq optU32Eq
  pkmEphAPk pkmHdr principalEntryTy queryPrim sendGuardE u32Beq u32OfNat v)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aop compRename compRename_cost embedTy
  embedVal exprRename_cost exprRename_eval liftRen mapComp mapExpr projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlCountE
  avlHeightCap avlInsertAtPathC avlKvE avlMkE avlPathItemTy avlRebalanceStepE avlSearchB192C
  avlSearchPair32C avlShapeE avlTy joinHeightE maxNatE mkShapeNodeE nodeHeightE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authFixedAtomicTy authFixedShadowStTy authRecvQAtomicTy authSendQAtomicTy fixedHasWonE
  fixedRoCacheE fixedRootRoCacheE roAvlTy roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy
  roRootListAtomicTy roShadowStepC syncFixedShadowRespC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (compRename_pureEval?)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBind2C shadowBindC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaKindHandlePostC cpaKindHandlePreC cpaRebuildE cpaRecvArmC cpaRecvKC
   cpaSendSlotKB liftAuthPrim1)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PBT ansBridgeReSamp
  canonAuthPTagQuery canonAuthPrimC mapQueryComp tightWidths widenAeadDom widenDmkDom widenSigDom
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB costAtS_reSampC
  cost_widenPBE_le_succ mapQueryComp_costAtS_le_mul)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (aeadCpa1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX (cpa_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaLev (BLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaAllFits (cpaArmRo cpaArmSendPost gInB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaFinX (cpaStateHst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaNonStep (cpa_xCD_hole cpa_xInit_hole_G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynX (cpaFinBitsX cpaGenSpkX cpaKind1X
  cpaRecvX cpaRegX cpaResBitsX cpaRoArmX cpaRoRootArmX cpaSendSlotX cpaStepX cpaSyncX
  cpa_xFin_bits_G cpa_xRes_bits_G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaPhaseFits (cpaFullStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynPre (AuCpaReach1 AuCpaReach2
  AuCpaReachP auAuthPrimCapG_canonAuthPTag)

/-! ## §1. Tight `45×` Online & `1×` Offline `costAtS` Bounds on `canonAuCpaR2` -/

/-- Decidable `45×`-exact `AuthPTag` predicate for `aeadCpa1KeyKindProgH`
(`auPTagHmExactB` plus `1000 ≤ a.val` on `.aeadEnc a m c`, since `cpa` calls `aeadEnc` at `a = 8318`). -/
@[expose] def auPTagCpaExactB : AuthPTag → Bool
  | .inr (.aeadEnc a m c) =>
      decide (1000 ≤ a.val ∧ a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | t => auPTagHmExactB t

@[expose] def CpaExactTag (t : AuthPTag) : Prop := auPTagCpaExactB t = true

instance (t : AuthPTag) : Decidable (CpaExactTag t) :=
  inferInstanceAs (Decidable (auPTagCpaExactB t = true))

macro "qin_cpax" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
  all_goals decide))

private theorem cpaH_handlePre_exact (S : Setup) (b : QueryBudget) :
    QueriesIn CpaExactTag (aeadCpa1KeyKindProgH S b).handlePre := by qin_cpax

private theorem cpaH_handlePost_exact (S : Setup) (b : QueryBudget) :
    QueriesIn CpaExactTag (aeadCpa1KeyKindProgH S b).handlePost := by qin_cpax

private theorem auPTagCpaExactB_imp_inRange {t : AuthPTag} (h : auPTagCpaExactB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t0 | t0 <;> cases t0 <;> simp_all [auPTagCpaExactB, auPTagHmExactB, AuthPTagInRange]

private theorem cost_canonAuthPTagQuery_cpa45 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagCpaExactB t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 45 * (e.cost + t.qCost) := by
  refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t with t0 | t0 <;> cases t0 <;>
    simp only [auPTagCpaExactB, auPTagHmExactB, decide_eq_true_eq, CanonComp.canonAuthPTag,
      AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
      AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at ht0 ⊢ <;>
    (try split_ifs) <;>
    omega

set_option linter.constructorNameAsVariable false in
/-- **`35 * costAtS ≤ 1575 * cpa.cOn` on online (`authQueryKind t = 0`) queries** (`45×`). -/
theorem canonAuCpa_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCpaR2 S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1575 * (canonAuthSplitNums S b).cpa.cOn ∧
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1575 * (canonAuthSplitNums S b).cpa.cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(aeadCpa1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hSp : (canonAuthSplitNums S b).cpa.cOn = (aeadCpa1KeyKindProgH_splitCert S b).cOn := rfl
  have hcPre := (aeadCpa1KeyKindProgH_splitCert S b).pre_on_le st t h0
  have hcPost := (aeadCpa1KeyKindProgH_splitCert S b).post_on_le st t h0
  rw [← hSp] at hcPre hcPost
  have hRePre : costAtS (canonAuCpaR2 S b w hw0).handlePre ρ =
      costAtS (canonAuthPrimC tightWidths (cpaKindHandlePreC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (cpaKindHandlePreC S F)) ρ
  have hRePost : costAtS (canonAuCpaR2 S b w hw0).handlePost ρ =
      costAtS (canonAuthPrimC tightWidths (cpaKindHandlePostC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (cpaKindHandlePostC S F)) ρ
  have hPre45 : costAtS (canonAuthPrimC tightWidths (cpaKindHandlePreC S F)) ρ ≤
      45 * costAtS (aeadCpa1KeyKindProgH S b).handlePre ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 45) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_cpa45
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (aeadCpa1KeyKindProgH S b).handlePre (cpaH_handlePre_exact S b) ρ
    simpa [canonAuthPrimC, aeadCpa1KeyKindProgH] using h
  have hPost45 : costAtS (canonAuthPrimC tightWidths (cpaKindHandlePostC S F)) ρ ≤
      45 * costAtS (aeadCpa1KeyKindProgH S b).handlePost ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 45) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_cpa45
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (aeadCpa1KeyKindProgH S b).handlePost (cpaH_handlePost_exact S b) ρ
    simpa [canonAuthPrimC, aeadCpa1KeyKindProgH] using h
  have h1Pre : costAtS (canonAuCpaR2 S b w hw0).handlePre ρ ≤
      45 * (canonAuthSplitNums S b).cpa.cOn :=
    le_trans (le_of_eq hRePre) (le_trans hPre45 (Nat.mul_le_mul_left 45 hcPre))
  have h1Post : costAtS (canonAuCpaR2 S b w hw0).handlePost ρ ≤
      45 * (canonAuthSplitNums S b).cpa.cOn :=
    le_trans (le_of_eq hRePost) (le_trans hPost45 (Nat.mul_le_mul_left 45 hcPost))
  have h35Pre := Nat.mul_le_mul_left 35 h1Pre
  have h35Post := Nat.mul_le_mul_left 35 h1Post
  exact ⟨le_trans h35Pre (le_of_eq (by omega)), le_trans h35Post (le_of_eq (by omega))⟩

private theorem queriesIn_false_compRename {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t),
      QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (compRename ξ c)
  | _, _, _, _, .ret _, _ => trivial
  | _, _, _, _, .sample _ _, _ => trivial
  | _, _, _, _, .query _ _, h => False.elim h
  | _, _, _, ξ, .bind c k, h =>
      ⟨queriesIn_false_compRename ξ c h.1, queriesIn_false_compRename (liftRen ξ) k h.2⟩
  | _, _, _, ξ, .ite _ c d, h =>
      ⟨queriesIn_false_compRename ξ c h.1, queriesIn_false_compRename ξ d h.2⟩
  | _, _, _, ξ, .caseOpt _ n0 s0, h =>
      ⟨queriesIn_false_compRename ξ n0 h.1, queriesIn_false_compRename (liftRen ξ) s0 h.2⟩
  | _, _, _, ξ, .caseSum _ l0 r0, h =>
      ⟨queriesIn_false_compRename (liftRen ξ) l0 h.1, queriesIn_false_compRename (liftRen ξ) r0 h.2⟩
  | _, _, _, ξ, .iter _ _ body, h => queriesIn_false_compRename (liftRen ξ) body h
  | _, _, _, ξ, .findM _ _ p, h => queriesIn_false_compRename (liftRen ξ) p h
  | _, _, _, ξ, .anyM _ _ p, h => queriesIn_false_compRename (liftRen ξ) p h
  | _, _, _, ξ, .mapM _ _ fn, h => queriesIn_false_compRename (liftRen ξ) fn h
  | _, _, _, ξ, .consumeFirstM _ _ p _, h => queriesIn_false_compRename (liftRen ξ) p h
  | _, _, _, ξ, .foldM _ _ _ fn, h => queriesIn_false_compRename (liftRen (liftRen ξ)) fn h

private theorem mapQueryComp_eq_self_of_queriesNone {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn (fun _ => False) c → mapQueryComp @fQ c = c
  | _, _, .ret _, _ => rfl
  | _, _, .sample _ _, _ => rfl
  | _, _, .query _ _, h => False.elim h
  | _, _, .bind c k, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ c h.1,
        mapQueryComp_eq_self_of_queriesNone fQ k h.2]
  | _, _, .ite _ c d, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ c h.1,
        mapQueryComp_eq_self_of_queriesNone fQ d h.2]
  | _, _, .caseOpt _ n0 s0, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ n0 h.1,
        mapQueryComp_eq_self_of_queriesNone fQ s0 h.2]
  | _, _, .caseSum _ l0 r0, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ l0 h.1,
        mapQueryComp_eq_self_of_queriesNone fQ r0 h.2]
  | _, _, .iter _ _ body, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ body h]
  | _, _, .findM _ _ p, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ p h]
  | _, _, .anyM _ _ p, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ p h]
  | _, _, .mapM _ _ fn, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ fn h]
  | _, _, .consumeFirstM _ _ p _, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ p h]
  | _, _, .foldM _ _ _ fn, h => by
      rw [mapQueryComp, mapQueryComp_eq_self_of_queriesNone fQ fn h]

set_option linter.constructorNameAsVariable false in
private theorem costAtS_canonAuthPrimC_dispatchAuthQ_kind1 {out : Ty pqAtomicSig}
    {S : Setup} {σ : Ty pqAtomicSig}
    (st : σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1)
    (a1 a2 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a4 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a5 a6 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a7 a8 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (_root_.ReductionDsl.PB 192 :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (a12 : Comp pqAtomicOps pqAuthPrimIface (_root_.ReductionDsl.PB 32 :: [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) out)
    (ha9 : QueriesIn (fun _ => False) a9)
    (ha10 : QueriesIn (fun _ => False) a10) :
    let qv : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy.denote :=
      (authCodec S).qenc t
    costAtS (canonAuthPrimC tightWidths
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ
          (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
        (.cons st (.cons qv .nil)) =
      costAtS
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ
          (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
        (.cons st (.cons qv .nil)) := by
  intro qv
  let ρ : Env [σ, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy] :=
    .cons st (.cons qv .nil)
  have hStep : ∀ {Γ' out'} {d : ℕ} {c₁ c₂ : Comp pqAtomicOps pqAuthPrimIface [σ, _] out'}
      {arm₁ arm₂ : Comp pqAtomicOps pqAuthPrimIface Γ' out'} {ρ'}
      (h₁ : DispatchesToS c₁ ρ d arm₁ ρ') (h₂ : DispatchesToS c₂ ρ d arm₂ ρ') (heq : arm₁ = arm₂),
      costAtS c₁ ρ = costAtS c₂ ρ := fun h₁ h₂ heq => by
    rw [costAtS_eq_of_dispatchesToS h₁, heq, ← costAtS_eq_of_dispatchesToS h₂]
  cases t with
  | roQuery sec =>
      refine hStep
        (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
        (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
        (mapQueryComp_eq_self_of_queriesNone _ _ (queriesIn_false_compRename _ a9 ha9))
  | roRootQuery rk dh =>
      refine hStep
        (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
        (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
         DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
        (mapQueryComp_eq_self_of_queriesNone _ _ (queriesIn_false_compRename _ a10 ha10))
  | _ => cases h1

private theorem cpaArmRo_queriesNone (S : Setup) (F : AuthKindFuels) :
    QueriesIn (fun _ => False) (cpaArmRo S F) := by
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private def cpaArmRoRootLocal (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32), cpaFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R cpaFullStTy) :=
  shadowArmC (.bind
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootFixedShadowArmC
      aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))

private theorem cpaArmRoRoot_queriesNone (S : Setup) (F : AuthKindFuels) :
    QueriesIn (fun _ => False) (cpaArmRoRootLocal S F) := by
  unfold cpaArmRoRootLocal
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

set_option linter.constructorNameAsVariable false in
/-- **`35 * costAtS ≤ 35 * cpa.cOff` on offline (`authQueryKind t = 1`) queries** (`1×`, zero queries). -/
theorem canonAuCpa_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCpaR2 S b w hw0).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (canonAuthSplitNums S b).cpa.cOff ∧
    35 * costAtS (canonAuCpaR2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (canonAuthSplitNums S b).cpa.cOff := by
  let F := AuthKindFuels.ofBudget S b
  let stF : cpaFullStTy.denote := st
  let ρ : Env [cpaFullStTy, (authCodec S).Q] :=
    .cons stF (.cons ((authCodec S).qenc t) .nil)
  have hSp : (canonAuthSplitNums S b).cpa.cOff = (aeadCpa1KeyKindProgH_splitCert S b).cOff := rfl
  have hcPre := (aeadCpa1KeyKindProgH_splitCert S b).pre_off_le st t h1
  have hcPost := (aeadCpa1KeyKindProgH_splitCert S b).post_off_le st t h1
  rw [← hSp] at hcPre hcPost
  have hRePre : costAtS (canonAuCpaR2 S b w hw0).handlePre ρ =
      costAtS (canonAuthPrimC tightWidths (cpaKindHandlePreC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (cpaKindHandlePreC S F)) ρ
  have hRePost : costAtS (canonAuCpaR2 S b w hw0).handlePost ρ =
      costAtS (canonAuthPrimC tightWidths (cpaKindHandlePostC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
      (canonAuthPrimC tightWidths (cpaKindHandlePostC S F)) ρ
  have hEqPre : costAtS (canonAuCpaR2 S b w hw0).handlePre ρ =
      costAtS (cpaKindHandlePreC S F) ρ :=
    hRePre.trans (costAtS_canonAuthPrimC_dispatchAuthQ_kind1 stF t h1
      _ _ _ _ _ _ _ _ _ _ _ _
      ⟨cpaArmRo_queriesNone S F, trivial⟩
      ⟨cpaArmRoRoot_queriesNone S F, trivial⟩)
  have hEqPost : costAtS (canonAuCpaR2 S b w hw0).handlePost ρ =
      costAtS (cpaKindHandlePostC S F) ρ :=
    hRePost.trans (costAtS_canonAuthPrimC_dispatchAuthQ_kind1 stF t h1
      _ _ _ _ _ _ _ _ _ _ _ _
      (cpaArmRo_queriesNone S F)
      (cpaArmRoRoot_queriesNone S F))
  exact ⟨Nat.mul_le_mul_left 35 (hEqPre.le.trans hcPre),
    Nat.mul_le_mul_left 35 (hEqPost.le.trans hcPost)⟩

/-! ## §2. Certificate-Extracted Lower Bounds on `cpa.cOff` and `cpa.cOn` -/

open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (avlInsertAtPathC_cost_ge
  avlSearchB192C_cost_ge avlSearchPair32C_cost_ge compRename_costAtS costAtS_bind_ge_left
  costAtS_bind_none_eq roFixedShadowArmC_costAtS_ge shadowArmC_costAtS_ge zeroVal)

private def cpaSt0Val : (aeadCpa1KeyKindProgH ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).σ.denote :=
  zeroVal _ rfl

private theorem cpaSt0Val_hasWon_false {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig}
    (x : t0.denote) (ρ : Env Γ) :
    (fixedHasWonE (.fst (.fst .v0))).eval
      (.cons ((cpaSt0Val.1.1.2.2, cpaSt0Val.1.2), x) ρ) = false := rfl

private theorem add_1108_3312_le (bc a b : ℕ) (ha : 1108 * bc ≤ a) (hb : 3312 * bc ≤ b) :
    4420 * bc ≤ a + b + 1 := by
  omega

private theorem add_768_3312_le (bc a b : ℕ) (ha : 768 * bc ≤ a) (hb : 3312 * bc ≤ b) :
    4080 * bc ≤ a + b + 1 := by
  omega

set_option linter.constructorNameAsVariable false in
/-- **`4420 * bits K_cap ≤ cpa.cOff`** via `(aeadCpa1KeyKindProgH_splitCert S b).post_off_le`. -/
theorem bits_K_cap_le_cpa_cOff (S : Setup) (b : QueryBudget) :
    4420 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).cpa.cOff := by
  let F := AuthKindFuels.ofBudget S b
  have hWon0 : ∀ {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig}
      (x : t0.denote) (ρ : Env Γ),
      (fixedHasWonE (.fst (.fst .v0))).eval
        (.cons ((cpaSt0Val.1.1.2.2, cpaSt0Val.1.2), x) ρ) = false := cpaSt0Val_hasWon_false
  generalize cpaSt0Val = st₀ at hWon0
  let ρ₀ : Env [(aeadCpa1KeyKindProgH S b).σ, (authCodec S).Q] :=
    Env.cons st₀ (Env.cons ((authCodec S).qenc (.roQuery [])) Env.nil)
  have hCert := (aeadCpa1KeyKindProgH_splitCert S b).post_off_le st₀ (.roQuery []) rfl
  have hSp : (canonAuthSplitNums S b).cpa.cOff = (aeadCpa1KeyKindProgH_splitCert S b).cOff := rfl
  rw [← hSp] at hCert
  refine le_trans ?_ hCert
  have hD1 : DispatchesToS (aeadCpa1KeyKindProgH S b).handlePost ρ₀ _ _ _ :=
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD1]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (le_of_eq (compRename_costAtS
    (Γ := [_root_.ReductionDsl.PB 192, (aeadCpa1KeyKindProgH S b).σ, (authCodec S).Q]) _
    (cpaArmRo S F) (Env.cons ([] : (_root_.ReductionDsl.PB 192).denote) ρ₀) _ ?_).symm)
  · refine le_trans ?_ (shadowArmC_costAtS_ge _ _ st₀ (.cons ((authCodec S).qenc (.roQuery [])) .nil))
    refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
    exact roFixedShadowArmC_costAtS_ge aiAuthPrim F.K_cap _ _ _ (hWon0 _ _)
  · intro a vr
    cases vr with
    | zero => rfl
    | succ vr => cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => nomatch vr

/-! ### Static `.cost` lower bounds on `syncRoBothC` (`8500 * bits K_cap`) and `hkdfRoC` (`100 * K_ro`) -/

private theorem syncRoHeadB192C_cost_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy) :
    4420 * bits cap ≤ (syncRoHeadB192C (I := pqAuthPrimIface) cap roE tblE).cost := by
  dsimp only [syncRoHeadB192C, Comp.cost]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_max_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine add_1108_3312_le (bits cap) _ _ (avlSearchB192C_cost_ge cap _ _) ?_
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_max_left _ _)
  exact avlInsertAtPathC_cost_ge cap _ _ _ _

private theorem syncRoHeadPair32C_cost_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy) :
    4080 * bits cap ≤ (syncRoHeadPair32C (I := pqAuthPrimIface) cap rtE tblE).cost := by
  dsimp only [syncRoHeadPair32C, Comp.cost]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_max_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine add_768_3312_le (bits cap) _ _ (avlSearchPair32C_cost_ge cap _ _) ?_
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_max_left _ _)
  exact avlInsertAtPathC_cost_ge cap _ _ _ _

private theorem syncRoBothC_cost_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roE : Expr pqAtomicOps Γ roListAtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (bE : Expr pqAtomicOps Γ roBothAvlTy) :
    8500 * bits cap ≤ (syncRoBothC (I := pqAuthPrimIface) cap roE rtE bE).cost := by
  dsimp only [syncRoBothC, Comp.cost]
  have h1 := syncRoHeadB192C_cost_ge cap
    (.fst .v0 : Expr pqAtomicOps ((.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy)) :: Γ) _)
    (.fst (.snd (.snd .v0)))
  have h2 := syncRoHeadPair32C_cost_ge cap
    (.fst (.snd .v1) : Expr pqAtomicOps
      (roAvlTy :: (.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy)) :: Γ) _)
    (.snd (.snd (.snd .v1)))
  omega

private theorem hkdfRoC_mapComp_cost_ge (K_ro : ℕ) {Γ Δ : List (Ty pqSig)}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    100 * K_ro ≤ (mapComp tlAuthPrim (hkdfRoC K_ro st sec)).cost := by
  dsimp only [hkdfRoC, letV, caseOptV, eFind, mapComp, mapExpr, Comp.cost, Expr.cost]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Nat.mul_comm 100 K_ro]
  refine Nat.mul_le_mul_left K_ro ?_
  simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq, v, mapExpr,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr, Expr.cost,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost]

private theorem shadowBindC_costAtS_ge {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR))
    (x : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) {M : ℕ}
    (hpre : M ≤ costAtS pre (.cons x (.cons st.1 (.cons st.2 ρ))) ∧
      pre.pureEval? (.cons x (.cons st.1 (.cons st.2 ρ))) = none) :
    M + post.cost ≤ costAtS (shadowBindC pre post) (.cons x (.cons st ρ)) := by
  dsimp only [shadowBindC]
  refine le_trans ?_ (le_of_eq (costAtS_eq_of_dispatchesToS
    (DispatchesToS.bind_pure (x := st.1) rfl <|
     DispatchesToS.bind_pure (x := st.2) rfl (DispatchesToS.refl _ _))).symm)
  refine le_trans ?_ (Nat.le_add_right _ _)
  have hN' : (compRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shPreRen pre).pureEval?
      (.cons st.2 (.cons st.1 (.cons x (.cons st ρ)))) = none := by
    rw [compRename_pureEval? _ pre (.cons x (.cons st.1 (.cons st.2 ρ))) _
      (fun v0 => by rcases v0 with _ | _ | _ | v0 <;> rfl)]
    exact hpre.2
  rw [costAtS_bind_none_eq _ _ _ hN']
  rw [compRename_costAtS _ pre (.cons x (.cons st.1 (.cons st.2 ρ))) _
    (fun v0 => by rcases v0 with _ | _ | _ | v0 <;> rfl)]
  dsimp only [Comp.cost]
  rw [compRename_cost]
  have h1 := hpre.1
  omega

private theorem shadowBind2C_costAtS_ge {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) r₁)
    (post2 : Comp pqAtomicOps pqAuthPrimIface (r₁ :: a :: σR :: Γ) (.prod r σR))
    (x : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) {M : ℕ}
    (hpre : M ≤ costAtS pre (.cons x (.cons st.1 (.cons st.2 ρ))) ∧
      pre.pureEval? (.cons x (.cons st.1 (.cons st.2 ρ))) = none) :
    M + post1.cost ≤ costAtS (shadowBind2C pre post1 post2) (.cons x (.cons st ρ)) := by
  dsimp only [shadowBind2C]
  refine le_trans ?_ (le_of_eq (costAtS_eq_of_dispatchesToS
    (DispatchesToS.bind_pure (x := st.1) rfl <|
     DispatchesToS.bind_pure (x := st.2) rfl (DispatchesToS.refl _ _))).symm)
  refine le_trans ?_ (Nat.le_add_right _ _)
  have hN' : (compRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shPreRen pre).pureEval?
      (.cons st.2 (.cons st.1 (.cons x (.cons st ρ)))) = none := by
    rw [compRename_pureEval? _ pre (.cons x (.cons st.1 (.cons st.2 ρ))) _
      (fun v0 => by rcases v0 with _ | _ | _ | v0 <;> rfl)]
    exact hpre.2
  rw [costAtS_bind_none_eq _ _ _ hN']
  rw [compRename_costAtS _ pre (.cons x (.cons st.1 (.cons st.2 ρ))) _
    (fun v0 => by rcases v0 with _ | _ | _ | v0 <;> rfl)]
  dsimp only [Comp.cost]
  rw [compRename_cost]
  have h1 := hpre.1
  omega

private theorem liftAuthPrim1_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqSig}
    {body : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] b}
    {arg : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} (argVal : (embedTy a).denote)
    (harg : arg.eval ρ = argVal)
    (h : M ≤ costAtS (mapComp tlAuthPrim body) (.cons argVal .nil) ∧
      (mapComp tlAuthPrim body).pureEval? (.cons argVal .nil) = none) :
    M ≤ costAtS (liftAuthPrim1 body arg) ρ ∧ (liftAuthPrim1 body arg).pureEval? ρ = none := by
  dsimp only [liftAuthPrim1, costAtS, Comp.pureEval?, Option.bind]
  rw [harg]
  rw [compRename_costAtS _ _ (.cons argVal .nil) (.cons argVal ρ)
    (fun vr => by cases vr with | zero => rfl | succ vr => nomatch vr)]
  rw [compRename_pureEval? _ _ (.cons argVal .nil) (.cons argVal ρ)
    (fun vr => by cases vr with | zero => rfl | succ vr => nomatch vr)]
  exact ⟨by have := h.1; omega, h.2⟩

private theorem bind_ret_set_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u} {ρ : Env Γ}
    (val : a.denote) (hval : e.eval ρ = val)
    (hk : M ≤ costAtS k (.cons val ρ) ∧ k.pureEval? (.cons val ρ) = none) :
    M ≤ costAtS (.bind (.ret e) k) ρ ∧ (Comp.bind (.ret e) k).pureEval? ρ = none := by
  dsimp only [costAtS, Comp.pureEval?, Option.bind]
  rw [hval]
  exact ⟨by have := hk.1; omega, hk.2⟩

private theorem bind_ret_unused_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u} {ρ : Env Γ}
    (hk : ∀ val : a.denote, M ≤ costAtS k (.cons val ρ) ∧ k.pureEval? (.cons val ρ) = none) :
    M ≤ costAtS (.bind (.ret e) k) ρ ∧ (Comp.bind (.ret e) k).pureEval? ρ = none := by
  dsimp only [costAtS, Comp.pureEval?, Option.bind]
  have h := hk (e.eval ρ)
  exact ⟨by have := h.1; omega, h.2⟩

private theorem bind_left_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u}
    {ρ : Env Γ} (hc : M ≤ costAtS c ρ ∧ c.pureEval? ρ = none) :
    M ≤ costAtS (.bind c k) ρ ∧ (Comp.bind c k).pureEval? ρ = none := by
  dsimp only [costAtS, Comp.pureEval?]
  rw [hc.2]
  exact ⟨by have := hc.1; omega, rfl⟩

private theorem bind_none_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u}
    {ρ : Env Γ} (hc : c.pureEval? ρ = none) (hk : M ≤ k.cost) :
    M ≤ costAtS (.bind c k) ρ ∧ (Comp.bind c k).pureEval? ρ = none := by
  dsimp only [costAtS, Comp.pureEval?]
  rw [hc]
  dsimp only
  exact ⟨by omega, rfl⟩

private theorem env_get_zero {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Γ : List (Ty S₀)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (x : a.denote) (ρ : Env Γ) (w : Var Γ b) : (Env.cons x ρ).get (.succ w) = ρ.get w := rfl

private theorem ite_false_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {t f : Comp pqAtomicOps pqAuthPrimIface Γ u} {ρ : Env Γ}
    (hb : b.eval ρ = false) (hf : M ≤ costAtS f ρ ∧ f.pureEval? ρ = none) :
    M ≤ costAtS (.ite b t f) ρ ∧ (Comp.ite b t f).pureEval? ρ = none := by
  dsimp only [costAtS, Comp.pureEval?]
  rw [hb]
  have hif : (if false = true then costAtS t ρ else costAtS f ρ) = costAtS f ρ := rfl
  rw [hif]
  exact ⟨by have := hf.1; omega, hf.2⟩

private theorem caseOpt_some_cn {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps pqAuthPrimIface Γ u}
    {s : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u} {ρ : Env Γ} (x : a.denote)
    (he : e.eval ρ = some x)
    (hs : M ≤ costAtS s (.cons x ρ) ∧ s.pureEval? (.cons x ρ) = none) :
    M ≤ costAtS (.caseOpt e n s) ρ ∧ (Comp.caseOpt e n s).pureEval? ρ = none := by
  dsimp only [costAtS, Comp.pureEval?]
  rw [he]
  dsimp only
  exact ⟨by have := hs.1; omega, hs.2⟩

private theorem cost_ge_bind_k {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    (hk : M ≤ k.cost) : M ≤ (Comp.bind c k).cost := by dsimp only [Comp.cost]; omega

private theorem cost_ge_bind_c {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    (hc : M ≤ c.cost) : M ≤ (Comp.bind c k).cost := by dsimp only [Comp.cost]; omega

private theorem cost_ge_ite_f {M : ℕ} {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {t f : Comp pqAtomicOps pqAuthPrimIface Γ u}
    (hf : M ≤ f.cost) : M ≤ (Comp.ite b t f).cost := by
  dsimp only [Comp.cost]; exact le_trans hf (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

private theorem cost_ge_caseOpt_s {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps pqAuthPrimIface Γ u}
    {s : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u}
    (hs : M ≤ s.cost) : M ≤ (Comp.caseOpt e n s).cost := by
  dsimp only [Comp.cost]; exact le_trans hs (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

private theorem cost_ge_caseOpt_n {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps pqAuthPrimIface Γ u}
    {s : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u}
    (hn : M ≤ n.cost) : M ≤ (Comp.caseOpt e n s).cost := by
  dsimp only [Comp.cost]; exact le_trans hn (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

private theorem cost_ge_caseSum_r {M : ℕ} {Γ : List (Ty pqAtomicSig)} {a b u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) u}
    {r : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) u}
    (hr : M ≤ r.cost) : M ≤ (Comp.caseSum e l r).cost := by
  dsimp only [Comp.cost]; exact le_trans hr (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

set_option linter.constructorNameAsVariable false in
/-- On any reachable `recv` query (`k : Fin S.N_id`, `j : Fin S.N_recv`, `l` / `o`),
`100 * F.K_ro + 8500 * bits F.K_cap ≤ cpa.cOn` (for *every* `F.K_on`, including `0`!). -/
private theorem kro_bits_le_cpa_cOn_of_recv (S : Setup) (b : QueryBudget)
    (k : Fin S.N_id) (j : Fin S.N_recv)
    (idx : Fin S.N_opk ⊕ Fin S.N_no_opk) :
    100 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤
      (canonAuthSplitNums S b).cpa.cOn := by
  let F := AuthKindFuels.ofBudget S b
  have hSp : (canonAuthSplitNums S b).cpa.cOn = (aeadCpa1KeyKindProgH_splitCert S b).cOn := rfl
  let st₀ : cpaFullStTy.denote := zeroVal _ rfl
  let z32 : Bytes := List.replicate 32 0
  have hSyncPost1 : 8500 * bits F.K_cap ≤
      (syncFixedShadowRespC (I := pqAuthPrimIface) F.K_cap
        (.v0 : Expr pqAtomicOps [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF,
          authRecvQAtomicTy, .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy) roBothAvlTy,
          (authCodec S).Q] _)
        (.snd .v2)).cost := by
    dsimp only [syncFixedShadowRespC, Comp.cost]
    have hs := syncRoBothC_cost_ge F.K_cap
      (fixedRoCacheE (.snd (.fst (.v0 : Expr pqAtomicOps
        [Ty.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF) roBothAvlTy,
         embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF,
         authRecvQAtomicTy,
         .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy) roBothAvlTy,
         (authCodec S).Q] _))))
      (fixedRootRoCacheE (.snd (.fst .v0))) (.snd .v0)
    omega
  let msgOf (opk : Bool) (v3 : ℕ) : PreKeyMsg :=
    { hdr := { ikAPk := z32, ekAPk := z32, spkId := UInt32.ofNat j.val,
               opkId? := if opk then some (UInt32.ofNat v3) else none,
               pqspkId := UInt32.ofNat j.val, kemCt := [] },
      ephAPk := z32, pqRatchetMsg := [], aeadCt := [] }
  have hArm : ∀ (opk : Bool) (v3 : ℕ) (q₀ : AuthQuery S),
      100 * F.K_ro + 8500 * bits F.K_cap ≤
        costAtS (cpaRecvArmC S F opk)
          (.cons (k.val, (j.val, (v3, _root_.SignalPqxdh.Costed.preKeyMsgV (msgOf opk v3))))
            (.cons st₀ (.cons ((authCodec S).qenc q₀) .nil))) := by
    intro opk v3 q₀
    let xv₀ : authRecvQAtomicTy.denote :=
      (k.val, (j.val, (v3, _root_.SignalPqxdh.Costed.preKeyMsgV (msgOf opk v3))))
    dsimp only [cpaRecvArmC]
    refine le_trans (Nat.add_le_add_left hSyncPost1 (100 * F.K_ro))
      (shadowBind2C_costAtS_ge _ _ _ xv₀ st₀ (.cons ((authCodec S).qenc q₀) .nil) ?_)
    refine liftAuthPrim1_cn ((st₀.1.1.2.2, xv₀), st₀.2) rfl ?_
    dsimp only [letV, bindV, mapComp]
    refine bind_ret_set_cn st₀.1.1.2.2 rfl <| bind_ret_set_cn xv₀ rfl <|
      bind_ret_unused_cn fun _ => bind_left_cn ?_
    dsimp only [cpaRecvKC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaRecvKC,
      letV, bindV, mapComp]
    refine bind_ret_set_cn st₀.1.1.2.2.1 rfl <| bind_ret_set_cn st₀.1.1.2.2.1.1 rfl <|
      bind_ret_unused_cn fun _ => bind_ret_unused_cn fun _ =>
      bind_ret_set_cn (_root_.SignalPqxdh.Costed.preKeyMsgV (msgOf opk v3)) rfl <|
      bind_ret_set_cn (_root_.SignalPqxdh.Costed.preKeyMsgV (msgOf opk v3)).1 rfl <|
      bind_ret_unused_cn fun _ => ?_
    refine ite_false_cn (by
      cases opk <;> dsimp [u32Beq, u32OfNat, optU32Eq,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
        natEq, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
        hdrSpkId, hdrPqspkId, hdrOpkId?, hdrIkAPk, hdrEkAPk, pkmEphAPk,
        mapExpr, Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedVar,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedTy,
        Expr.eval, Env.get, env_get_zero, env_get_succ, pqAtomicOps, atomicPureOps, AtomicPureOp.eval,
        xv₀, msgOf, _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV, z32, v] <;>
        (simp; repeat (first | constructor | rfl))) ?_
    refine ite_false_cn (by
      cases opk <;> (dsimp [eAny, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
        asUsedRecvNoOPK, mapExpr, Computational.Proofs.SignalPqxdh.AtomicLift.embedVar,
        Expr.eval, env_get_zero, env_get_succ, st₀, zeroVal, v]; rw [List.take_nil]; rfl)) ?_
    refine bind_none_cn (by
      dsimp only [koskSenderOkC, findHonestC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.findMV,
        letV, bindV, mapComp, Comp.pureEval?, Option.bind]
      rfl) ?_
    dsimp only [letV, bindV, caseOptV, caseSumV, mapComp]
    repeat (first
      | exact cost_ge_bind_c (cost_ge_caseOpt_n (cost_ge_ite_f (hkdfRoC_mapComp_cost_ge F.K_ro _ _)))
      | apply cost_ge_bind_k
      | apply cost_ge_ite_f
      | apply cost_ge_caseOpt_s
      | apply cost_ge_caseSum_r)
  have hFinish : ∀ (opk : Bool) (v3 : ℕ) (q₀ : AuthQuery S) (hk₀ : authQueryKind q₀ = 0) {d} {Γ'} {ρ' : Env Γ'} {ren}
      (_hD : DispatchesToS (aeadCpa1KeyKindProgH S b).handlePost (.cons st₀ (.cons ((authCodec S).qenc q₀) .nil))
        d (compRename ren (cpaRecvArmC S F opk)) ρ')
      (hRen : ∀ {u0} (vr : Var [authRecvQAtomicTy, cpaFullStTy, (authCodec S).Q] u0),
        (Env.cons (k.val, (j.val, (v3, _root_.SignalPqxdh.Costed.preKeyMsgV (msgOf opk v3))))
          (.cons st₀ (.cons ((authCodec S).qenc q₀) .nil))).get vr = ρ'.get (ren vr)),
      100 * F.K_ro + 8500 * bits F.K_cap ≤ (canonAuthSplitNums S b).cpa.cOn := by
    intro opk v3 q₀ hk₀ d Γ' ρ' ren hD hRen
    have hCert := (aeadCpa1KeyKindProgH_splitCert S b).post_on_le st₀ q₀ hk₀
    rw [← hSp] at hCert
    exact (hArm opk v3 q₀).trans <|
      (le_of_eq (compRename_costAtS _ (cpaRecvArmC S F opk) _ _ (fun vr => (hRen vr).symm)).symm).trans <|
      (Nat.le_add_right _ _).trans <| (le_of_eq (costAtS_eq_of_dispatchesToS hD).symm).trans hCert
  rcases idx with o | l
  · exact hFinish true o.val (.recvOPK k j o (msgOf true o.val)) rfl
      (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
      (fun {u} vr => by cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => nomatch vr)
  · exact hFinish false l.val (.recvNoOPK k j l (msgOf false l.val)) rfl
      (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
      (fun {u} vr => by cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => nomatch vr)

set_option linter.constructorNameAsVariable false in
/-- On any reachable `send` query (`u : Fin S.N_id`, `i : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk`)
under `1 ≤ F.K_on`, `100 * F.K_ro + 8500 * bits F.K_cap ≤ cpa.cOn`. -/
private theorem kro_bits_le_cpa_cOn_of_send (S : Setup) (b : QueryBudget)
    (u : Fin S.N_id) (idx : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (hKon1 : 1 ≤ (AuthKindFuels.ofBudget S b).K_on) :
    100 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤
      (canonAuthSplitNums S b).cpa.cOn := by
  let F := AuthKindFuels.ofBudget S b
  have hSp : (canonAuthSplitNums S b).cpa.cOn = (aeadCpa1KeyKindProgH_splitCert S b).cOn := rfl
  let zPrin : (embedTy principalEntryTy).denote := zeroVal _ rfl
  let zFull : cpaFullStTy.denote := zeroVal _ rfl
  let stBase := zFull.1.1.2.2.1.1
  let stBase' : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy).denote :=
    (stBase.1, stBase.2.1, [(u.val, zPrin)], stBase.2.2.2)
  let fhst' : authFixedAtomicTy.denote :=
    (((stBase', zFull.1.1.2.2.1.2), zFull.1.1.2.2.2))
  let st₁ : cpaFullStTy.denote :=
    (((zFull.1.1.1, zFull.1.1.2.1, fhst'), zFull.1.2), zFull.2)
  have hTake : ([(u.val, zPrin)]).take F.K_on = [(u.val, zPrin)] := by
    have hk1 : 1 ≤ F.K_on := hKon1
    rcases hk : F.K_on with _ | _ | k'
    · omega
    · rfl
    · dsimp only [List.take]
  let buOf (opk : Bool) : PreKeyBundleInput :=
    { ikB := [], spkId := 0, spkB := [], spkSig := [],
      opkB? := if opk then some (0, []) else none,
      pqspkId := 0, pqspkB := [], pqspkSig := [] }
  have hArm : ∀ (opk : Bool) (iVal : ℕ) (q₀ : AuthQuery S),
      100 * F.K_ro + 8500 * bits F.K_cap ≤
        costAtS (cpaArmSendPost S F opk)
          (.cons (u.val, (iVal, (bundleV (buOf opk), ([], []))))
            (.cons st₁ (.cons ((authCodec S).qenc q₀) .nil))) := by
    intro opk iVal q₀
    let xv₀ : authSendQAtomicTy.denote := (u.val, (iVal, (bundleV (buOf opk), ([], []))))
    dsimp only [cpaArmSendPost]
    refine le_trans (Nat.add_le_add_left ?_ (100 * F.K_ro))
      (shadowBindC_costAtS_ge _ _ xv₀ st₁ (.cons ((authCodec S).qenc q₀) .nil) ?_)
    · exact cost_ge_bind_c (syncRoBothC_cost_ge F.K_cap _ _ _)
    · refine liftAuthPrim1_cn ((st₁.1.1, xv₀), st₁.2) rfl ?_
      dsimp only [letV, bindV, mapComp]
      refine bind_ret_set_cn st₁.1.1 rfl ?_
      refine bind_ret_set_cn xv₀ rfl ?_
      refine bind_ret_unused_cn fun _ => ?_
      refine bind_ret_unused_cn fun _ => ?_
      refine bind_ret_unused_cn fun _ => ?_
      refine bind_ret_set_cn fhst' rfl ?_
      refine bind_left_cn ?_
      dsimp only [cpaSendSlotKB,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH.cpaSendSlotKB,
        letV, caseOptV, bindV, mapComp]
      refine bind_ret_unused_cn fun _ => ?_
      refine ite_false_cn (by cases opk <;> rfl) ?_
      refine bind_ret_set_cn fhst'.1 rfl ?_
      refine bind_ret_set_cn stBase' rfl ?_
      refine bind_ret_set_cn (bundleV (buOf opk)) rfl ?_
      refine bind_ret_set_cn ([] : Bytes) rfl ?_
      refine bind_ret_set_cn ([] : Bytes) rfl ?_
      refine bind_ret_unused_cn fun _ => ?_
      refine ite_false_cn rfl ?_
      refine ite_false_cn (by
        dsimp [eAny, asUsedSendSessions, mapExpr,
          Computational.Proofs.SignalPqxdh.AtomicLift.embedVar,
          Expr.eval, env_get_zero, env_get_succ, stBase', stBase, zFull, zeroVal, v]
        rw [List.take_nil]; rfl) ?_
      refine caseOpt_some_cn (u.val, zPrin) (by
        dsimp [eFind, asPrincipals, natEq, mapExpr,
          Computational.Proofs.SignalPqxdh.AtomicLift.embedVar,
          Expr.eval, env_get_zero, env_get_succ, stBase', xv₀, v]
        rw [hTake]
        dsimp [List.find?, Computational.Proofs.SignalPqxdh.AtomicLift.embedVar,
          Expr.eval, env_get_zero, env_get_succ]
        simp only [decide_true]) ?_
      refine bind_ret_unused_cn fun _ => ?_
      refine bind_none_cn (by
        dsimp only [findHonestHC, queryPrim, bindV, mapComp, Comp.pureEval?]
        rfl) ?_
      repeat (first
        | exact cost_ge_bind_c (cost_ge_ite_f (hkdfRoC_mapComp_cost_ge F.K_ro _ _))
        | apply cost_ge_bind_k
        | apply cost_ge_ite_f
        | apply cost_ge_caseOpt_s)
  rcases idx with i | i
  · let q₀ : AuthQuery S := .sendOPK u i (buOf true) [] []
    have hCert := (aeadCpa1KeyKindProgH_splitCert S b).post_on_le st₁ q₀ rfl
    rw [← hSp] at hCert
    refine le_trans ?_ hCert
    let ρ₀ : Env [cpaFullStTy, (authCodec S).Q] :=
      .cons st₁ (.cons ((authCodec S).qenc q₀) .nil)
    have hD1 : DispatchesToS (aeadCpa1KeyKindProgH S b).handlePost ρ₀ _ _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    refine le_trans ?_ (le_of_eq (costAtS_eq_of_dispatchesToS hD1).symm)
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans (hArm true i.val q₀) (le_of_eq (compRename_costAtS
      (Γ := [authSendQAtomicTy, cpaFullStTy, (authCodec S).Q]) _
      (cpaArmSendPost S F true) (.cons (u.val, (i.val, (bundleV (buOf true), ([], [])))) ρ₀) _
      (fun {u0} vr => by cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => nomatch vr)).symm)
  · let q₀ : AuthQuery S := .sendNoOPK u i (buOf false) [] []
    have hCert := (aeadCpa1KeyKindProgH_splitCert S b).post_on_le st₁ q₀ rfl
    rw [← hSp] at hCert
    refine le_trans ?_ hCert
    let ρ₀ : Env [cpaFullStTy, (authCodec S).Q] :=
      .cons st₁ (.cons ((authCodec S).qenc q₀) .nil)
    have hD1 : DispatchesToS (aeadCpa1KeyKindProgH S b).handlePost ρ₀ _ _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    refine le_trans ?_ (le_of_eq (costAtS_eq_of_dispatchesToS hD1).symm)
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans (hArm false i.val q₀) (le_of_eq (compRename_costAtS
      (Γ := [authSendQAtomicTy, cpaFullStTy, (authCodec S).Q]) _
      (cpaArmSendPost S F false) (.cons (u.val, (i.val, (bundleV (buOf false), ([], [])))) ρ₀) _
      (fun {u0} vr => by cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => cases vr with | zero => rfl | succ vr => nomatch vr)).symm)

/-! ## §3. Closed `CompXB` (`exactX`) Upper Bounds Across All 6 Phases -/

set_option linter.constructorNameAsVariable false in
/-- **1/6 (`init`)**: `CompXB` with `X (.cons () .nil) ≤ 1000000000` (`= F.cpaXI`). -/
theorem canonAuCpa_init_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).init X ∧
      X (.cons () .nil) ≤ 1000000000 :=
  cpa_xInit_hole_G S b hw (auAuthPrimCapG authAnsCap) _ (by decide)

set_option linter.constructorNameAsVariable false in
/-- **2/6 (`chDone`)**: `CompXB` with `∀ s bb, X (.cons s (.cons bb .nil)) ≤ 1000000000` (`= F.cpaXC`). -/
theorem canonAuCpa_cd_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).chDone X ∧
      ∀ s bb, X (.cons s (.cons bb .nil)) ≤ 1000000000 :=
  cpa_xCD_hole S b hw _ _ (by decide)

set_option linter.constructorNameAsVariable false in
/-- **3/6 (`resume`)**: `CompXB` with `X ≤ 55 * (authNIO n + 1) + 1700000000` (`= F.cpaXR`) under
`AuCpaReachP` (`q_cap ≤ 2 ^ 20`). -/
theorem canonAuCpa_res_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (_hw192 : w ≤ 192) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).resume X ∧
      ∀ {n q_cap k : ℕ} (s : cpaFullStTy.denote) (pv : (embedTy cpaPayloadTy).denote)
        (y : Option Bytes),
        q_cap ≤ 2 ^ 20 → AuCpaReachP S b n q_cap k pv s →
        X (.cons s (.cons pv (.cons y .nil))) ≤ 55 * (authNIO n + 1) + 1700000000 := by
  intro hw0 A EC
  obtain ⟨X, hX, hbnd⟩ := cpa_xRes_bits_G S b hw (auAuthPrimCapG authAnsCap) A
  refine ⟨X, hX, fun {n q_cap k} s pv y hq20 hp => ?_⟩
  have hsum := hp.2.pv_sum
  have hopk : ∀ o, pv.2.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ 116508 := by
    intro o ho
    rw [ho] at hsum
    dsimp only [PqCanonAuthCpaPhaseFits.optOpkLen] at hsum
    omega
  have hx := hbnd s pv y (L_ik := 116508) (L_spk := 116508) (L_opk := 116508) (L_msg := 116508)
    (by omega) (by omega) hopk (by omega)
  have hdiv : 116508 / w ≤ 116508 / 64 := Nat.div_le_div_left hw (by decide)
  have hcap : auAuthPrimCapG authAnsCap (.inl .pow8) = 131072 := rfl
  dsimp only [cpaResBitsX] at hx
  rw [hcap] at hx
  omega

set_option linter.constructorNameAsVariable false in
/-- **4/6 (`finish`)**: `CompXB` with `X ≤ F.cpaXF` under `AuCpaReach2 S b n q_cap k s` (`q_cap ≤ 2 ^ 20`). -/
theorem canonAuCpa_fin_compXB (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (_hw192 : w ≤ 192) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let mOn := authKindCounts b 0
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).finish X ∧
      ∀ {n q_cap k : ℕ} (s : cpaFullStTy.denote) (bb : Bool) (y : Option Bytes),
        q_cap ≤ 2 ^ 20 → AuCpaReach2 S b n q_cap k s →
        X (.cons s (.cons bb (.cons y .nil))) ≤
          (1000000000 + 500000000 * (mOn * (mOn + 1))) + 60 * ((mOn + 1) * (n + 1)) := by
  intro hw0 A EC mOn
  have hA : (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) : AnsPred pqAuthPrimIface) = A :=
    (nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)).symm
  obtain ⟨X, hX, hbnd⟩ := cpa_xFin_bits_G S b hw (auAuthPrimCapG authAnsCap)
  rw [hA] at hX
  refine ⟨X, hX, fun {n q_cap k} s bb y hq20 hs => ?_⟩
  have hfh := hs.1.finHstBounds hw
  let hst := cpaStateHst S b hw0 s
  have hInitPk : ∀ r ∈ hst.2.1.take (AuthKindFuels.ofBudget S b).K_on,
      r.2.2.2.length ≤ 29127 ∧ r.2.2.1.length ≤ 29127 ∧ r.2.1.length ≤ 116508 := by
    intro r hr
    have hmem := List.mem_of_mem_take hr
    have h1 := hfh.2.2.2.2.1 r hmem
    have h2 := hs.2.1.1.1.2.2.1.2.1 r hmem
    have hpk : r.2.1.length ≤ q_cap / 9 := by
      have hp' : r.2.1.length ≤ gInB.eval 0 0 0 (q_cap / 9) (authNIO n / 9) := h2.2.1
      simpa [gInB, BLen.eval] using hp'
    exact ⟨h1.1, h1.2.1, by omega⟩
  have hx := hbnd s bb y
    (L_ik := 14563) (L_spk := 14563) (L_opk := 14563) (L_ekSk := 32)
    (L_pqspk := 116508) (L_ss := 29127) (L_ct := 29127)
    (fun p hp => hfh.1 p (List.mem_of_mem_take hp))
    (fun sb hsb => (hfh.2.1 sb (List.mem_of_mem_take hsb)).1)
    (fun o ho => hfh.2.2.1 o (List.mem_of_mem_take ho))
    (fun se hse => hfh.2.2.2.1 se (List.mem_of_mem_take hse))
    (fun sb hsb => le_trans (hfh.2.1 sb (List.mem_of_mem_take hsb)).2 (by decide))
    hInitPk
  have hKon : (AuthKindFuels.ofBudget S b).K_on = mOn := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min mOn S.N_dh ≤ mOn := Nat.min_le_left _ _
  have hcapP8 : auAuthPrimCapG authAnsCap (.inl .pow8) = 131072 := rfl
  have hcapXb : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 131072 := rfl
  have hd9_17 : 131072 / 9 = 14563 := rfl
  dsimp only [cpaFinBitsX] at hx
  rw [hcapP8, hcapXb, hd9_17, hKon] at hx
  have hlin : min mOn S.N_dh * ((49 * (9 * 14563 + 11) + 68 * 131072 + (w + 14306)) +
      (49 * (9 * 14563 + 11) + 68 * 131072 + (w + 14306)) +
      (49 * (9 * 14563 + 11) + 68 * 131072 + (w + 14306)) +
      (49 * (9 * 32 + 11) + 68 * 131072 + (w + 14306)) +
      (49 * (9 * 14563 + 11) + 68 * 131072 + (w + 14306))) ≤ mOn * 75000000 :=
    Nat.mul_le_mul hKdh (by omega)
  have hkd_sq : (4 * min mOn S.N_dh) * ((4 * min mOn S.N_dh) * (139 * (14563 / w + 1))) ≤
      510000 * (mOn * mOn) := by
    have hd1 : 14563 / w ≤ 227 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
    have h0 : 139 * (14563 / w + 1) ≤ 31692 := by omega
    have h4 : 4 * min mOn S.N_dh ≤ 4 * mOn := Nat.mul_le_mul_left 4 hKdh
    have h1 : (4 * min mOn S.N_dh) * ((4 * min mOn S.N_dh) * (139 * (14563 / w + 1))) ≤
        (4 * mOn) * ((4 * mOn) * 31692) :=
      Nat.mul_le_mul h4 (Nat.mul_le_mul h4 h0)
    have hr : (4 * mOn) * ((4 * mOn) * 31692) = 507072 * (mOn * mOn) := by ring
    rw [hr] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (by decide))
  have hksq1 : mOn * (mOn * (139 * (116508 / w + 1))) ≤ 260000 * (mOn * mOn) := by
    have hd3 : 116508 / w ≤ 1820 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
    have h0 : 139 * (116508 / w + 1) ≤ 253119 := by omega
    have h1 : mOn * (mOn * (139 * (116508 / w + 1))) ≤ mOn * (mOn * 253119) :=
      Nat.mul_le_mul_left mOn (Nat.mul_le_mul_left mOn h0)
    have hr : mOn * (mOn * 253119) = 253119 * (mOn * mOn) := by ring
    rw [hr] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (by decide))
  have hksq2 : mOn * (mOn * (139 * (29127 / w + 1) + 139 * (29127 / w + 1) + 139 * (116508 / w + 1))) ≤
      400000 * (mOn * mOn) := by
    have hd2 : 29127 / w ≤ 455 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
    have hd3 : 116508 / w ≤ 1820 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
    have h0 : 139 * (29127 / w + 1) + 139 * (29127 / w + 1) + 139 * (116508 / w + 1) ≤ 379887 := by omega
    have h1 : mOn * (mOn * (139 * (29127 / w + 1) + 139 * (29127 / w + 1) + 139 * (116508 / w + 1))) ≤
        mOn * (mOn * 379887) :=
      Nat.mul_le_mul_left mOn (Nat.mul_le_mul_left mOn h0)
    have hr : mOn * (mOn * 379887) = 379887 * (mOn * mOn) := by ring
    rw [hr] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (by decide))
  refine hx.trans ((Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlin hkd_sq) hksq1) hksq2) le_rfl).trans ?_)
  have hquad : mOn * (mOn + 1) = mOn * mOn + mOn := by ring
  rw [hquad]
  have hFinLin : ∀ (m0 sq : ℕ),
      m0 * 75000000 + 510000 * sq + 260000 * sq + 400000 * sq + 6 ≤
        1000000000 + 500000000 * (sq + m0) := by
    clear * -; intro m0 sq; omega
  exact (hFinLin mOn (mOn * mOn)).trans (Nat.le_add_right _ (60 * ((mOn + 1) * (n + 1))))

private theorem cpaSyncX_116508_le {w : ℕ} (hw : 64 ≤ w) (cap L_sec L_x : ℕ)
    (hsec : L_sec ≤ 116508) (hx : L_x ≤ 116508) :
    cpaSyncX w cap (max 116508 L_sec) (max 116508 32) (max 116508 L_x) ≤
      76430042 * bits cap + 33000000 := by
  have hm1 : max 116508 L_sec = 116508 := Nat.max_eq_left hsec
  have hm2 : max 116508 32 = 116508 := by decide
  have hm3 : max 116508 L_x = 116508 := Nat.max_eq_left hx
  have hd : 116508 / w ≤ 1820 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hH : avlHeightCap cap = 2 * bits cap := rfl
  dsimp only [cpaSyncX]
  rw [hm1, hm2, hm3, hH]
  suffices ∀ (bk dw : ℕ), dw ≤ 1820 →
      2 * bk * (63 * 116508 + 202 * 116508 + 63 * 116508 + 397) +
        139 * (dw + 1) + 139 * (116508 + 116508) + 296 ≤
      76430042 * bk + 33000000 from
    this (bits cap) (116508 / w) hd
  intro bk dw hdw; omega

private theorem cpaSendSlotX_lin {w L_in m_sig d_in p1 p2 p3 p4 p5 p6 K_on K_ro : ℕ}
    (hw192 : w ≤ 192) (hL : L_in ≤ 116508) (hmL : m_sig ≤ 116508) (hd_in : d_in ≤ 1820)
    (hp1 : p1 ≤ 16000000 * K_on) (hp2 : p2 ≤ 35000 * K_on)
    (hp3 : p3 ≤ 100000 * K_on) (hp4 : p4 ≤ 16000000 * K_on)
    (hp5 : p5 ≤ 200000 * K_ro) (hp6 : p6 ≤ 40000 * K_ro) :
    let cQ24 := w + 14306 + 24
    let S3 := 3 * 6 + 6000
    let Q_p8_bu := 49 * (9 * L_in + 11) + 68 * 131072 + cQ24
    let M_findH := Q_p8_bu + p1
    let M_koskB := 6 * Q_p8_bu + 3 * p1 + 3 * p2
    let M_sv1 := 38 * L_in + 104 +
      (49 * (9 * m_sig + 9 * (L_in + 1) + 9 * L_in + 13) + 68 * 8 + cQ24)
    let M_sv2 := 38 * L_in + 104 +
      (49 * (9 * m_sig + 9 * (L_in + 1) + 9 * L_in + 13) + 68 * 8 + cQ24)
    let M_kemE := 49 * (9 * L_in + 9 * 32 + 12) + 68 * 262144 + cQ24
    let M_xb32 := 49 * (9 * 32 + 11) + 68 * 131072 + cQ24
    let M_prov := 2 * Q_p8_bu + 2 * p1 + p3
    let M_spkH := Q_p8_bu + p4
    let M_dh1 := 49 * (9 * 14563 + 9 * L_in + 12) + 68 * 131072 + cQ24
    let M_dh32 := 49 * (9 * 32 + 9 * L_in + 12) + 68 * 131072 + cQ24
    let M_sec_e := 190 * (4 * 14563 + 29127) + 20000
    let M_ro_e := p5 + S3
    let M_root_e := p6 + 2 * S3
    let M_ckdf_e := 2 * S3 +
      (49 * (9 * 116508 + 13) + 68 * 131072 + cQ24) +
      (49 * (9 * 116508 + 13) + 68 * 131072 + cQ24)
    let M_spqrS := 49 * (9 * 32 + 9 * 32 + 14) + 68 * 8388608 + cQ24
    let M_ad_e := 500 * (14563 + L_in + 14563 + 932067) + 50000
    let L_ad_e := 14563 + L_in + 2 * 14563 + 2 * 932067 + 20
    let M_dmk_e := S3 +
      (49 * (9 * 14563 + 9 * 932067 + 15) + 68 * 131072 + cQ24)
    let M_enc := 49 * (9 * 14563 + 9 * 14563 + 9 * 14563 + 9 * L_ad_e + 9 * L_in + 17) +
      68 * 8388608 + cQ24
    let M_fin := 3 * Q_p8_bu + 139 * (d_in + 1) + 40000
    10000 + M_findH + 139 * (d_in + 1) + M_koskB + 4 * S3 + M_sv1 + M_sv2 + M_kemE +
      2 * M_xb32 + M_prov + M_spkH + M_dh1 + 4 * M_dh32 + 5000 + M_sec_e + M_ro_e + M_root_e +
      M_ckdf_e + M_spqrS + M_ad_e + M_dmk_e + M_enc + M_fin ≤
    150000000 * K_on + 250000 * K_ro + 5000000000 := by
  dsimp only
  omega

private theorem cpaSendSlotX_bound {w L_in : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hL : L_in ≤ 116508) (K_on K_ro : ℕ) :
    cpaSendSlotX w 6 (auAuthPrimCapG authAnsCap) 49 (fun g => 68 * auAuthPrimCapG authAnsCap g)
      (w + 14306) K_on K_ro 14563 29127 116508 L_in L_in ≤
      150000000 * K_on + 250000 * K_ro + 5000000000 := by
  have hc1 : auAuthPrimCapG authAnsCap (.inl .pow8) = 131072 := rfl
  have hc2 : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 131072 := rfl
  have hc3 : auAuthPrimCapG authAnsCap (.inl .x25519) = 131072 := rfl
  have hc4 : auAuthPrimCapG authAnsCap (.inl (.sigVerify 33)) = 8 := rfl
  have hc5 : auAuthPrimCapG authAnsCap (.inl (.sigVerify 1569)) = 8 := rfl
  have hc6 : auAuthPrimCapG authAnsCap (.inl .kemEncaps) = 262144 := rfl
  have hc7 : auAuthPrimCapG authAnsCap (.inr .chainKdfSeed) = 131072 := rfl
  have hc8 : auAuthPrimCapG authAnsCap (.inr .chainKdfNext) = 131072 := rfl
  have hc9 : auAuthPrimCapG authAnsCap (.inr (.deriveMsgKeys 32)) = 131072 := rfl
  have hc10 : auAuthPrimCapG authAnsCap (.inr (.spqrInitSend 32 _root_.SignalPqxdh.authMaxWireLen)) =
      8388608 := rfl
  have hc11 : auAuthPrimCapG authAnsCap
      (.inr (.aeadEnc 8318 authMaxMsgLen _root_.SignalPqxdh.authMaxWireLen)) = 8388608 := rfl
  have hd9_17 : 131072 / 9 = 14563 := rfl
  have hd9_18 : 262144 / 9 = 29127 := rfl
  have hd9_23 : 8388608 / 9 = 932067 := rfl
  have hm1 : max 32 116508 = 116508 := by decide
  have hm2 : max 32 14563 = 14563 := by decide
  have hd_p8 : 14563 / w ≤ 227 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_kem : 29127 / w ≤ 455 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_32 : 32 / w ≤ 0 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_secE : (32 + 4 * 14563 + 29127) / w ≤ 1365 :=
    (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_in : L_in / w ≤ 1820 :=
    (Nat.div_le_div_right hL).trans ((Nat.div_le_div_left hw (by decide)).trans (by decide))
  have hmL : max 14563 L_in ≤ 116508 := max_le (by decide) hL
  have hKon_mul : ∀ c d : ℕ, c ≤ d → K_on * c ≤ d * K_on :=
    fun _ _ hc => (Nat.mul_le_mul_left K_on hc).trans (by rw [Nat.mul_comm])
  have hKro_mul : ∀ c d : ℕ, c ≤ d → K_ro * c ≤ d * K_ro :=
    fun _ _ hc => (Nat.mul_le_mul_left K_ro hc).trans (by rw [Nat.mul_comm])
  dsimp only [cpaSendSlotX]
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hd9_17, hd9_18, hd9_23, hm1, hm2]
  exact cpaSendSlotX_lin hw192 hL hmL hd_in
    (hKon_mul _ 16000000 (by
      suffices ∀ dp : ℕ, dp ≤ 227 →
          49 * (9 * 14563 + 11) + 68 * 131072 + (w + 14306 + 24) + 139 * (dp + 1) ≤ 16000000 from
        this (14563 / w) hd_p8
      intro dp hdp; omega))
    (hKon_mul _ 35000 (by
      suffices ∀ dp : ℕ, dp ≤ 227 → 139 * (dp + 1) ≤ 35000 from this (14563 / w) hd_p8
      intro dp hdp; omega))
    (hKon_mul _ 100000 (by
      suffices ∀ dp dk : ℕ, dp ≤ 227 → dk ≤ 455 → 139 * (dp + 1) + 139 * (dk + 1) ≤ 100000 from
        this (14563 / w) (29127 / w) hd_p8 hd_kem
      intro dp dk hdp hdk; omega))
    (hKon_mul _ 16000000 (by
      suffices ∀ dp : ℕ, dp ≤ 227 →
          49 * (9 * 14563 + 11) + 68 * 131072 + (w + 14306 + 24) + 139 * (dp + 1) + 139 * (dp + 1) ≤
            16000000 from
        this (14563 / w) hd_p8
      intro dp hdp; omega))
    (hKro_mul _ 200000 (by
      suffices ∀ ds : ℕ, ds ≤ 1365 → 139 * (ds + 1) ≤ 200000 from
        this ((32 + 4 * 14563 + 29127) / w) hd_secE
      intro ds hds; omega))
    (hKro_mul _ 40000 (by
      suffices ∀ d3 dp : ℕ, d3 ≤ 0 → dp ≤ 227 → 139 * (d3 + 1) + 139 * (dp + 1) ≤ 40000 from
        this (32 / w) (14563 / w) hd_32 hd_p8
      intro d3 dp hd3 hdp; omega))

private theorem cpaRecvX_lin {w L_in d_p8 d_in d_add p1 p2 p3 p4 p5 p6 p7 K_on K_ro : ℕ}
    (hw192 : w ≤ 192) (hL : L_in ≤ 116508)
    (hd_p8 : d_p8 ≤ 227) (hd_in : d_in ≤ 1820) (hd_add : d_add ≤ 3870)
    (hp1 : p1 ≤ 25000000 * K_on) (hp2 : p2 ≤ 35000 * K_on)
    (hp3 : p3 ≤ 20000 * K_on) (hp4 : p4 ≤ 100000000 * K_on)
    (hp5 : p5 ≤ 160000 * K_ro) (hp6 : p6 ≤ 40000 * K_ro)
    (hp7 : p7 ≤ 150000000 * K_on) :
    let cQ24 := w + 14306 + 24
    let S3 := 3 * 6 + 6000
    let Q_p8_32 := 49 * (9 * 32 + 11) + 68 * 131072 + cQ24
    let M_koskS := p1 + Q_p8_32 + p2
    let M_kyb := p3
    let M_can := 49 * (9 * 32 + 11) + 68 * 8 + cQ24
    let M_kemD := 49 * (9 * 29127 + 9 * L_in + 12) + 68 * 131072 + cQ24
    let M_dh_pk32 := 49 * (9 * 14563 + 9 * 32 + 12) + 68 * 131072 + cQ24
    let M_sec_d := 190 * (4 * 14563 + 14563) + 20000
    let M_fhC := p1
    let M_match := p4
    let M_ro_d := p5 + S3
    let M_sameEph := Q_p8_32 + (49 * (9 * 14563 + 11) + 68 * 131072 + cQ24) + 139 * (d_p8 + 1)
    let M_root_d := p6 + 2 * S3
    let M_ckdf_d := 2 * S3 +
      (49 * (9 * 116508 + 13) + 68 * 131072 + cQ24) +
      (49 * (9 * 116508 + 13) + 68 * 131072 + cQ24)
    let M_spqrR := 49 * (9 * 32 + 9 * L_in + 14) + 68 * 8388608 + cQ24
    let M_sameMk := 76 * 932067 + 76 * 932068 + 25000
    let M_mkOut := S3 +
      (49 * (9 * 14563 + 9 * 932067 + 15) + 68 * 131072 + cQ24) + p7
    let M_ad_d := 500 * (64 + 14563 + L_in) + 50000
    let L_ad_d := 14563 + 2 * L_in + 116
    let M_dec := 139 * (d_add + 1) + 139 * (d_in + 1) + 6 +
      (49 * (9 * 14563 + 9 * 14563 + 9 * 14563 + 9 * L_ad_d + 9 * L_in + 17) +
        68 * 8388608 + cQ24)
    50000 + M_koskS + M_kyb + 2 * M_can + M_kemD + 5 * M_dh_pk32 + M_sec_d + 2 * M_fhC +
      M_match + M_ro_d + M_sameEph + M_root_d + M_ckdf_d + M_spqrR + M_sameMk + M_mkOut +
      M_ad_d + M_dec ≤
    400000000 * K_on + 250000 * K_ro + 2500000000 := by
  dsimp only
  omega

private theorem cpaRecvX_bound {w L_in : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hL : L_in ≤ 116508) (K_on K_ro : ℕ) :
    cpaRecvX w 6 (auAuthPrimCapG authAnsCap) 49 (fun g => 68 * auAuthPrimCapG authAnsCap g)
      (w + 14306) K_on K_ro 14563 29127 116508 L_in ≤
      400000000 * K_on + 250000 * K_ro + 2500000000 := by
  have hc1 : auAuthPrimCapG authAnsCap (.inl .pow8) = 131072 := rfl
  have hc2 : auAuthPrimCapG authAnsCap (.inl .x25519) = 131072 := rfl
  have hc3 : auAuthPrimCapG authAnsCap (.inl .isCanonical) = 8 := rfl
  have hc4 : auAuthPrimCapG authAnsCap (.inl .kemDecaps) = 131072 := rfl
  have hc5 : auAuthPrimCapG authAnsCap (.inr .chainKdfSeed) = 131072 := rfl
  have hc6 : auAuthPrimCapG authAnsCap (.inr .chainKdfNext) = 131072 := rfl
  have hc7 : auAuthPrimCapG authAnsCap (.inr (.deriveMsgKeys 32)) = 131072 := rfl
  have hc8 : auAuthPrimCapG authAnsCap (.inr (.spqrInitRecv 32 _root_.SignalPqxdh.authMaxWireLen)) =
      8388608 := rfl
  have hc9 : auAuthPrimCapG authAnsCap
      (.inr (.aeadDec 8318 _root_.SignalPqxdh.authMaxWireLen _root_.SignalPqxdh.authMaxWireLen)) =
      8388608 := rfl
  have hd9_17 : 131072 / 9 = 14563 := rfl
  have hd9_23 : 8388608 / 9 = 932067 := rfl
  have hm932 : max 14563 932068 = 932068 := by decide
  have hmck : max 32 (max 14563 116508) = 116508 := by decide
  have hmms : max 32 (max 14563 14563) = 14563 := by decide
  have hd_p8 : 14563 / w ≤ 227 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_kem : 29127 / w ≤ 455 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_32 : 32 / w ≤ 0 := (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_secD : (32 + 4 * 14563 + 14563) / w ≤ 1138 :=
    (Nat.div_le_div_left hw (by decide)).trans (by decide)
  have hd_in : L_in / w ≤ 1820 :=
    (Nat.div_le_div_right hL).trans ((Nat.div_le_div_left hw (by decide)).trans (by decide))
  have hAdd2 : 14563 + 2 * L_in + 116 ≤ 247695 := by omega
  have hd_add : (14563 + 2 * L_in + 116) / w ≤ 3870 :=
    (Nat.div_le_div_right hAdd2).trans ((Nat.div_le_div_left hw (by decide)).trans (by decide))
  have hKon_mul : ∀ c d : ℕ, c ≤ d → K_on * c ≤ d * K_on :=
    fun _ _ hc => (Nat.mul_le_mul_left K_on hc).trans (by rw [Nat.mul_comm])
  have hKro_mul : ∀ c d : ℕ, c ≤ d → K_ro * c ≤ d * K_ro :=
    fun _ _ hc => (Nat.mul_le_mul_left K_ro hc).trans (by rw [Nat.mul_comm])
  dsimp only [cpaRecvX]
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hd9_17, hd9_23, hm932, hmck, hmms]
  exact cpaRecvX_lin hw192 hL hd_p8 hd_in hd_add
    (hKon_mul _ 25000000 (by
      suffices ∀ dp : ℕ, dp ≤ 227 →
          49 * (9 * 32 + 9 * 14563 + 22) + 2 * (68 * 131072) + 2 * (w + 14306 + 24) +
            139 * (dp + 1) ≤ 25000000 from
        this (14563 / w) hd_p8
      intro dp hdp; omega))
    (hKon_mul _ 35000 (by
      suffices ∀ dp : ℕ, dp ≤ 227 → 139 * (dp + 1) ≤ 35000 from this (14563 / w) hd_p8
      intro dp hdp; omega))
    (hKon_mul _ 20000 (by
      suffices ∀ d3 : ℕ, d3 ≤ 0 → 139 * (d3 + 1) + 10000 ≤ 20000 from this (32 / w) hd_32
      intro d3 hd3; omega))
    (hKon_mul _ 100000000 (by
      suffices ∀ dp dk : ℕ, dp ≤ 227 → dk ≤ 455 →
          49 * (45 * 14563 + 653) + 7 * (68 * 131072) + 7 * (w + 14306 + 24) +
            5 * (139 * (dp + 1)) + 2 * (139 * (dk + 1)) ≤ 100000000 from
        this (14563 / w) (29127 / w) hd_p8 hd_kem
      clear * - hw192; intro dp dk hdp hdk; omega))
    (hKro_mul _ 160000 (by
      suffices ∀ ds : ℕ, ds ≤ 1138 → 139 * (ds + 1) ≤ 160000 from
        this ((32 + 4 * 14563 + 14563) / w) hd_secD
      clear * -; intro ds hds; omega))
    (hKro_mul _ 40000 (by
      suffices ∀ d3 dp : ℕ, d3 ≤ 0 → dp ≤ 227 → 139 * (d3 + 1) + 139 * (dp + 1) ≤ 40000 from
        this (32 / w) (14563 / w) hd_32 hd_p8
      clear * -; intro d3 dp hd3 hdp; omega))
    (hKon_mul _ 150000000 (by decide))

private theorem cpaRoArmX_116508_le {w L_in : ℕ} (hw : 64 ≤ w) (hL : L_in ≤ 116508) (kCap : ℕ) :
    cpaRoArmX w 6 kCap L_in ≤ 15000000 * bits kCap + 300000 := by
  have hd : L_in / w ≤ 1820 :=
    (Nat.div_le_div_right hL).trans ((Nat.div_le_div_left hw (by decide)).trans (by decide))
  have hH : avlHeightCap kCap = 2 * bits kCap := rfl
  have hm : 2 * bits kCap * (63 * L_in + 86) ≤ 2 * bits kCap * 7340090 :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [cpaRoArmX]; rw [hH]
  suffices ∀ (bk r d : ℕ), r ≤ 2 * bk * 7340090 → d ≤ 1820 →
      r + 139 * (d + 1) + 3 * 6 + 6006 ≤ 15000000 * bk + 300000 from
    this (bits kCap) _ (L_in / w) hm hd
  intro bk r d hr hd0; omega

private theorem cpaRoRootArmX_116508_le {L_in : ℕ} (hL : L_in ≤ 116508) (kCap : ℕ) :
    cpaRoRootArmX 6 kCap L_in ≤ 47500000 * bits kCap + 17000000 := by
  have hH : avlHeightCap kCap = 2 * bits kCap := rfl
  have hm : 2 * bits kCap * (202 * L_in + 311) ≤ 2 * bits kCap * 23534927 :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [cpaRoRootArmX]; rw [hH]
  suffices ∀ (bk r : ℕ), r ≤ 2 * bk * 23534927 →
      r + 139 * L_in + 6 * 6 + 12290 ≤ 47500000 * bk + 17000000 from
    this (bits kCap) _ hm
  intro bk r hr; omega

private theorem cpaGenSpkX_bound {w : ℕ} (hw192 : w ≤ 192) :
    cpaGenSpkX 6 (auAuthPrimCapG authAnsCap) 49
      (fun g => 68 * auAuthPrimCapG authAnsCap g) (w + 14306) 14563 ≤ 750000000 := by
  have c1 : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 131072 := rfl
  have c2 : auAuthPrimCapG authAnsCap (.inl .kemKeyGen) = 262144 := rfl
  have c3 : auAuthPrimCapG authAnsCap (.inl (.sigSign 33)) = 131072 := rfl
  have c4 : auAuthPrimCapG authAnsCap (.inl (.sigSign 1569)) = 131072 := rfl
  have d1 : 131072 / 9 = 14563 := rfl
  have d2 : 262144 / 9 = 29127 := rfl
  dsimp only [cpaGenSpkX]; rw [c1, c2, c3, c4, d1, d2]; omega

private theorem cpaRegX_bound {w : ℕ} (hw192 : w ≤ 192) :
    cpaRegX (auAuthPrimCapG authAnsCap) 49
      (fun g => 68 * auAuthPrimCapG authAnsCap g) (w + 14306) ≤ 50000000 := by
  have c1 : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 131072 := rfl
  have c2 : auAuthPrimCapG authAnsCap (.inl .pow8) = 131072 := rfl
  have d1 : 131072 / 9 = 14563 := rfl
  dsimp only [cpaRegX]; rw [c1, c2, d1]; omega

/-- Shared algebraic bound closing `cpaStepX` on online queries (`1 ≤ authKindCounts b 0`)
against both `F.cpaXP`/`F.cpaXO` and `pqCanonDelta` (`9100 * cpa.cOn`). -/
private theorem cpaStepX_bound_of_cOn (S : Setup) (b : QueryBudget) (n : ℕ) {w L_in : ℕ}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hL : L_in ≤ 116508)
    (hmOn1 : 1 ≤ authKindCounts b 0)
    (hcOn : 100 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).cpa.cOn) :
    cpaStepX w 6 (auAuthPrimCapG authAnsCap) 49 (fun g => 68 * auAuthPrimCapG authAnsCap g)
      (w + 14306) (AuthKindFuels.ofBudget S b) 14563 29127 116508 116508 L_in ≤
    min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (9100 * (canonAuthSplitNums S b).cpa.cOn +
        4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
  let F := AuthKindFuels.ofBudget S b
  have hKon_eq : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKon_q : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro_q : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hbk_q : bits F.K_cap ≤ 3 * b.q_total + 2 := by
    have hkc : F.K_cap ≤ 3 * b.q_total + 1 := by
      dsimp only [F, AuthKindFuels.ofBudget]
      have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
      have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
      omega
    have hb : bits F.K_cap ≤ F.K_cap + 1 := by
      unfold bits; exact Nat.succ_le_succ (Nat.log_le_self 2 _)
    omega
  have hSend := Nat.add_le_add (cpaSendSlotX_bound hw hw192 hL F.K_on F.K_ro)
    (cpaSyncX_116508_le hw F.K_cap
      (32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
        auAuthPrimCapG authAnsCap (.inl .kemEncaps) / 9)
      (auAuthPrimCapG authAnsCap (.inl .x25519) / 9)
      (by decide) (by decide))
  have hRecv := Nat.add_le_add (cpaRecvX_bound hw hw192 hL F.K_on F.K_ro)
    (cpaSyncX_116508_le hw F.K_cap
      (32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
        auAuthPrimCapG authAnsCap (.inl .kemDecaps) / 9)
      (auAuthPrimCapG authAnsCap (.inl .x25519) / 9)
      (by decide) (by decide))
  have hTop : cpaStepX w 6 (auAuthPrimCapG authAnsCap) 49
        (fun g => 68 * auAuthPrimCapG authAnsCap g) (w + 14306) F 14563 29127 116508 116508 L_in ≤
      400000000 * F.K_on + 250000 * F.K_ro + 76430042 * bits F.K_cap + 5033000000 := by
    dsimp only [cpaStepX]
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
    · exact (cpaGenSpkX_bound hw192).trans (by omega)
    · exact (cpaRegX_bound hw192).trans (by omega)
    · refine (cpaRoArmX_116508_le hw hL F.K_cap).trans ?_
      suffices ∀ bk : ℕ, 15000000 * bk + 300000 ≤
          400000000 * F.K_on + 250000 * F.K_ro + 76430042 * bk + 5033000000 from
        this (bits F.K_cap)
      intro bk; omega
    · refine (cpaRoRootArmX_116508_le hL F.K_cap).trans ?_
      suffices ∀ bk : ℕ, 47500000 * bk + 17000000 ≤
          400000000 * F.K_on + 250000 * F.K_ro + 76430042 * bk + 5033000000 from
        this (bits F.K_cap)
      intro bk; omega
    · refine hSend.trans ?_
      suffices ∀ kOn kRo bk : ℕ,
          150000000 * kOn + 250000 * kRo + 5000000000 + (76430042 * bk + 33000000) ≤
          400000000 * kOn + 250000 * kRo + 76430042 * bk + 5033000000 from
        this F.K_on F.K_ro (bits F.K_cap)
      intro kOn kRo bk; omega
    · refine hRecv.trans ?_
      suffices ∀ kOn kRo bk : ℕ,
          400000000 * kOn + 250000 * kRo + 2500000000 + (76430042 * bk + 33000000) ≤
          400000000 * kOn + 250000 * kRo + 76430042 * bk + 5033000000 from
        this F.K_on F.K_ro (bits F.K_cap)
      intro kOn kRo bk; omega
  refine hTop.trans (le_min ?_ ?_)
  · have hLin1 : ∀ kOn kRo bk qTot n0 : ℕ,
        1 ≤ kOn → kOn ≤ qTot → kRo ≤ qTot → bk ≤ 3 * qTot + 2 →
        400000000 * kOn + 250000 * kRo + 76430042 * bk + 5033000000 ≤
          4000000000 * (qTot + 1) + 150 * (n0 + 1) := by
      clear * -; intro kOn kRo bk qTot n0 h1 h2 h3 h4; omega
    exact hLin1 F.K_on F.K_ro (bits F.K_cap) b.q_total n (by rw [hKon_eq]; exact hmOn1) hKon_q hKro_q hbk_q
  · have hLin2 : ∀ kOn mOn kRo bk cOn n0 : ℕ,
        kOn = mOn → 1 ≤ mOn → 100 * kRo + 8500 * bk ≤ cOn →
        400000000 * kOn + 250000 * kRo + 76430042 * bk + 5033000000 ≤
          9100 * cOn + 4000000000 * (mOn + 1) + 150 * (n0 + 1) := by
      clear * -; intro kOn mOn kRo bk cOn n0 heq h1 h2; omega
    exact hLin2 F.K_on (authKindCounts b 0) F.K_ro (bits F.K_cap)
      (canonAuthSplitNums S b).cpa.cOn n hKon_eq hmOn1 hcOn

private theorem cpaKind1X_bound (S : Setup) (b : QueryBudget) (n : ℕ) {w L_in : ℕ}
    (hw : 64 ≤ w) (hL : L_in ≤ 116508) :
    cpaKind1X w 6 (AuthKindFuels.ofBudget S b).K_cap L_in ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (canonAuthSplitNums S b).cpa.cOff + 30 * (n + 1) + 400000000) := by
  let F := AuthKindFuels.ofBudget S b
  have hc := bits_K_cap_le_cpa_cOff S b
  have hbk_q : bits F.K_cap ≤ 3 * b.q_total + 2 := by
    have hkc : F.K_cap ≤ 3 * b.q_total + 1 := by
      dsimp only [F, AuthKindFuels.ofBudget]
      have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
      have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
      omega
    have hb : bits F.K_cap ≤ F.K_cap + 1 := by
      unfold bits; exact Nat.succ_le_succ (Nat.log_le_self 2 _)
    omega
  have hTop : cpaKind1X w 6 F.K_cap L_in ≤ 47500000 * bits F.K_cap + 17000000 := by
    dsimp only [cpaKind1X]
    refine max_le ((cpaRoArmX_116508_le hw hL F.K_cap).trans ?_)
      (cpaRoRootArmX_116508_le hL F.K_cap)
    suffices ∀ bk : ℕ, 15000000 * bk + 300000 ≤ 47500000 * bk + 17000000 from
      this (bits F.K_cap)
    intro bk; omega
  refine hTop.trans (le_min ?_ ?_)
  · suffices ∀ bk qTot : ℕ, bk ≤ 3 * qTot + 2 →
        47500000 * bk + 17000000 ≤ 4000000000 * (qTot + 1) + 150 * (n + 1) from
      this (bits F.K_cap) b.q_total hbk_q
    intro bk qTot h1; omega
  · suffices ∀ bk cOff : ℕ, 4420 * bk ≤ cOff →
        47500000 * bk + 17000000 ≤ 10800 * cOff + 30 * (n + 1) + 400000000 from
      this (bits F.K_cap) (canonAuthSplitNums S b).cpa.cOff hc
    intro bk cOff h1; omega

set_option linter.constructorNameAsVariable false in
private theorem exactX_canonAuthPrim_le_dynX {out : Ty pqAtomicSig} {S : Setup} {w : ℕ}
    (hw0 : 0 < w)
    (cRaw : Comp pqAtomicOps pqAuthPrimIface [cpaFullStTy, (authCodec S).Q] out)
    (hcR : QueriesIn (AuthPTagInRange tightWidths) cRaw)
    (s : cpaFullStTy.denote) (t : AuthQuery S) :
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let B := PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG hw0 (auAuthPrimCapG authAnsCap)
    exactX A (pqAuthEMF w) EC
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (canonAuthPrimC tightWidths cRaw))
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      dynX (I := pqAuthPrimIface)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (PqCanonAuthCpaDynX.pqAuthSiteD w 6 (PqCanonAuthCpaDynX.cpaCanonQW B))
        cRaw (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  intro A EC B
  have hA : (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) : AnsPred pqAuthPrimIface) = A :=
    (nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)).symm
  rw [← hA]
  refine (PqCanonAuthCpaDynX.exactX_le_pqAuthDynX hw0 (auAuthPrimCapG authAnsCap) EC EC.queryX
    (fun s0 x0 => le_of_eq (PqQuerySerG.pqECNatReSampG_sampX (I := pqAuthPrimIface) w hw0
      (pqBaseSampFn w hw0) rfl (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthPrimQuerySer hw0)
      (auAuthPrimCapG authAnsCap) s0 x0))
    (fun _ _ => le_rfl)
    (canonAuthPrimC tightWidths cRaw) _).trans ?_
  exact PqCanonAuthCpaDynX.dynX_canonAuthPrimC_le tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canonAuthPTag authAnsCap) B
    (fun g => congrArg (68 * ·) (auAuthPrimCapG_canonAuthPTag authAnsCap g))
    cRaw hcR _

set_option linter.constructorNameAsVariable false in
private theorem canonAuCpa_handle_compXB_core (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) {q_cap : ℕ} (hq20 : q_cap ≤ 2 ^ 20)
    (s : cpaFullStTy.denote) (t : AuthQuery S) {out : Ty pqAtomicSig}
    (cRaw : Comp pqAtomicOps pqAuthPrimIface [cpaFullStTy, (authCodec S).Q] out)
    (hcR : QueriesIn (AuthPTagInRange tightWidths) cRaw)
    (hDynOn : dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (PqCanonAuthCpaDynX.pqAuthSiteD w 6 (PqCanonAuthCpaDynX.cpaCanonQW
          (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap))))
        cRaw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      cpaStepX w 6 (auAuthPrimCapG authAnsCap)
        (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).κq
        (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).capQ
        (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).cQ
        (AuthKindFuels.ofBudget S b) 14563 29127 116508 116508 (q_cap / 9))
    (hDynOff : (authGame S).kind t ≠ 0 →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (PqCanonAuthCpaDynX.pqAuthSiteD w 6 (PqCanonAuthCpaDynX.cpaCanonQW
          (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap))))
        cRaw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      cpaKind1X w 6 (AuthKindFuels.ofBudget S b).K_cap (q_cap / 9))
    (hBase : (authGame S).kind t = 0 →
      (∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1) →
      (∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1) →
      (∀ k0 j o msg, t ≠ .recvOPK k0 j o msg) →
      (∀ k0 j l msg, t ≠ .recvNoOPK k0 j l msg) →
      dynX (I := pqAuthPrimIface) (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (PqCanonAuthCpaDynX.pqAuthSiteD w 6 (PqCanonAuthCpaDynX.cpaCanonQW
          (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap))))
        cRaw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      max (cpaGenSpkX 6 (auAuthPrimCapG authAnsCap)
            (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).κq
            (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).capQ
            (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).cQ 14563)
          (cpaRegX (auAuthPrimCapG authAnsCap)
            (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).κq
            (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).capQ
            (PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG (cpa_hw0 hw) (auAuthPrimCapG authAnsCap)).cQ)) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let X := exactX A (pqAuthEMF w) EC
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw))
    ((authGame S).kind t = 0 → 1 ≤ authKindCounts b 0 →
      X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (9100 * (canonAuthSplitNums S b).cpa.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) ∧
    ((authGame S).kind t ≠ 0 →
      X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (10800 * (canonAuthSplitNums S b).cpa.cOff + 30 * (n + 1) + 400000000)) := by
  intro hw0 A EC X
  let B := PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG hw0 (auAuthPrimCapG authAnsCap)
  let F := AuthKindFuels.ofBudget S b
  have hq4 : q_cap / 9 ≤ 116508 := by omega
  have hDyn := exactX_canonAuthPrim_le_dynX hw0 cRaw hcR s t
  have hMaxBnd : max (cpaGenSpkX 6 (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ 14563)
        (cpaRegX (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (9100 * (canonAuthSplitNums S b).cpa.cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) :=
    max_le ((cpaGenSpkX_bound hw192).trans (le_min (by omega) (by omega)))
      ((cpaRegX_bound hw192).trans (le_min (by omega) (by omega)))
  refine ⟨fun hk0 hmOn1 => ?_, fun hk1 => hDyn.trans ((hDynOff hk1).trans (cpaKind1X_bound S b n hw hq4))⟩
  have hKon1 : 1 ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact hmOn1
  cases t with
  | sendOPK u i bu m0 m1 =>
      exact hDyn.trans (hDynOn.trans (cpaStepX_bound_of_cOn S b n hw hw192 hq4 hmOn1 (kro_bits_le_cpa_cOn_of_send S b u (.inl i) hKon1)))
  | sendNoOPK u i bu m0 m1 =>
      exact hDyn.trans (hDynOn.trans (cpaStepX_bound_of_cOn S b n hw hw192 hq4 hmOn1 (kro_bits_le_cpa_cOn_of_send S b u (.inr i) hKon1)))
  | recvOPK k0 j o msg =>
      exact hDyn.trans (hDynOn.trans (cpaStepX_bound_of_cOn S b n hw hw192 hq4 hmOn1 (kro_bits_le_cpa_cOn_of_recv S b k0 j (.inl o))))
  | recvNoOPK k0 j l msg =>
      exact hDyn.trans (hDynOn.trans (cpaStepX_bound_of_cOn S b n hw hw192 hq4 hmOn1 (kro_bits_le_cpa_cOn_of_recv S b k0 j (.inr l))))
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | registerKey _ =>
      exact hDyn.trans ((hBase hk0 (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
        (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)).trans hMaxBnd)
  | roQuery _ | roRootQuery _ _ => nomatch hk0

set_option linter.constructorNameAsVariable false in
private theorem cpaBaseArms_dynX_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (s : cpaFullStTy.denote) (t : AuthQuery S)
    (hSt : PqCanonAuthCpaDynX.CpaStateBnd 14563 29127 116508 116508 s.1.1.2.2 s.2)
    (hk0 : (authGame S).kind t = 0)
    (hns1 : ∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1)
    (hns2 : ∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1)
    (hnr1 : ∀ k0 j o msg, t ≠ .recvOPK k0 j o msg)
    (hnr2 : ∀ k0 j l msg, t ≠ .recvNoOPK k0 j l msg) :
    let hw0 := cpa_hw0 hw
    let B := PqCanonAuthCpaDynX.cpaQueryBnd_pqECNatCpaG hw0 (auAuthPrimCapG authAnsCap)
    let F := AuthKindFuels.ofBudget S b
    let A_G := nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)
    let W_G := PqCanonAuthCpaDynX.pqAuthSiteD w 6 (PqCanonAuthCpaDynX.cpaCanonQW B)
    (dynX (I := pqAuthPrimIface) A_G W_G (cpaKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      max (cpaGenSpkX 6 (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ 14563)
          (cpaRegX (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ)) ∧
    (dynX (I := pqAuthPrimIface) A_G W_G (cpaKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      max (cpaGenSpkX 6 (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ 14563)
          (cpaRegX (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ)) := by
  intro hw0 B F A_G W_G
  let M := max (cpaGenSpkX 6 (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ 14563)
      (cpaRegX (auAuthPrimCapG authAnsCap) B.κq B.capQ B.cQ)
  have hInit : 3 * 6 + 6000 + (B.κq * 299 + B.capQ (.inl .x25519Base) + (B.cQ + 24)) ≤ M := by
    refine le_trans ?_ (Nat.le_max_left _ _)
    have hk : B.κq * 299 ≤ B.κq * (18 * 14563 + 9 * (auAuthPrimCapG authAnsCap (.inl .x25519Base) / 9) +
        9 * (auAuthPrimCapG authAnsCap (.inl .kemKeyGen) / 9) + 2085) :=
      Nat.mul_le_mul_left B.κq (by omega)
    dsimp only [cpaGenSpkX]; omega
  have hWrap : ∀ {a b' : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [a, cpaFullStTy, (authCodec S).Q] (.prod (authCodec S).R cpaFullStTy))
      (va : a.denote) (hm : dynX (I := pqAuthPrimIface) A_G W_G m (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M),
      dynX (I := pqAuthPrimIface) A_G W_G (.bind m (.ret (.inl .v0 : Expr _ _ (.sum _ b')))) (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M :=
    fun m va hm => (PqCanonAuthCpaDynX.dynX_bind_le (A := A_G) (W := W_G) m (.ret (.inl .v0)) _ (M₁ := M) (M₂ := 0) hm
      (fun _ _ => PqCanonAuthCpaDynX.dynX_ret_le _ _ (le_of_eq rfl))).trans (le_of_eq (Nat.add_zero _))
  have hBoth : ∀ {a b' : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [a, cpaFullStTy, (authCodec S).Q] (.prod (authCodec S).R cpaFullStTy))
      (va : a.denote),
      dynX (I := pqAuthPrimIface) A_G W_G m (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M →
      dynX (I := pqAuthPrimIface) A_G W_G (.bind m (.ret (.inl .v0 : Expr _ _ (.sum _ b')))) (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M ∧
      dynX (I := pqAuthPrimIface) A_G W_G m (.cons va (.cons s (.cons ((authCodec S).qenc t) .nil))) ≤ M :=
    fun m va hm => ⟨hWrap m va hm, hm⟩
  dsimp only [cpaKindHandlePreC, cpaKindHandlePostC]
  refine And.imp
    ((Nat.le_of_eq (PqCanonAuthCpaDynX.dynX_dispatchAuthQ_eq (A := A_G) (W := W_G)
      (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _ (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl)).trans)
    ((Nat.le_of_eq (PqCanonAuthCpaDynX.dynX_dispatchAuthQ_eq (A := A_G) (W := W_G)
      (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _ (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl)).trans) ?_
  cases t with
  | initPrin u =>
      apply hBoth; refine le_trans ?_ hInit; apply PqCanonAuthCpaDynX.dynX_shadowArmC_le (A := A_G) (W := W_G)
      apply PqCanonAuthCpaDynX.cpaBaseArmC_dynX_le B S; exact PqCanonAuthCpaDynX.initPrin1KeyFixedKB_dynX_le B F _ _ _
  | corruptIK u =>
      apply hBoth; refine le_trans ?_ (Nat.zero_le _); apply PqCanonAuthCpaDynX.dynX_shadowArmC_le (A := A_G) (W := W_G)
      apply PqCanonAuthCpaDynX.cpaBaseArmC_dynX_le B S; exact PqCanonAuthCpaDynX.corruptFixedKB_dynX_le B F _ _ _
  | genSPK u j =>
      apply hBoth; refine le_trans ?_ (Nat.le_max_left _ _); apply PqCanonAuthCpaDynX.dynX_shadowArmC_le (A := A_G) (W := W_G)
      apply PqCanonAuthCpaDynX.cpaBaseArmC_dynX_le B S
      exact PqCanonAuthCpaDynX.genSpkFixedKB_dynX_le B hw F _ _ _ fun e he => (hSt.prin_ok e he).2.2.1
  | genOPK u j o =>
      apply hBoth; refine le_trans ?_ hInit; apply PqCanonAuthCpaDynX.dynX_shadowArmC_le (A := A_G) (W := W_G)
      apply PqCanonAuthCpaDynX.cpaBaseArmC_dynX_le B S; exact PqCanonAuthCpaDynX.genOpkFixedKB_dynX_le B F _ _ _
  | revealDhSecrets =>
      apply hBoth; refine le_trans ?_ (Nat.zero_le _); apply PqCanonAuthCpaDynX.dynX_shadowArmC_le (A := A_G) (W := W_G)
      exact PqCanonAuthCpaDynX.dynX_ret_le _ _ (le_of_eq rfl)
  | registerKey sk =>
      apply hBoth; refine le_trans ?_ (Nat.le_max_right _ _); apply PqCanonAuthCpaDynX.dynX_shadowArmC_le (A := A_G) (W := W_G)
      apply PqCanonAuthCpaDynX.cpaBaseArmC_dynX_le B S; exact PqCanonAuthCpaDynX.registerFixedKB_dynX_le B hw _ _ _
  | sendOPK u i bu m0 m1 => exact (hns1 u i bu m0 m1 rfl).elim
  | sendNoOPK u i bu m0 m1 => exact (hns2 u i bu m0 m1 rfl).elim
  | recvOPK k0 j o msg => exact (hnr1 k0 j o msg rfl).elim
  | recvNoOPK k0 j l msg => exact (hnr2 k0 j l msg rfl).elim
  | roQuery _ | roRootQuery _ _ => nomatch hk0

set_option linter.constructorNameAsVariable false in
/-- **5/6 (`handlePre`)**: per-kind closed `CompXB` bound on `(pqAuthEMF w, pqECNatAuthPrimG w hw0 authAnsCap)`. -/
theorem canonAuCpa_pre_compXB (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).handlePre X ∧
      ∀ {q_cap k : ℕ} (s : cpaFullStTy.denote) (t : AuthQuery S),
        q_cap ≤ n → q_cap ≤ 2 ^ 20 → AuCpaReach1 S b n q_cap k s →
        ((authGame S).encQ t).length ≤ q_cap →
        ((authGame S).kind t = 0 → 1 ≤ authKindCounts b 0 →
          X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (canonAuthSplitNums S b).cpa.cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) ∧
        ((authGame S).kind t ≠ 0 →
          X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10800 * (canonAuthSplitNums S b).cpa.cOff + 30 * (n + 1) + 400000000)) := by
  intro hw0 A EC
  have hA : (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) : AnsPred pqAuthPrimIface) = A :=
    (nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)).symm
  refine ⟨exactX A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).handlePre,
    by rw [← hA]; exact PqCanonAuthCpaDynX.compXB_exactX_pqAuthPrimG hw0 (auAuthPrimCapG authAnsCap) EC _,
    fun {q_cap k} s t hqn hq20 hs hlen => ?_⟩
  have hSt := hs.toStateBnd hqn hq20
  exact canonAuCpa_handle_compXB_core S b n hw hw192 hq20 s t (cpaKindHandlePreC S (AuthKindFuels.ofBudget S b))
    (cpaH_inRange S b).handlePre
    (PqCanonAuthCpaDynX.cpaKindHandlePreC_dynX_le _ hw S _ s t hSt hlen)
    (fun hk1 => PqCanonAuthCpaDynX.cpaKindHandlePreC_dynX_kind1_le _ S _ s t hk1 hlen)
    (fun hk0 h1 h2 h3 h4 => (cpaBaseArms_dynX_le S b hw s t hSt hk0 h1 h2 h3 h4).1)

set_option linter.constructorNameAsVariable false in
/-- **6/6 (`handlePost`)**: per-kind closed `CompXB` bound on `(pqAuthEMF w, pqECNatAuthPrimG w hw0 authAnsCap)`. -/
theorem canonAuCpa_post_compXB (S : Setup) (b : QueryBudget) (n : ℕ) {w : ℕ}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    let hw0 := cpa_hw0 hw
    let A := nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (auAuthPrimCapG authAnsCap)
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).handlePost X ∧
      ∀ {q_cap k : ℕ} (s : cpaFullStTy.denote) (t : AuthQuery S),
        q_cap ≤ n → q_cap ≤ 2 ^ 20 → AuCpaReach2 S b n q_cap k s →
        ((authGame S).encQ t).length ≤ q_cap →
        ((authGame S).kind t = 0 → 1 ≤ authKindCounts b 0 →
          X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (9100 * (canonAuthSplitNums S b).cpa.cOn +
                4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) ∧
        ((authGame S).kind t ≠ 0 →
          X (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
            min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
              (10800 * (canonAuthSplitNums S b).cpa.cOff + 30 * (n + 1) + 400000000)) := by
  intro hw0 A EC
  have hA : (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) : AnsPred pqAuthPrimIface) = A :=
    (nativeAnsAG_reSamp_eq pqAuthPrimAnsBridge (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap)).symm
  refine ⟨exactX A (pqAuthEMF w) EC (canonAuCpaR2 S b w hw0).handlePost,
    by rw [← hA]; exact PqCanonAuthCpaDynX.compXB_exactX_pqAuthPrimG hw0 (auAuthPrimCapG authAnsCap) EC _,
    fun {q_cap k} s t hqn hq20 hs hlen => ?_⟩
  have hSt := hs.toStateBnd
  exact canonAuCpa_handle_compXB_core S b n hw hw192 hq20 s t (cpaKindHandlePostC S (AuthKindFuels.ofBudget S b))
    (cpaH_inRange S b).handlePost
    (PqCanonAuthCpaDynX.cpaKindHandlePostC_dynX_le _ hw S _ s t hSt hlen)
    (fun hk1 => PqCanonAuthCpaDynX.cpaKindHandlePostC_dynX_kind1_le _ S _ s t hk1 hlen)
    (fun hk0 h1 h2 h3 h4 => (cpaBaseArms_dynX_le S b hw s t hSt hk0 h1 h2 h3 h4).2)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaDynClose
