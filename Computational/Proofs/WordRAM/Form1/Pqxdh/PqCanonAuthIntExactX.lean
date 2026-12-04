/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXPoly -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Dynamic `exactX` Closure & `AuHmDynReach` Instances for `Auth.int` (`PqCanonAuthIntExactX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PB Sig Ty Var atomicPureOps bits
  foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery HandshakeHdr PreKeyBundleInput PreKeyMsg QueryBudget Setup
  authMaxMsgLen authMaxWireLen isAuthOnlineQuery)
open _root_.SignalPqxdh.Costed (authCodec authQenc pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compRename compRename_cost embedCtx
  embedTy embedVar exprRename exprRename_cost exprRename_eval liftRen mapComp mapExpr tlPrfHmac)
open _root_.SignalPqxdh.LegacyCosted (bundleOfV pqPrimIface pqSig pqxdhOps preKeyMsgOfV)
open _root_.SignalPqxdh.Security.ReductionDsl (principalEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (ahsBase ahsfHybrid asPrincipals
  asUsedRecvNoOPK asUsedRecvOPK asUsedSendSessions authHybridStateFixedTy authRespTy bindV bytesBeq
  bytesLen caseOptV caseSumV eAny eFind findHonestC findHonestHC hdrEkAPk hdrIkAPk hdrOpkId?
  hdrPqspkId hdrSpkId hkdfRoC idealShadowTy koskSenderOkC letV liftPrimComp nat3Eq natEq optU32Eq
  pkmEphAPk pkmHdr recvQTy sendGuardE sendQTy sidEq u32Beq u32OfNat v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmRecvPrepC hmStTy muStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop avlCountE
  avlHeightCap avlInsertAtPathC avlKvE avlMkE avlPathItemTy avlRebalanceStepE avlSearchB192C
  avlShapeE avlShapeTy avlTy joinHeightE maxNatE mkShapeNodeE nodeHeightE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowBindC shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ fixedRoCacheE fixedRootRoCacheE roBothAvlTy
  syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (compRename_pureEval?)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmRecvTailKC hmSchedKC hmSchedPrepKC hmSendKC intSendPrepKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  hmPostRunC liftPrfHmac1 prfHmac1KeyKindProgH prfHmacKindFinishC prfHmacKindHandleC shA)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonPrfHmacC
  canonPrfHmacQuery mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue (auHmDynReachG_of_exactX
  auHmDynReach_of_exactX authQenc_arm_kind hmFin_sites_qfit hmHandle_arms_sites_qfit
  hmInit_sites_qfit hmWorstAns reSampHandle_eq_dispatch)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (B0_fin B0_worst Bad_worst
  Bfix_max Bmk_max Bpend_arg_max CostPoly W0_max checkFinPolyP checkInitPolyP checkOfflineArmPolyP
  checkOnlineArmPolyP checkSendArmPolyP compSum_canonPrfHmacC_le compSum_compRename
  compSum_syncRoBothC_le cwFin cwStep hmRaw_queriesInExactB hm_poly_certs_ok noOpsLegE
  opCharge_exprRename opCharge_liftExpr1_zero opCharge_mapExpr_zero_of_noOpsLegE pArm1 pArm2 pArm3
  pArm4 pArm5 pArm6 pArm7 pArm8 pArm9 pArm10 pArm11 pArm12 pFin pInit pSyncAvl qWt
  queriesInExactB queryArgOK_mono queryX_le_qWt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXPoly (hm_compSum_le_poly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_byte0 Lin10 VShpOK
  cwTightB tyMaxWords)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK compQFitAll
  exactX_le_compSumR_qfit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_dom0 B_pend_arg B_pend_expr
  HmFullStTy HmReach2 hmArm1 hmArm10 hmArm11 hmArm12 hmArm2 hmArm3 hmArm4 hmArm5 hmArm6 hmArm7
  hmArm8 hmArm9 hmBaseParams hmOnlineArmC intFpSt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmDynReach AuHmDynReachG
  AuIntSide auHmAns xStep_off_of_bits_K_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1
  canonAuthHeadlineFuels canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (prfHmac1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG pqECNatPrfHmacG
  pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (gsupp_bind_congr_sub
  gsupp_reSampC_eq_of_deq mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqPrfHmacQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (avlInsertAtPathC_cost_ge
  avlSearchB192C_cost_ge compRename_costAtS zeroVal)

/-! ## §1. `reSampC` Transport & Monotonicity -/

section ReSampTransport

private theorem gsupp_foldML_sub {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface pqAtomicSig T₁} {I₂ : Iface pqAtomicSig T₂} (A₁ : AnsPred I₁) (A₂ : AnsPred I₂)
    {α β : Type} {f₁ : α → β → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → β → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x acc, gsupp I₁ A₁ (f₁ x acc) ⊆ gsupp I₂ A₂ (f₂ x acc)) :
    ∀ (xs : List α) (b : β), gsupp I₁ A₁ (foldML f₁ b xs) ⊆ gsupp I₂ A₂ (foldML f₂ b xs)
  | [], _ => fun _ hy => (mem_gsupp_pure_iff A₂).mpr ((mem_gsupp_pure_iff A₁).mp hy)
  | x :: xs, b => gsupp_bind_congr_sub A₁ A₂ (hf x b) fun b' _ => gsupp_foldML_sub A₁ A₂ hf xs b'

private theorem gsupp_iterM_sub {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface pqAtomicSig T₁} {I₂ : Iface pqAtomicSig T₂} (A₁ : AnsPred I₁) (A₂ : AnsPred I₂)
    {α : Type} {f₁ : α → OracleComp (unifSpec + wireSpec I₁) α}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) α}
    (hf : ∀ a, gsupp I₁ A₁ (f₁ a) ⊆ gsupp I₂ A₂ (f₂ a)) :
    ∀ (k : ℕ) (a : α), gsupp I₁ A₁ (iterM f₁ k a) ⊆ gsupp I₂ A₂ (iterM f₂ k a)
  | 0, _ => fun _ hy => (mem_gsupp_pure_iff A₂).mpr ((mem_gsupp_pure_iff A₁).mp hy)
  | k + 1, a => gsupp_bind_congr_sub A₁ A₂ (hf a) fun x _ => gsupp_iterM_sub A₁ A₂ hf k x

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  (f : SampFn I) (hdeq : ∀ s x, f s x =ᵈ I.smp.samp s x) (A : AnsPred I)
include hdeq

private theorem foldrM_reSamp_eq {α t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps I (α :: t :: Γ) t) (ρ : Env Γ) (z : t.denote) (xs : List α.denote) :
    gsupp (reSampI I f) A (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ))) z xs) =
      gsupp I A (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ))) z xs) :=
  Set.Subset.antisymm
    (gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x acc => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons x (.cons acc ρ)))) xs z)
    (gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x acc => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons x (.cons acc ρ))).symm) xs z)

private theorem iterM_reSamp_eq {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps I (t :: Γ) t) (ρ : Env Γ) (k : Nat) (z : t.denote) :
    gsupp (reSampI I f) A (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k z) =
      gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k z) :=
  Set.Subset.antisymm
    (gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A (fun a => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons a ρ))) k z)
    (gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A (fun a => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons a ρ)).symm) k z)

private theorem sitesOK_reSampC_mono
    {R1 R2 : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Expr pqAtomicOps Γ t → Env Γ → Prop}
    (hR : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ), R1 e ρ → R2 e ρ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      SitesOK (I := I) A R1 cm ρ → SitesOK (I := reSampI I f) A R2 (reSampC f cm) ρ := by
  intro Γ₀ t₀ cm
  induction cm with
  | ret e | sample _ e | query _ e => exact fun ρ h => hR e ρ h
  | bind c k ihc ihk =>
    intro ρ ⟨hc, hk⟩
    exact ⟨ihc ρ hc, fun x hx => ihk _ (hk x (by rwa [gsupp_reSampC_eq_of_deq f hdeq A c ρ] at hx))⟩
  | ite b _ _ ihc ihd => exact fun ρ ⟨hb, hc, hd⟩ => ⟨hR b ρ hb, fun ht => ihc ρ (hc ht), fun hf => ihd ρ (hd hf)⟩
  | caseOpt e _ _ ihn ihs =>
    intro ρ ⟨he, h⟩; refine ⟨hR e ρ he, ?_⟩
    rcases hval : e.eval ρ with _ | v <;> simp only [hval, Option.elim] at h ⊢
    · exact ihn ρ h
    · exact ihs _ h
  | caseSum e _ _ ihl ihr =>
    intro ρ ⟨he, h⟩; refine ⟨hR e ρ he, ?_⟩
    rcases hval : e.eval ρ with a | b <;> simp only [hval, Sum.elim] at h ⊢
    · exact ihl _ h
    · exact ihr _ h
  | iter _ e body ih =>
    intro ρ ⟨he, hb⟩
    exact ⟨hR e ρ he, fun k hk a ha => ih _ (hb k hk a (by rwa [iterM_reSamp_eq f hdeq A body ρ k (e.eval ρ)] at ha))⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih => exact fun ρ ⟨hl, hp⟩ => ⟨hR l ρ hl, fun x hx => ih _ (hp x hx)⟩
  | consumeFirstM _ l _ mk ih => exact fun ρ ⟨hl, hp⟩ => ⟨hR l ρ hl, fun x hx => ⟨ih _ (hp x hx).1, hR mk _ (hp x hx).2⟩⟩
  | foldM _ l z body ih =>
    intro ρ ⟨hl, hz, hb⟩
    exact ⟨hR l ρ hl, hR z ρ hz, fun k hk x hx acc hacc =>
      ih _ (hb k hk x hx acc (by rwa [foldrM_reSamp_eq f hdeq A body ρ (z.eval ρ) ((l.eval ρ).take k)] at hacc))⟩

private theorem compQFitAll_reSampC_mono
    {Q1 Q2 : ∀ g : I.Tag, (I.dom g).denote → Prop} (hQ : ∀ g x, Q1 g x → Q2 g x) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      compQFitAll (I := I) A Q1 cm ρ → compQFitAll (I := reSampI I f) A Q2 (reSampC f cm) ρ := by
  intro Γ₀ t₀ cm
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => exact fun ρ h => hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
    intro ρ ⟨hc, hk⟩
    exact ⟨ihc ρ hc, fun x hx => ihk _ (hk x (by rwa [gsupp_reSampC_eq_of_deq f hdeq A c ρ] at hx))⟩
  | ite b _ _ ihc ihd =>
    intro ρ h; dsimp only [reSampC, compQFitAll] at h ⊢
    split at h <;> (next hb => simp only [hb]; first | exact ihc ρ h | exact ihd ρ h)
  | caseOpt e _ _ ihn ihs =>
    intro ρ h; dsimp only [reSampC, compQFitAll] at h ⊢
    rcases hval : e.eval ρ with _ | v <;> simp only [hval] at h ⊢
    · exact ihn ρ h
    · exact ihs _ h
  | caseSum e _ _ ihl ihr =>
    intro ρ h; dsimp only [reSampC, compQFitAll] at h ⊢
    rcases hval : e.eval ρ with a | b <;> simp only [hval] at h ⊢
    · exact ihl _ h
    · exact ihr _ h
  | iter _ e body ih =>
    exact fun ρ h k hk a ha => ih _ (h k hk a (by rwa [iterM_reSamp_eq f hdeq A body ρ k (e.eval ρ)] at ha))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => exact fun ρ h x hx => ih _ (h x hx)
  | foldM _ l z body ih =>
    exact fun ρ h k hk x hx acc hacc =>
      ih _ (h k hk x hx acc (by rwa [foldrM_reSamp_eq f hdeq A body ρ (z.eval ρ) ((l.eval ρ).take k)] at hacc))

end ReSampTransport

private theorem compSum_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (cw : AtomicPureOp → Nat) (swS : I.smp.Samp → Nat) (swQ : I.Tag → Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t),
      compSum (I := reSampI I f) ⟨opCharge cw, swS, swQ⟩ (reSampC f cm) = compSum ⟨opCharge cw, swS, swQ⟩ cm := by
  intro _ _ cm; induction cm <;> simp_all [reSampI, reSampC, compSum]

private theorem tyMaxWords_mono {B B' : Nat} (hB : B ≤ B') :
    ∀ (t : Ty pqAtomicSig), tyMaxWords B t ≤ tyMaxWords B' t
  | .base b => by cases b <;> dsimp only [tyMaxWords] <;> omega
  | .unit | .bool | .nat | .list _ | .tbl _ => le_rfl
  | .opt t => Nat.add_le_add_right (tyMaxWords_mono hB t) 1
  | .prod t1 t2 | .sum t1 t2 => Nat.add_le_add_right (Nat.add_le_add (tyMaxWords_mono hB t1) (tyMaxWords_mono hB t2)) 1

private theorem cwTightB_mono {W0 W0' B B' : Nat} (hW : W0 ≤ W0') (hB : B ≤ B') (o : AtomicPureOp) :
    cwTightB true W0 B o ≤ cwTightB true W0' B' o := by
  have hd := tyMaxWords_mono hB (pqAtomicOps.dom o); have hc := tyMaxWords_mono hB (pqAtomicOps.cod o)
  dsimp only [pqAtomicOps, atomicPureOps] at hd hc; unfold cwTightB; dsimp only [pqAtomicOps, atomicPureOps]
  split <;> (try simp only [Bool.true_and, ↓reduceIte]) <;> (try split_ifs) <;> omega

private theorem opCharge_mono {cw1 cw2 : AtomicPureOp → Nat} (h : ∀ o, cw1 o ≤ cw2 o) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t), opCharge cw1 e ≤ opCharge cw2 e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => Nat.add_le_add (opCharge_mono h a) (h o)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => opCharge_mono h a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b =>
      Nat.add_le_add (opCharge_mono h a) (opCharge_mono h b)
  | _, _, .tset m i a => Nat.add_le_add (Nat.add_le_add (opCharge_mono h m) (opCharge_mono h i)) (opCharge_mono h a)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      Nat.add_le_add (opCharge_mono h c) (max_le_max (opCharge_mono h a) (opCharge_mono h b))
  | _, _, .findB K l q | _, _, .anyB K l q | _, _, .mapB K l q =>
      Nat.add_le_add (opCharge_mono h l) (Nat.mul_le_mul_left K (opCharge_mono h q))
  | _, _, .foldrB K l z f =>
      Nat.add_le_add (Nat.add_le_add (opCharge_mono h l) (opCharge_mono h z)) (Nat.mul_le_mul_left K (opCharge_mono h f))

/-! ## §2. `dispatchAuthQ` `exactX` Router & Closed `auHm_xInit_le` / `auHm_xFin_le` -/

private theorem exactX_dispatchAuthQ_v1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} (A : AnsPred I) (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (a1 a2 : Comp pqAtomicOps I [.nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a3 : Comp pqAtomicOps I [.prod .nat .nat, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a4 : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a5 a6 : Comp pqAtomicOps I [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a7 a8 : Comp pqAtomicOps I [authRecvQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a9 : Comp pqAtomicOps I [PB 192, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a10 : Comp pqAtomicOps I [.prod (PB 32) (PB 32), HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a11 : Comp pqAtomicOps I [.unit, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (a12 : Comp pqAtomicOps I [PB 32, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
    (s : HmFullStTy.denote) (qv : (authCodec S).Q.denote) {B : Nat}
    (h1 : ∀ u, qv = .inl u → exactX A E EC a1 (.cons u (.cons s (.cons qv .nil))) ≤ B)
    (h2 : ∀ u, qv = .inr (.inl u) → exactX A E EC a2 (.cons u (.cons s (.cons qv .nil))) ≤ B)
    (h3 : ∀ x, qv = .inr (.inr (.inl x)) → exactX A E EC a3 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h4 : ∀ x, qv = .inr (.inr (.inr (.inl x))) → exactX A E EC a4 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h5 : ∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) → exactX A E EC a5 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h6 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) → exactX A E EC a6 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h7 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → exactX A E EC a7 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h8 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → exactX A E EC a8 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h9 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → exactX A E EC a9 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h10 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → exactX A E EC a10 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h11 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → exactX A E EC a11 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h12 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → exactX A E EC a12 (.cons x (.cons s (.cons qv .nil))) ≤ B) :
    exactX A E EC (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) (.cons s (.cons qv .nil)) ≤ B := by
  have hInl : ∀ {Γ : List (Ty pqAtomicSig)} {t₁ t₂ u0 : Ty pqAtomicSig}
      {e : Expr pqAtomicOps Γ (.sum t₁ t₂)} {l : Comp pqAtomicOps I (t₁ :: Γ) u0} {r : Comp pqAtomicOps I (t₂ :: Γ) u0}
      {ρ : Env Γ} {x : t₁.denote}, exprExtra E e ρ = 0 → e.eval ρ = .inl x → exactX A E EC l (.cons x ρ) ≤ B →
      exactX A E EC (.caseSum e l r) ρ ≤ B := fun hx he hl => by dsimp only [exactX]; rw [hx, he, Nat.zero_add]; exact hl
  have hInr : ∀ {Γ : List (Ty pqAtomicSig)} {t₁ t₂ u0 : Ty pqAtomicSig}
      {e : Expr pqAtomicOps Γ (.sum t₁ t₂)} {l : Comp pqAtomicOps I (t₁ :: Γ) u0} {r : Comp pqAtomicOps I (t₂ :: Γ) u0}
      {ρ : Env Γ} {y : t₂.denote}, exprExtra E e ρ = 0 → e.eval ρ = .inr y → exactX A E EC r (.cons y ρ) ≤ B →
      exactX A E EC (.caseSum e l r) ρ ≤ B := fun hx he hr => by dsimp only [exactX]; rw [hx, he, Nat.zero_add]; exact hr
  have hren : ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (f : ∀ {x}, Var Γ x → Var Δ x) (ρ : Env Γ) (ρ' : Env Δ),
      exactX A E EC c ρ ≤ B → (∀ {a} (v : Var Γ a), ρ'.get (f v) = ρ.get v) →
      exactX A E EC (compRename f c) ρ' ≤ B :=
    fun c f ρ ρ' hle hρ =>
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_compRename A E EC c f ρ ρ' hρ).trans_le hle
  dsimp only [dispatchAuthQ]
  rcases qv with u | u | x | x | x | x | x | x | x | x | x | x
  · exact hInl rfl rfl (h1 u rfl)
  all_goals
    repeat refine hInr rfl rfl ?_
    try refine hInl rfl rfl ?_
  · exact hren _ _ _ _ (h2 u rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h3 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h4 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h5 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h6 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h7 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h8 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h9 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h10 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h11 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h12 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])

set_option linter.style.haveILetI false in
private theorem exactX_canon_le_poly {w B_arg B_ad : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (cw : AtomicPureOp → Nat) (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    (S : Setup) (b : QueryBudget) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cRaw : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) (p : CostPoly)
    {R1 : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}, Expr pqAtomicOps Γ' t' → Env Γ' → Prop}
    {Q1 : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    (hR : ∀ {Γ' t'} (e : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'), R1 e ρ' → exprExtra (pqAuthEMF w) e ρ' ≤ opCharge cw e)
    (hQ : ∀ g x, Q1 g x → QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg g x)
    (hCompLe : compSum ⟨opCharge cw, fun _ => 6, fun g => qWt B_arg B_ad g + 30⟩ cRaw ≤ p.eval S (AuthKindFuels.ofBudget S b) b)
    (hEx : queriesInExactB cRaw = true)
    (hSites :
      letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
      SitesOK hmWorstAns R1 (canonPrfHmacC tightWidths cRaw) ρ)
    (hQFit :
      letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
      compQFitAll hmWorstAns Q1 (canonPrfHmacC tightWidths cRaw) ρ) :
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) ρ ≤ p.eval S (AuthKindFuels.ofBudget S b) b := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  let f := pqBaseSampFn w hw0
  letI : BitCodec (Σ g : (reSampI pqPrfHmacIface f).Tag, ((reSampI pqPrfHmacIface f).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqPrfHmacIface f).Tag, ((reSampI pqPrfHmacIface f).dom g).denote), (wireSpec (reSampI pqPrfHmacIface f)).Range q) := ‹_›
  have h1 := exactX_le_compSumR_qfit (I := reSampI pqPrfHmacIface f) hmWorstAns
    (QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
    ⟨opCharge cw, fun _ => 6, qWt B_arg B_ad⟩
    (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cw e') (fun {_ _} _ _ h => h)
    (fun s {_} e' ρ' _ => by
      dsimp only [pqECNatPrfHmacG]
      rw [pqECNatReSampG_sampX w hw0 f rfl (pqPrfHmacQuerySer hw0) (auPrfHmacCapG authAnsCap) s (e'.eval ρ')])
    (fun g {_} e' ρ' _ hqa => queryX_le_qWt hw0 hw192 g (e'.eval ρ') hqa)
    (reSampC f (canonPrfHmacC tightWidths cRaw)) ρ
    (sitesOK_reSampC_mono f (pqBaseSampFn_deq w hw0) hmWorstAns hR _ ρ hSites)
    (compQFitAll_reSampC_mono f (pqBaseSampFn_deq w hw0) hmWorstAns hQ _ ρ hQFit)
  exact le_trans h1 ((compSum_reSampC (I := pqPrfHmacIface) f cw (fun _ => 6) (qWt B_arg B_ad) _).trans_le
    (le_trans (compSum_canonPrfHmacC_le hcw (fun _ => 6) B_arg B_ad cRaw hEx) hCompLe))

private theorem avlHeightCap_le_of_lt {k m : Nat} (hm : 1 ≤ m) (hk : k < 2 ^ m) : avlHeightCap k ≤ 2 * m := by
  have := bits_le_of_lt_two_pow hm hk; unfold avlHeightCap; omega

private theorem pSyncAvl_c0_cAvl_le : pSyncAvl.c0 + pSyncAvl.cAvl * 6 ≤ 300000000 := by
  unfold pSyncAvl cwStep W0_max cwTightB; simp only [PNat.val_ofNat]; norm_num

private theorem poly_eval_le_of_c0_cAvl (S : Setup) (b : QueryBudget) (p : CostPoly) (B : Nat) (hq1 : b.q_total ≤ 1)
    (hp : p.cOn = 0 ∧ p.cDh = 0 ∧ p.cSess = 0 ∧ p.cRo = 0 ∧ p.cInit = 0 ∧ p.cOn2 = 0) (hc : p.c0 + p.cAvl * 6 ≤ B) :
    p.eval S (AuthKindFuels.ofBudget S b) b ≤ B := by
  set F := AuthKindFuels.ofBudget S b
  have hMoff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hMon : F.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hAvl : avlHeightCap F.K_cap ≤ 6 := avlHeightCap_le_of_lt (m := 3) (by decide) (by change F.M_off + 2 * F.M_on + 1 < 8; omega)
  have := Nat.mul_le_mul_left p.cAvl hAvl
  dsimp only [CostPoly.eval]; rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
  simp only [Nat.zero_mul, Nat.add_zero]; omega

private theorem pSyncAvl_eval_le_of_q1 (S : Setup) (b : QueryBudget) (hq1 : b.q_total ≤ 1) :
    pSyncAvl.eval S (AuthKindFuels.ofBudget S b) b ≤ 300000000 :=
  poly_eval_le_of_c0_cAvl S b pSyncAvl 300000000 hq1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ pSyncAvl_c0_cAvl_le

private theorem pFin_eval_le (S : Setup) (b : QueryBudget) (n : Nat) :
    pFin.eval S (AuthKindFuels.ofBudget S b) b ≤ (canonAuthHeadlineFuels S b n).intXF := by
  have hCert := hm_poly_certs_ok.2.1; dsimp only [checkFinPolyP] at hCert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCert
  rcases hCert with ⟨⟨⟨⟨⟨hcDh, hcSess⟩, hcRo⟩, hcAvl⟩, hcInit⟩, hNum0, hNumOn⟩
  dsimp only [CostPoly.eval, canonAuthHeadlineFuels, canonAuthNatFuels]
  rw [hcDh, hcSess, hcRo, hcAvl, hcInit]; simp only [Nat.zero_mul, Nat.add_zero]
  set mOn := authKindCounts b 0
  have := Nat.mul_le_mul_left pFin.cOn (Nat.le_mul_of_pos_right mOn (by omega : 0 < mOn + 1))
  have := Nat.mul_le_mul_left pFin.cOn2 (Nat.mul_le_mul_left mOn (by omega : mOn ≤ mOn + 1))
  have hQuad : pFin.cOn * (mOn * (mOn + 1)) + pFin.cOn2 * (mOn * (mOn + 1)) = (pFin.cOn + pFin.cOn2) * (mOn * (mOn + 1)) := by ring
  have := Nat.mul_le_mul_right (mOn * (mOn + 1)) hNumOn
  change pFin.c0 + pFin.cOn * mOn + pFin.cOn2 * (mOn * mOn) ≤ 1000000000 + 500000000 * (mOn * (mOn + 1)); omega

private theorem hmBaseParams_bounds {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ} (hq_cap : q_cap ≤ 2 ^ 20) :
    let P := hmBaseParams S b q_cap c0 c1
    B_dom0.eval P + 30000 ≤ Bfix_max ∧ PqCanonAuthIntReach.B_mk0.eval P ≤ Bmk_max ∧
    B_dom0.eval P ≤ W0_max ∧ P.W0 ≤ W0_max := by
  dsimp only [B_dom0, PqCanonAuthIntReach.B_mk0, Lin10.wireW, Lin10.const, Lin10.eval, hmBaseParams, Bfix_max, Bmk_max, W0_max]
  exact ⟨by omega, by omega, by omega, by omega⟩

set_option linter.style.haveILetI false in
theorem auHm_xInit_le {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuHmR S b w hw0).init (.cons () .nil) ≤ 1000000000 := by
  intro hw0; obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := hmBaseParams_bounds (S := S) (b := b) (c0 := 0) (c1 := 0) hq_cap
  have hByte0 : B_byte0.eval (hmBaseParams S b q_cap 0 0) ≤ B0_worst := by
    dsimp only [B_byte0, Lin10.eval, hmBaseParams, B0_worst]; omega
  obtain ⟨hS0, hQ0⟩ := hmInit_sites_qfit hSide hq_cap
  have hMain := exactX_canon_le_poly (B_arg := B0_worst) (B_ad := B0_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
    S b (prfHmac1KeyKindProgH S b).init (.cons () .nil) pInit
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hByte0) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hByte0 hByte0 g x hq)
    (hm_compSum_le_poly S b).1 (hmRaw_queriesInExactB S b).1 hS0 hQ0
  exact hMain.trans (by unfold pInit CostPoly.eval; dsimp only; simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option linter.style.haveILetI false in
theorem auHm_xFin_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (s : HmFullStTy.denote) (bv : Bool) (hR : HmReach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil)) ≤ (canonAuthHeadlineFuels S b n).intXF := by
  intro hw0; obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := hmBaseParams_bounds (S := S) (b := b) (c0 := c0) (c1 := c1) hq_cap
  have hPendE : B_pend_expr.eval (hmBaseParams S b q_cap c0 c1) ≤ B0_fin := by
    dsimp only [B_pend_expr, Lin10.eval, hmBaseParams, B0_fin]; omega
  have hPendA : B_pend_arg.eval (hmBaseParams S b q_cap c0 c1) ≤ Bpend_arg_max := by
    dsimp only [B_pend_arg, Lin10.eval, hmBaseParams, Bpend_arg_max]; omega
  obtain ⟨hS0, hQ0⟩ := hmFin_sites_qfit hSide hq_cap hc s bv hR
  exact (exactX_canon_le_poly (B_arg := Bpend_arg_max) (B_ad := B0_fin) hw0 hSide.1.2 cwFin (fun _ _ => le_rfl)
    S b (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC (AuthKindFuels.ofBudget S b)))
    (.cons s (.cons bv .nil)) pFin
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hPendE) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hPendE hPendA g x hq)
    (hm_compSum_le_poly S b).2.1 (hmRaw_queriesInExactB S b).2.1 hS0 hQ0).trans (pFin_eval_le S b n)

/-! ### Input-specialized `cOn` lower bounds on `send*` / `recv*` (`(prfHmac1KeyKindProgH_splitCert S b).on_le`) -/

section COnBounds

private def hmStZero : HmFullStTy.denote := zeroVal HmFullStTy rfl

private def hmStWithPrin (u : Nat) : HmFullStTy.denote :=
  let s0 := hmStZero; let base0 := s0.1.1.2.1.1.1
  ((((s0.1.1.1, ((((base0.1, (base0.2.1, ([(u, zeroVal (embedTy principalEntryTy) rfl)], base0.2.2.2))), s0.1.1.2.1.1.2), s0.1.1.2.1.2), s0.1.1.2.2)), s0.1.2), s0.2))

private def CostNoneGe {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (B : Nat) (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ) : Prop :=
  cm.pureEval? ρ = none ∧ B ≤ costAtS cm ρ

private abbrev mCh {Γ₀ : List (Ty pqSig)} {t₀ : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₀ t₀) :
    Comp pqAtomicOps pqPrfHmacIface (embedCtx Γ₀) (embedTy t₀) := mapComp tlPrfHmac c

private abbrev mPr {Γ₀ : List (Ty pqSig)} {t₀ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ₀ t₀) :
    Comp pqAtomicOps pqPrfHmacIface (embedCtx Γ₀) (embedTy t₀) := mapComp tlPrfHmac (liftPrimComp c)

private theorem cng_bind_none {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {B₁ B₂ : Nat}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ}
    (hc : CostNoneGe B₁ c ρ) (hk : B₂ ≤ k.cost) : CostNoneGe (B₁ + B₂) (.bind c k) ρ :=
  ⟨by simp [Comp.pureEval?, hc.1], by simp only [costAtS, hc.1]; have := hc.2; omega⟩

private theorem cng_bind_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} {B : Nat} (e : Expr pqAtomicOps Γ a)
    {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} (hk : CostNoneGe B k (.cons (e.eval ρ) ρ)) :
    CostNoneGe B (.bind (.ret e) k) ρ :=
  ⟨hk.1, by simp only [costAtS, Comp.pureEval?]; have := hk.2; omega⟩

private theorem cng_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    {B : Nat} {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {ρ' : Env Δ}
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) (hc : CostNoneGe B c ρ) :
    CostNoneGe B (compRename ξ c) ρ' :=
  ⟨(compRename_pureEval? ξ c ρ ρ' hρ).trans hc.1, (compRename_costAtS ξ c ρ ρ' hρ).symm ▸ hc.2⟩

private theorem cng_mCh_letV {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat} (e : Expr pqxdhOps Γ₀ τ)
    (k : Var (τ :: Γ₀) τ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ :: Γ₀) t₀)
    {ρ : Env (embedCtx Γ₀)} (hk : CostNoneGe B (mCh (k .zero)) (.cons ((mapExpr e).eval ρ) ρ)) :
    CostNoneGe B (mCh (letV e k)) ρ := cng_bind_ret (mapExpr e) hk

private theorem cng_mCh_bindPrim {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat}
    (c : Comp pqxdhOps pqPrimIface Γ₀ τ)
    (k : Var (τ :: Γ₀) τ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ :: Γ₀) t₀)
    {ρ : Env (embedCtx Γ₀)} (hc : CostNoneGe B (mPr c) ρ) :
    CostNoneGe B (mCh (bindV (liftPrimComp c) k)) ρ := by
  dsimp only [mCh, mPr, bindV, liftPrimComp, mapComp] at hc ⊢
  have h := cng_bind_none (I := pqPrfHmacIface) (k := mapComp tlPrfHmac (k .zero)) (B₁ := B) (B₂ := 0) hc (Nat.zero_le _)
  rwa [Nat.add_zero] at h

private theorem cng_mPr_letV {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat} (e : Expr pqxdhOps Γ₀ τ)
    (k : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀) {ρ : Env (embedCtx Γ₀)}
    (hk : CostNoneGe B (mPr (k .zero)) (.cons ((mapExpr e).eval ρ) ρ)) :
    CostNoneGe B (mPr (letV e k)) ρ := cng_bind_ret (mapExpr e) hk

private theorem cng_mPr_ite_false {Γ₀ : List (Ty pqSig)} {t₀ : Ty pqSig} {B : Nat}
    (b : Expr pqxdhOps Γ₀ .bool) (c d : Comp pqxdhOps pqPrimIface Γ₀ t₀) {ρ : Env (embedCtx Γ₀)}
    (hb : (mapExpr b).eval ρ = false) (hd : CostNoneGe B (mPr d) ρ) : CostNoneGe B (mPr (.ite b c d)) ρ := by
  dsimp only [mPr, liftPrimComp, mapComp] at hd ⊢
  exact ⟨by simp only [Comp.pureEval?, hb, Bool.false_eq_true, ↓reduceIte]; exact hd.1,
    by simp only [costAtS, hb, Bool.false_eq_true, ↓reduceIte]; have := hd.2; omega⟩

private theorem cng_mPr_caseOpt_some {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat}
    (e : Expr pqxdhOps Γ₀ (.opt τ)) (n : Comp pqxdhOps pqPrimIface Γ₀ t₀)
    (s : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀) {ρ : Env (embedCtx Γ₀)}
    {val : (embedTy τ).denote} (he : (mapExpr e).eval ρ = some val)
    (hs : CostNoneGe B (mPr (s .zero)) (.cons val ρ)) : CostNoneGe B (mPr (caseOptV e n s)) ρ := by
  dsimp only [mPr, caseOptV, liftPrimComp, mapComp] at hs ⊢
  have he' : @Expr.eval pqAtomicSig pqAtomicOps (embedCtx Γ₀) (.opt (embedTy τ)) (mapExpr e) ρ = some val := he
  exact ⟨by simp only [Comp.pureEval?, he']; exact hs.1, by simp only [costAtS, he']; have := hs.2; omega⟩

private theorem cng_mPr_bind_none {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B₁ B₂ : Nat}
    (c : Comp pqxdhOps pqPrimIface Γ₀ τ) (k : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀)
    {ρ : Env (embedCtx Γ₀)} (hc : CostNoneGe B₁ (mPr c) ρ) (hk : B₂ ≤ (mPr (k .zero)).cost) :
    CostNoneGe (B₁ + B₂) (mPr (bindV c k)) ρ := cng_bind_none hc hk

private theorem cng_mPr_findHonestHC (S : Setup) (K : Nat) {Γ₁ Δ : List (Ty pqSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    (ik : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env (embedCtx Δ)) :
    CostNoneGe 0 (mPr (findHonestHC S K st ik)) ρ := by
  dsimp only [mPr, findHonestHC, bindV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    liftPrimComp, mapComp, tlPrfHmac, Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery]
  exact cng_bind_none ⟨rfl, Nat.zero_le _⟩ (Nat.zero_le _)

private theorem cng_mPr_koskSenderOkC (S : Setup) (K : Nat) {Γ₁ Δ : List (Ty pqSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    (ik : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env (embedCtx Δ)) :
    CostNoneGe 0 (mPr (koskSenderOkC S K st ik)) ρ := by
  dsimp only [koskSenderOkC]; refine cng_mPr_letV _ _ ?_
  refine (Nat.add_zero 0) ▸ cng_mPr_bind_none _ _ ?_ (Nat.zero_le _)
  dsimp only [findHonestC]; exact cng_mPr_letV _ _ ⟨rfl, Nat.zero_le _⟩

private theorem mPr_letV_cost_ge {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat} {e : Expr pqxdhOps Γ₀ τ}
    {k : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀} (hk : B ≤ (mPr (k .zero)).cost) :
    B ≤ (mPr (letV e k)).cost := by
  dsimp only [mPr, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.ReductionDsl.Comp.letC, liftPrimComp, mapComp, Comp.cost] at hk ⊢; omega

private theorem mPr_bindV_left_ge {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat}
    {c : Comp pqxdhOps pqPrimIface Γ₀ τ} {k : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀}
    (hc : B ≤ (mPr c).cost) : B ≤ (mPr (bindV c k)).cost := by
  dsimp only [mPr, bindV, liftPrimComp, mapComp, Comp.cost] at hc ⊢; omega

private theorem mPr_bindV_right_ge {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat}
    {c : Comp pqxdhOps pqPrimIface Γ₀ τ} {k : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀}
    (hk : B ≤ (mPr (k .zero)).cost) : B ≤ (mPr (bindV c k)).cost := by
  dsimp only [mPr, bindV, liftPrimComp, mapComp, Comp.cost] at hk ⊢; omega

private theorem mPr_ite_right_ge {Γ₀ : List (Ty pqSig)} {t₀ : Ty pqSig} {B : Nat}
    {b : Expr pqxdhOps Γ₀ .bool} {c d : Comp pqxdhOps pqPrimIface Γ₀ t₀} (hd : B ≤ (mPr d).cost) :
    B ≤ (mPr (.ite b c d)).cost := by
  dsimp only [mPr, liftPrimComp, mapComp, Comp.cost] at hd ⊢
  have := Nat.le_max_right (mapComp tlPrfHmac (liftPrimComp c)).cost (mapComp tlPrfHmac (liftPrimComp d)).cost; omega

private theorem mPr_caseOptV_some_ge {Γ₀ : List (Ty pqSig)} {τ t₀ : Ty pqSig} {B : Nat}
    {e : Expr pqxdhOps Γ₀ (.opt τ)} {n : Comp pqxdhOps pqPrimIface Γ₀ t₀}
    {s : Var (τ :: Γ₀) τ → Comp pqxdhOps pqPrimIface (τ :: Γ₀) t₀} (hs : B ≤ (mPr (s .zero)).cost) :
    B ≤ (mPr (caseOptV e n s)).cost := by
  dsimp only [mPr, caseOptV, liftPrimComp, mapComp, Comp.cost] at hs ⊢
  have := Nat.le_max_right (mapComp tlPrfHmac (liftPrimComp n)).cost (mapComp tlPrfHmac (liftPrimComp (s .zero))).cost; omega

private theorem mPr_hkdfRoC_cost_ge (K : Nat) {Γ₁ Δ : List (Ty pqSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    (sec : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 192)) :
    384 * K ≤ (mPr (hkdfRoC K st sec)).cost := by
  dsimp only [hkdfRoC]; refine mPr_letV_cost_ge ?_
  dsimp only [mPr, caseOptV, eFind, bytesBeq, liftPrimComp, mapComp, mapExpr,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
    Comp.cost, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]
  rw [show (192 : ℕ+).val = 192 from rfl]
  refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_right _ (max _ _))
  refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Nat.mul_comm 384 K]; exact Nat.mul_le_mul_left K (by omega)

private theorem syncRoBothC_cost_ge_local (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    7732 * bits cap ≤ (syncRoBothC (I := pqPrfHmacIface) cap roListE rootListE roBothE).cost := by
  dsimp only [syncRoBothC, Comp.cost]
  refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_left _ _); refine le_trans ?_ (Nat.le_add_right _ 1)
  rw [show 7732 * bits cap = 4420 * bits cap + 3312 * bits cap by omega]
  refine Nat.add_le_add ?_ ?_
  · dsimp only [syncRoHeadB192C, Comp.cost]
    refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.le_max_right _ _); refine le_trans ?_ (Nat.le_add_right _ 1)
    refine le_trans ?_ (Nat.le_add_left _ _); refine le_trans ?_ (Nat.le_add_right _ 1)
    rw [show 4420 * bits cap = 1108 * bits cap + 3312 * bits cap by omega]
    exact Nat.add_le_add (avlSearchB192C_cost_ge cap _ _)
      (le_trans (avlInsertAtPathC_cost_ge cap _ _ _ _) (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1))))
  · refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_right _ _)
    dsimp only [syncRoHeadPair32C, Comp.cost]
    refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.le_add_right _ 1); refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.le_max_right _ _); refine le_trans ?_ (Nat.le_add_right _ 1)
    refine le_trans ?_ (Nat.le_add_left _ _); refine le_trans ?_ (Nat.le_add_right _ 1)
    refine le_trans ?_ (Nat.le_add_left _ _); refine le_trans ?_ (Nat.le_add_right _ 1)
    exact le_trans (avlInsertAtPathC_cost_ge cap _ _ _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _))

private theorem hmOnlineArmC_costAtS_ge {S : Setup} {F : AuthKindFuels} {arg : Ty pqSig}
    (cLegBody : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy] (.prod (.prod authRespTy hmStTy) idealShadowTy))
    (x : (embedTy arg).denote) (s : HmFullStTy.denote) (qv : (authCodec S).Q.denote) {B₁ : Nat}
    (hBody : CostNoneGe B₁ (mCh cLegBody) (.cons ((s.1.1, x), s.2) .nil)) :
    B₁ + 7732 * bits F.K_cap ≤
      costAtS (shadowBindC (t := embedTy (.prod authRespTy hmStTy))
        (liftPrfHmac1 cLegBody (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))) (.cons x (.cons s (.cons qv .nil))) := by
  let ρ0 : Env [embedTy arg, HmFullStTy, (authCodec S).Q] := .cons x (.cons s (.cons qv .nil))
  let ρ2 := Env.cons s.2 (Env.cons s.1 ρ0)
  let ρPre1 : Env [embedTy arg, .prod (embedTy hmStTy) roBothAvlTy, shA, (authCodec S).Q] := .cons x (.cons s.1 (.cons s.2 (.cons qv .nil)))
  have hPre : CostNoneGe B₁ (compRename shPreRen (liftPrfHmac1 cLegBody (.pair (.pair (.fst .v1) .v0) .v2))) ρ2 :=
    cng_compRename shPreRen (ρ := ρPre1) (fun {_} v => by rcases v with _ | (_ | (_ | (_ | v))) <;> [rfl; rfl; rfl; rfl; nomatch v])
      (cng_bind_ret (.pair (.pair (.fst .v1) .v0) .v2)
        (cng_compRename dropShadow0 (ρ := .cons ((s.1.1, x), s.2) .nil) (fun {_} v => by rcases v with _ | v <;> [rfl; nomatch v]) hBody))
  dsimp only [shadowBindC]
  refine (cng_bind_ret (.fst (.var (.succ .zero))) (cng_bind_ret (.snd (.var (.succ (.succ .zero))))
    (cng_bind_none (k := .bind (.bind (.ret (.fst (.var .zero))) (compRename shPostRen
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))))
      (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))))) hPre ?_))).2
  dsimp only [Comp.cost]; rw [compRename_cost]; dsimp only [Comp.cost]
  have hSync := syncRoBothC_cost_ge_local F.K_cap (fixedRoCacheE (.fst (.snd (.snd (.v0 : Expr pqAtomicOps
    [embedTy (.prod authRespTy hmStTy), embedTy arg, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q] _)))))
    (fixedRootRoCacheE (.fst (.snd (.snd .v0)))) (.snd .v2)
  omega

private theorem cOn_ge_of_online_arm (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (cLegBody : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy] (.prod (.prod authRespTy hmStTy) idealShadowTy))
    (st : HmFullStTy.denote) (t_wit : AuthQuery S) (ht : authQueryKind t_wit = 0)
    {x : (embedTy arg).denote} {B₁ : Nat} {Δ : List (Ty pqAtomicSig)}
    {f : ∀ {a}, Var [embedTy arg, HmFullStTy, (authCodec S).Q] a → Var Δ a} {ρ' : Env Δ} {nStep : Nat}
    (hD : DispatchesToS (prfHmac1KeyKindProgH S b).handle
      (.cons st (.cons ((authCodec S).qenc t_wit) .nil) : Env [(prfHmac1KeyKindProgH S b).σ, (authCodec S).Q]) nStep
      (compRename f (shadowBindC (t := embedTy (.prod authRespTy hmStTy))
        (liftPrfHmac1 cLegBody (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC (AuthKindFuels.ofBudget S b).K_cap
            (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))) ρ')
    (hρ : ∀ {a} (v : Var [embedTy arg, HmFullStTy, (authCodec S).Q] a),
      ρ'.get (f v) = (Env.cons x (.cons st (.cons ((authCodec S).qenc t_wit) .nil))).get v)
    (hBody : CostNoneGe B₁ (mCh cLegBody) (.cons ((st.1.1, x), st.2) .nil)) :
    B₁ + 7732 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).int.cOn := by
  refine le_trans ?_ ((prfHmac1KeyKindProgH_splitCert S b).on_le st t_wit ht)
  rw [costAtS_eq_of_dispatchesToS hD]
  exact le_trans (le_trans (hmOnlineArmC_costAtS_ge cLegBody x st _ hBody)
    (le_of_eq (compRename_costAtS _ _ _ _ hρ).symm)) (Nat.le_add_right _ _)

private theorem cOn_ge_of_send (S : Setup) (b : QueryBudget) (hmOn1 : 1 ≤ authKindCounts b 0)
    (opk : Bool) (u : Fin S.N_id) (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk)) :
    384 * (AuthKindFuels.ofBudget S b).K_ro + 7732 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).int.cOn := by
  set F := AuthKindFuels.ofBudget S b
  have hKon1 : 1 ≤ F.K_on := by have := AuthKindFuels.K_on_eq_M_on S b; change F.K_on = authKindCounts b 0 at this; omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : F.K_on ≠ 0) with ⟨kOnPred, hkOnSucc⟩
  let st := hmStWithPrin u.val
  let bu0 : PreKeyBundleInput :=
    { ikB := [], spkId := 0, spkB := [], spkSig := [],
      opkB? := if opk then some (0, []) else none, pqspkId := 0, pqspkB := [], pqspkSig := [] }
  let cLegBody (bOpk : Bool) : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy sendQTy) idealShadowTy] (.prod (.prod authRespTy hmStTy) idealShadowTy) :=
    letV (.fst (.fst (.var .zero))) fun sV => letV (.snd (.fst (.var (.succ .zero)))) fun xV =>
    letV (.snd (.var (.succ (.succ .zero)))) fun shV => letV (.fst (v sV)) fun jt =>
    letV (.fst (.snd (v sV))) fun fhst => letV (.snd (.snd (v sV))) fun mst =>
    bindV (liftPrimComp (hmSendKC S F.K_on F.K_ro bOpk jt fhst mst xV shV)) fun _pre =>
    hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))
  have hBody : ∀ (bOpk : Bool) (iVal : Nat),
      let xVal : authSendQAtomicTy.denote := (u.val, (iVal, (_root_.ReductionDsl.bundleV
        { ikB := [], spkId := 0, spkB := [], spkSig := [], opkB? := if bOpk then some (0, []) else none,
          pqspkId := 0, pqspkB := [], pqspkSig := [] }, ([], []))))
      CostNoneGe (384 * F.K_ro) (mCh (cLegBody bOpk)) (.cons ((st.1.1, xVal), st.2) .nil) := fun bOpk iVal => by
    dsimp only [cLegBody]; iterate 6 refine cng_mCh_letV _ _ ?_
    refine cng_mCh_bindPrim _ _ ?_; dsimp only [hmSendKC]
    refine cng_mPr_ite_false _ _ _ (by cases bOpk <;> rfl) ?_
    refine (Nat.add_zero (384 * F.K_ro)) ▸ cng_mPr_bind_none _ _ ?_ (Nat.zero_le _)
    dsimp only [intSendPrepKC]; iterate 6 refine cng_mPr_letV _ _ ?_
    refine cng_mPr_ite_false _ _ _ rfl (cng_mPr_ite_false _ _ _ (by change (List.take F.K_on ([] : List _)).any _ = false; simp) ?_)
    have hFindU : (List.take F.K_on [(u.val, zeroVal (embedTy principalEntryTy) rfl)]).find?
        (fun e => e.1 == u.val) = some (u.val, zeroVal (embedTy principalEntryTy) rfl) := by rw [hkOnSucc]; simp
    refine cng_mPr_caseOpt_some _ _ _ hFindU (cng_mPr_letV _ _ ?_)
    refine (Nat.zero_add (384 * F.K_ro)) ▸ cng_mPr_bind_none _ _ (cng_mPr_findHonestHC S F.K_on _ _ _) ?_
    repeat first
      | exact mPr_bindV_left_ge (mPr_ite_right_ge (mPr_hkdfRoC_cost_ge F.K_ro _ _))
      | refine mPr_letV_cost_ge ?_ | refine mPr_bindV_right_ge ?_ | refine mPr_ite_right_ge ?_ | refine mPr_caseOptV_some_ge ?_
  cases opk
  · exact cOn_ge_of_online_arm S b (cLegBody false) st (.sendNoOPK u i bu0 [] []) rfl
      (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
      (fun {_} v => by rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v]) (hBody false i.val)
  · exact cOn_ge_of_online_arm S b (cLegBody true) st (.sendOPK u i bu0 [] []) rfl
      (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
      (fun {_} v => by rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v]) (hBody true i.val)

set_option linter.unusedSimpArgs false in
private theorem cOn_ge_of_recv (S : Setup) (b : QueryBudget)
    (opk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin (if opk then S.N_opk else S.N_no_opk)) :
    384 * (AuthKindFuels.ofBudget S b).K_ro + 7732 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).int.cOn := by
  set F := AuthKindFuels.ofBudget S b; let st := hmStZero
  let z32 : List UInt8 := List.replicate 32 0; have hz32 : z32.length = 32 := rfl
  let mkMsg (bOpk : Bool) (oVal : Nat) : PreKeyMsg :=
    { hdr := { ikAPk := z32, ekAPk := z32, spkId := UInt32.ofNat j.val, opkId? := if bOpk then some (UInt32.ofNat oVal) else none,
               pqspkId := UInt32.ofNat j.val, kemCt := [] }, ephAPk := z32, pqRatchetMsg := [], aeadCt := [] }
  let cLegBody (bOpk : Bool) : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy recvQTy) idealShadowTy] (.prod (.prod authRespTy hmStTy) idealShadowTy) :=
    letV (.fst (.fst (.var .zero))) fun sV => letV (.snd (.fst (.var (.succ .zero)))) fun xV =>
    letV (.snd (.var (.succ (.succ .zero)))) fun shV => letV (.fst (v sV)) fun jt =>
    letV (.fst (.snd (v sV))) fun fhst => letV (.snd (.snd (v sV))) fun mst =>
    bindV (liftPrimComp (hmRecvKC S F.K_on F.K_ro bOpk jt fhst mst xV shV)) fun _pre =>
    hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))
  have hBody : ∀ (bOpk : Bool) (oVal : Nat),
      let xVal : (embedTy recvQTy).denote := (k.val, (j.val, (oVal, _root_.SignalPqxdh.Costed.preKeyMsgV (mkMsg bOpk oVal))))
      CostNoneGe (384 * F.K_ro) (mCh (cLegBody bOpk)) (.cons ((st.1.1, xVal), st.2) .nil) := fun bOpk oVal => by
    dsimp only [cLegBody]; iterate 6 refine cng_mCh_letV _ _ ?_
    refine cng_mCh_bindPrim _ _ ?_; dsimp only [hmRecvKC]
    refine (Nat.zero_add (384 * F.K_ro)) ▸ cng_mPr_bind_none _ _ ?_ ?_
    · dsimp only [hmRecvPrepC]; iterate 5 refine cng_mPr_letV _ _ ?_
      refine cng_mPr_ite_false _ _ _ (by
        cases bOpk <;> ·
          dsimp only [mkMsg, ahsBase, ahsfHybrid, pkmHdr, pkmEphAPk, hdrSpkId, hdrPqspkId, hdrOpkId?, hdrIkAPk, hdrEkAPk,
            u32Beq, u32OfNat, optU32Eq, natEq, bytesLen, v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.step,
            embedVar, embedCtx, embedTy, recvQTy, authRecvQAtomicTy, hmStTy, idealShadowTy, shA, _root_.ReductionDsl.Ops.sum,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, mapExpr,
            Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
            Expr.eval, pqAtomicOps, atomicPureOps, AtomicPureOp.eval, _root_.SignalPqxdh.Costed.preKeyMsgV, _root_.ReductionDsl.hdrV]
          simp [hz32]; repeat (first | rfl | exact beq_self_eq_true (UInt32.ofNat oVal) | refine ⟨?_, ?_⟩)) ?_
      refine cng_mPr_ite_false _ _ _ (by cases bOpk <;> (change (List.take F.K_on ([] : List _)).any _ = false; simp)) ?_
      exact (Nat.add_zero 0) ▸ cng_mPr_bind_none _ _ (cng_mPr_koskSenderOkC S F.K_on _ _ _) (Nat.zero_le _)
    · refine mPr_caseOptV_some_ge (mPr_bindV_left_ge ?_); dsimp only [hmRecvTailKC]
      iterate 9 refine mPr_letV_cost_ge ?_
      refine mPr_bindV_left_ge ?_; dsimp only [hmSchedKC]; iterate 6 refine mPr_letV_cost_ge ?_
      refine mPr_bindV_left_ge ?_; dsimp only [hmSchedPrepKC]
      repeat first
        | exact mPr_bindV_left_ge (mPr_ite_right_ge (mPr_hkdfRoC_cost_ge F.K_ro _ _))
        | refine mPr_letV_cost_ge ?_ | refine mPr_bindV_right_ge ?_
  cases opk
  · exact cOn_ge_of_online_arm S b (cLegBody false) st (.recvNoOPK k j o (mkMsg false o.val)) rfl
      (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
      (fun {_} v => by rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v]) (hBody false o.val)
  · exact cOn_ge_of_online_arm S b (cLegBody true) st (.recvOPK k j o (mkMsg true o.val)) rfl
      (DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
       DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
      (fun {_} v => by rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v]) (hBody true o.val)

end COnBounds

/-! ### Unified Online/Send/Offline Polynomial Bounds -/

private theorem poly_on_le_target (S : Setup) (b : QueryBudget) (n qMin hAvl0 cLin : Nat)
    (hq192 : b.q_total ≤ 2 ^ 192) (hqMin : qMin ≤ b.q_total) (hmOn1 : 1 ≤ authKindCounts b 0)
    (hqBounds : (qMin = 1 ∧ hAvl0 = 6 ∧ cLin = 3869100000) ∨ (qMin = 2 ∧ hAvl0 = 8 ∧ cLin = 2900000000))
    (p : CostPoly) (hcInit : p.cInit = 0) (hcOn2 : p.cOn2 = 0)
    (hcOnBnd : p.cRo * (AuthKindFuels.ofBudget S b).K_ro + p.cAvl * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) ≤
      8800 * (canonAuthSplitNums S b).int.cOn)
    (hb0 : p.c0 + (p.cOn + p.cDh + p.cSess) ≤ 8000000000) (hbAvl : 2 * p.cAvl ≤ 68041600)
    (hbSmall : (p.c0 + hAvl0 * p.cAvl) + qMin * (p.cOn + p.cDh + p.cSess + p.cRo) ≤ 4000000000 * (qMin + 1))
    (hbLin : p.cOn + p.cDh + p.cSess + p.cRo ≤ cLin) :
    p.eval S (AuthKindFuels.ofBudget S b) b ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (8800 * (canonAuthSplitNums S b).int.cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMonEq : F.M_on = authKindCounts b 0 := rfl
  have hMonQ : F.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hMoffQ : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDhQ : min F.K_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) (AuthKindFuels.K_on_le_q_total S b)
  have hSessQ : min F.K_on S.N_sess_tot ≤ b.q_total := le_trans (Nat.min_le_left _ _) (AuthKindFuels.K_on_le_q_total S b)
  have hRoQ : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKcapEq : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
  refine le_min ?_ ?_
  · dsimp only [CostPoly.eval]; rw [hcInit, hcOn2]; simp only [Nat.zero_mul, Nat.add_zero]
    have := Nat.mul_le_mul_left p.cOn hMonQ; have := Nat.mul_le_mul_left p.cDh hDhQ
    have := Nat.mul_le_mul_left p.cSess hSessQ; have := Nat.mul_le_mul_left p.cRo hRoQ
    have hLin : (p.cOn + p.cDh + p.cSess + p.cRo) * b.q_total ≤
        qMin * (p.cOn + p.cDh + p.cSess + p.cRo) + cLin * (b.q_total - qMin) := by
      calc (p.cOn + p.cDh + p.cSess + p.cRo) * b.q_total
        _ = qMin * (p.cOn + p.cDh + p.cSess + p.cRo) + (p.cOn + p.cDh + p.cSess + p.cRo) * (b.q_total - qMin) := by
            (conv_lhs => rw [show b.q_total = qMin + (b.q_total - qMin) by omega]); ring
        _ ≤ qMin * (p.cOn + p.cDh + p.cSess + p.cRo) + cLin * (b.q_total - qMin) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hbLin) _
    have hAdd : p.cOn * b.q_total + p.cDh * b.q_total + p.cSess * b.q_total + p.cRo * b.q_total =
        (p.cOn + p.cDh + p.cSess + p.cRo) * b.q_total := by ring
    by_cases hq2 : b.q_total ≤ 2
    · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 3) (by decide) (by omega : F.K_cap < 2 ^ 3))
      rcases hqBounds with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    · by_cases hq4 : b.q_total ≤ 4
      · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 4) (by decide) (by omega : F.K_cap < 2 ^ 4))
        rcases hqBounds with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
      · by_cases hq255 : b.q_total ≤ 255
        · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 10) (by decide) (by omega : F.K_cap < 2 ^ 10))
          rcases hqBounds with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
        · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 195) (by decide) (by omega : F.K_cap < 2 ^ 195))
          rcases hqBounds with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  · dsimp only [CostPoly.eval]; rw [hcInit, hcOn2]; simp only [Nat.zero_mul, Nat.add_zero]
    unfold avlHeightCap; rw [← hMonEq, ← hKon]
    have hKon1 : 1 ≤ F.K_on := by omega
    have := Nat.mul_le_mul_left p.cDh (Nat.min_le_left F.K_on S.N_dh)
    have := Nat.mul_le_mul_left p.cSess (Nat.min_le_left F.K_on S.N_sess_tot)
    have hKonLin : p.c0 + p.cOn * F.K_on + p.cDh * F.K_on + p.cSess * F.K_on ≤ 8000000000 + cLin * (F.K_on - 1) := by
      calc p.c0 + p.cOn * F.K_on + p.cDh * F.K_on + p.cSess * F.K_on
        _ = (p.c0 + (p.cOn + p.cDh + p.cSess)) + (p.cOn + p.cDh + p.cSess) * (F.K_on - 1) := by
            (conv_lhs => rw [show F.K_on = 1 + (F.K_on - 1) by omega]); ring
        _ ≤ 8000000000 + cLin * (F.K_on - 1) := Nat.add_le_add hb0 (Nat.mul_le_mul_right _ (by omega))
    rcases hqBounds with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private theorem offline_poly_le_target (S : Setup) (b : QueryBudget) (n : Nat) (p : CostPoly)
    (hcOn : p.cOn = 0) (hcDh : p.cDh = 0) (hcSess : p.cSess = 0)
    (hcRo : p.cRo = 0) (hcInit : p.cInit = 0) (hcOn2 : p.cOn2 = 0)
    (hb : p.c0 + 2 * p.cAvl ≤ 417500000 ∧ 2 * p.cAvl ≤ 44200000 ∧ p.c0 + 400 * p.cAvl ≤ 8000000000) :
    p.eval S (AuthKindFuels.ofBudget S b) b ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000) := by
  apply xStep_off_of_bits_K_cap S b n
  set F := AuthKindFuels.ofBudget S b
  dsimp only [CostPoly.eval]; rw [hcOn, hcDh, hcSess, hcRo, hcInit, hcOn2]; simp only [Nat.zero_mul, Nat.add_zero]
  unfold avlHeightCap
  have hbPos : 1 ≤ bits F.K_cap := Nat.succ_pos _
  have := Nat.mul_le_mul_right (bits F.K_cap - 1) hb.2.1
  have : p.cAvl * (2 * bits F.K_cap) = 2 * p.cAvl + 2 * p.cAvl * (bits F.K_cap - 1) := by
    (conv_lhs => rw [show bits F.K_cap = 1 + (bits F.K_cap - 1) by omega]); ring
  omega

/-! ### `c0 = 0` Short-Circuit `exactX` on `send*` Arms -/

section PseHelpers

private abbrev trC (w : Nat) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) : Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) Γ t :=
  reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)

@[local irreducible] private def trLeg2 (w : Nat) (hw0 : 0 < w)
    {Γ₀ : List (Ty pqSig)} {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t₀ : Ty pqSig}
    (ξ₁ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (ξ₂ : ∀ {a}, Var (embedCtx Γ₀) a → Var Δ₁ a)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₀ t₀) :
    Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) Δ₂ (embedTy t₀) :=
  trC w hw0 (compRename ξ₁ (compRename ξ₂ (mapComp tlPrfHmac c)))

private def PureSitesExact {w : Nat} (hw0 : 0 < w)
    [BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote)]
    [BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q)]
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) Γ t) (ρ : Env Γ) (P : t.denote → Prop) (B : Nat) : Prop :=
  (∃ val, P val ∧ wireEval cm ρ = pure val) ∧
  (SitesOK (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) hmWorstAns
      (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cwStep e') cm ρ →
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) cm ρ ≤ B)

private theorem liftRen_get {Γ Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (h : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) (x : u.denote) :
    ∀ {a} (v : Var (u :: Γ) a), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => h v

private theorem opCharge2_eq {Γ₀ : List (Ty pqSig)} {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t₀ : Ty pqSig}
    (ξ₁ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (ξ₂ : ∀ {a}, Var (embedCtx Γ₀) a → Var Δ₁ a) (e : Expr pqxdhOps Γ₀ t₀) :
    opCharge cwStep (exprRename ξ₁ (exprRename ξ₂ (mapExpr e))) = opCharge cwStep (mapExpr e) := by
  rw [opCharge_exprRename, opCharge_exprRename]

variable {w : Nat} (hw0 : 0 < w)
  [BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote)]
  [BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q)]
  {Γ₀ : List (Ty pqSig)} {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {t₀ : Ty pqSig}
  (ξ₁ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (ξ₂ : ∀ {a}, Var (embedCtx Γ₀) a → Var Δ₁ a)

private theorem pse_ret (ρ₀ : Env (embedCtx Γ₀)) (ρ₁ : Env Δ₁) (ρ₂ : Env Δ₂)
    (h₁ : ∀ {a} (v : Var Δ₁ a), ρ₂.get (ξ₁ v) = ρ₁.get v)
    (h₂ : ∀ {a} (v : Var (embedCtx Γ₀) a), ρ₁.get (ξ₂ v) = ρ₀.get v)
    (e : Expr pqxdhOps Γ₀ t₀) {P : (embedTy t₀).denote → Prop} {B : Nat}
    (hB : opCharge cwStep (mapExpr e) ≤ B) (hP : P ((mapExpr e).eval ρ₀)) :
    PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ (.ret e)) ρ₂ P B := by
  rw [show trLeg2 w hw0 ξ₁ ξ₂ (.ret e) = .ret (exprRename ξ₁ (exprRename ξ₂ (mapExpr e))) from by unfold trLeg2; rfl]
  exact ⟨⟨(mapExpr e).eval ρ₀, hP, by dsimp only [wireEval]; rw [(exprRename_eval _ ξ₁ ρ₁ ρ₂ h₁).trans (exprRename_eval _ ξ₂ ρ₀ ρ₁ h₂)]⟩,
    fun hS => le_trans hS ((opCharge2_eq ξ₁ ξ₂ e).trans_le hB)⟩

private theorem pse_ite (ρ₂ : Env Δ₂) (b : Expr pqxdhOps Γ₀ .bool)
    (c d : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₀ t₀)
    {P : (embedTy t₀).denote → Prop} {B₀ B₁ : Nat} (hb : opCharge cwStep (mapExpr b) ≤ B₀)
    (hc : PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ c) ρ₂ P B₁)
    (hd : PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ d) ρ₂ P B₁) :
    PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ (.ite b c d)) ρ₂ P (B₀ + B₁) := by
  rw [show trLeg2 w hw0 ξ₁ ξ₂ (.ite b c d) = .ite (exprRename ξ₁ (exprRename ξ₂ (mapExpr b))) (trLeg2 w hw0 ξ₁ ξ₂ c) (trLeg2 w hw0 ξ₁ ξ₂ d) from by unfold trLeg2; rfl]
  have hChg := (opCharge2_eq ξ₁ ξ₂ b).trans_le hb
  refine ⟨by dsimp only [wireEval]; split <;> [exact hc.1; exact hd.1], fun ⟨hbS, hcS, hdS⟩ => ?_⟩
  dsimp only [exactX]; split
  · next ht => exact Nat.add_le_add (le_trans hbS hChg) (hc.2 (hcS ht))
  · next hf => exact Nat.add_le_add (le_trans hbS hChg) (hd.2 (hdS (by simpa using hf)))

private theorem pse_caseOpt_none {τ : Ty pqSig} (ρ₀ : Env (embedCtx Γ₀)) (ρ₁ : Env Δ₁) (ρ₂ : Env Δ₂)
    (h₁ : ∀ {a} (v : Var Δ₁ a), ρ₂.get (ξ₁ v) = ρ₁.get v)
    (h₂ : ∀ {a} (v : Var (embedCtx Γ₀) a), ρ₁.get (ξ₂ v) = ρ₀.get v)
    (e : Expr pqxdhOps Γ₀ (.opt τ)) (kn : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₀ t₀)
    (ks : Var (τ :: Γ₀) τ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ :: Γ₀) t₀)
    {P : (embedTy t₀).denote → Prop} {B : Nat} (he : noOpsLegE e = true) (hNone : (mapExpr e).eval ρ₀ = none)
    (hn : PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ kn) ρ₂ P B) :
    PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ (caseOptV e kn ks)) ρ₂ P B := by
  rw [show trLeg2 w hw0 ξ₁ ξ₂ (caseOptV e kn ks) = .caseOpt (exprRename ξ₁ (exprRename ξ₂ (mapExpr e)))
    (trLeg2 w hw0 ξ₁ ξ₂ kn) (trLeg2 w hw0 (Γ₀ := τ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (ks .zero)) from by unfold trLeg2; rfl]
  have hEval := ((exprRename_eval _ ξ₁ ρ₁ ρ₂ h₁).trans (exprRename_eval _ ξ₂ ρ₀ ρ₁ h₂)).trans hNone
  have hChg := (opCharge2_eq ξ₁ ξ₂ e).trans (opCharge_mapExpr_zero_of_noOpsLegE cwStep e he)
  refine ⟨by dsimp only [wireEval]; rw [hEval]; exact hn.1, fun ⟨heS, hns⟩ => ?_⟩
  dsimp only [exactX]; simp only [hEval, Option.elim] at hns ⊢
  rw [Nat.eq_zero_of_le_zero (le_trans heS (le_of_eq hChg)), Nat.zero_add]; exact hn.2 hns

private theorem pse_caseSum_inl {τ₁ τ₂ : Ty pqSig} (ρ₀ : Env (embedCtx Γ₀)) (ρ₁ : Env Δ₁) (ρ₂ : Env Δ₂)
    (h₁ : ∀ {a} (v : Var Δ₁ a), ρ₂.get (ξ₁ v) = ρ₁.get v)
    (h₂ : ∀ {a} (v : Var (embedCtx Γ₀) a), ρ₁.get (ξ₂ v) = ρ₀.get v)
    (e : Expr pqxdhOps Γ₀ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ₁ :: Γ₀) t₀)
    (kr : Var (τ₂ :: Γ₀) τ₂ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ₂ :: Γ₀) t₀)
    {P : (embedTy t₀).denote → Prop} {B : Nat} {aVal : (embedTy τ₁).denote}
    (he : noOpsLegE e = true) (hInl : (mapExpr e).eval ρ₀ = .inl aVal)
    (hl : ∀ (_ : ∀ {a} (v : Var (embedTy τ₁ :: Δ₁) a), (Env.cons aVal ρ₂).get (liftRen ξ₁ v) = (Env.cons aVal ρ₁).get v)
        (_ : ∀ {a} (v : Var (embedCtx (τ₁ :: Γ₀)) a), (Env.cons aVal ρ₁).get (liftRen ξ₂ v) = (Env.cons aVal ρ₀).get v),
      PureSitesExact hw0 (trLeg2 w hw0 (Γ₀ := τ₁ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (kl .zero)) (.cons aVal ρ₂) P B) :
    PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ (caseSumV e kl kr)) ρ₂ P B := by
  rw [show trLeg2 w hw0 ξ₁ ξ₂ (caseSumV e kl kr) = .caseSum (exprRename ξ₁ (exprRename ξ₂ (mapExpr e)))
    (trLeg2 w hw0 (Γ₀ := τ₁ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (kl .zero))
    (trLeg2 w hw0 (Γ₀ := τ₂ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (kr .zero)) from by unfold trLeg2; rfl]
  have hEval := ((exprRename_eval _ ξ₁ ρ₁ ρ₂ h₁).trans (exprRename_eval _ ξ₂ ρ₀ ρ₁ h₂)).trans hInl
  have hChg := (opCharge2_eq ξ₁ ξ₂ e).trans (opCharge_mapExpr_zero_of_noOpsLegE cwStep e he)
  obtain ⟨hWE, hSE⟩ := hl (liftRen_get ξ₁ ρ₁ ρ₂ h₁ aVal) (liftRen_get ξ₂ ρ₀ ρ₁ h₂ aVal)
  refine ⟨by dsimp only [wireEval]; rw [hEval]; exact hWE, fun ⟨heS, hlr⟩ => ?_⟩
  dsimp only [exactX]; simp only [hEval, Sum.elim] at hlr ⊢
  rw [Nat.eq_zero_of_le_zero (le_trans heS (le_of_eq hChg)), Nat.zero_add]; exact hSE hlr

private theorem pse_bindV {τ : Ty pqSig} (ρ₀ : Env (embedCtx Γ₀)) (ρ₁ : Env Δ₁) (ρ₂ : Env Δ₂)
    (h₁ : ∀ {a} (v : Var Δ₁ a), ρ₂.get (ξ₁ v) = ρ₁.get v)
    (h₂ : ∀ {a} (v : Var (embedCtx Γ₀) a), ρ₁.get (ξ₂ v) = ρ₀.get v)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₀ τ)
    (k : Var (τ :: Γ₀) τ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ :: Γ₀) t₀)
    {Q : (embedTy τ).denote → Prop} {P : (embedTy t₀).denote → Prop} {B₁ B₂ : Nat}
    (hc : PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ c) ρ₂ Q B₁)
    (hk : ∀ val, Q val →
      ∀ (_ : ∀ {a} (v : Var (embedTy τ :: Δ₁) a), (Env.cons val ρ₂).get (liftRen ξ₁ v) = (Env.cons val ρ₁).get v)
        (_ : ∀ {a} (v : Var (embedCtx (τ :: Γ₀)) a), (Env.cons val ρ₁).get (liftRen ξ₂ v) = (Env.cons val ρ₀).get v),
      PureSitesExact hw0 (trLeg2 w hw0 (Γ₀ := τ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (k .zero)) (.cons val ρ₂) P B₂) :
    PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ (bindV c k)) ρ₂ P (B₁ + B₂) := by
  rw [show trLeg2 w hw0 ξ₁ ξ₂ (bindV c k) = .bind (trLeg2 w hw0 ξ₁ ξ₂ c)
    (trLeg2 w hw0 (Γ₀ := τ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (k .zero)) from by unfold trLeg2; rfl]
  obtain ⟨⟨vMid, hQ, hWEc⟩, hSEc⟩ := hc
  obtain ⟨⟨vOut, hP, hWEk⟩, hSEk⟩ := hk vMid hQ (liftRen_get ξ₁ ρ₁ ρ₂ h₁ vMid) (liftRen_get ξ₂ ρ₀ ρ₁ h₂ vMid)
  refine ⟨⟨vOut, hP, by dsimp only [wireEval]; rw [hWEc, pure_bind]; exact hWEk⟩, fun ⟨hcS, hkS⟩ => ?_⟩
  refine Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_le _ _ _
    (trLeg2 w hw0 ξ₁ ξ₂ c) _ ρ₂ (hSEc hcS) fun x hx => ?_
  change x ∈ gsupp _ _ (wireEval (trLeg2 w hw0 ξ₁ ξ₂ c) ρ₂) at hx
  have hxEq : x = vMid := by rw [hWEc] at hx; simpa [gsupp] using hx
  subst hxEq; exact hSEk (hkS x (by change x ∈ gsupp _ _ (wireEval (trLeg2 w hw0 ξ₁ ξ₂ c) ρ₂); rw [hWEc]; simp [gsupp]))

private theorem pse_letV {τ : Ty pqSig} (ρ₀ : Env (embedCtx Γ₀)) (ρ₁ : Env Δ₁) (ρ₂ : Env Δ₂)
    (h₁ : ∀ {a} (v : Var Δ₁ a), ρ₂.get (ξ₁ v) = ρ₁.get v)
    (h₂ : ∀ {a} (v : Var (embedCtx Γ₀) a), ρ₁.get (ξ₂ v) = ρ₀.get v)
    (e : Expr pqxdhOps Γ₀ τ) (k : Var (τ :: Γ₀) τ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (τ :: Γ₀) t₀)
    {P : (embedTy t₀).denote → Prop} {B : Nat} {val : (embedTy τ).denote}
    (he : noOpsLegE e = true) (hVal : (mapExpr e).eval ρ₀ = val)
    (hk : ∀ (_ : ∀ {a} (v : Var (embedTy τ :: Δ₁) a), (Env.cons val ρ₂).get (liftRen ξ₁ v) = (Env.cons val ρ₁).get v)
        (_ : ∀ {a} (v : Var (embedCtx (τ :: Γ₀)) a), (Env.cons val ρ₁).get (liftRen ξ₂ v) = (Env.cons val ρ₀).get v),
      PureSitesExact hw0 (trLeg2 w hw0 (Γ₀ := τ :: Γ₀) (liftRen ξ₁) (liftRen ξ₂) (k .zero)) (.cons val ρ₂) P B) :
    PureSitesExact hw0 (trLeg2 w hw0 ξ₁ ξ₂ (letV e k)) ρ₂ P B := by
  rw [show trLeg2 w hw0 ξ₁ ξ₂ (letV e k) = trLeg2 w hw0 ξ₁ ξ₂ (bindV (.ret e) k) from by unfold trLeg2; rfl]
  exact (Nat.zero_add B) ▸ pse_bindV hw0 ξ₁ ξ₂ ρ₀ ρ₁ ρ₂ h₁ h₂ (.ret e) k (Q := fun v => v = val) (B₁ := 0) (B₂ := B)
    (pse_ret hw0 ξ₁ ξ₂ ρ₀ ρ₁ ρ₂ h₁ h₂ e (le_of_eq (opCharge_mapExpr_zero_of_noOpsLegE cwStep e he)) hVal)
    (fun v' hv' h₁' h₂' => by subst hv'; exact hk h₁' h₂')

end PseHelpers

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
private theorem exactX_shadowBind_online_le {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hq1 : b.q_total ≤ 1)
    (s : HmFullStTy.denote) (x : authSendQAtomicTy.denote) (qv : (authCodec S).Q.denote)
    (cLegBody : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy sendQTy) idealShadowTy] (.prod (.prod authRespTy hmStTy) idealShadowTy))
    (postRaw : Comp pqAtomicOps pqPrfHmacIface
      [embedTy (.prod authRespTy hmStTy), authSendQAtomicTy, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)))
    (hExPost : queriesInExactB (compRename shPostRen postRaw :
      Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authRespTy hmStTy), embedTy (.prod (.prod authRespTy hmStTy) idealShadowTy),
        shA, .prod (embedTy hmStTy) roBothAvlTy, authSendQAtomicTy, HmFullStTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))) = true)
    (hCompPost : compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (compRename shPostRen postRaw : Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authRespTy hmStTy),
        embedTy (.prod (.prod authRespTy hmStTy) idealShadowTy), shA, .prod (embedTy hmStTy) roBothAvlTy,
        authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))) ≤
      pSyncAvl.eval S (AuthKindFuels.ofBudget S b) b)
    {R1 : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}, Expr pqAtomicOps Γ' t' → Env Γ' → Prop}
    {Q1 : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    (hR : ∀ {Γ' t'} (e : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'), R1 e ρ' → exprExtra (pqAuthEMF w) e ρ' ≤ opCharge cwStep e)
    (hQ : ∀ g a, Q1 g a → QueryArgOK Bfix_max Bmk_max W0_max Bad_worst B0_worst g a)
    (hBodyPSE :
      letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
      let ρ2 : Env [shA, .prod (embedTy hmStTy) roBothAvlTy, authSendQAtomicTy, HmFullStTy, (authCodec S).Q] :=
        .cons s.2 (.cons s.1 (.cons x (.cons s (.cons qv .nil))))
      PureSitesExact hw0 (trLeg2 w hw0 (Γ₀ := [.prod (.prod hmStTy sendQTy) idealShadowTy]) (liftRen shPreRen) dropShadow0 cLegBody)
        (.cons (((s.1.1, x), s.2) : (embedTy (.prod (.prod hmStTy sendQTy) idealShadowTy)).denote) ρ2) (fun _ => True) 26) :
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let armRaw := shadowBindC (t := embedTy (.prod authRespTy hmStTy)) (liftPrfHmac1 cLegBody (.pair (.pair (.fst .v1) .v0) .v2)) postRaw
    SitesOK hmWorstAns R1 (canonPrfHmacC tightWidths armRaw) (.cons x (.cons s (.cons qv .nil))) →
    compQFitAll hmWorstAns Q1 (canonPrfHmacC tightWidths armRaw) (.cons x (.cons s (.cons qv .nil))) →
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths armRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ 4000000000 := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  letI : BitCodec (Σ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag, ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag, ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote),
    (wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))).Range q) := ‹_›
  intro armRaw hSites hQFit
  let F := AuthKindFuels.ofBudget S b; let f := pqBaseSampFn w hw0
  let ρ0 : Env [authSendQAtomicTy, HmFullStTy, (authCodec S).Q] := .cons x (.cons s (.cons qv .nil))
  let ρ1 : Env [.prod (embedTy hmStTy) roBothAvlTy, authSendQAtomicTy, HmFullStTy, (authCodec S).Q] := .cons s.1 ρ0
  let ρ2 : Env [shA, .prod (embedTy hmStTy) roBothAvlTy, authSendQAtomicTy, HmFullStTy, (authCodec S).Q] := .cons s.2 ρ1
  let valArg : (embedTy (.prod (.prod hmStTy sendQTy) idealShadowTy)).denote := ((s.1.1, x), s.2)
  let argPreE : Expr pqAtomicOps [authSendQAtomicTy, .prod (embedTy hmStTy) roBothAvlTy, shA, (authCodec S).Q]
    (embedTy (.prod (.prod hmStTy sendQTy) idealShadowTy)) := .pair (.pair (.fst .v1) .v0) .v2
  obtain ⟨⟨vPre, -, hWEBody⟩, hSEBody⟩ := hBodyPSE; unfold trLeg2 at hWEBody hSEBody
  have hS_re := sitesOK_reSampC_mono f (pqBaseSampFn_deq w hw0) hmWorstAns hR _ ρ0 hSites
  dsimp only [armRaw, shadowBindC, canonPrfHmacC, mapQueryComp, reSampC] at hS_re ⊢
  obtain ⟨he1, hk1⟩ := hS_re
  obtain ⟨he2, hk2⟩ := hk1 s.1 ((mem_gsupp_pure_iff (I := reSampI pqPrfHmacIface f) hmWorstAns).mpr rfl)
  obtain ⟨⟨hSArg, hkBody⟩, hk3⟩ := hk2 s.2 ((mem_gsupp_pure_iff (I := reSampI pqPrfHmacIface f) hmWorstAns).mpr rfl)
  have hArgEval : (exprRename shPreRen argPreE).eval ρ2 = valArg := rfl
  have hWEPre : wireEval (reSampC f (mapQueryComp (canonPrfHmacQuery tightWidths) (compRename shPreRen (liftPrfHmac1 cLegBody argPreE)))) ρ2 = pure vPre := by
    change (pure ((exprRename shPreRen argPreE).eval ρ2) >>= fun z =>
      wireEval (trC w hw0 (compRename (liftRen shPreRen) (compRename dropShadow0 (mapComp tlPrfHmac cLegBody)))) (.cons z ρ2)) = pure vPre
    rw [pure_bind, hArgEval]; exact hWEBody
  have hXPre : exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (reSampC f (mapQueryComp (canonPrfHmacQuery tightWidths) (compRename shPreRen (liftPrfHmac1 cLegBody argPreE)))) ρ2 ≤ 26 := by
    change exactX _ _ _ (.bind (.ret (exprRename shPreRen argPreE))
      (trC w hw0 (compRename (liftRen shPreRen) (compRename dropShadow0 (mapComp tlPrfHmac cLegBody))))) ρ2 ≤ 26
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_ret, hArgEval,
      Nat.eq_zero_of_le_zero (le_trans hSArg (by rw [opCharge_exprRename]; rfl)), Nat.zero_add]
    exact hSEBody (hkBody valArg ((mem_gsupp_pure_iff (I := reSampI pqPrfHmacIface f) hmWorstAns).mpr hArgEval.symm))
  dsimp only [armRaw, shadowBindC, canonPrfHmacC, mapQueryComp] at hSites hQFit
  have hvPreRaw : vPre ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (mapQueryComp (canonPrfHmacQuery tightWidths) (compRename shPreRen (liftPrfHmac1 cLegBody argPreE))) ρ2) := by
    rw [← gsupp_reSampC_eq_of_deq f (pqBaseSampFn_deq w hw0) hmWorstAns _ ρ2, hWEPre]
    exact (mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl
  let postRenRaw : Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authRespTy hmStTy),
    embedTy (.prod (.prod authRespTy hmStTy) idealShadowTy), shA, .prod (embedTy hmStTy) roBothAvlTy,
    authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
    compRename shPostRen postRaw
  have hXPost : exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (reSampC f (canonPrfHmacC tightWidths postRenRaw)) (.cons vPre.1 (.cons vPre ρ2)) ≤ 300000000 :=
    (exactX_canon_le_poly (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hw192 cwStep (fun _ _ => le_rfl) S b
      postRenRaw (.cons vPre.1 (.cons vPre ρ2)) pSyncAvl hR hQ hCompPost hExPost
      (((hSites.2 s.1 ((mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl)).2 s.2
        ((mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl)).2 vPre hvPreRaw |>.1.2 vPre.1
        ((mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl))
      (((hQFit.2 s.1 ((mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl)).2 s.2
        ((mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl)).2 vPre hvPreRaw |>.1.2 vPre.1
        ((mem_gsupp_pure_iff (I := pqPrfHmacIface) hmWorstAns).mpr rfl))).trans (pSyncAvl_eval_le_of_q1 S b hq1)
  have hevP : ∀ {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (v : Var Γ (.prod a b)) (ρ : Env Γ),
      (Expr.fst (O := pqAtomicOps) (.var v)).eval ρ = (ρ.get v).1 ∧ (Expr.snd (O := pqAtomicOps) (.var v)).eval ρ = (ρ.get v).2 := fun _ _ => ⟨rfl, rfl⟩
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_ret, (hevP _ _).1, show ρ0.get (.succ .zero) = s from rfl,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_ret, (hevP _ _).2, show ρ1.get (.succ (.succ .zero)) = s from rfl,
    Nat.eq_zero_of_le_zero (le_trans he1 le_rfl), Nat.eq_zero_of_le_zero (le_trans he2 le_rfl), Nat.zero_add, Nat.zero_add]
  refine le_trans (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_le _ _ _ _ _ ρ2 hXPre (B₂ := 300000000) fun z hz => ?_) (by decide)
  have hzEq : z = vPre := by rw [hWEPre] at hz; simpa [gsupp] using hz
  subst hzEq; have hS3 := hk3 z hz
  refine le_trans (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_le _ _ _ _ _ (.cons z ρ2) (B₁ := 300000000) (B₂ := 0) ?_
    fun out hout => Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (le_trans (hS3.2 out hout) le_rfl))) (by decide)
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_bind_ret, (hevP _ _).1, show (Env.cons z ρ2).get .zero = z from rfl,
    Nat.eq_zero_of_le_zero (le_trans hS3.1.1 le_rfl), Nat.zero_add]
  exact hXPost

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
private theorem exactX_hmSend_c0_zero {S : Setup} {b : QueryBudget} {w q_cap c1 : ℕ}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hq1 : b.q_total ≤ 1)
    (s : HmFullStTy.denote) (hRch : HmReach2 S b q_cap 0 c1 s) (opk : Bool)
    (x : authSendQAtomicTy.denote) (qv : (authCodec S).Q.denote)
    {R1 : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}, Expr pqAtomicOps Γ' t' → Env Γ' → Prop}
    {Q1 : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    (hR : ∀ {Γ' t'} (e : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'), R1 e ρ' → exprExtra (pqAuthEMF w) e ρ' ≤ opCharge cwStep e)
    (hQ : ∀ g a, Q1 g a → QueryArgOK Bfix_max Bmk_max W0_max Bad_worst B0_worst g a) :
    letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
    letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
    let cArm := hmOnlineArmC S (AuthKindFuels.ofBudget S b)
      (fun jt fhst mst xa sh => hmSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk jt fhst mst xa sh)
    SitesOK hmWorstAns R1 (canonPrfHmacC tightWidths cArm) (.cons x (.cons s (.cons qv .nil))) →
    compQFitAll hmWorstAns Q1 (canonPrfHmacC tightWidths cArm) (.cons x (.cons s (.cons qv .nil))) →
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cArm)) (.cons x (.cons s (.cons qv .nil))) ≤ 4000000000 := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  intro cArm hSites hQFit
  have hPrinNil : s.1.1.2.1.1.1.2.2.1 = [] := by
    have hlen := hRch.1.1.2.1.1.1.2.2.1.2.1; dsimp only [Lin10.eval, hmBaseParams] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  let F := AuthKindFuels.ofBudget S b
  let ρ2 : Env [shA, .prod (embedTy hmStTy) roBothAvlTy, authSendQAtomicTy, HmFullStTy, (authCodec S).Q] :=
    .cons s.2 (.cons s.1 (.cons x (.cons s (.cons qv .nil))))
  let ρPre1 : Env [authSendQAtomicTy, .prod (embedTy hmStTy) roBothAvlTy, shA, (authCodec S).Q] :=
    .cons x (.cons s.1 (.cons s.2 (.cons qv .nil)))
  let valArg : (embedTy (.prod (.prod hmStTy sendQTy) idealShadowTy)).denote := ((s.1.1, x), s.2)
  let ρLeg0 : Env (embedCtx [.prod (.prod hmStTy sendQTy) idealShadowTy]) := .cons valArg .nil
  let cLegBody : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy sendQTy) idealShadowTy] (.prod (.prod authRespTy hmStTy) idealShadowTy) :=
    letV (.fst (.fst (.var .zero))) fun sV => letV (.snd (.fst (.var (.succ .zero)))) fun xV =>
    letV (.snd (.var (.succ (.succ .zero)))) fun shV => letV (.fst (v sV)) fun jt =>
    letV (.fst (.snd (v sV))) fun fhst => letV (.snd (.snd (v sV))) fun mst =>
    bindV (liftPrimComp (hmSendKC S F.K_on F.K_ro opk jt fhst mst xV shV)) fun _pre =>
    hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero (.succ (.succ (.succ (.succ .zero))))
  have hBodyPSE : PureSitesExact hw0
      (trLeg2 w hw0 (Γ₀ := [.prod (.prod hmStTy sendQTy) idealShadowTy]) (liftRen shPreRen) dropShadow0 cLegBody)
      (.cons valArg ρ2) (fun _ => True) 26 := by
    refine pse_letV hw0 _ _ ρLeg0 (.cons valArg ρPre1) (.cons valArg ρ2)
      (liftRen_get shPreRen ρPre1 ρ2 (fun {_} v => by rcases v with _ | (_ | (_ | (_ | v))) <;> [rfl; rfl; rfl; rfl; nomatch v]) valArg)
      (fun {_} v => by rcases v with _ | v <;> [rfl; nomatch v]) _ _ (val := s.1.1) rfl rfl fun h1_1 h2_1 =>
      pse_letV hw0 _ _ _ _ _ h1_1 h2_1 _ _ (val := x) rfl rfl fun h1_2 h2_2 =>
      pse_letV hw0 _ _ _ _ _ h1_2 h2_2 _ _ (val := s.2) rfl rfl fun h1_3 h2_3 =>
      pse_letV hw0 _ _ _ _ _ h1_3 h2_3 _ _ (val := s.1.1.1) rfl rfl fun h1_4 h2_4 =>
      pse_letV hw0 _ _ _ _ _ h1_4 h2_4 _ _ (val := s.1.1.2.1) rfl rfl fun h1_5 h2_5 =>
      pse_letV hw0 _ _ _ _ _ h1_5 h2_5 _ _ (val := s.1.1.2.2) rfl rfl fun h1_6 h2_6 =>
      pse_bindV hw0 (τ := .sum _ _) _ _ _ _ _ h1_6 h2_6 _ _ (Q := fun v0 => ∃ r, v0 = Sum.inl r) (B₁ := 26) (B₂ := 0) ?_ ?_
    · have hLBind : ∀ {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle} {Γ₀ τ₁ τ₂} (m : Comp pqxdhOps pqPrimIface Γ₀ τ₁)
          (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ₀) τ₂),
          liftPrimComp (C := C) (bindV m k) = bindV (liftPrimComp m) (fun z => liftPrimComp (k z)) := fun _ _ => rfl
      have hLLet : ∀ {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle} {Γ₀ τ₁ τ₂} (e : Expr pqxdhOps Γ₀ τ₁)
          (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ₀) τ₂),
          liftPrimComp (C := C) (letV e k) = letV e (fun z => liftPrimComp (k z)) := fun _ _ => rfl
      have hLIte : ∀ {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle} {Γ₀ τ} (bE : Expr pqxdhOps Γ₀ .bool)
          (c1 c2 : Comp pqxdhOps pqPrimIface Γ₀ τ),
          liftPrimComp (C := C) (.ite bE c1 c2) = .ite bE (liftPrimComp c1) (liftPrimComp c2) := fun _ _ _ => rfl
      have hLOpt : ∀ {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle} {Γ₀ τ₁ τ₂} (e : Expr pqxdhOps Γ₀ (.opt τ₁))
          (kn : Comp pqxdhOps pqPrimIface Γ₀ τ₂) (ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ₀) τ₂),
          liftPrimComp (C := C) (caseOptV e kn ks) = caseOptV e (liftPrimComp kn) (fun z => liftPrimComp (ks z)) := fun _ _ _ => rfl
      have hLRet : ∀ {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle} {Γ₀ τ} (e : Expr pqxdhOps Γ₀ τ),
          liftPrimComp (C := C) (.ret e) = .ret e := fun _ => rfl
      dsimp only [hmSendKC]; rw [hLIte, hLRet]
      refine pse_ite hw0 _ _ _ (B₀ := 0) (B₁ := 26) _ _ _ (le_of_eq (opCharge_mapExpr_zero_of_noOpsLegE cwStep _ (by cases opk <;> rfl)))
        (pse_ret hw0 _ _ _ _ _ h1_6 h2_6 _ ((opCharge_mapExpr_zero_of_noOpsLegE cwStep _ rfl).trans_le (Nat.zero_le 26)) ⟨_, rfl⟩) ?_
      rw [hLBind]
      refine pse_bindV hw0 (τ := .opt _) _ _ _ _ _ h1_6 h2_6 _ _ (Q := fun p => p = none) (B₁ := 26) (B₂ := 0) ?_ ?_
      · dsimp only [intSendPrepKC]
        rw [hLLet]; refine pse_letV hw0 _ _ _ _ _ h1_6 h2_6 _ _ (val := s.1.1.2.1.1) rfl rfl fun g1_1 g2_1 => ?_
        rw [hLLet]; refine pse_letV hw0 _ _ _ _ _ g1_1 g2_1 _ _ (val := s.1.1.2.1.1.1) rfl rfl fun g1_2 g2_2 => ?_
        rw [hLLet]; refine pse_letV hw0 _ _ _ _ _ g1_2 g2_2 _ _ (val := x.2.2.1) rfl rfl fun g1_3 g2_3 => ?_
        rw [hLLet]; refine pse_letV hw0 _ _ _ _ _ g1_3 g2_3 _ _ (val := x.2.2.2.1) rfl rfl fun g1_4 g2_4 => ?_
        rw [hLLet]; refine pse_letV hw0 _ _ _ _ _ g1_4 g2_4 _ _ (val := x.2.2.2.2) rfl rfl fun g1_5 g2_5 => ?_
        rw [hLLet]; refine pse_letV hw0 _ _ _ _ _ g1_5 g2_5 _ _
          (val := if opk then Sum.inl (x.1, x.2.1) else Sum.inr (Sum.inl (x.1, x.2.1)))
          (by cases opk <;> rfl) (by cases opk <;> rfl) fun g1_6 g2_6 => ?_
        have hCond1 : ∀ {Δ : List (Ty pqSig)} (e1 e2 : Var Δ (_root_.SignalPqxdh.LegacyCosted.B authMaxMsgLen)),
            opCharge cwStep (mapExpr (.not (natEq (bytesLen authMaxMsgLen (.var e1)) (bytesLen authMaxMsgLen (.var e2))))) ≤ 26 := by
          intro Δ e1 e2; dsimp only [natEq, bytesLen, mapExpr, Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr,
            Computational.Proofs.SignalPqxdh.AtomicLift.aop, opCharge, cwStep, cwTightB]; omega
        rw [hLIte, hLRet]
        refine pse_ite hw0 _ _ _ (B₀ := 26) (B₁ := 0) _ _ _ (hCond1 _ _) (pse_ret hw0 _ _ _ _ _ g1_6 g2_6 _ le_rfl rfl) ?_
        rw [hLIte, hLRet]
        refine pse_ite hw0 _ _ _ (B₀ := 0) (B₁ := 0) _ _ _ (le_of_eq (opCharge_mapExpr_zero_of_noOpsLegE cwStep _ rfl))
          (pse_ret hw0 _ _ _ _ _ g1_6 g2_6 _ le_rfl rfl) ?_
        rw [hLOpt, hLRet]
        exact pse_caseOpt_none hw0 _ _ _ _ _ g1_6 g2_6 _ _ _ rfl
          (by change (List.take F.K_on s.1.1.2.1.1.1.2.2.1).find? _ = none; rw [hPrinNil]; simp)
          (pse_ret hw0 _ _ _ _ _ g1_6 g2_6 _ le_rfl rfl)
      · rintro _ rfl j1 j2; rw [hLOpt, hLRet]
        exact pse_caseOpt_none hw0 _ _ _ _ _ j1 j2 _ _ _ rfl rfl
          (pse_ret hw0 _ _ _ _ _ j1 j2 _ (le_of_eq (opCharge_mapExpr_zero_of_noOpsLegE cwStep _ rfl)) ⟨_, rfl⟩)
    · rintro _ ⟨rVal, rfl⟩ k1 k2; dsimp only [hmPostRunC]
      exact pse_caseSum_inl hw0 _ _ _ _ _ k1 k2 _ _ _ rfl rfl fun l1 l2 =>
        pse_ret hw0 _ _ _ _ _ l1 l2 _ (le_of_eq (opCharge_mapExpr_zero_of_noOpsLegE cwStep _ rfl)) trivial
  let postRaw : Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authRespTy hmStTy), authSendQAtomicTy,
      .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q] (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
    .bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd (.snd .v0)))) (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))
  have hCompPost : compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (compRename shPostRen postRaw : Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authRespTy hmStTy),
        embedTy (.prod (.prod authRespTy hmStTy) idealShadowTy), shA, .prod (embedTy hmStTy) roBothAvlTy,
        authSendQAtomicTy, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))) ≤
      pSyncAvl.eval S F b := by
    have opz : ∀ {Γ : List (Ty pqAtomicSig)} {t₁ t₂ : Ty pqAtomicSig} (a : Expr pqAtomicOps Γ t₁) (b : Expr pqAtomicOps Γ t₂),
        opCharge cwStep a = 0 → opCharge cwStep b = 0 → opCharge cwStep (.pair a b) = 0 :=
      fun _ _ ha hb => by dsimp only [opCharge]; rw [ha, hb]
    rw [compSum_compRename]; dsimp only [postRaw, compSum]
    rw [opz _ _ rfl (opz _ _ rfl rfl), Nat.add_zero]
    refine (compSum_syncRoBothC_le cwStep F.K_cap _ _ _ (opCharge_liftExpr1_zero _ rfl _ rfl) (opCharge_liftExpr1_zero _ rfl _ rfl) rfl).trans ?_
    unfold pSyncAvl CostPoly.eval; dsimp only
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
        Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
  exact exactX_shadowBind_online_le hw0 hw192 hq1 s x qv cLegBody postRaw rfl hCompPost hR hQ hBodyPSE hSites hQFit

set_option linter.style.haveILetI false in
theorem auHm_xStep_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (s : HmFullStTy.denote) (t : AuthQuery S) (hk0_lt : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : HmReach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8800 * (canonAuthSplitNums S b).int.cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000) := by
  intro hw0
  letI := (auHmWS w hw0).domCodec; letI := (auHmWS w hw0).pairCodec
  letI : BitCodec (Σ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag, ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag, ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote),
    (wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))).Range q) := ‹_›
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have hq1 : 1 ≤ b.q_total := by omega
  have hW : q_cap / 9 ≤ W0_max := by dsimp only [W0_max]; omega
  have hB : 2 * (q_cap / 9) + 1950000 ≤ B0_worst := by dsimp only [B0_worst]; omega
  have hAd : q_cap / 9 + 965000 ≤ Bad_worst := by dsimp only [Bad_worst]; omega
  have hBfix : q_cap / 9 + 30000 ≤ Bfix_max := by dsimp only [Bfix_max]; omega
  have hMk0 : 14563 ≤ Bmk_max := by dsimp only [Bmk_max]; decide
  have hR_step : ∀ {Γ' t'} (e' : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'),
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e' →
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cwStep e' :=
    fun e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW hB) e')
  have hQ_step := fun g xa hq => queryArgOK_mono hBfix hMk0 hW hAd hB g xa hq
  set F := AuthKindFuels.ofBudget S b; let qv := (authCodec S).qenc t
  let Tgt := if (authGame S).kind t = 0 then
    min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (8800 * (canonAuthSplitNums S b).int.cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
    else min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000)
  have hArms := hmHandle_arms_sites_qfit hSide hq_cap (le_of_lt hc) s t hlen hR
  obtain ⟨_, _, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, cs10, cs11, cs12⟩ := hm_compSum_le_poly S b
  obtain ⟨_, _, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9, ex10, ex11, ex12⟩ := hmRaw_queriesInExactB S b
  obtain ⟨_, _, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, pc11, pc12⟩ := hm_poly_certs_ok
  have hOnArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB cRaw = true → checkOnlineArmPolyP p = true →
      (p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 8800 * (canonAuthSplitNums S b).int.cOn) →
      (SitesOK hmWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000))
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t = 0 →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc hcOnBnd ⟨hs0, hq0⟩ hk0
    dsimp only [Tgt]; simp only [hk0, ↓reduceIte]
    have hmOn1 : 1 ≤ authKindCounts b 0 := by have := hk0_lt hk0; omega
    dsimp only [checkOnlineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨hcI, hcO2⟩, hbnd⟩
    exact (exactX_canon_le_poly (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      S b cRaw _ p hR_step hQ_step hcs hex hs0 hq0).trans
      (poly_on_le_target S b n 1 6 3869100000 hq192 hq1 hmOn1 (.inl ⟨rfl, rfl, rfl⟩) p hcI hcO2 hcOnBnd
        (by omega) hbnd.2.2.1 (by omega) hbnd.2.2.2.2)
  have hSendArm : ∀ (opk : Bool) (p : CostPoly) (x : authSendQAtomicTy.denote),
      let cRaw := hmOnlineArmC S F (fun jt fhst mst xa sh => hmSendKC S F.K_on F.K_ro opk jt fhst mst xa sh)
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB cRaw = true → checkSendArmPolyP p = true →
      (p.c0 + (p.cOn + p.cDh + p.cSess) ≤ 8000000000) →
      (1 ≤ authKindCounts b 0 → p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 8800 * (canonAuthSplitNums S b).int.cOn) →
      (SitesOK hmWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000))
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t = 0 →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro opk p x cRaw hcs hex hpc hc0Sum hcOnBnd ⟨hs0, hq0⟩ hk0
    dsimp only [Tgt]; simp only [hk0, ↓reduceIte]
    have hmOn1 : 1 ≤ authKindCounts b 0 := by have := hk0_lt hk0; omega
    by_cases hq2 : 2 ≤ b.q_total
    · dsimp only [checkSendArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨⟨hcI, hcO2⟩, hbnd⟩
      exact (exactX_canon_le_poly (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
        S b cRaw _ p hR_step hQ_step hcs hex hs0 hq0).trans
        (poly_on_le_target S b n 2 8 2900000000 hq192 hq2 hmOn1 (.inr ⟨rfl, rfl, rfl⟩) p hcI hcO2 (hcOnBnd hmOn1)
          hc0Sum hbnd.2.2.1 (by omega) hbnd.2.2.2.2)
    · have hc0 : c0 = 0 := by omega
      subst hc0
      exact (exactX_hmSend_c0_zero hw0 hSide.1.2 (by omega) s hR opk x qv hR_step hQ_step hs0 hq0).trans
        (le_min (by omega) (by omega))
  have hOffArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqPrfHmacIface [argT, HmFullStTy, (authCodec S).Q] (.prod (authCodec S).R HmFullStTy))
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB cRaw = true → checkOfflineArmPolyP p = true →
      (SitesOK hmWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000))
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t ≠ 0 →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc ⟨hs0, hq0⟩ hkn
    dsimp only [Tgt]; simp only [hkn, ↓reduceIte]
    dsimp only [checkOfflineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨⟨⟨⟨⟨hcOn, hcDh⟩, hcSess⟩, hcRo⟩, hcI⟩, hcO2⟩, hbnd⟩
    exact (exactX_canon_le_poly (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      S b cRaw _ p hR_step hQ_step hcs hex hs0 hq0).trans
      (offline_poly_le_target S b n p hcOn hcDh hcSess hcRo hcI hcO2 hbnd)
  have hZeroRoAvl : ∀ (p : CostPoly), p.cRo = 0 → p.cAvl = 0 →
      p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 8800 * (canonAuthSplitNums S b).int.cOn :=
    fun p hr ha => by rw [hr, ha]; simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.zero_le _
  have hFromLB : ∀ (p : CostPoly), p.cRo ≤ 3379200 → 2 * p.cAvl ≤ 68041600 →
      384 * F.K_ro + 7732 * bits F.K_cap ≤ (canonAuthSplitNums S b).int.cOn →
      p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 8800 * (canonAuthSplitNums S b).int.cOn :=
    fun p hr ha hlb => by
      have := Nat.mul_le_mul_right F.K_ro hr; have := Nat.mul_le_mul_right (bits F.K_cap) ha
      have : p.cAvl * (2 * bits F.K_cap) = 2 * p.cAvl * bits F.K_cap := by ring
      omega
  have hKindArm := authQenc_arm_kind S t
  rw [reSampHandle_eq_dispatch S b w hw0]
  exact exactX_dispatchAuthQ_v1 (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0))
    (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) _ _ _ _ _ _ _ _ _ _ _ _ s qv
    (fun u hu => hOnArm (hmArm1 S F) pArm1 u cs1 ex1 pc1 (hZeroRoAvl pArm1 rfl rfl) (hArms.1 u hu) (hKindArm.1 u hu))
    (fun u hu => hOnArm (hmArm2 S F) pArm2 u cs2 ex2 pc2 (hZeroRoAvl pArm2 rfl rfl) (hArms.2.1 u hu) (hKindArm.2.1 u hu))
    (fun x hx => hOnArm (hmArm3 S F) pArm3 x cs3 ex3 pc3 (hZeroRoAvl pArm3 rfl rfl) (hArms.2.2.1 x hx) (hKindArm.2.2.1 x hx))
    (fun x hx => hOnArm (hmArm4 S F) pArm4 x cs4 ex4 pc4 (hZeroRoAvl pArm4 rfl rfl) (hArms.2.2.2.1 x hx) (hKindArm.2.2.2.1 x hx))
    (fun x hx => hSendArm true pArm5 x cs5 ex5 pc5 (by clear *- ; dsimp only [pArm5]; omega)
      (fun hmOn1 => by cases t with | sendOPK u i _ _ _ => exact hFromLB pArm5 (by clear *- ; dsimp only [pArm5]; omega) (by clear *- ; dsimp only [pArm5]; omega) (cOn_ge_of_send S b hmOn1 true u i) | _ => dsimp only [qv, authCodec, authQenc] at hx; cases hx)
      (hArms.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.1 x hx))
    (fun x hx => hSendArm false pArm6 x cs6 ex6 pc6 (by clear *- ; dsimp only [pArm6]; omega)
      (fun hmOn1 => by cases t with | sendNoOPK u i _ _ _ => exact hFromLB pArm6 (by clear *- ; dsimp only [pArm6]; omega) (by clear *- ; dsimp only [pArm6]; omega) (cOn_ge_of_send S b hmOn1 false u i) | _ => dsimp only [qv, authCodec, authQenc] at hx; cases hx)
      (hArms.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (hmArm7 S F) pArm7 x cs7 ex7 pc7
      (by cases t with | recvOPK k j o _ => exact hFromLB pArm7 (by clear *- ; dsimp only [pArm7]; omega) (by clear *- ; dsimp only [pArm7]; omega) (cOn_ge_of_recv S b true k j o) | _ => dsimp only [qv, authCodec, authQenc] at hx; cases hx)
      (hArms.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (hmArm8 S F) pArm8 x cs8 ex8 pc8
      (by cases t with | recvNoOPK k j o _ => exact hFromLB pArm8 (by clear *- ; dsimp only [pArm8]; omega) (by clear *- ; dsimp only [pArm8]; omega) (cOn_ge_of_recv S b false k j o) | _ => dsimp only [qv, authCodec, authQenc] at hx; cases hx)
      (hArms.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (hmArm9 S F) pArm9 x cs9 ex9 pc9 (hArms.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (hmArm10 S F) pArm10 x cs10 ex10 pc10 (hArms.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (hmArm11 S) pArm11 x cs11 ex11 pc11 (hZeroRoAvl pArm11 rfl rfl) (hArms.2.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (hmArm12 S) pArm12 x cs12 ex12 pc12 (hZeroRoAvl pArm12 rfl rfl) (hArms.2.2.2.2.2.2.2.2.2.2.2 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.2 x hx))

/-- **Closed Regime-A & Regime-B `AuHmDynReachG` instance** under `AuIntSide S b w n` and
`q_cap ≤ 2 ^ 20` (`n`-unrestricted at `w = 192, n = 2 ^ 130`!). -/
def auHmDynReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    AuHmDynReachG S b (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.AuthHmDomShort
      (2 ^ 17) (2 ^ 17) (2 ^ 17))
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim.AuHmShortDom q_cap hSide :=
  auHmDynReachG_of_exactX S b hSide hq_cap (auHm_xInit_le hSide hq_cap)
    (fun _ _ hc hk0_lt _ hlen hR => auHm_xStep_le hSide hq_cap hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auHm_xFin_le hSide hq_cap hc _ bv hR)

/-- **Closed headline `AuHmDynReach` instance** under `UnboundedAuthSide S b w n`. -/
def auHmDynReach (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    AuHmDynReach S b hs :=
  auHmDynReach_of_exactX S b hs (auHm_xInit_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1)
    (fun _ _ hc hk0_lt _ hlen hR => auHm_xStep_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auHm_xFin_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ bv hR)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactX
