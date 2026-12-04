/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed

/-!
# `PQ-AU-RES-cpa` (`#9`) Per-Phase Query & Input Wire Bounds (`PqCanonAuthCpaHonestQ`)
Untrusted proof module (`Computational/Proofs/`, `std3` axioms only). Provides `AuCpaShortDom0`,
per-phase executed-query bounds on `canonAuCpaR2 S b w hw`, and honest Stage-1/Stage-2 wire bounds.
-/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ

open Classical (propDecidable)
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup authMaxAdLen authMaxMsgLen
  authMaxWireLen)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight samplerZeroQueryWeight
  stepCostBudgetRAM stepCostBudgetSplitRAM stepCostLead)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF aNone authHybridStateFixedTy
  authRespTy bindV caseSumV idealShadowTy letV primW primWS queries_letC recvQTy sendQTy v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaFinishC cpaInitC cpaPayloadTy cpaStTy
  cpa_finish_queries cpa_init_queries)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename compRename_queries
  embedTy mapComp mapComp_queries_le tlAuthPrim tlAuthPrim_primW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedRoCacheE fixedRootRoCacheE genOpkFixedKB
  genSpkFixedKB initPrin1KeyFixedKB registerFixedKB roBothAvlTy roFixedShadowArmC
  roRootFixedShadowArmC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowBindC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_queries shadowBind2C_queries shadowBindC_queries shadowFstC_queries
   shadowInitC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH
  (cpaRecvKC cpaSendSlotKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaBaseArmC cpaKindFinishC cpaKindHandlePostC cpaKindHandlePreC
   cpaKindInitC cpaRebuildE cpaRecvArmC liftAuthPrim1 shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
  (cpaKindChDoneC_queries_prim_le cpaKindResumeC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
  (cpaRecvKC_queries_prim_le cpaSendSlotKB_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le roFixedShadowArmC_queries_zero roRootFixedShadowArmC_queries_zero
   syncFixedShadowRespC_queries_zero syncRoBothC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedFixed
  (corruptFixedKB_queries_prim_le genOpkFixedKB_queries_prim_le genSpkFixedKB_queries_prim_le
   initPrin1KeyFixedKB_queries_prim_le registerFixedKB_queries_prim_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp canonAuthPrimC
  canonAuthPrimC_queries mapQueryComp pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_of_shortAnsAt
  isVarAuthPTag nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CpaIn₂Honest authNIO cpaChOK
  pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (wireAnsPred)

attribute [local instance] propDecidable

/-! ## 1. `AuCpaShortDom0` → `auCpaAns` & Per-Phase Executed-Query Bounds on `canonAuCpaR2` -/

abbrev auCpaJ (w : ℕ) (hw : 0 < w) := reSampI pqAuthPrimIface (pqBaseSampFn w hw)
abbrev auCpaWS (w : ℕ) (hw : 0 < w) := (pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw)
abbrev auCpaAns (w : ℕ) (hw : 0 < w) : AnsPred (auCpaJ w hw) :=
  nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw)) (auAuthPrimCapG authAnsCap)

@[expose] def AuCpaShortDom0 : (g : AuthPTag) → (pqAuthPrimIface.dom g).denote → Prop
  | .inr (.spqrInitSend _ _), (ck, r) => ck.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (ck, m) => ck.length ≤ 14563 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), (k, ad, pt) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 200000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), (k, ad, ct) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧
      ad.length ≤ 200000 ∧ ct.length ≤ 131072
  | _, _ => True

section ShortAnsAndPhaseQueries

private theorem auCpaShortDom_budget_le_authAnsCap (t : AuthPTag) (x : t.dom.denote)
    (hx : AuCpaShortDom0 t x) (hVar : isVarAuthPTag t = true) :
    pqPrimAnsBudget (t.enc x) ≤ authAnsCap := by
  have hle : ∀ m : Nat, m < 2 ^ 5 - 1 → (BitCodec.encode m).length ≤ 12 := fun m _ => by
    have h1 := encode_nat_len_le m
    have h2 : Nat.log 2 (m + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
    omega
  have h14 := hle 14 (by decide); have h15 := hle 15 (by decide)
  have h17 := hle 17 (by decide); have h18 := hle 18 (by decide)
  have hcap : authAnsCap = 8388608 := by unfold authAnsCap; decide
  rcases t with t0 | t0
  · cases t0 <;> cases hVar
  · cases t0 with
    | spqrInitSend _ _ =>
        rcases x with ⟨k, r⟩; obtain ⟨hk, hr⟩ := hx
        change 2 * (enc (14 : Nat) ++ enc k ++ enc r).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]; rw [encode_bytes_len k, encode_bytes_len r]; omega
    | spqrInitRecv _ _ =>
        rcases x with ⟨k, m⟩; obtain ⟨hk, hm⟩ := hx
        change 2 * (enc (15 : Nat) ++ enc k ++ enc m).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]; rw [encode_bytes_len k, encode_bytes_len m]; omega
    | aeadEnc _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩; dsimp only [AuCpaShortDom0] at hx
        obtain ⟨hck, hmk, hiv, had, hpt⟩ := hx
        change 2 * (enc (17 : Nat) ++ (enc ck ++ enc mk ++ enc iv) ++ enc ad ++ enc pt).length +
          2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]
        rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv, encode_bytes_len ad, encode_bytes_len pt]
        omega
    | aeadDec _ _ _ =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩; dsimp only [AuCpaShortDom0] at hx
        obtain ⟨hck, hmk, hiv, had, hct⟩ := hx
        change 2 * (enc (18 : Nat) ++ (enc ck ++ enc mk ++ enc iv) ++ enc ad ++ enc ct).length +
          2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]
        rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv, encode_bytes_len ad, encode_bytes_len ct]
        omega
    | _ => cases hVar

set_option linter.style.haveILetI false in
theorem auCpa_shortAnsAt_to_auCpaAns (w : ℕ) (hw : 0 < w) :
    letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
    letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
    letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
      (auCpaWS w hw).pairCodec
    letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
      (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
    ∀ g x y, AuCpaShortDom0 g x →
      ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ) ⟨g, x⟩ y →
      auCpaAns w hw g x y :=
  letI : BitCodec (wireSpec (auCpaJ w hw)).Domain := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote) := (auCpaWS w hw).domCodec
  letI : BitCodec (Σ q : (wireSpec (auCpaJ w hw)).Domain, (wireSpec (auCpaJ w hw)).Range q) :=
    (auCpaWS w hw).pairCodec
  letI : BitCodec (Σ q : (Σ g : (auCpaJ w hw).Tag, ((auCpaJ w hw).dom g).denote),
    (wireSpec (auCpaJ w hw)).Range q) := (auCpaWS w hw).pairCodec
  fun g x y hDom hShort =>
    auPTagCapG_of_shortAnsAt g x y hShort (auCpaShortDom_budget_le_authAnsCap g x hDom)

theorem guardedQueriesWithin_of_queries_zero {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : _root_.OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ) {Γ : List (Ty S₁)} {t : Ty S₁}
    (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ) (hz : cm.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  AuthCkResBase.guardedQueriesWithin_of_queries_zero A Q Q_cap cm ρ hz

theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : _root_.OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) {Q_cap : ℕ} {Γ : List (Ty S₁)} {t : Ty S₁}
    (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hQ : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  AuthCkResBase.guardedQueriesWithin_of_compQFit_le A Q cm ρ hle hQ

theorem supportWhere_sub_gsupp {S₁ : Sig} {ι₁ : Type} {T₁ : _root_.OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    supportWhere (wireAnsPred (I := I₁) A) oa ⊆ gsupp I₁ A oa :=
  AuthCkResBase.supportWhere_sub_gsupp A oa

private theorem canonPrimReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths cm)).queries
      (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) (fun _ => 1) (fun _ => 0)
    (canonAuthPrimC tightWidths cm)).trans
    (canonAuthPrimC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) cm)

private theorem unit_wt_eq : (fun _ : AuthPTag => (1 : ℕ)) = authPrimIfacePrimQueryWeight := rfl
private theorem zero_ws_eq : (fun _ : pqAuthPrimIface.smp.Samp => (0 : ℕ)) = samplerZeroQueryWeight := rfl

theorem canonAuCpaR2_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonPrimReSamp_queries_unit w hw (aeadCpa1KeyKindProgH S b).init).trans ?_
  dsimp only [aeadCpa1KeyKindProgH]; rw [shadowInitC_queries, unit_wt_eq, zero_ws_eq]
  have hq : (cpaInitC S b.q_total).queries primW primWS = 0 := cpa_init_queries S b.q_total
  have hm := mapComp_queries_le tlAuthPrim primW primWS
    authPrimIfacePrimQueryWeight tlAuthPrim_primW (cpaInitC S b.q_total)
  apply Nat.eq_zero_of_le_zero; unfold cpaKindInitC; simp only [Comp.queries, Nat.add_zero]
  exact hm.trans (by omega)

theorem canonAuCpaR2_chDone_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonPrimReSamp_queries_unit w hw (aeadCpa1KeyKindProgH S b).chDone).trans ?_
  dsimp only [aeadCpa1KeyKindProgH]; rw [shadowFstC_queries]; exact cpaKindChDoneC_queries_prim_le

private theorem pqCanonQFix_floor (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    3 ≤ pqCanonQFix S b q_off ∧ 5 * min (min b.q_on b.q_total) S.N_dh ≤ pqCanonQFix S b q_off := by
  have hL : 3 ≤ stepCostLead := by unfold stepCostLead; decide
  have hLead : ∀ k : ℕ, 3 ≤ stepCostLead * (k + 1) * (k + 1) := fun k =>
    le_trans (by omega : 3 ≤ 3 * 1 * 1)
      (Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.le_add_left 1 k)) (Nat.le_add_left 1 k))
  have hDhTot : min (min b.q_on b.q_total) S.N_dh ≤ min b.q_total S.N_dh :=
    le_min (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)) (Nat.min_le_right _ _)
  have hDhTerm : ∀ (k d s : ℕ), 5 * d ≤ 2 ^ 15 * (k + 1) * (d + s) := fun k d s =>
    le_trans (by omega : 5 * d ≤ (5 * 1) * (d + s))
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 5 ≤ 2 ^ 15) (Nat.le_add_left 1 k)) le_rfl)
  have hUnif : 3 ≤ stepCostBudgetRAM S b ∧
      5 * min (min b.q_on b.q_total) S.N_dh ≤ stepCostBudgetRAM S b := by
    unfold stepCostBudgetRAM; dsimp only
    rw [← show stepCostLead = 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) from rfl]
    have h1 := hLead b.q_total
    have h2 := hDhTerm b.q_total (min b.q_total S.N_dh) (min b.q_total S.N_sess_tot); omega
  have hSplit : 3 ≤ stepCostBudgetSplitRAM S b q_off ∧
      5 * min (min b.q_on b.q_total) S.N_dh ≤ stepCostBudgetSplitRAM S b q_off := by
    unfold stepCostBudgetSplitRAM; dsimp only
    rw [← show stepCostLead = 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) from rfl]
    have h1 := hLead (min b.q_on b.q_total)
    have h2 := hDhTerm (min b.q_on b.q_total)
      (min (min b.q_on b.q_total) S.N_dh) (min (min b.q_on b.q_total) S.N_sess_tot); omega
  exact ⟨le_min hUnif.1 hSplit.1, le_min hUnif.2 hSplit.2⟩

theorem canonAuCpaR2_resume_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).resume.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b q_off :=
  (canonPrimReSamp_queries_unit w hw (aeadCpa1KeyKindProgH S b).resume).trans_le
    ((cpaKindResumeC_queries_prim_le S).trans (pqCanonQFix_floor S b q_off).1)

theorem canonAuCpaR2_finish_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b q_off := by
  refine (canonPrimReSamp_queries_unit w hw (aeadCpa1KeyKindProgH S b).finish).trans_le ?_
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [aeadCpa1KeyKindProgH]; rw [shadowFstC_queries]
  have hq : (cpaFinishC S F.K_on).queries primW primWS = min F.K_on S.N_dh * 5 :=
    cpa_finish_queries S F.K_on
  have hm := mapComp_queries_le tlAuthPrim primW primWS
    authPrimIfacePrimQueryWeight tlAuthPrim_primW (cpaFinishC S F.K_on)
  have h1 : (cpaKindFinishC S F).queries (fun _ => 1) (fun _ => 0) ≤ 5 * min F.K_on S.N_dh := by
    unfold cpaKindFinishC; simp only [Comp.queries, Nat.zero_add]; erw [compRename_queries]
    exact hm.trans (by omega)
  rw [hKon] at h1; exact h1.trans (pqCanonQFix_floor S b q_off).2

abbrev CpaSt : Ty pqAtomicSig := .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA

private theorem liftAuthPrim1_queries_unit_le {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftAuthPrim1 c e).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queries (fun _ => 1) (fun _ => 0) := by
  have hm := mapComp_queries_le tlAuthPrim (fun _ => 1) (fun _ => 0) authPrimIfacePrimQueryWeight
    tlAuthPrim_primW c
  unfold liftAuthPrim1 samplerZeroQueryWeight; simp only [Comp.queries, Nat.zero_add]
  rw [compRename_queries]; exact hm

private abbrev cpaSplitQ0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  40 + 20 * min F.K_on S.N_dh + 10 * min F.K_on S.N_sess_tot

private theorem cpaBaseArm_queries_unit_le (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : (step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
      (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero).queries
      (fun _ => 1) (fun _ => 0) ≤ Q)
    (hQ : Q ≤ cpaSplitQ0 S F) :
    (cpaBaseArmC S step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaSplitQ0 S F := by
  have hl := liftAuthPrim1_queries_unit_le
    (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
    (.pair (.snd (.snd (.fst .v1))) .v0 :
      Expr pqAtomicOps (embedTy arg :: .prod (embedTy cpaStTy) roBothAvlTy :: Γ) _)
  unfold cpaBaseArmC; simp only [letV, queries_letC, Comp.queries, Nat.add_zero] at hl ⊢
  exact hl.trans (hq.trans hQ)

private theorem cpaRecvArm_queries_unit_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaRecvArmC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaSplitQ0 S F := by
  have hq : (cpaRecvKC S F.K_on F.K_ro opk
      (.zero : Var [authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
      (.zero : Var [recvQTy, authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
      (.zero : Var [idealShadowTy, recvQTy, authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy] _)
      (Δ := [idealShadowTy, recvQTy, authHybridStateFixedTy, .prod (.prod authHybridStateFixedTy recvQTy) idealShadowTy])).queries
      (fun _ => 1) (fun _ => 0) ≤ 25 + 20 * min F.K_on S.N_dh + 10 * min F.K_on S.N_sess_tot :=
    cpaRecvKC_queries_prim_le S F.K_on F.K_ro opk _ _ _
  unfold cpaRecvArmC; rw [shadowBind2C_queries]
  simp only [Comp.queries, syncFixedShadowRespC_queries_zero, Nat.add_zero]
  refine (liftAuthPrim1_queries_unit_le _ _).trans ?_
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.cpaRecvKC,
    letV, bindV, v, queries_letC, Comp.queries, Nat.add_zero]
  unfold cpaSplitQ0; omega

private theorem cpaRoArm_queries_zero (S : Setup) (F : AuthKindFuels) :
    (Comp.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [PB 192, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  simp only [Comp.queries, Nat.add_zero]
  exact roFixedShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap _ _

private theorem cpaRoRootArm_queries_zero (S : Setup) (F : AuthKindFuels) :
    (Comp.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  simp only [Comp.queries, Nat.add_zero]
  exact roRootFixedShadowArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap _ _

private theorem cpaSendSlot_queries_split_aux (S : Setup) (F : AuthKindFuels) (opk pre : Bool) :
    (cpaSendSlotKB S F.K_on F.K_ro opk pre
      (.zero : Var [.nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var [.nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var [authHybridStateFixedTy, .nat, .nat, idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var [sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (.zero : Var [idealShadowTy, sendQTy, cpaStTy, .prod (.prod cpaStTy sendQTy) idealShadowTy] _)
      (Δ := [authHybridStateFixedTy, .nat, .nat, idealShadowTy, sendQTy, cpaStTy,
        .prod (.prod cpaStTy sendQTy) idealShadowTy])).queries (fun _ => 1) (fun _ => 0) ≤
      28 + 20 * min F.K_on S.N_dh :=
  cpaSendSlotKB_queries_prim_le S F.K_on F.K_ro opk pre _ _ _ _ _

private theorem cpaHandle_queries_split_common (S : Setup) (F : AuthKindFuels) {out : Ty pqAtomicSig}
    (wrap : ∀ {a : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface [a, CpaSt, (authCodec S).Q]
      (.prod (authCodec S).R CpaSt) → Comp pqAtomicOps pqAuthPrimIface [a, CpaSt, (authCodec S).Q] out)
    (hWrap : ∀ {a : Ty pqAtomicSig} (m : Comp pqAtomicOps pqAuthPrimIface [a, CpaSt, (authCodec S).Q]
        (.prod (authCodec S).R CpaSt)),
      m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F →
      (wrap m).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F)
    (sT sF : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CpaSt, (authCodec S).Q] out)
    (hsT : sT.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F)
    (hsF : sF.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F) :
    (dispatchAuthQ (Γ := [CpaSt, (authCodec S).Q]) (out := out) (.var (.succ .zero))
      (wrap (shadowArmC (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))))
      (wrap (shadowArmC (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u))))
      (wrap (shadowArmC (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))))
      (wrap (shadowArmC (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))))
      sT sF
      (wrap (cpaRecvArmC S F true))
      (wrap (cpaRecvArmC S F false))
      (wrap (shadowArmC (.bind
        (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
      (wrap (shadowArmC (.bind
        (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
      (wrap (shadowArmC (.ret (.pair (.inl .unit) .v1))))
      (wrap (shadowArmC (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk))))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F := by
  have sh : ∀ {a r : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [a, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
        (.prod r (.prod (embedTy cpaStTy) roBothAvlTy))),
      m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F →
      (shadowArmC (sh := shA) m).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F :=
    fun m hm => by rw [shadowArmC_queries]; exact hm
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hWrap _ (sh _ (cpaBaseArm_queries_unit_le S F _ (initPrin1KeyFixedKB_queries_prim_le F _ _) (by unfold cpaSplitQ0; omega))))
    (hWrap _ (sh _ (cpaBaseArm_queries_unit_le S F _ (Nat.le_of_eq (corruptFixedKB_queries_prim_le F _ _)) (by unfold cpaSplitQ0; omega))))
    (hWrap _ (sh _ (cpaBaseArm_queries_unit_le S F _ (genSpkFixedKB_queries_prim_le F _ _) (by unfold cpaSplitQ0; omega))))
    (hWrap _ (sh _ (cpaBaseArm_queries_unit_le S F _ (genOpkFixedKB_queries_prim_le F _ _) (by unfold cpaSplitQ0; omega))))
    hsT hsF
    (hWrap _ (cpaRecvArm_queries_unit_le S F true))
    (hWrap _ (cpaRecvArm_queries_unit_le S F false))
    (hWrap _ (sh _ (by rw [cpaRoArm_queries_zero S F]; exact Nat.zero_le _)))
    (hWrap _ (sh _ (by rw [cpaRoRootArm_queries_zero S F]; exact Nat.zero_le _)))
    (hWrap _ (sh _ (by simp only [Comp.queries]; exact Nat.zero_le _)))
    (hWrap _ (sh _ (cpaBaseArm_queries_unit_le S F _ (registerFixedKB_queries_prim_le _ _) (by unfold cpaSplitQ0; omega))))

private theorem cpaKindHandlePreC_queries_split_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F := by
  have hSend : ∀ opk : Bool,
      (Comp.bind (.ret (.fst .v1)) (.bind (.ret (.snd .v2))
        (.bind (liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun idx =>
           letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
           bindV (cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
           letV (.fst (v rs)) fun r =>
           caseSumV (v r)
             (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))) (.snd (v rs))))
             (fun p => .ret (.pair (.inr (.pair (.fst (v p))
               (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p))))))) (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v2) .v0))
        (.caseSum (.fst .v0)
          (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
              (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3))
            (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
          (.ret (.inr (.pair (.fst .v0)
            (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1))))))))) :
        Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CpaSt, (authCodec S).Q]
          (.sum (.prod (authCodec S).R CpaSt)
            (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
              (.prod (embedTy cpaPayloadTy) CpaSt)))).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F := fun opk => by
    have hq := cpaSendSlot_queries_split_aux S F opk true
    simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero, Nat.zero_add, Nat.max_self]
    refine (liftAuthPrim1_queries_unit_le _ _).trans ?_
    simp only [letV, bindV, caseSumV, v, queries_letC, Comp.queries, Nat.add_zero, Nat.max_self]
    unfold cpaSplitQ0; omega
  exact cpaHandle_queries_split_common S F (fun m => .bind m (.ret (.inl .v0)))
    (fun _ hm => by simpa only [Comp.queries, Nat.add_zero] using hm) _ _ (hSend true) (hSend false)

private theorem cpaKindHandlePostC_queries_split_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F := by
  have hSend : ∀ opk : Bool,
      (shadowBindC (t := embedTy (.prod authRespTy cpaStTy))
        (liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun idx =>
           letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
           bindV (cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
           letV (.fst (v rs)) fun r =>
           caseSumV (v r)
             (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
             (fun _ => .ret (.pair (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
            (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CpaSt, (authCodec S).Q]
          (.prod (authCodec S).R CpaSt)).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ cpaSplitQ0 S F := fun opk => by
    have hq := cpaSendSlot_queries_split_aux S F opk false
    rw [shadowBindC_queries]; simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero]
    refine (liftAuthPrim1_queries_unit_le _ _).trans ?_
    simp only [letV, bindV, caseSumV, v, queries_letC, Comp.queries, Nat.add_zero, Nat.max_self]
    unfold cpaSplitQ0; omega
  exact cpaHandle_queries_split_common S F id (fun _ hm => hm) _ _ (hSend true) (hSend false)

theorem canonAuCpaR2_handlePre_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 := by
  refine (canonPrimReSamp_queries_unit w hw (aeadCpa1KeyKindProgH S b).handlePre).trans_le ?_
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have h0 := cpaKindHandlePreC_queries_split_le S (AuthKindFuels.ofBudget S b)
  unfold cpaSplitQ0 at h0; rw [hKon] at h0
  dsimp only [aeadCpa1KeyKindProgH, pqCanonQKind, Matrix.cons_val_zero]; rw [unit_wt_eq, zero_ws_eq]; omega

theorem canonAuCpaR2_handlePost_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 := by
  refine (canonPrimReSamp_queries_unit w hw (aeadCpa1KeyKindProgH S b).handlePost).trans_le ?_
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have h0 := cpaKindHandlePostC_queries_split_le S (AuthKindFuels.ofBudget S b)
  unfold cpaSplitQ0 at h0; rw [hKon] at h0
  dsimp only [aeadCpa1KeyKindProgH, pqCanonQKind, Matrix.cons_val_zero]; rw [unit_wt_eq, zero_ws_eq]; omega

private theorem dispatchAuthQ_cpa_kind1_guarded (S : Setup) {out : Ty pqAtomicSig}
    (w : ℕ) (hw : 0 < w) (A : AnsPred (auCpaJ w hw))
    (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : CpaSt.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1)
    (hComp : Comp pqAtomicOps pqAuthPrimIface [CpaSt, (authCodec S).Q] out)
    (a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
    (hDisp : hComp = dispatchAuthQ (.var (.succ .zero))
      a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
    (hzRo : armRo.queries (fun _ => 1) (fun _ => 0) = 0)
    (hzRt : armRoRoot.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (auCpaJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths hComp))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hDisp]
  cases t with
  | roQuery sec =>
      dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval, authCodec,
        _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface)
        (canonAuthPrimC tightWidths (compRename _ armRo))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [canonPrimReSamp_queries_unit w hw _]; erw [compRename_queries]; exact hzRo
  | roRootQuery rk dh =>
      dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval, authCodec,
        _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface)
        (canonAuthPrimC tightWidths (compRename _ armRoRoot))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [canonPrimReSamp_queries_unit w hw _]; erw [compRename_queries]; exact hzRt
  | _ => cases hk

theorem canonAuCpaR2_handlePre_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuCpaR2 S b w hw).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (auCpaJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuCpaR2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  let outTy : Ty pqAtomicSig :=
    .sum (.prod (authCodec S).R CpaSt)
      (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
        (.prod (embedTy cpaPayloadTy) CpaSt))
  let roArm : Comp pqAtomicOps pqAuthPrimIface [PB 192, CpaSt, (authCodec S).Q] outTy :=
    .bind (shadowArmC (.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))) (.ret (.inl .v0))
  let rtArm : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), CpaSt, (authCodec S).Q] outTy :=
    .bind (shadowArmC (.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))) (.ret (.inl .v0))
  have hzRo : roArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [roArm]; simp only [Comp.queries, Nat.add_zero, shadowArmC_queries]
    erw [roFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]
  have hzRt : rtArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [rtArm]; simp only [Comp.queries, Nat.add_zero, shadowArmC_queries]
    erw [roRootFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]
  exact dispatchAuthQ_cpa_kind1_guarded S w hw A Q Q_cap s t hk (cpaKindHandlePreC S F)
    _ _ _ _ _ _ _ _ roArm rtArm _ _ rfl hzRo hzRt

theorem canonAuCpaR2_handlePost_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuCpaR2 S b w hw).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (auCpaJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuCpaR2 S b w hw).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  let roArm : Comp pqAtomicOps pqAuthPrimIface [PB 192, CpaSt, (authCodec S).Q] (.prod (authCodec S).R CpaSt) :=
    shadowArmC (.bind
      (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))
  let rtArm : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), CpaSt, (authCodec S).Q] (.prod (authCodec S).R CpaSt) :=
    shadowArmC (.bind
      (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))
  have hzRo : roArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [roArm]; rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
    erw [roFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]
  have hzRt : rtArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [rtArm]; rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
    erw [roRootFixedShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _]
  exact dispatchAuthQ_cpa_kind1_guarded S w hw A Q Q_cap s t hk (cpaKindHandlePostC S F)
    _ _ _ _ _ _ _ _ roArm rtArm _ _ rfl hzRo hzRt

end ShortAnsAndPhaseQueries

/-! ## 2. Honest Stage-1 & Stage-2 Input Wire Bounds (`authNIO n`, Arbitrary `n : ℕ`) -/

theorem unitInHonest_cpa_encode_le_authNIO {S : Setup} (n : ℕ) (x : Unit) :
    ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n := by
  cases x; exact Nat.zero_le _

theorem cpaIn2Honest_encode_le_authNIO {S : Setup} {n : ℕ}
    {ch : Bytes × Bytes × Bytes} (hch : cpaChOK n ch)
    {c? : Option Bytes} (hc : CpaIn₂Honest ch c?) :
    ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n := by
  have h18 : n + 2 ^ 18 ≤ authNIO n := le_max_left _ _
  cases c? with
  | none =>
      have he : ((cpaWire (authGame S)).cIn₂.encode none).length = 1 := rfl
      rw [he]; omega
  | some ct =>
      have hct := hc ct rfl
      have he : ((cpaWire (authGame S)).cIn₂.encode (some ct)).length =
          (BitCodec.encode ct).length + 1 := rfl
      rw [he, encode_bytes_len ct]; obtain ⟨hc1, hc2⟩ := hch; omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ
