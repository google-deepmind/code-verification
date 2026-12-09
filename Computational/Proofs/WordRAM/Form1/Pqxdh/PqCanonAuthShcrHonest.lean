/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge

/-!
# Honest-run invariant for the `Auth.shcr` kind program (`PqCanonAuthShcrHonest`)

Untrusted, proof-side only (`std3` axioms only). Exports `ShcrHonestSt` / `ShcrHonestPause` and
the four phase lemmas `shcrHonest_{init,pre,res,post}` consumed by `PqCanonAuthShcrQBounds`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHonest

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes Setup kyberCtLen authMaxMsgLen authMaxWireLen QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B PSamp PTag authRT pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy drKeyTy opkEntryTy preKeyMsgTy
  principalEntryTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext FinTy RS SCS bindV caseOptV checkSigsC
  eMap findHonestC hkdfOrRoC koskSenderOkC letV onBase pauseTy preCheckC recvQTy rootRoC scUpd
  sendQTy shcrFinC shcrStTy stUpd tryPauseC v)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedEnv embedTy embedVal
  embedVal_projVal exprRename_eval mapComp mapExpr mapExpr_eval projVal projVal_embedVal
  tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authBaseAtomicTy authBaseShadowStTy authQueryAtomicTy
  authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy baseRoCacheE baseRootRoCacheE
  baseSetRoCacheE baseSetRootRoCacheE corruptKB dispatchAuthQ emptyRoBothAvlE genOpkKB
  initPrin1KeyKB liftExpr1 liftExpr2 registerKB roAvlTy roBaseShadowArmC roBothAvlTy
  roListAtomicTy roRootAvlTy roRootBaseShadowArmC roRootListAtomicTy roRootShadowStepC
  roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs (recvKB
  recvTailKC shcrAcceptKB shcrFinishSendKC shcrResumeKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (liftAuthPrim1
  shcrAuth1KeyKindProgH shcrBaseArmC shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC
  shcrKindResumeC syncShcrShadowRespC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (CkBaseInv HonestPrimAns OpkEntryOK
  PrinEntryOK RespFit SpkEntryOK encode_rdec_le_of_respFit honest_aeadDec honest_aeadEnc
  honest_chainKdfNext honest_kemDecaps honest_kemEncaps honest_kemKeyGen honest_sigSign
  honest_spqrInitSend honest_x25519Base roListV rootListV syncRoBothC_preserves_ex)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (NoVarLenPrimB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegWP SampOk legWP_hs_hkdfOrRoC_true
  legWP_hs_rootRoC legWP_triv_of_noVarLen pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (gsupp_mapSamp_bytes32
  gsupp_mapSamp_drKey96 gsupp_mapSamp_index gsupp_mapSamp_msgKeys80 gsupp_mapSamp_random64
  mem_gsupp_liftAuthPrim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort (findHonestC_noVarLen
  koskSenderOkC_noVarLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampFixedVal_eq_self clampIn2 clampPhase1 clampPhase3 needsClamp renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv roBothAvlInv_empty roRootShadowStepC_preserves roShadowStepC_preserves)

/-! ## 1. State / pause / query invariants & `LegWP` → `gsupp` soundness -/

/-- Honest-run byte-length invariant on `shcrStTy`. -/
structure ShcrBaseOK (sc : shcrStTy.denote) : Prop where
  base : CkBaseInv sc.1
  tpk_ok : sc.2.2.1.length ≤ 1568
  tsk_ok : sc.2.2.2.1.length ≤ 3168

/-- Honest-run invariant on the kind-split state `(embedTy shcrStTy) × roBothAvlTy`. -/
@[expose] def ShcrHonestStV (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) : Prop :=
  ShcrBaseOK (projVal shcrStTy s.1) ∧ ∃ L m hBnd, RoBothAvlInv L m hBnd s.2

/-- Pause payload `d = (sid, bu, (m0, m1), (uE, pp, pt))` produced by `tryPauseC` on query `t`. -/
@[expose] def ShcrPauseOK {S : Setup} (t : AuthQuery S) (d : pauseTy.denote) : Prop :=
  ((∃ u i bu, t = .sendOPK u i bu d.2.2.1.1 d.2.2.1.2) ∨
    (∃ u i bu, t = .sendNoOPK u i bu d.2.2.1.1 d.2.2.1.2)) ∧
  d.2.2.1.1.length = d.2.2.1.2.length ∧
  d.2.2.2.2.2.length = d.2.2.1.1.length ∧
  PrinEntryOK d.2.2.2.1

/-- Honest pause: the pause payload fits query `t` and the state is honest. -/
@[expose] def ShcrHonestPauseV {S : Setup} (t : AuthQuery S) (d : (embedTy pauseTy).denote)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) : Prop :=
  ShcrPauseOK t (projVal pauseTy d) ∧ ShcrHonestStV s

/-- Honest-run state invariant of `shcrAuth1KeyKindProgH`. -/
@[expose] def ShcrHonestSt {S : Setup} {b : QueryBudget} :
    (shcrAuth1KeyKindProgH S b).σ.denote → Prop :=
  fun s => ShcrHonestStV s

/-- Honest pause invariant: payload fits the paused query and the state is honest. -/
@[expose] def ShcrHonestPause {S : Setup} {b : QueryBudget} :
    AuthQuery S → (shcrAuth1KeyKindProgH S b).π.denote → (shcrAuth1KeyKindProgH S b).σ.denote →
      Prop :=
  fun t pv s => ShcrHonestPauseV t pv s

private def SendQOf {S : Setup} (t : AuthQuery S) (xv : sendQTy.denote) : Prop :=
  (∃ u i bu, t = .sendOPK u i bu xv.2.2.2.1 xv.2.2.2.2) ∨
  (∃ u i bu, t = .sendNoOPK u i bu xv.2.2.2.1 xv.2.2.2.2)

private def RecvQOf {S : Setup} (t : AuthQuery S) (xv : recvQTy.denote) : Prop :=
  (∃ k j o msg, t = .recvOPK k j o msg ∧
    xv.2.2.2.1.2.2.2.2.2 = msg.hdr.kemCt ∧ xv.2.2.2.2.2.2 = msg.aeadCt) ∨
  (∃ k j l msg, t = .recvNoOPK k j l msg ∧
    xv.2.2.2.1.2.2.2.2.2 = msg.hdr.kemCt ∧ xv.2.2.2.2.2.2 = msg.aeadCt)

private abbrev TQ : (g : PTag) → g.dom.denote → Prop := fun _ _ => True

private abbrev HWP {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  LegWP (pullAns HonestPrimAns) TQ c ρ P

private def BaseStepOK (r : RS.denote) : Prop :=
  (∀ {S : Setup} (t : AuthQuery S), RespFit t r.1) ∧ CkBaseInv r.2

private def StepOK {S : Setup} (t : AuthQuery S) (r : SCS.denote) : Prop :=
  RespFit t r.1 ∧ ShcrBaseOK r.2

private def PreStepOK {S : Setup} (t : AuthQuery S)
    (o : (Ty.opt (.prod (B 1568) pauseTy)).denote) : Prop :=
  ∀ p, o = some p → ShcrPauseOK t p.2

private theorem legWP_gQ_mono {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ₁ gQ₂ : ∀ g : PTag, g.dom.denote → Prop} (hQ : ∀ g x, gQ₁ g x → gQ₂ g x)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} :
    (c : Comp pqxdhOps pqPrimIface Γ t) → {ρ : Env Γ} → {P : t.denote → Prop} →
    LegWP gAns gQ₁ c ρ P → LegWP gAns gQ₂ c ρ P
  | .ret _, _, _, h => h
  | .sample _ _, _, _, h => h
  | .query _ _, _, _, h => ⟨hQ _ _ h.1, h.2⟩
  | .bind c k, _, _, h => legWP_gQ_mono hQ c (LegWP.mono c (fun _ hx => legWP_gQ_mono hQ k hx) h)
  | .ite b c d, ρ, _, h => by
      dsimp only [LegWP] at h ⊢
      split_ifs with hb
      · exact legWP_gQ_mono hQ c (by simpa [hb] using h)
      · exact legWP_gQ_mono hQ d (by simpa [hb] using h)
  | .caseOpt e n s, ρ, _, h => by
      dsimp only [LegWP] at h ⊢
      cases he : e.eval ρ with
      | none => exact legWP_gQ_mono hQ n (by simpa [he] using h)
      | some x => exact legWP_gQ_mono hQ s (by simpa [he] using h)
  | .caseSum e l r, ρ, _, h => by
      dsimp only [LegWP] at h ⊢
      cases he : e.eval ρ with
      | inl x => exact legWP_gQ_mono hQ l (by simpa [he] using h)
      | inr x => exact legWP_gQ_mono hQ r (by simpa [he] using h)
  | .findM _ _ p, _, _, h => ⟨fun x hx => legWP_gQ_mono hQ p (h.1 x hx), h.2⟩
  | .anyM _ _ p, _, _, h => ⟨fun x hx => legWP_gQ_mono hQ p (h.1 x hx), h.2⟩
  | .mapM _ _ f, _, _, h => ⟨fun x hx => legWP_gQ_mono hQ f (h.1 x hx), h.2⟩
  | .consumeFirstM _ _ p _, _, _, h => ⟨fun x hx => legWP_gQ_mono hQ p (h.1 x hx), h.2⟩
  | .iter _ _ body, _, _, h => ⟨fun a => legWP_gQ_mono hQ body (h.1 a), h.2⟩
  | .foldM _ _ _ f, _, _, h => ⟨fun x hx acc => legWP_gQ_mono hQ f (h.1 x hx acc), h.2⟩

private theorem projVal_sampOk' (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (s : PSamp) (ρ : Env Γ) {y : (embedTy s.ty).denote}
    (hy : y ∈ gsupp pqAuthPrimIface A
      (wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiAuthPrim s) ρ)) :
    SampOk s (projVal s.ty y) := by
  cases s with
  | bool => trivial
  | index N => exact gsupp_mapSamp_index A N ρ hy
  | bytes32 => exact gsupp_mapSamp_bytes32 A ρ hy
  | random64 => exact gsupp_mapSamp_random64 A ρ hy
  | drKey96 => exact gsupp_mapSamp_drKey96 A ρ hy
  | msgKeys80 => exact gsupp_mapSamp_msgKeys80 A ρ hy

private theorem query_gsupp (A : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqSig)} (g : PTag) (e : Expr pqxdhOps Γ g.dom) (ρ : Env Γ) :
    ∀ y ∈ gsupp pqAuthPrimIface A
      (wireEval (mapComp tlAuthPrim (Comp.query (I := pqPrimIface) g e)) (embedEnv ρ)),
      pullAns A g (e.eval ρ) (projVal g.cod y) := by
  intro y hy
  cases g with
  | x25519 => have h := gsupp_query_inr_subset A (.inl .x25519) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | x25519Base => have h := gsupp_query_inr_subset A (.inl .x25519Base) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | isCanonical => have h := gsupp_query_inr_subset A (.inl .isCanonical) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | pow8 => have h := gsupp_query_inr_subset A (.inl .pow8) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | sigPkGen => have h := gsupp_query_inr_subset A (.inl .sigPkGen) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | sigSign m => have h := gsupp_query_inr_subset A (.inl (.sigSign m)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | sigVerify m => have h := gsupp_query_inr_subset A (.inl (.sigVerify m)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | kemKeyGen => have h := gsupp_query_inr_subset A (.inl .kemKeyGen) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | kemEncaps => have h := gsupp_query_inr_subset A (.inl .kemEncaps) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; cases y <;> exact h
  | kemDecaps => have h := gsupp_query_inr_subset A (.inl .kemDecaps) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; cases y <;> exact h
  | hkdfDerive96 w => have h := gsupp_query_inr_subset A (.inl (.hkdfDerive96 w)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | rootCreateChain => have h := gsupp_query_inr_subset A (.inr .rootCreateChain) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | chainKdfSeed => have h := gsupp_query_inr_subset A (.inr .chainKdfSeed) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | chainKdfNext => have h := gsupp_query_inr_subset A (.inr .chainKdfNext) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | spqrInitSend p c => have h := gsupp_query_inr_subset A (.inr (.spqrInitSend p c)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; rcases y with _ | ⟨_, _ | _, _⟩ <;> exact h
  | spqrInitRecv p c => have h := gsupp_query_inr_subset A (.inr (.spqrInitRecv p c)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; rcases y with _ | ⟨_, _ | _⟩ <;> exact h
  | deriveMsgKeys s => have h := gsupp_query_inr_subset A (.inr (.deriveMsgKeys s)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | aeadEnc a m c => have h := gsupp_query_inr_subset A (.inr (.aeadEnc a m c)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; exact h
  | aeadDec a c m => have h := gsupp_query_inr_subset A (.inr (.aeadDec a c m)) ((mapExpr e).eval (embedEnv ρ)) hy; rw [mapExpr_eval e ρ] at h; cases y <;> exact h

private theorem legWP_gsupp (A : AnsPred pqAuthPrimIface) {gQ : (g : PTag) → g.dom.denote → Prop} :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) {P : t.denote → Prop},
      LegWP (pullAns A) gQ c ρ P →
      ∀ y ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) (embedEnv ρ)),
        P (projVal t y)
  | _, _, .ret e, ρ, _, h => fun y hy => by
      have heq := mem_gsupp_pure hy
      rw [mapExpr_eval e ρ] at heq; rw [heq, projVal_embedVal]; exact h
  | _, _, .sample s _, ρ, _, h => fun y hy => h _ (projVal_sampOk' A s (embedEnv ρ) hy)
  | _, _, .query g e, ρ, _, h => fun y hy => h.2 _ (query_gsupp A g e ρ y hy)
  | _, _, .bind c k, ρ, _, h => fun y hy => by
      obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
      exact legWP_gsupp A k (.cons (projVal _ x) ρ) (legWP_gsupp A c ρ h x hx) y
        (by simpa only [embedEnv, embedVal_projVal] using hy')
  | _, _, .ite b c d, ρ, _, h => by
      dsimp only [mapComp, wireEval, LegWP] at h ⊢; rw [mapExpr_eval b ρ]
      cases hb : b.eval ρ <;>
        [simp only [embedVal, Bool.false_eq_true, ↓reduceIte]; simp only [embedVal, ↓reduceIte]] <;>
        [exact legWP_gsupp A d ρ (by simpa [hb] using h); exact legWP_gsupp A c ρ (by simpa [hb] using h)]
  | _, _, .caseOpt e n s, ρ, _, h => by
      dsimp only [mapComp, wireEval, LegWP] at h ⊢; rw [mapExpr_eval e ρ]
      cases he : e.eval ρ with
      | none => exact legWP_gsupp A n ρ (by simpa [he] using h)
      | some x => exact legWP_gsupp A s (.cons x ρ) (by simpa [he] using h)
  | _, _, .caseSum e l r, ρ, _, h => by
      dsimp only [mapComp, wireEval, LegWP] at h ⊢; rw [mapExpr_eval e ρ]
      cases he : e.eval ρ with
      | inl x => exact legWP_gsupp A l (.cons x ρ) (by simpa [he] using h)
      | inr x => exact legWP_gsupp A r (.cons x ρ) (by simpa [he] using h)
  | _, _, .findM K l p, ρ, P, h => fun y hy => by
      cases y with
      | none => exact h.2.1
      | some v =>
          have hmem := List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy)
          rw [mapExpr_eval l ρ] at hmem; simp only [embedVal, List.mem_map] at hmem
          obtain ⟨x, hxmem, hxeq⟩ := hmem
          change P (some (projVal _ v))
          rw [show projVal _ v = x by rw [← hxeq, projVal_embedVal]]
          exact h.2.2 x hxmem
  | _, _, .anyM _ _ _, _, _, h => fun y _ => by cases y <;> [exact h.2.1; exact h.2.2]
  | _, _, .mapM _ _ _, _, _, h => fun _ _ => h.2 _
  | _, _, .consumeFirstM _ _ _ _, _, _, h => fun _ _ => h.2 _
  | _, _, .iter _ _ _, _, _, h => fun _ _ => h.2 _
  | _, _, .foldM _ _ _ _, _, _, h => fun _ _ => h.2 _

/-! ## 2. Step definitions, shared `HWP` combinators & `RespFit` helpers -/

private def baseStepC (arg : Ty pqSig)
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) :
    Comp pqxdhOps pqPrimIface [.prod authStateTy arg] RS :=
  letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => step st x

private def genSpkStepC (S : Setup) (K_on : ℕ) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)] SCS :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S K_on s x

private def sendPreStepC (S : Setup) (K_on : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy)) :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
  bindV (tryPauseC S K_on opk s x) fun p =>
  .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt (v p) .noneE fun d =>
    .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu (v d))) (v d)))

private def sendStepHC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] SCS :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrSendKC
      S K_on K_ro opk s x

private def recvStepC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy recvQTy] SCS :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    shcrAcceptKB S K_on K_ro opk s x

private def resumeStepC (K_on1 K_ro : ℕ) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))] SCS :=
  letV (.fst (.var .zero)) fun s =>
  letV (.fst (.snd (.var (.succ .zero)))) fun d =>
  letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc =>
  shcrResumeKC K_on1 K_ro sc d s

private def roArmC (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface
      (_root_.ReductionDsl.PB 192 :: .prod (embedTy shcrStTy) roBothAvlTy :: Γ)
      (.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)) :=
  .bind (roBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0)
      (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))

private def roRootArmC (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps pqAuthPrimIface
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) ::
        .prod (embedTy shcrStTy) roBothAvlTy :: Γ)
      (.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)) :=
  .bind (roRootBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0)
      (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))

@[simp] private theorem eval_v_refl {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (x : Var Γ τ) (ρ : Env Γ) : (@v Γ Γ τ (@Ext.refl Γ) x).eval ρ = ρ.get x := rfl

@[simp] private theorem eval_v_step {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} {h : Ext Γ Δ}
    (x : Var Γ τ) (y : σ.denote) (ρ : Env Δ) :
    (@v Γ (σ :: Δ) τ (@Ext.step Γ Δ σ h) x).eval (.cons y ρ) = (@v Γ Δ τ h x).eval ρ := rfl

private theorem hwp_triv {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop} :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    (c : Comp pqxdhOps pqPrimIface Γ t) → (ρ : Env Γ) → LegWP gAns TQ c ρ (fun _ => True)
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _, _ => fun _ _ => trivial
  | _, _, .query _ _, _ => ⟨trivial, fun _ _ => trivial⟩
  | _, _, .bind c k, ρ => LegWP.mono c (fun x _ => hwp_triv k (.cons x ρ)) (hwp_triv c ρ)
  | _, _, .ite _ c d, ρ => by dsimp only [LegWP]; split <;> [exact hwp_triv c ρ; exact hwp_triv d ρ]
  | _, _, .caseOpt _ n s, ρ => by dsimp only [LegWP]; split <;> [exact hwp_triv n ρ; exact hwp_triv s _]
  | _, _, .caseSum _ l r, ρ => by dsimp only [LegWP]; split <;> [exact hwp_triv l _; exact hwp_triv r _]
  | _, _, .findM _ _ p, _ => ⟨fun _ _ => hwp_triv p _, trivial, fun _ _ => trivial⟩
  | _, _, .anyM _ _ p, _ => ⟨fun _ _ => hwp_triv p _, trivial, trivial⟩
  | _, _, .mapM _ _ f, _ => ⟨fun _ _ => hwp_triv f _, fun _ => trivial⟩
  | _, _, .consumeFirstM _ _ p _, _ => ⟨fun _ _ => hwp_triv p _, fun _ => trivial⟩
  | _, _, .iter _ _ body, _ => ⟨fun _ => hwp_triv body _, fun _ => trivial⟩
  | _, _, .foldM _ _ _ f, _ => ⟨fun _ _ _ => hwp_triv f _, fun _ => trivial⟩

private theorem ite_prop {b : Bool} {P Q : Prop} (ht : P) (hf : Q) :
    (if (b = true) then P else Q) := by cases b <;> [exact hf; exact ht]

private theorem hwp_ret {Γ : List (Ty pqSig)} {a : Ty pqSig} {e : Expr pqxdhOps Γ a} {ρ : Env Γ}
    {P : a.denote → Prop} (h : P (e.eval ρ)) : HWP (.ret e) ρ P := h

private theorem hwp_letU {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x : a.denote, HWP (k .zero) (.cons x ρ) P) : HWP (letV e k) ρ P := h (e.eval ρ)

private theorem hwp_letE {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x : a.denote, x = e.eval ρ → HWP (k .zero) (.cons x ρ) P) : HWP (letV e k) ρ P :=
  h (e.eval ρ) rfl

private theorem hwp_letas {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (v₀ : a.denote) (he : e.eval ρ = v₀) (h : HWP (k .zero) (.cons v₀ ρ) P) :
    HWP (letV e k) ρ P := by dsimp only [HWP, letV, Comp.letC, LegWP]; rwa [he]

private theorem hwp_iteC {Γ : List (Ty pqSig)} {a : Ty pqSig} {cond : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env Γ} {P : a.denote → Prop}
    (hc : HWP c ρ P) (hd : HWP d ρ P) : HWP (.iteC cond c d) ρ P := by
  dsimp only [HWP, Comp.iteC, LegWP]; cases cond.eval ρ <;> [exact hd; exact hc]

private theorem hwp_iteH {Γ : List (Ty pqSig)} {t : Ty pqSig} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (hc : b.eval ρ = true → HWP c ρ P) (hd : b.eval ρ = false → HWP d ρ P) :
    HWP (.ite b c d) ρ P := by
  dsimp only [HWP, LegWP]; cases h : b.eval ρ <;> [exact hd h; exact hc h]

private theorem hwp_caseOptV {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ (.opt a)}
    {kn : Comp pqxdhOps pqPrimIface Γ b}
    {ks : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hn : HWP kn ρ P) (hs : ∀ x, e.eval ρ = some x → HWP (ks .zero) (.cons x ρ) P) :
    HWP (caseOptV e kn ks) ρ P := by
  dsimp only [HWP, caseOptV, Comp.caseOptC, LegWP]
  cases he : e.eval ρ with | none => exact hn | some x => exact hs x he

private theorem hwp_bindV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ}
    {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : HWP c ρ R) (hk : ∀ x, R x → HWP (k .zero) (.cons x ρ) P) :
    HWP (bindV c k) ρ P := LegWP.mono c hk hc

private theorem hwp_bindV_triv {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a) (hc : NoVarLenPrimB c = true)
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : a.denote, HWP (k .zero) (.cons x ρ) P) : HWP (bindV c k) ρ P :=
  hwp_bindV (legWP_gQ_mono (fun _ _ _ => trivial) c
    (legWP_triv_of_noVarLen (pullAns HonestPrimAns) 0 0 0 c ρ hc)) (fun x _ => hk x)

private theorem hwp_sampleBytes32 {Γ : List (Ty pqSig)} {b : Ty pqSig}
    {k : Var (B 32 :: Γ) (B 32) → Comp pqxdhOps pqPrimIface (B 32 :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : Bytes, x.length = 32 → HWP (k .zero) (.cons x ρ) P) :
    HWP (bindV .sampleBytes32 k) ρ P := hk

private theorem hwp_queryPrim {Γ : List (Ty pqSig)} (g : PTag) {e : Expr pqxdhOps Γ g.dom}
    {b : Ty pqSig} {k : Var (g.cod :: Γ) g.cod → Comp pqxdhOps pqPrimIface (g.cod :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ y : g.cod.denote, pullAns HonestPrimAns g (e.eval ρ) y → HWP (k .zero) (.cons y ρ) P) :
    HWP (bindV (.queryPrim g e) k) ρ P := ⟨trivial, hk⟩

private theorem hwp_hkdfOrRoC {K : ℕ} {Γ Δ : List (Ty pqSig)}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) (ρ : Env Δ)
    (hRo : ∀ e ∈ roListV ((v st).eval ρ), DrKeyBytes32 e.2) :
    HWP (hkdfOrRoC K true st sec) ρ
      (fun drOut => DrKeyBytes32 drOut.1 ∧ ∀ e ∈ drOut.2, DrKeyBytes32 e.2) :=
  legWP_gQ_mono (fun _ _ _ => trivial) _
    (legWP_hs_hkdfOrRoC_true (pullAns HonestPrimAns) 0 0 0 K st sec ρ
      (fun e he => ⟨hRo e he, hRo⟩)
      (fun dk hdk => ⟨hdk.toLe32, fun e he => by
        rcases List.mem_cons.mp he with rfl | hm; exact hdk.toLe32; exact hRo e hm⟩))

private theorem hwp_rootRoC {K : ℕ} {Γ Δ : List (Ty pqSig)}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hRt : ∀ er ∈ rootListV ((v st).eval ρ), Pair32Bytes32 er.2) :
    HWP (rootRoC K st rk dh) ρ
      (fun rkOut => Pair32Bytes32 rkOut.1 ∧ ∀ er ∈ rkOut.2, Pair32Bytes32 er.2) :=
  legWP_gQ_mono (fun _ _ _ => trivial) _
    (legWP_hs_rootRoC (pullAns HonestPrimAns) 0 0 0 K st rk dh ρ
      (fun er her => ⟨hRt er her, hRt⟩)
      (fun _ _ hrk hck => ⟨⟨hrk.le, hck.le⟩, fun er her => by
        rcases List.mem_cons.mp her with rfl | hm; exact ⟨hrk.le, hck.le⟩; exact hRt er hm⟩))

private theorem ckBaseInv_hs_stUpd {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ authStateTy)
    (secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv) (ρ : Env Γ)
    (hP : ∀ x ∈ prin.eval ρ, PrinEntryOK x.2) (hS : ∀ x ∈ spks.eval ρ, SpkEntryOK x.2)
    (hO : ∀ x ∈ opks.eval ρ, OpkEntryOK x.2) (hRo : ∀ x ∈ ro.eval ρ, DrKeyBytes32 x.2)
    (hRt : ∀ x ∈ root.eval ρ, Pair32Bytes32 x.2) :
    CkBaseInv ((stUpd e secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE
      ro root adv).eval ρ) := ⟨hP, hS, hO, hRo, hRt⟩

private theorem shcrBaseOK_scUpd {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ shcrStTy)
    (base cnt iR rR chosen) (ρ : Env Γ)
    (hs : ShcrBaseOK (e.eval ρ)) (hb : CkBaseInv (base.eval ρ)) :
    ShcrBaseOK ((scUpd e base cnt iR rR chosen).eval ρ) := ⟨hb, hs.tpk_ok, hs.tsk_ok⟩

private theorem respFit_none {S : Setup} (t : AuthQuery S) :
    RespFit t (Sum.inl () : _root_.SignalPqxdh.Security.ReductionDsl.authRespTy.denote) := by
  cases t <;> trivial

private theorem respFit_initPrin {S : Setup} (t : AuthQuery S) (a b : Bytes)
    (ha : a.length ≤ 32) (hb : b.length ≤ 32) :
    RespFit t (Sum.inr (Sum.inl (a, b)) : _root_.SignalPqxdh.Security.ReductionDsl.authRespTy.denote) := by
  cases t <;> exact ⟨ha, hb⟩

private theorem respFit_pk {S : Setup} (t : AuthQuery S) (a : Bytes) (ha : a.length ≤ 32) :
    RespFit t (Sum.inr (Sum.inr (Sum.inl a)) : _root_.SignalPqxdh.Security.ReductionDsl.authRespTy.denote) := by
  cases t <;> exact ha

private theorem respFit_corr {S : Setup} (t : AuthQuery S) (a b : Bytes)
    (ha : a.length ≤ 32) (hb : b.length ≤ 32) :
    RespFit t (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b)))) :
      _root_.SignalPqxdh.Security.ReductionDsl.authRespTy.denote) := by
  cases t <;> exact ⟨ha, hb⟩

private theorem respFit_bundle {S : Setup} (t : AuthQuery S)
    (b : _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy.denote)
    (h1 : b.1.length ≤ 32) (h2 : b.2.2.1.length ≤ 32) (h3 : b.2.2.2.1.length ≤ 64)
    (h4 : ∀ p, b.2.2.2.2.1 = some p → p.2.length ≤ 32) (h5 : b.2.2.2.2.2.2.1.length ≤ 1568)
    (h6 : b.2.2.2.2.2.2.2.length ≤ 64) :
    RespFit t (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))) :
      _root_.SignalPqxdh.Security.ReductionDsl.authRespTy.denote) := by
  cases t <;> exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem respFit_recvUnfresh {S : Setup} {t : AuthQuery S} {xv : recvQTy.denote}
    (hx : RecvQOf t xv) {dk : drKeyTy.denote} {rk ck pt : Bytes}
    (hkem : xv.2.2.2.1.2.2.2.2.2.length = kyberCtLen) (hdk : DrKeyBytes32 dk)
    (hrk : rk.length ≤ 32) (hck : ck.length ≤ 32) (hpt : pt.length ≤ xv.2.2.2.2.2.2.length) :
    RespFit t (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, (rk, (ck, pt)))))))))))) := by
  rcases hx with ⟨k, j, o, msg, rfl, h1, h2⟩ | ⟨k, j, l, msg, rfl, h1, h2⟩ <;>
    (rw [h1] at hkem; rw [h2] at hpt; exact ⟨hkem, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hpt⟩)

private theorem respFit_sendOpt {S : Setup} {t : AuthQuery S} {m0 m1 : Bytes}
    (ht : (∃ u i bu, t = .sendOPK u i bu m0 m1) ∨ (∃ u i bu, t = .sendNoOPK u i bu m0 m1))
    (hmEq : m0.length = m1.length) {pp : Option (ℕ × principalEntryTy.denote)}
    {dk : drKeyTy.denote} {rk ck : Bytes} {wm : preKeyMsgTy.denote}
    (hdk : DrKeyBytes32 dk) (hrk : rk.length ≤ 32) (hck : ck.length ≤ 32)
    (hikA : wm.1.1.length ≤ 32) (hekA : wm.1.2.1.length ≤ 32)
    (hkemCt : wm.1.2.2.2.2.2.length ≤ 1568) (hephA : wm.2.1.length ≤ 32)
    (hpq : wm.2.2.1.length ≤ 8192) (hct : wm.2.2.2.length ≤ m0.length + 24) :
    RespFit t (match pp with
      | none => .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, (rk, (ck, wm)))))))))
      | some _ => .inr (.inr (.inr (.inr (.inr (.inl wm)))))) := by
  cases pp with
  | none =>
      rcases ht with ⟨u, i, bu, rfl⟩ | ⟨u, i, bu, rfl⟩ <;>
        exact ⟨hmEq, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hikA, hekA, hkemCt, hephA, hpq, hct⟩
  | some _ =>
      rcases ht with ⟨u, i, bu, rfl⟩ | ⟨u, i, bu, rfl⟩ <;>
        exact ⟨hmEq, hikA, hekA, hkemCt, hephA, hpq, hct⟩

/-! ## 3. Per-arm `HWP` proofs (offline, send, recv, resume, init) -/

private theorem initPrinStep_hwp (F : AuthKindFuels) (st : authStateTy.denote) (u : ℕ)
    (hs : CkBaseInv st) :
    HWP (baseStepC .nat (fun st u => initPrin1KeyKB F st u)) (.cons (st, u) .nil) BaseStepOK := by
  unfold baseStepC initPrin1KeyKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.initPrin1KeyFuelB
  dsimp only [letV, bindV, Comp.letC, Comp.iteC, Comp.queryPrim, Comp.sampleBytes32, HWP, LegWP]
  split_ifs
  · exact ⟨fun t => respFit_none t, hs⟩
  · refine fun s0 hs0 => ⟨trivial, fun y hy => ⟨fun t =>
      respFit_initPrin t _ _ (honest_x25519Base hy).le (honest_x25519Base hy).le, ?_⟩⟩
    refine ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun e he => ?_)
      hs.spk_ok hs.opk_ok hs.ro_ok hs.root_ok
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨hs0.le, (honest_x25519Base hy).le, hs0.le, (honest_x25519Base hy).le⟩
    · exact hs.prin_ok e hm

private theorem corruptStep_hwp (F : AuthKindFuels) (st : authStateTy.denote) (u : ℕ)
    (hs : CkBaseInv st) :
    HWP (baseStepC .nat (fun st u => corruptKB F st u)) (.cons (st, u) .nil) BaseStepOK := by
  unfold baseStepC corruptKB _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.corruptB
  dsimp only [letV, caseOptV, Comp.letC, HWP, LegWP]
  split
  · exact ⟨fun t => respFit_none t, hs⟩
  · rename_i e hf
    have heOK := hs.prin_ok e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
    refine ⟨fun t => respFit_corr t _ _ heOK.1 heOK.2.2.1,
      ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun e' he' => ?_)
        hs.spk_ok hs.opk_ok hs.ro_ok hs.root_ok⟩
    simp only [eMap, Expr.eval, List.mem_map] at he'
    obtain ⟨e0, he0, rfl⟩ := he'
    have h0 := hs.prin_ok e0 (List.mem_of_mem_take he0)
    split_ifs <;> exact h0

private theorem genOpkStep_hwp (F : AuthKindFuels) (st : authStateTy.denote) (x : ℕ × ℕ × ℕ)
    (hs : CkBaseInv st) :
    HWP (baseStepC (.prod .nat (.prod .nat .nat)) (fun st x => genOpkKB F st x))
      (.cons (st, x) .nil) BaseStepOK := by
  unfold baseStepC genOpkKB _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.genOpkB
  dsimp only [letV, bindV, Comp.letC, Comp.iteC, Comp.queryPrim, Comp.sampleBytes32, HWP, LegWP]
  split_ifs
  · exact ⟨fun t => respFit_none t, hs⟩
  · refine fun sk hsk => ⟨trivial, fun pk hpk => ⟨fun t => respFit_pk t _ (honest_x25519Base hpk).le,
      ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hs.prin_ok hs.spk_ok (fun e he => ?_) hs.ro_ok hs.root_ok⟩⟩
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨hsk.le, (honest_x25519Base hpk).le⟩
    · exact hs.opk_ok e hm

private theorem registerStep_hwp (st : authStateTy.denote) (sk : (B 32).denote) (hs : CkBaseInv st) :
    HWP (baseStepC (B 32) (fun st sk => registerKB st sk)) (.cons (st, sk) .nil) BaseStepOK := by
  unfold baseStepC registerKB _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.registerB
  dsimp only [letV, bindV, Comp.letC, Comp.iteC, Comp.queryPrim, HWP, LegWP]
  split_ifs
  · exact ⟨fun t => respFit_none t, hs⟩
  · exact ⟨trivial, fun y hy => ⟨trivial, fun _ _ => ⟨fun t => respFit_pk t _ (honest_x25519Base hy).le,
      ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hs.prin_ok hs.spk_ok hs.opk_ok hs.ro_ok hs.root_ok⟩⟩⟩

private theorem genSpkB_hwp (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) (hb : CkBaseInv ((v st).eval ρ)) :
    HWP (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.genSpkB K st x) ρ BaseStepOK := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.genSpkB
  dsimp only [bindV, caseOptV, Comp.iteC, Comp.caseOptC, Comp.sampleBytes32, Comp.sampleRandom64,
    Comp.queryPrim, HWP, LegWP]
  split_ifs; · exact ⟨fun t => respFit_none t, hb⟩
  split; · exact ⟨fun t => respFit_none t, hb⟩
  rename_i hf
  have huOK := hb.prin_ok _ (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine fun _ hsk => ⟨trivial, fun _ hpk => fun _ _ => ⟨trivial, fun _ hs1 => fun _ _ =>
      ⟨trivial, fun _ hkp => fun _ _ => ⟨trivial, fun _ hs2 => ?_⟩⟩⟩⟩
  have hkp' := honest_kemKeyGen hkp
  refine ⟨fun t => respFit_bundle t _ huOK.2.1 (honest_x25519Base hpk).le (honest_sigSign hs1).le
    (fun p hp => nomatch hp) hkp'.1.le (honest_sigSign hs2).le,
    ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb.prin_ok (fun e he => ?_)
      hb.opk_ok hb.ro_ok hb.root_ok⟩
  rcases List.mem_cons.mp he with rfl | hm
  · exact ⟨hsk.le, (honest_x25519Base hpk).le, (honest_sigSign hs1).le, hkp'.2.le, hkp'.1.le,
      (honest_sigSign hs2).le⟩
  · exact hb.spk_ok e hm

private theorem genSpkStep_hwp (S : Setup) (K_on : ℕ) (sc : shcrStTy.denote) (x : ℕ × ℕ)
    (hs : ShcrBaseOK sc) :
    HWP (genSpkStepC S K_on) (.cons (sc, x) .nil)
      (fun r => (∀ {S' : Setup} (t : AuthQuery S'), RespFit t r.1) ∧ ShcrBaseOK r.2) := by
  unfold genSpkStepC _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.queryPrim, Comp.sampleBytes32,
    Comp.sampleRandom64, HWP, LegWP]
  split
  · unfold onBase; dsimp only [bindV, letV, Comp.letC, LegWP]
    exact LegWP.mono _ (fun _ h => ⟨h.1, h.2, hs.tpk_ok, hs.tsk_ok⟩) (genSpkB_hwp K_on _ _ _ hs.base)
  split
  · unfold onBase; dsimp only [bindV, letV, Comp.letC, LegWP]
    exact LegWP.mono _ (fun _ h => ⟨h.1, h.2, hs.tpk_ok, hs.tsk_ok⟩) (genSpkB_hwp K_on _ _ _ hs.base)
  split; · exact ⟨fun t => respFit_none t, hs⟩
  split; · exact ⟨fun t => respFit_none t, hs⟩
  rename_i hf
  refine fun _ hsk => ⟨trivial, fun _ hpk => fun _ _ => ⟨trivial, fun _ hs1 => fun _ _ =>
    ⟨trivial, fun _ hs2 => ?_⟩⟩⟩
  have huOK := hs.base.prin_ok _ (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine ⟨fun t => respFit_bundle t _ huOK.2.1 (honest_x25519Base hpk).le (honest_sigSign hs1).le
    (fun p hp => nomatch hp) hs.tpk_ok (honest_sigSign hs2).le,
    ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs.base.prin_ok (fun e he => ?_)
      hs.base.opk_ok hs.base.ro_ok hs.base.root_ok, hs.tpk_ok, hs.tsk_ok⟩
  rcases List.mem_cons.mp he with rfl | hm
  · exact ⟨hsk.le, (honest_x25519Base hpk).le, (honest_sigSign hs1).le, hs.tsk_ok, hs.tpk_ok,
      (honest_sigSign hs2).le⟩
  · exact hs.base.spk_ok e hm

private theorem shcrInitStep_hwp (S : Setup) (M : ℕ) (x : (Ty.prod (B 1568) (B 3168)).denote)
    (hx : x.1.length ≤ 1568 ∧ x.2.length ≤ 3168) :
    HWP (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC S M) (.cons x .nil)
      (fun r => ShcrBaseOK r.2) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC
  split_ifs
  all_goals dsimp only [bindV, Comp.sampleBool, Comp.sampleIndex, HWP, LegWP]
  all_goals intros
  all_goals exact ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ h => (by cases h)⟩, hx.1, hx.2⟩

private def PcOK (xv : sendQTy.denote) (d : pauseTy.denote) : Prop :=
  d.2.2.1 = (xv.2.2.2.1, xv.2.2.2.2) ∧ d.2.2.1.1.length = d.2.2.1.2.length ∧
    d.2.2.2.2.2.length = d.2.2.1.1.length ∧ PrinEntryOK d.2.2.2.1

private theorem wp_rb {Γ : List (Ty pqSig)} {a b : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {k : Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : HWP k (.cons (e.eval ρ) ρ) P) : HWP (.bind (.ret e) k) ρ P := h

private theorem ite_len {α : Type} (b1 b2 : Bool) (m0 m1 : List α) (h : m0.length = m1.length) :
    (if b1 = true then (if b2 = true then m1 else m0) else m0).length = m0.length := by
  cases b1 <;> cases b2 <;> simp [h]

private theorem preCheck_body_hwp {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hst : CkBaseInv ((v st).eval ρ)) (opk : Bool) (S : Setup) (K : ℕ) (hoisted : Bool) :
    HWP (if hoisted then _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S K opk st x
         else preCheckC S K opk st x) ρ
      (fun pc => ∀ d, pc = some d → PcOK ((v x).eval ρ) d) := by
  cases hoisted <;>
    (simp only [↓reduceIte, Bool.false_eq_true];
     first | unfold preCheckC | unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC) <;>
    (dsimp only [letV, Comp.letC, Comp.iteC];
     refine wp_rb (wp_rb (wp_rb (wp_rb ?_)));
     refine hwp_iteH (fun _ _ h => by cases h) fun hlen =>
       hwp_iteH (fun _ _ h => by cases h) fun _ =>
       hwp_caseOptV (hwp_ret (fun _ h => by cases h)) fun uE huE =>
       hwp_bindV (hwp_triv _ _) fun _ _ => wp_rb <|
       hwp_iteH (fun _ _ h => by cases h) fun _ =>
       hwp_bindV (hwp_triv _ _) fun _ _ =>
       hwp_iteH (fun _ _ h => by cases h) fun _ => ?_;
     rintro d ⟨⟩;
     have hl : ((v x).eval ρ).2.2.2.1.length = ((v x).eval ρ).2.2.2.2.length := by
       have h' : (!decide (((v x).eval ρ).2.2.2.1.length = ((v x).eval ρ).2.2.2.2.length)) = false := hlen
       simpa using h'
     exact ⟨rfl, hl, ite_len _ _ _ _ hl, hst.prin_ok uE (List.mem_of_mem_take (List.mem_of_find?_eq_some huE))⟩)

private theorem preCheckC_hwp (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hst : CkBaseInv ((v st).eval ρ)) :
    HWP (preCheckC S K opk st x) ρ (fun pc => ∀ d, pc = some d → PcOK ((v x).eval ρ) d) :=
  preCheck_body_hwp st x ρ hst opk S K false

private theorem preCheckHC_hwp (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hst : CkBaseInv ((v st).eval ρ)) :
    HWP (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S K opk st x) ρ
      (fun pc => ∀ d, pc = some d → PcOK ((v x).eval ρ) d) :=
  preCheck_body_hwp st x ρ hst opk S K true

private theorem pauseOK_of {S : Setup} {t : AuthQuery S} {xv : sendQTy.denote} {d : pauseTy.denote}
    (hx : SendQOf t xv) (h : PcOK xv d) : ShcrPauseOK t d := by
  obtain ⟨heq, h1, h2, h3⟩ := h
  exact ⟨by rw [congrArg Prod.fst heq, congrArg Prod.snd heq]; exact hx, h1, h2, h3⟩

private theorem tryPauseC_hwp (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hs : ShcrBaseOK ((v s).eval ρ)) :
    HWP (tryPauseC S K opk s x) ρ (fun p => ∀ d, p = some d → PcOK ((v x).eval ρ) d) := by
  unfold HWP tryPauseC
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, LegWP]
  refine ite_prop (fun _ h => by cases h) ?_
  refine LegWP.mono _ (fun pc hpc => ?_) (preCheckC_hwp S K opk _ _ _ (by exact hs.base))
  cases pc with
  | none => intro _ h; cases h
  | some d =>
      refine LegWP.mono _ (fun ok _ d' hd' => ?_) (hwp_triv (checkSigsC S K _ _) _)
      cases ok with
      | false => cases hd'
      | true =>
          change (if _ then some d else none) = some d' at hd'
          split_ifs at hd'; cases hd'; exact hpc d rfl

private theorem sendPreStep_hwp (S : Setup) (K_on : ℕ) (opk : Bool) {t : AuthQuery S}
    (sc : shcrStTy.denote) (xv : sendQTy.denote) (hs : ShcrBaseOK sc) (hx : SendQOf t xv) :
    HWP (sendPreStepC S K_on opk) (.cons (sc, xv) .nil) (PreStepOK t) := by
  unfold HWP sendPreStepC
  dsimp only [letV, bindV, Comp.letC, LegWP]
  refine LegWP.mono _ (fun p hp o ho => ?_) (tryPauseC_hwp S K_on opk _ _ _ hs)
  cases p with | none => cases ho | some d => cases ho; exact pauseOK_of hx (hp d rfl)

private theorem shcrFinishSendKC_hwp (K_on K_ro : ℕ) {S : Setup} {t : AuthQuery S}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hBase : CkBaseInv ((v st).eval ρ)) (hp : ShcrPauseOK t ((v d).eval ρ))
    (hcoins : ((v ks).eval ρ).2.2.length ≤ 32) (hkemCt : ((v sc).eval ρ).2.length ≤ 1568) :
    HWP (shcrFinishSendKC K_on K_ro st d ks sc) ρ
      (fun out : FinTy.denote => RespFit t out.1 ∧ ∀ st', out.2 = some st' → CkBaseInv st') := by
  unfold shcrFinishSendKC
  set dV := (v d).eval ρ; set ksV := (v ks).eval ρ
  refine hwp_letas dV.1 rfl <| hwp_letas dV.2.1 rfl <|
    hwp_letas dV.2.2.1.1 rfl <| hwp_letas dV.2.2.1.2 rfl <|
    hwp_letas dV.2.2.2.1 rfl <| hwp_letU fun pp => hwp_letas dV.2.2.2.2.2 rfl <|
    hwp_letas ksV.1 rfl <| hwp_letas ksV.2.1 rfl <| hwp_letas ksV.2.2 rfl <| hwp_letU fun _ =>
    hwp_queryPrim .x25519Base fun ekPk hekPk => ?_
  have hekLen := honest_x25519Base hekPk
  refine hwp_queryPrim .x25519 fun _ _ => hwp_queryPrim .x25519 fun _ _ =>
    hwp_queryPrim .x25519 fun _ _ => hwp_queryPrim .x25519 fun _ _ =>
    hwp_bindV (hwp_hkdfOrRoC st _ _ hBase.ro_ok) fun dr hdr =>
    hwp_queryPrim .x25519Base fun ephPk hephPk => ?_
  have hephLen := honest_x25519Base hephPk
  refine hwp_queryPrim .x25519 fun _ _ =>
    hwp_bindV (hwp_rootRoC st _ _ _ hBase.root_ok) fun rkOut hrkOut =>
    hwp_queryPrim .chainKdfSeed fun _ _ => hwp_queryPrim .chainKdfNext fun ck11 hck11 => ?_
  have hckLen := honest_chainKdfNext hck11
  refine hwp_queryPrim (.spqrInitSend 32 authMaxWireLen) fun _ hsp? =>
    hwp_caseOptV (hwp_ret ⟨trivial, fun _ h => by cases h⟩) fun sp hsp_eq => ?_
  have hpqLen := honest_spqrInitSend hsp? hdr.1.2.2 hcoins hsp_eq
  refine hwp_queryPrim (.deriveMsgKeys 32) fun _ _ => hwp_letU fun _ =>
    hwp_queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) fun ct hct => ?_
  have hctLen : ct.length ≤ dV.2.2.1.1.length + 24 := by
    rw [← hp.2.2.1]; exact honest_aeadEnc hct
  refine hwp_letE fun wm hwm => hwp_letU fun _ => hwp_letU fun _ => hwp_ret ⟨?_, fun st' hst' => ?_⟩
  · cases pp with
    | none =>
        exact respFit_sendOpt (pp := none) (wm := wm) hp.1 hp.2.1 hdr.1 hrkOut.1.1 hckLen.le
          (by rw [hwm]; exact hp.2.2.2.2.1) (by rw [hwm]; exact hekLen.le)
          (by rw [hwm]; exact hkemCt) (by rw [hwm]; exact hephLen.le)
          (by rw [hwm]; exact hpqLen) (by rw [hwm]; exact hctLen)
    | some p =>
        exact respFit_sendOpt (pp := some p) (wm := wm) hp.1 hp.2.1 hdr.1 hrkOut.1.1 hckLen.le
          (by rw [hwm]; exact hp.2.2.2.2.1) (by rw [hwm]; exact hekLen.le)
          (by rw [hwm]; exact hkemCt) (by rw [hwm]; exact hephLen.le)
          (by rw [hwm]; exact hpqLen) (by rw [hwm]; exact hctLen)
  · cases Option.some.inj hst'
    exact ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hBase.prin_ok hBase.spk_ok hBase.opk_ok hdr.2 hrkOut.2

private theorem shcrFinC_hwp {S : Setup} {t : AuthQuery S} {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy)
    (sid : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.sessionIdTy)
    (pqspkPk : Expr pqxdhOps Δ (B 1568))
    (sc : Var Γ₂ (.prod (B 32) (B 1568))) (out : Var Γ₃ FinTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hs : ShcrBaseOK ((v s).eval ρ))
    (hout : RespFit t ((v out).eval ρ).1 ∧ ∀ st', ((v out).eval ρ).2 = some st' → CkBaseInv st') :
    HWP (shcrFinC s sid pqspkPk sc out) ρ (StepOK t) := by
  unfold shcrFinC
  exact hwp_letU fun _ => hwp_caseOptV
    (hwp_ret ⟨hout.1, shcrBaseOK_scUpd _ _ _ _ _ _ _ hs hs.base⟩)
    fun b' hb' => hwp_ret ⟨hout.1, shcrBaseOK_scUpd _ _ _ _ _ _ _ hs (hout.2 b' hb')⟩

private theorem sendStepH_hwp (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {t : AuthQuery S}
    (sc : shcrStTy.denote) (xv : sendQTy.denote) (hs : ShcrBaseOK sc) (hx : SendQOf t xv) :
    HWP (sendStepHC S K_on K_ro opk) (.cons (sc, xv) .nil) (StepOK t) := by
  unfold HWP sendStepHC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrSendKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, Comp.sampleBytes32,
    Comp.queryPrim, LegWP]
  refine ite_prop ⟨trivial, hs⟩ ?_
  refine LegWP.mono _ (fun pc hpc => ?_) (preCheckHC_hwp S K_on opk _ _ _ (by exact hs.base))
  cases pc with
  | none => exact ⟨trivial, hs⟩
  | some d =>
      have hd := pauseOK_of hx (hpc d rfl)
      intro _ _ _ _ _ _ _ hsc
      refine LegWP.mono _ (fun _ _ => ?_)
        (hwp_triv (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsHC S K_on _ _) _)
      refine ite_prop ⟨trivial, hs⟩ ⟨trivial, fun enc henc => ?_⟩
      cases enc with
      | none => exact ⟨trivial, ⟨hs.base, hs.tpk_ok, hs.tsk_ok⟩⟩
      | some sct =>
          have hl := honest_kemEncaps henc rfl
          exact LegWP.mono _ (fun _ hout => shcrFinC_hwp _ _ _ _ _ _ hs hout)
            (shcrFinishSendKC_hwp K_on K_ro _ _ _ _ _ hs.base hd hsc.le hl.2.le)

private theorem hwp_optDh4 (opk : Bool) {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ (.prod (B 32) (B 32))) (ρ : Env Γ) :
    HWP (if opk then bindV (.queryPrim .x25519 e) fun dh4 => .ret (.someE (v dh4))
      else .ret .noneE) ρ (fun _ => True) := by
  cases opk <;> [exact trivial; exact ⟨trivial, fun _ _ => trivial⟩]

private theorem recvTailKC_hwp (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {t : AuthQuery S}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy)
    (oSk? : Expr pqxdhOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hBase : CkBaseInv ((v st).eval ρ)) (hx : RecvQOf t ((v x).eval ρ)) :
    HWP (recvTailKC S K_on K_ro opk st x kE bE oSk?) ρ
      (fun r : RS.denote => RespFit t r.1 ∧ CkBaseInv r.2) := by
  unfold recvTailKC
  set stV := (v st).eval ρ; set xv := (v x).eval ρ
  have hNone : RespFit t (.inl ()) ∧ CkBaseInv stV := ⟨trivial, hBase⟩
  refine hwp_letU fun _ => hwp_letas xv.2.2.2 rfl <| hwp_letas xv.2.2.2.1 rfl <| hwp_letU fun _ =>
    hwp_queryPrim .isCanonical fun _ _ => hwp_queryPrim .isCanonical fun _ _ => hwp_letU fun _ =>
    hwp_iteC (hwp_ret hNone) <| hwp_queryPrim .kemDecaps fun _ hdec =>
    hwp_caseOptV (hwp_ret hNone) fun _ hss => ?_
  have hkem := honest_kemDecaps hdec hss
  refine hwp_queryPrim .x25519 fun _ _ => hwp_queryPrim .x25519 fun _ _ =>
    hwp_queryPrim .x25519 fun _ _ =>
    hwp_bindV (hwp_optDh4 opk _ _) fun _ _ =>
    hwp_bindV (hwp_hkdfOrRoC st _ _ hBase.ro_ok) fun dr hdr =>
    hwp_queryPrim .x25519 fun _ _ =>
    hwp_bindV (hwp_rootRoC st _ _ _ hBase.root_ok) fun rkOut hrkOut =>
    hwp_queryPrim .chainKdfSeed fun _ _ => hwp_queryPrim .chainKdfNext fun ck11 hck11 => ?_
  have hckLen := honest_chainKdfNext hck11
  refine hwp_queryPrim (.spqrInitRecv 32 authMaxWireLen) fun _ _ =>
    hwp_caseOptV (hwp_ret ⟨trivial, ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hBase.prin_ok hBase.spk_ok hBase.opk_ok hdr.2 hrkOut.2⟩) fun _ _ =>
    hwp_queryPrim (.deriveMsgKeys 32) fun _ _ =>
    hwp_queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen) fun _ hpt? =>
    hwp_caseOptV (hwp_ret ⟨trivial, ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hBase.prin_ok hBase.spk_ok hBase.opk_ok hdr.2 hrkOut.2⟩) fun pt hpt_eq => ?_
  have hptLen := honest_aeadDec hpt? hpt_eq
  refine hwp_bindV_triv _ (findHonestC_noVarLen S K_on st _) fun snd? =>
    hwp_letE fun _ hst' => hwp_ret ⟨?_, ?_⟩
  · cases snd? with
    | none => exact respFit_recvUnfresh hx hkem hdr.1 hrkOut.1.1 hckLen.le hptLen
    | some _ => exact trivial
  · rw [hst']
    cases opk with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hBase.prin_ok hBase.spk_ok hBase.opk_ok hdr.2 hrkOut.2
    | true =>
        simp only [↓reduceIte]
        refine ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hBase.prin_ok hBase.spk_ok (fun e he => ?_) hdr.2 hrkOut.2
        simp only [eMap, Expr.mapBounded, Expr.eval, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        have h0 := hBase.opk_ok e0 (List.mem_of_mem_take he0)
        split_ifs <;> exact h0

private theorem recvKB_hwp (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {t : AuthQuery S}
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hBase : CkBaseInv ((v st).eval ρ)) (hx : RecvQOf t ((v x).eval ρ)) :
    HWP (recvKB S K_on K_ro opk st x) ρ
      (fun r : RS.denote => RespFit t r.1 ∧ CkBaseInv r.2) := by
  unfold recvKB
  have hNone : RespFit t (.inl ()) ∧ CkBaseInv ((v st).eval ρ) := ⟨trivial, hBase⟩
  refine hwp_letU fun _ => hwp_letU fun _ => hwp_letU fun _ =>
    hwp_iteC (hwp_ret hNone) <| hwp_iteC (hwp_ret hNone) <|
    hwp_bindV_triv _ (koskSenderOkC_noVarLen S K_on st _) fun _ =>
    hwp_iteC (hwp_ret hNone) <| hwp_caseOptV (hwp_ret hNone) fun _ _ =>
    hwp_caseOptV (hwp_ret hNone) fun _ _ => hwp_letU fun _ => hwp_letU fun _ => ?_
  cases opk with
  | false => exact recvTailKC_hwp S K_on K_ro false st x .vz .vz .noneE _ (by simpa using hBase) (by simpa using hx)
  | true =>
      simp only [↓reduceIte]
      refine hwp_caseOptV (hwp_ret hNone) fun _ _ => hwp_iteC (hwp_ret hNone) ?_
      exact recvTailKC_hwp S K_on K_ro true st x .vz .vz _ _ (by simpa using hBase) (by simpa using hx)

private theorem shcrAcceptKB_hwp (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {t : AuthQuery S}
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (hs : ShcrBaseOK ((v s).eval ρ)) (hx : RecvQOf t ((v x).eval ρ)) :
    HWP (shcrAcceptKB S K_on K_ro opk s x) ρ (StepOK t) := by
  unfold shcrAcceptKB
  have hOnBase : HWP (onBase s fun g => recvKB S K_on K_ro opk g x) ρ (StepOK t) := by
    unfold onBase
    exact hwp_bindV (hwp_letas ((v s).eval ρ).1 rfl (recvKB_hwp S K_on K_ro opk .vz x _ hs.base hx))
      fun r0 hr0 => hwp_ret ⟨hr0.1, shcrBaseOK_scUpd _ _ _ _ _ _ _ hs hr0.2⟩
  exact hwp_bindV hOnBase fun r hr => hwp_letU fun _ => hwp_caseOptV (hwp_ret hr) fun _ _ =>
    hwp_queryPrim .kemDecaps fun _ _ => hwp_caseOptV (hwp_ret hr) fun _ _ =>
    hwp_ret ⟨hr.1, shcrBaseOK_scUpd _ _ _ _ _ _ _ hr.2 hr.2.base⟩

private theorem recvStep_hwp (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {t : AuthQuery S}
    (sc : shcrStTy.denote) (xv : recvQTy.denote) (hs : ShcrBaseOK sc) (hx : RecvQOf t xv) :
    HWP (recvStepC S K_on K_ro opk) (.cons (sc, xv) .nil) (StepOK t) := by
  unfold recvStepC
  exact hwp_letas sc rfl <| hwp_letas xv rfl <| shcrAcceptKB_hwp S K_on K_ro opk .vz .vz _ hs hx

private theorem resumeStep_hwp (K_on1 K_ro : ℕ) {S : Setup} {t : AuthQuery S}
    (sc : shcrStTy.denote) (d : pauseTy.denote) (c : (Ty.prod (B 32) (B 1568)).denote)
    (hs : ShcrBaseOK sc) (hp : ShcrPauseOK t d) (hc : c.1.length = 32 ∧ c.2.length = 1568) :
    HWP (resumeStepC K_on1 K_ro) (.cons (sc, (d, c)) .nil) (StepOK t) := by
  unfold resumeStepC shcrResumeKC
  exact hwp_letas sc rfl <| hwp_letas d rfl <| hwp_letas c rfl <| hwp_letas sc.1 rfl <|
    hwp_sampleBytes32 fun ekSk _ => hwp_sampleBytes32 fun ephSk _ =>
    hwp_sampleBytes32 fun spqrCoins hcoins => hwp_letas (ekSk, (ephSk, spqrCoins)) rfl <|
    hwp_bindV (shcrFinishSendKC_hwp K_on1 K_ro .vz .vz .vz .vz _ hs.base hp hcoins.le hc.2.le)
      fun _ hout => hwp_bindV (shcrFinC_hwp .vz _ _ .vz .vz _ hs hout) fun r hr =>
    hwp_ret ⟨hr.1, shcrBaseOK_scUpd _ _ _ _ _ _ _ hr.2 hr.2.base⟩

/-! ## 4. Atomic `GOK` combinators, RO arms & `dispatchAuthQ` routing -/

private def GOK {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp pqAuthPrimIface HonestPrimAns (wireEval c ρ), P y

private theorem GOK.ret {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {P : t.denote → Prop} (h : P (e.eval ρ)) :
    GOK (.ret e) ρ P := fun _ hy => (mem_gsupp_pure hy).symm ▸ h

private theorem GOK.bind {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : GOK c ρ R) (hk : ∀ x, R x → GOK k (.cons x ρ) P) : GOK (.bind c k) ρ P :=
  fun y hy => let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; hk x (hc x hx) y hyk

private theorem GOK.letC {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop} (hk : GOK k (.cons (e.eval ρ) ρ) P) :
    GOK (.bind (.ret e) k) ρ P :=
  GOK.bind (R := fun x => x = e.eval ρ) (GOK.ret rfl) (fun _ hx => hx ▸ hk)

private theorem GOK.mono {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t} {ρ : Env Γ} {P Q : t.denote → Prop}
    (h : GOK c ρ P) (hPQ : ∀ y, P y → Q y) : GOK c ρ Q := fun y hy => hPQ y (h y hy)

private theorem GOK.caseOpt {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps pqAuthPrimIface Γ b}
    {s : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hn : e.eval ρ = none → GOK n ρ P) (hs : ∀ x, e.eval ρ = some x → GOK s (.cons x ρ) P) :
    GOK (.caseOpt e n s) ρ P := fun y hy => by
  cases he : e.eval ρ with
  | none => exact hn he y (by simpa only [wireEval, he] using hy)
  | some x => exact hs x he y (by simpa only [wireEval, he] using hy)

private theorem gok_map {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    (x : (embedTy a).denote) {P : r.denote → Prop} (h : HWP c (.cons (projVal a x) .nil) P) :
    GOK (mapComp tlAuthPrim c) (.cons x .nil) (fun y => P (projVal r y)) := fun y hy =>
  legWP_gsupp HonestPrimAns c _ h y (by simpa only [embedEnv, embedVal_projVal] using hy)

private theorem gok_lift {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {P : r.denote → Prop} (h : HWP c (.cons (projVal a (e.eval ρ)) .nil) P) :
    GOK (liftAuthPrim1 c e) ρ (fun y => P (projVal r y)) := fun y hy =>
  gok_map c (e.eval ρ) h y (mem_gsupp_liftAuthPrim1 HonestPrimAns c e ρ hy)

private theorem eval_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) _
    (fun | .zero => rfl | .succ w => nomatch w),
    ← show embedEnv (.cons (projVal a (argE.eval ρ)) .nil) = .cons (argE.eval ρ) .nil from
      congrArg (Env.cons · .nil) (embedVal_projVal a (argE.eval ρ)), mapExpr_eval]

private theorem eval_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a)) (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [exprRename_eval arg0 Var.succ ρ _ (fun _ => rfl),
    exprRename_eval (mapExpr e) _ (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) _
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => nomatch w),
    ← show embedEnv (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil)) =
        .cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil) from
      congrArg₂ Env.cons (embedVal_projVal a _) (congrArg (Env.cons · .nil) (embedVal_projVal b _)),
    mapExpr_eval]

private theorem baseRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (ρ : Env Γ) :
    (baseRoCacheE stE).eval ρ = roListV (projVal authStateTy (stE.eval ρ)) := by
  rw [baseRoCacheE, eval_liftExpr1]
  show embedVal (.list (.prod (B 192) drKeyTy)) (roListV (projVal authStateTy (stE.eval ρ))) = _
  generalize roListV (projVal authStateTy (stE.eval ρ)) = l
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih

private theorem baseRootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (ρ : Env Γ) :
    (baseRootRoCacheE stE).eval ρ = rootListV (projVal authStateTy (stE.eval ρ)) := by
  rw [baseRootRoCacheE, eval_liftExpr1]
  show embedVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))
    (rootListV (projVal authStateTy (stE.eval ρ))) = _
  generalize rootListV (projVal authStateTy (stE.eval ρ)) = l
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih

private theorem ckBaseInv_setRo {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ)
    (hB : CkBaseInv (projVal authStateTy (stE.eval ρ))) (hRo : ∀ kv ∈ roE.eval ρ, DrKeyBytes32 kv.2) :
    CkBaseInv (projVal authStateTy ((baseSetRoCacheE stE roE).eval ρ)) := by
  unfold baseSetRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal]
  refine ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB.prin_ok hB.spk_ok hB.opk_ok ?_ hB.root_ok
  have hId : projVal (.list (.prod (B 192) drKeyTy)) (roE.eval ρ) = roE.eval ρ := by
    induction roE.eval ρ with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
  show ∀ x ∈ projVal (.list (.prod (B 192) drKeyTy)) (roE.eval ρ), DrKeyBytes32 x.2
  rw [hId]; exact hRo

private theorem ckBaseInv_setRt {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ)
    (hB : CkBaseInv (projVal authStateTy (stE.eval ρ))) (hRt : ∀ kv ∈ rtE.eval ρ, Pair32Bytes32 kv.2) :
    CkBaseInv (projVal authStateTy ((baseSetRootRoCacheE stE rtE).eval ρ)) := by
  unfold baseSetRootRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal]
  refine ckBaseInv_hs_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB.prin_ok hB.spk_ok hB.opk_ok hB.ro_ok ?_
  have hId : projVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) (rtE.eval ρ) = rtE.eval ρ := by
    induction rtE.eval ρ with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
  show ∀ x ∈ projVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) (rtE.eval ρ),
    Pair32Bytes32 x.2
  rw [hId]; exact hRt

private theorem roShadowStep_gok (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192)) (ρ : Env Γ)
    (ht : RoAvlInv L m hBnd (tblE.eval ρ)) (hSec : (secE.eval ρ).length ≤ L) :
    GOK (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ
      (fun out => DrKeyBytes32 out.1 ∧
        RoAvlInv L (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
        (∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2))) :=
  fun _ hout => roShadowStepC_preserves aiAuthPrim HonestPrimAns cap roListE tblE secE ρ rfl ht hSec hout

private theorem roRootShadowStep_gok (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)))
    (ρ : Env Γ) (ht : RoRootAvlInv L m hBnd (tblE.eval ρ))
    (hInp : (inpE.eval ρ).1.length ≤ L ∧ (inpE.eval ρ).2.length ≤ L) :
    GOK (roRootShadowStepC aiAuthPrim cap rootListE tblE inpE) ρ
      (fun out => Pair32Bytes32 out.1 ∧
        RoRootAvlInv L (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
        (∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2))) :=
  fun _ hout => roRootShadowStepC_preserves aiAuthPrim HonestPrimAns cap rootListE tblE inpE ρ rfl ht hInp hout

private theorem roBaseShadow_gok (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy)
    (secE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192)) (ρ : Env Γ) {L m hBnd : ℕ}
    (hB : CkBaseInv (projVal authStateTy (sE.eval ρ).1))
    (hAvl : RoBothAvlInv L m hBnd (sE.eval ρ).2) (hsec : (secE.eval ρ).length ≤ L) :
    GOK (roBaseShadowArmC aiAuthPrim cap sE secE) ρ (fun v0 =>
      (∀ {S : Setup} (t : AuthQuery S), RespFit t (projVal authRT v0.1)) ∧
      CkBaseInv (projVal authStateTy v0.2.1) ∧
      RoBothAvlInv L (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) v0.2.2) := by
  unfold roBaseShadowArmC
  refine GOK.letC (GOK.bind (roShadowStep_gok cap (baseRoCacheE (.fst (.fst .v0)))
      (.fst (.snd (.fst .v0))) (.snd .v0) (.cons (sE.eval ρ, secE.eval ρ) ρ) hAvl.1 hsec)
    fun _ hso => GOK.ret ⟨?_, ?_, ?_⟩)
  · intro S t; dsimp only [Expr.eval]; unfold aDrKeyAtomicE; rw [eval_liftExpr1, projVal_embedVal]
    cases t <;> exact hso.1
  · refine ckBaseInv_setRo _ _ _ hB fun kv hkv => ?_
    rcases hso.2.2 kv hkv with h | h
    · rw [baseRoCacheE_eval] at h; exact hB.ro_ok kv h
    · exact h.2
  · exact ⟨hso.2.1, hAvl.2.mono le_rfl (Nat.le_succ m) (by omega)⟩

private theorem roRootBaseShadow_gok (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)))
    (ρ : Env Γ) {L m hBnd : ℕ}
    (hB : CkBaseInv (projVal authStateTy (sE.eval ρ).1))
    (hAvl : RoBothAvlInv L m hBnd (sE.eval ρ).2)
    (hinp : (inpE.eval ρ).1.length ≤ L ∧ (inpE.eval ρ).2.length ≤ L) :
    GOK (roRootBaseShadowArmC aiAuthPrim cap sE inpE) ρ (fun v0 =>
      (∀ {S : Setup} (t : AuthQuery S), RespFit t (projVal authRT v0.1)) ∧
      CkBaseInv (projVal authStateTy v0.2.1) ∧
      RoBothAvlInv L (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) v0.2.2) := by
  unfold roRootBaseShadowArmC
  refine GOK.letC (GOK.bind (roRootShadowStep_gok cap (baseRootRoCacheE (.fst (.fst .v0)))
      (.snd (.snd (.fst .v0))) (.snd .v0) (.cons (sE.eval ρ, inpE.eval ρ) ρ) hAvl.2 hinp)
    fun _ hso => GOK.ret ⟨?_, ?_, ?_⟩)
  · intro S t; dsimp only [Expr.eval]; unfold aRootKdfAtomicE; rw [eval_liftExpr1, projVal_embedVal]
    cases t <;> exact hso.1
  · refine ckBaseInv_setRt _ _ _ hB fun kv hkv => ?_
    rcases hso.2.2 kv hkv with h | h
    · rw [baseRootRoCacheE_eval] at h; exact hB.root_ok kv h
    · exact h.2
  · exact ⟨hAvl.1.mono le_rfl (Nat.le_succ m) (by omega), hso.2.1⟩

private theorem roArm_honest (cap : ℕ) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    (sec : (_root_.ReductionDsl.PB 192).denote)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (hs : ShcrHonestStV s) :
    GOK (roArmC cap) (.cons sec (.cons s ρ))
      (fun y => (∀ {S : Setup} (t : AuthQuery S), RespFit t (projVal authRT y.1)) ∧ ShcrHonestStV y.2) := by
  obtain ⟨hB, L, m, hBnd, hAvl⟩ := hs
  unfold roArmC
  exact GOK.bind
    (roBaseShadow_gok cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 (.cons sec (.cons s ρ))
      (L := max L sec.length) hB.base (hAvl.mono (Nat.le_max_left _ _) le_rfl le_rfl) (Nat.le_max_right _ _))
    fun _ hv0 => GOK.ret ⟨hv0.1, ⟨hv0.2.1, hB.tpk_ok, hB.tsk_ok⟩, _, _, _, hv0.2.2⟩

private theorem roRootArm_honest (cap : ℕ) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    (x : (Ty.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (hs : ShcrHonestStV s) :
    GOK (roRootArmC cap) (.cons x (.cons s ρ))
      (fun y => (∀ {S : Setup} (t : AuthQuery S), RespFit t (projVal authRT y.1)) ∧ ShcrHonestStV y.2) := by
  obtain ⟨hB, L, m, hBnd, hAvl⟩ := hs
  unfold roRootArmC
  exact GOK.bind
    (roRootBaseShadow_gok cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 (.cons x (.cons s ρ))
      (L := max L (max x.1.length x.2.length)) hB.base (hAvl.mono (Nat.le_max_left _ _) le_rfl le_rfl)
      ⟨(Nat.le_max_left _ _).trans (Nat.le_max_right _ _),
       (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)⟩)
    fun _ hv0 => GOK.ret ⟨hv0.1, ⟨hv0.2.1, hB.tpk_ok, hB.tsk_ok⟩, _, _, _, hv0.2.2⟩

private theorem gok_syncRo (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2)
    (hRoot : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2) :
    GOK (syncRoBothC (I := pqAuthPrimIface) cap roListE rootListE roBothE) ρ
      (fun both' => ∃ L m hBnd, RoBothAvlInv L m hBnd both') :=
  fun _ hb => syncRoBothC_preserves_ex roListE rootListE roBothE ρ ht hRo hRoot hb

set_option linter.constructorNameAsVariable false in
private theorem gok_sync (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hBase : ShcrBaseOK (projVal shcrStTy (scsE.eval ρ).2))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ)) :
    GOK (syncShcrShadowRespC cap scsE roBothE) ρ
      (fun out => out.1 = (scsE.eval ρ).1 ∧ ShcrHonestStV out.2) := by
  unfold syncShcrShadowRespC
  refine GOK.letC (GOK.bind (gok_syncRo cap _ _ _ _ hAvl (fun kv hkv => ?_) (fun kv hkv => ?_))
    fun _ hboth' => GOK.ret ⟨rfl, hBase, hboth'⟩)
  · rw [baseRoCacheE_eval] at hkv; exact hBase.base.ro_ok kv hkv
  · rw [baseRootRoCacheE_eval] at hkv; exact hBase.base.root_ok kv hkv

set_option linter.constructorNameAsVariable false in
private theorem dispatch_gok {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t) {P : out.denote → Prop}
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (_root_.ReductionDsl.PB 192 :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (_root_.ReductionDsl.PB 32 :: Γ) out)
    (h0 : ∀ u, GOK a0 (.cons u ρ) P) (h1 : ∀ u, GOK a1 (.cons u ρ) P)
    (h2 : ∀ x, GOK a2 (.cons x ρ) P) (h3 : ∀ x, GOK a3 (.cons x ρ) P)
    (h4 : ∀ x, SendQOf t (projVal sendQTy x) → GOK a4 (.cons x ρ) P)
    (h5 : ∀ x, SendQOf t (projVal sendQTy x) → GOK a5 (.cons x ρ) P)
    (h6 : ∀ x, RecvQOf t (projVal recvQTy x) → GOK a6 (.cons x ρ) P)
    (h7 : ∀ x, RecvQOf t (projVal recvQTy x) → GOK a7 (.cons x ρ) P)
    (h8 : ∀ x, GOK a8 (.cons x ρ) P) (h9 : ∀ x, GOK a9 (.cons x ρ) P)
    (h10 : t = .revealDhSecrets → GOK a10 (.cons () ρ) P) (h11 : ∀ x, GOK a11 (.cons x ρ) P) :
    GOK (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ P := by
  have wk_ok : ∀ {a : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) out) (x : a.denote) (ρ' : Env Δ)
      (hfn : ∀ {z}, Var Γ z → Var Δ z) (heq : ∀ {z} (w : Var Γ z), ρ'.get (hfn w) = ρ.get w),
      GOK arm (.cons x ρ) P →
      let ren : ∀ {z}, Var (a :: Γ) z → Var (a :: Δ) z := fun | .zero => .zero | .succ w' => .succ (hfn w')
      GOK (compRename ren arm) (.cons x ρ') P := by
    intro a Δ arm x ρ' hfn heq hgs ren y hy
    rw [Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename (I := pqAuthPrimIface)
      arm ren (.cons x ρ) (.cons x ρ') (fun | .zero => rfl | .succ w' => heq w')] at hy
    exact hgs y hy
  unfold GOK dispatchAuthQ; simp only [wireEval]; rw [hQ]
  cases t with
  | initPrin u => exact h0 u.val
  | corruptIK u => exact wk_ok a1 _ _ _ (fun _ => rfl) (h1 u.val)
  | genSPK u j => exact wk_ok a2 _ _ _ (fun _ => rfl) (h2 (u.val, j.val))
  | genOPK u j o => exact wk_ok a3 _ _ _ (fun _ => rfl) (h3 (u.val, (j.val, o.val)))
  | sendOPK u i bu _ _ => exact wk_ok a4 _ _ _ (fun _ => rfl) (h4 _ (Or.inl ⟨u, i, bu, rfl⟩))
  | sendNoOPK u i bu _ _ => exact wk_ok a5 _ _ _ (fun _ => rfl) (h5 _ (Or.inr ⟨u, i, bu, rfl⟩))
  | recvOPK k j o msg => exact wk_ok a6 _ _ _ (fun _ => rfl) (h6 _ (Or.inl ⟨k, j, o, msg, rfl, rfl, rfl⟩))
  | recvNoOPK k j l msg => exact wk_ok a7 _ _ _ (fun _ => rfl) (h7 _ (Or.inr ⟨k, j, l, msg, rfl, rfl, rfl⟩))
  | roQuery sec => exact wk_ok a8 _ _ _ (fun _ => rfl) (h8 sec)
  | roRootQuery rk dh => exact wk_ok a9 _ _ _ (fun _ => rfl) (h9 (rk, dh))
  | revealDhSecrets => exact wk_ok a10 _ _ _ (fun _ => rfl) (h10 rfl)
  | registerKey sk => exact wk_ok a11 _ _ _ (fun _ => rfl) (h11 sk)

/-! ## 5. Unified phase closures (`shcrHonest_{init,pre,res,post}`) -/

private abbrev PostOK (S : Setup) (b : QueryBudget) (n : ℕ) (t : AuthQuery S)
    (v : (Ty.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ).denote) : Prop :=
  (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ ShcrHonestStV v.2

private def PreOK (S : Setup) (b : QueryBudget) (n : ℕ) (t : AuthQuery S)
    (v : ((Ty.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ).sum
      (Ty.prod (_root_.ReductionDsl.PB 1568)
        (Ty.prod (shcrAuth1KeyKindProgH S b).π (shcrAuth1KeyKindProgH S b).σ))).denote) : Prop :=
  match v with
  | .inl (r, s') => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧ ShcrHonestStV s'
  | .inr (_, pv, s') => ShcrHonestPauseV t pv s'

set_option linter.constructorNameAsVariable false in
private theorem shcrHonest_step_common (S : Setup) (b : QueryBudget) {n : ℕ} (hn : authWireMin ≤ n)
    (s : (embedTy shcrStTy).denote × roBothAvlTy.denote) (hs : ShcrHonestStV s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {out : Ty pqAtomicSig} {P : out.denote → Prop}
    (wrap : ∀ {Γ : List (Ty pqAtomicSig)},
      Comp pqAtomicOps pqAuthPrimIface Γ (.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ) →
      Comp pqAtomicOps pqAuthPrimIface Γ out)
    (hwrap : ∀ {Γ} {m : Comp pqAtomicOps pqAuthPrimIface Γ _} {ρ : Env Γ},
      GOK m ρ (PostOK S b n t) → GOK (wrap m) ρ P)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface
      (authSendQAtomicTy :: (shcrAuth1KeyKindProgH S b).σ :: (authCodec S).Q :: []) out)
    (h4 : ∀ x, SendQOf t (projVal sendQTy x) →
      GOK a4 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h5 : ∀ x, SendQOf t (projVal sendQTy x) →
      GOK a5 (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (a10 : Comp pqAtomicOps pqAuthPrimIface
      (.unit :: (shcrAuth1KeyKindProgH S b).σ :: (authCodec S).Q :: []) out)
    (h10 : t = .revealDhSecrets →
      GOK a10 (.cons () (.cons s (.cons ((authCodec S).qenc t) .nil))) P) :
    let F := AuthKindFuels.ofBudget S b
    GOK (dispatchAuthQ (.var (.succ .zero))
      (wrap (shcrBaseArmC (S := S) (fun st x => initPrin1KeyKB F st x)))
      (wrap (shcrBaseArmC (S := S) (fun st x => corruptKB F st x)))
      (wrap (.bind (liftAuthPrim1 (genSpkStepC S F.K_on) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (wrap (shcrBaseArmC (S := S) (fun st x => genOpkKB F st x)))
      a4 a5
      (wrap (.bind (liftAuthPrim1 (recvStepC S F.K_on F.K_ro true) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      (wrap (.bind (liftAuthPrim1 (recvStepC S F.K_on F.K_ro false) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
      (wrap (roArmC F.K_cap))
      (wrap (roRootArmC F.K_cap))
      a10
      (wrap (shcrBaseArmC (S := S) (fun st x => registerKB st x))))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) P := by
  intro F
  have hbase : ∀ {v : (Ty.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ).denote},
      ((∀ t' : AuthQuery S, RespFit t' (projVal authRT v.1)) ∧ ShcrHonestStV v.2) →
        PostOK S b n t v :=
    fun h => ⟨encode_rdec_le_of_respFit hn t ht _ (h.1 t), h.2⟩
  have hBaseArm : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
      (_ : ∀ st x, CkBaseInv st → HWP (baseStepC arg step) (.cons (st, x) .nil) BaseStepOK)
      (xv : (embedTy arg).denote),
      GOK (wrap (shcrBaseArmC (S := S) step))
        (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))) P := by
    intro arg step hstep xv
    refine hwrap ?_
    unfold shcrBaseArmC
    exact GOK.bind (gok_lift (baseStepC arg step) _ _ (hstep _ _ hs.1.base)) fun _ hr =>
      GOK.ret (hbase ⟨fun t' => hr.1 t', ⟨hr.2, hs.1.tpk_ok, hs.1.tsk_ok⟩, hs.2⟩)
  have hRecv : ∀ (opk : Bool) (x : authRecvQAtomicTy.denote),
      RecvQOf t (projVal recvQTy x) →
      GOK (wrap (.bind (liftAuthPrim1 (recvStepC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) P := fun opk _ hx =>
    hwrap (GOK.bind (gok_lift (recvStepC S F.K_on F.K_ro opk) _ _
        (recvStep_hwp S F.K_on F.K_ro opk _ _ hs.1 hx)) fun _ hr =>
      (gok_sync _ _ _ _ (by exact hr.2) (by exact hs.2)).mono fun _ hout =>
        ⟨by rw [hout.1]; exact encode_rdec_le_of_respFit hn t ht _ hr.1, hout.2⟩)
  refine dispatch_gok (.var (.succ .zero)) _ t rfl _ _ _ _ _ _ _ _ _ _ _ _
    (hBaseArm (fun st u => initPrin1KeyKB F st u) (initPrinStep_hwp F))
    (hBaseArm (fun st u => corruptKB F st u) (corruptStep_hwp F))
    (fun _ => hwrap (GOK.bind (gok_lift (genSpkStepC S F.K_on) _ _ (genSpkStep_hwp S F.K_on _ _ hs.1))
      fun _ hr => GOK.ret (hbase ⟨fun t' => hr.1 t', hr.2, hs.2⟩)))
    (hBaseArm (fun st x => genOpkKB F st x) (genOpkStep_hwp F)) h4 h5 (hRecv true) (hRecv false)
    (fun sec => hwrap ((roArm_honest F.K_cap _ sec s hs).mono fun _ h => hbase ⟨fun t' => h.1 t', h.2⟩))
    (fun x => hwrap ((roRootArm_honest F.K_cap _ x s hs).mono fun _ h => hbase ⟨fun t' => h.1 t', h.2⟩))
    (fun h => h10 h)
    (hBaseArm (fun st sk => registerKB st sk) registerStep_hwp)

set_option linter.constructorNameAsVariable false in
theorem shcrHonest_init (S : Setup) (b : QueryBudget) (x₁ : Bytes × Bytes)
    (hx₁ : x₁.1.length ≤ 1568 ∧ x₁.2.length ≤ 3168)
    (v : (Ty.unit.prod (shcrAuth1KeyKindProgH S b).σ).denote)
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (clampIn2 (shcrAuth1KeyKindProgH S b)).init (.cons x₁ .nil))) :
    @ShcrHonestSt S b v.2 := by
  rcases x₁ with ⟨xa, xb⟩
  have hcl : clampFixedVal (Ty.prod (_root_.ReductionDsl.PB 1568) (_root_.ReductionDsl.PB 3168)) (xa, xb) = (xa, xb) :=
    clampFixedVal_eq_self ⟨hx₁.1, hx₁.2⟩
  have hw : wireEval (clampIn2 (shcrAuth1KeyKindProgH S b)).init (.cons (xa, xb) .nil) =
      wireEval (shcrKindInitC S b) (.cons (xa, xb) .nil) := by
    show wireEval (clampPhase1 (shcrKindInitC S b)) _ = _
    unfold clampPhase1
    have hnc : needsClamp (Ty.prod (_root_.ReductionDsl.PB 1568) (_root_.ReductionDsl.PB 3168)) = true := rfl
    simp only [hnc, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get, hcl]
    exact Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename (shcrKindInitC S b)
      renClamp1 _ _ fun {_} wv => by cases wv with | zero => rfl | succ v' => cases v'
  rw [hw] at hv
  have h : GOK (shcrKindInitC S b) (.cons (xa, xb) .nil) (fun v => ShcrHonestStV v.2) := by
    unfold shcrKindInitC
    exact GOK.bind (gok_map (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC S b.q_total)
      (xa, xb) (shcrInitStep_hwp S b.q_total (xa, xb) hx₁)) fun ⟨_, _⟩ hv0 =>
      GOK.ret ⟨hv0, 0, 0, 0, roBothAvlInv_empty 0 _⟩
  exact h v hv

set_option linter.constructorNameAsVariable false in
theorem shcrHonest_pre (S : Setup) (b : QueryBudget) {n : ℕ} (hn : authWireMin ≤ n)
    (s : (shcrAuth1KeyKindProgH S b).σ.denote) (hs : @ShcrHonestSt S b s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (v : ((Ty.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ).sum
      (Ty.prod (_root_.ReductionDsl.PB 1568)
        (Ty.prod (shcrAuth1KeyKindProgH S b).π (shcrAuth1KeyKindProgH S b).σ))).denote)
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (shcrAuth1KeyKindProgH S b).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    match v with
    | .inl (r, s') =>
        (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧ @ShcrHonestSt S b s'
    | .inr (_, pv, s') => @ShcrHonestPause S b t pv s' := by
  let F := AuthKindFuels.ofBudget S b
  have hInl : ∀ {Γ} {m : Comp pqAtomicOps pqAuthPrimIface Γ _} {ρ : Env Γ},
      GOK m ρ (PostOK S b n t) → GOK (.bind m (.ret (.inl .v0))) ρ (PreOK S b n t) :=
    fun hm => GOK.bind hm fun ⟨_, _⟩ hx => GOK.ret hx
  have hSendPre : ∀ (opk : Bool) x, SendQOf t (projVal sendQTy x) →
      GOK (.bind (liftAuthPrim1 (sendPreStepC S F.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (sendStepHC S F.K_on F.K_ro opk) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC F.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) (PreOK S b n t) := fun opk _ hx =>
    GOK.bind (gok_lift (sendPreStepC S F.K_on opk) _ _ (sendPreStep_hwp S F.K_on opk _ _ hs.1 hx))
      fun o ho => GOK.caseOpt
        (fun _ => hInl (GOK.bind (gok_lift (sendStepHC S F.K_on F.K_ro opk) _ _
            (sendStepH_hwp S F.K_on F.K_ro opk _ _ hs.1 hx)) fun _ hr =>
          (gok_sync _ _ _ _ (by exact hr.2) (by exact hs.2)).mono fun _ hout =>
            ⟨by rw [hout.1]; exact encode_rdec_le_of_respFit hn t ht _ hr.1, hout.2⟩))
        (fun p hp => GOK.ret ⟨ho (projVal _ p) (by change o = some p at hp; rw [hp]; rfl), hs⟩)
  have h : GOK (shcrKindHandlePreC S F) (.cons s (.cons ((authCodec S).qenc t) .nil)) (PreOK S b n t) := by
    unfold shcrKindHandlePreC
    exact shcrHonest_step_common S b hn s hs t ht (fun m => .bind m (.ret (.inl .v0))) hInl _ _
      (hSendPre true) (hSendPre false) _ (fun _ => GOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ (by cases t <;> trivial), hs⟩)
  have h' := h v hv
  rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h'

set_option linter.constructorNameAsVariable false in
set_option linter.unusedVariables false in
theorem shcrHonest_res (S : Setup) (b : QueryBudget) {n : ℕ} (hn : authWireMin ≤ n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (pv : (shcrAuth1KeyKindProgH S b).π.denote) (s : (shcrAuth1KeyKindProgH S b).σ.denote)
    (hp : @ShcrHonestPause S b t pv s) (c : Bytes) (x₂ : Bytes × Bytes)
    (hx₂ : x₂.1.length = 32 ∧ x₂.2.length = 1568)
    (v : (Ty.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ).denote)
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (clampIn2 (shcrAuth1KeyKindProgH S b)).resume
        (.cons s (.cons pv (.cons x₂ .nil))))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ @ShcrHonestSt S b v.2 := by
  obtain ⟨hpd, hs⟩ := hp
  rcases x₂ with ⟨xa, xb⟩
  have hcl : clampFixedVal (Ty.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 1568)) (xa, xb) = (xa, xb) :=
    clampFixedVal_eq_self ⟨hx₂.1.le, hx₂.2.le⟩
  have hw : wireEval (clampIn2 (shcrAuth1KeyKindProgH S b)).resume (.cons s (.cons pv (.cons (xa, xb) .nil))) =
      wireEval (shcrKindResumeC S (AuthKindFuels.ofBudget S b)) (.cons s (.cons pv (.cons (xa, xb) .nil))) := by
    show wireEval (clampPhase3 (shcrKindResumeC S (AuthKindFuels.ofBudget S b))) _ = _
    unfold clampPhase3
    have hnc : needsClamp (Ty.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 1568)) = true := rfl
    simp only [hnc, ↓reduceIte, wireEval, pure_bind]
    exact Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename _ renClamp3 _ _
      fun {_} wv => by
        cases wv with
        | zero => rfl
        | succ w => cases w with
          | zero => rfl
          | succ w' => cases w' with
            | zero => exact (clampFixedE_eval _ _ _).trans hcl
            | succ w'' => cases w''
  rw [hw] at hv
  let F := AuthKindFuels.ofBudget S b
  have h : GOK (shcrKindResumeC S F) (.cons s (.cons pv (.cons (xa, xb) .nil))) (PostOK S b n t) := by
    unfold shcrKindResumeC
    exact GOK.bind (gok_lift (resumeStepC F.K_on1 F.K_ro) _ _ (resumeStep_hwp F.K_on1 F.K_ro _ _ (xa, xb) hs.1 hpd hx₂))
      fun _ hr => (gok_sync _ _ _ _ (by exact hr.2) (by exact hs.2)).mono fun _ hout =>
        ⟨by rw [hout.1]; exact encode_rdec_le_of_respFit hn t ht _ hr.1, hout.2⟩
  exact h v hv

theorem shcrHonest_post (S : Setup) (b : QueryBudget) {n : ℕ} (hn : authWireMin ≤ n)
    (s : (shcrAuth1KeyKindProgH S b).σ.denote) (hs : @ShcrHonestSt S b s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (v : (Ty.prod (authCodec S).R (shcrAuth1KeyKindProgH S b).σ).denote)
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAns
      (wireEval (shcrAuth1KeyKindProgH S b).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ @ShcrHonestSt S b v.2 := by
  let F := AuthKindFuels.ofBudget S b
  have hSend : ∀ (opk : Bool) x, SendQOf t (projVal sendQTy x) →
      GOK (.bind (liftAuthPrim1 (sendStepHC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) (PostOK S b n t) := fun opk _ hx =>
    GOK.bind (gok_lift (sendStepHC S F.K_on F.K_ro opk) _ _
        (sendStepH_hwp S F.K_on F.K_ro opk _ _ hs.1 hx)) fun _ hr =>
      (gok_sync _ _ _ _ (by exact hr.2) (by exact hs.2)).mono fun _ hout =>
        ⟨by rw [hout.1]; exact encode_rdec_le_of_respFit hn t ht _ hr.1, hout.2⟩
  have h : GOK (shcrKindHandlePostC S F) (.cons s (.cons ((authCodec S).qenc t) .nil)) (PostOK S b n t) := by
    unfold shcrKindHandlePostC
    exact shcrHonest_step_common S b hn s hs t ht id (fun hm => hm) _ _ (hSend true) (hSend false)
      _ (fun _ => GOK.ret ⟨encode_rdec_le_of_respFit hn t ht _ (by cases t <;> trivial), hs⟩)
  exact h v hv

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHonest
