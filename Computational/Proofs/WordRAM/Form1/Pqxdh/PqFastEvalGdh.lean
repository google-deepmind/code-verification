/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`liftGdhComp` in exported GDH transport signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
-- proof-setup: allow-public-import (`SdI`, `pqSigDdhHooks*`, `ptagDeclOut` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
-- proof-setup: allow-public-import (`fPTagDomChk`, `fPTagShortChk`, `fPrimQryHon` in exported fast hooks)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks

/-!
# Shared Fast Gap-DH / Sig+DDH Query Hooks & Certificate Drivers (`PqFastEvalGdh`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Unifies the `pqSigAndDdhIface` (`Cs`) and `pqGapDhIface` (`Gdh`) direct abstract-interpreter
transport theorems, fast query hooks, and certificate drivers shared by `AuthGdhReach2`
and `AuthM5GdhRecvCert`:

1. Static loop-cap and literal-bound transport (`compLoopCaps_map{Cs,Gdh}`,
   `compLitsLeBI_map{Cs,Gdh}`);
2. Relational evaluator transport (`evalQryCs`, `evalQryGdh`, `evalCompR_mapCs`,
   `evalCompRPq_liftGdh`, `evalCompR_mapGdh`);
3. Fast `Gdh` and `Cs` query hooks (`fGdhQry{Dom,Short,Hon}`, `fCsQry{Dom,Short,Hon}`) reusing
   `fPTagDomChk`, `fPTagShortChk`, and `fPrimQryHon` from `PqFastEvalHooks`;
4. Single-step certificate drivers (`checkWp2_gdhDom`, `checkWp1Q_gdhDom`, `checkShort_gdhShort`,
   `checkHon2_gdhHon`, `checkWp2_csDom`, `checkShort_csShort`, `checkHon2_csHon`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalGdh

open _root_.ReductionDsl (Comp)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh embedTy mapComp tlAuthSigDdh)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
  (SdI pqSigDdhHooksDom pqSigDdhHooksHonest pqSigDdhHooksShort ptagDeclOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (checkHon2 checkShort checkWp2 compLitsLeBI wpOkQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
  (RIfHooks compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
  (FuelTag LinB RShp WorkP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (popTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
  (authPTagBitCap authPTagShortOut authPTagWorstOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
  (LShp PT REnvP bAnd bAnd2_eq bGuard checkHon2L checkHon2_map_toR checkShortL checkShort_map_toR
   checkWp1QL checkWp1Q_map_toR checkWp2L checkWp2_map_toR fLinFitsOk fLinFitsOk_eq lOfR lToR
   nat_add_eq nat_mul_eq optMap_guard)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
  (fPTagDomChk fPTagDomChk_eq fPTagShortChk fPTagShortChk_eq fPrimQryHon fPrimQryHon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
  (compLitsLeBI_mapComp compLitsLeBPq compLoopCapsPq compLoopCaps_mapComp evalCompRPq
   evalCompR_mapComp evalCompR_mapSamp evalExprRPq evalExprR_mapExpr evalLegCompFast
   evalLegCompFast_eq evalSampAtomic legSmpEval legSmpEval_eq psampLitsLeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPTagCapG)

/-! ## §1. Static Loop-Cap & Literal-Bound Transport for `Cs` / `Gdh` -/

theorem compLoopCapsPq_liftGdh : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
    compLoopCapsPq (liftGdhComp c) = compLoopCapsPq c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => by rcases g with _ | ⟨⟩ <;> rfl
  | _, _, .bind c k => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCapsPq_liftGdh c, compLoopCapsPq_liftGdh k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCapsPq_liftGdh c, compLoopCapsPq_liftGdh d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCapsPq_liftGdh bd]
  | _, _, .consumeFirstM _ _ p _ => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCapsPq_liftGdh p]
  | _, _, .foldM _ _ _ f => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCapsPq_liftGdh f]

theorem compLoopCaps_mapCs {Γ t} (c : Comp pqxdhOps pqSigAndDdhIface Γ t) :
    compLoopCaps SdI (mapComp tlAuthSigDdh c) = compLoopCapsPq c :=
  compLoopCaps_mapComp tlAuthSigDdh (fun s _ => by cases s <;> rfl)
    (fun g e => by
      rcases g with t | (m | ⟨⟩)
      · cases t <;> exact PqFastEvalLegBase.exprLoopCaps_mapExpr e
      · exact PqFastEvalLegBase.exprLoopCaps_mapExpr e
      · exact PqFastEvalLegBase.exprLoopCaps_mapExpr e) c

theorem compLoopCaps_mapGdh {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLoopCaps SdI (mapComp tlAuthSigDdh (liftGdhComp c)) = compLoopCapsPq c :=
  (compLoopCaps_mapCs (liftGdhComp c)).trans (compLoopCapsPq_liftGdh c)

theorem compLitsLeBPq_liftGdh (B : ℕ) : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
    compLitsLeBPq (psampLitsLeB B) B (liftGdhComp c) = compLitsLeBPq (psampLitsLeB B) B c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => by rcases g with _ | ⟨⟩ <;> rfl
  | _, _, .bind c k => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B c, compLitsLeBPq_liftGdh B k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B c, compLitsLeBPq_liftGdh B d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B bd]
  | _, _, .consumeFirstM _ _ p _ => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B p]
  | _, _, .foldM _ _ _ f => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B f]

theorem compLitsLeBI_mapCs (B : ℕ) {Γ t} (c : Comp pqxdhOps pqSigAndDdhIface Γ t) :
    compLitsLeBI SdI rfl B (mapComp tlAuthSigDdh c) = compLitsLeBPq (psampLitsLeB B) B c :=
  compLitsLeBI_mapComp tlAuthSigDdh rfl (psampLitsLeB B) B
    (fun s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl)
    (fun g e => by
      rcases g with t | (m | ⟨⟩)
      · cases t <;> exact PqFastEvalLegBase.exprLitsLeB_mapExpr B e
      · exact PqFastEvalLegBase.exprLitsLeB_mapExpr B e
      · exact PqFastEvalLegBase.exprLitsLeB_mapExpr B e) c

theorem compLitsLeBI_mapGdh (B : ℕ) {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitsLeBI SdI rfl B (mapComp tlAuthSigDdh (liftGdhComp c)) =
      compLitsLeBPq (psampLitsLeB B) B c :=
  (compLitsLeBI_mapCs B (liftGdhComp c)).trans (compLitsLeBPq_liftGdh B c)

/-! ## §2. Relational Evaluator Transport for `Cs` / `Gdh` -/

/-- Query hook mapping legacy `pqSigAndDdhIface` tags to atomic `SdI` hooks. -/
@[expose] def evalQryCs (H : RIfHooks SdI) :
    (g : pqSigAndDdhIface.Tag) → RShp (embedTy (pqSigAndDdhIface.dom g)) →
      Option (RShp (embedTy (pqSigAndDdhIface.cod g)) × WorkP)
  | .inl .x25519, sa => H.qryEval (.inl (.inl .x25519)) sa
  | .inl .x25519Base, sa => H.qryEval (.inl (.inl .x25519Base)) sa
  | .inl .isCanonical, sa => H.qryEval (.inl (.inl .isCanonical)) sa
  | .inl .pow8, sa => H.qryEval (.inl (.inl .pow8)) sa
  | .inl .sigPkGen, sa => H.qryEval (.inl (.inl .sigPkGen)) sa
  | .inl (.sigSign m), sa => H.qryEval (.inl (.inl (.sigSign m))) sa
  | .inl (.sigVerify m), sa => H.qryEval (.inl (.inl (.sigVerify m))) sa
  | .inl .kemKeyGen, sa => H.qryEval (.inl (.inl .kemKeyGen)) sa
  | .inl .kemEncaps, sa => H.qryEval (.inl (.inl .kemEncaps)) sa
  | .inl .kemDecaps, sa => H.qryEval (.inl (.inl .kemDecaps)) sa
  | .inl (.hkdfDerive96 w), sa => H.qryEval (.inl (.inl (.hkdfDerive96 w))) sa
  | .inl .rootCreateChain, sa => H.qryEval (.inl (.inr .rootCreateChain)) sa
  | .inl .chainKdfSeed, sa => H.qryEval (.inl (.inr .chainKdfSeed)) sa
  | .inl .chainKdfNext, sa => H.qryEval (.inl (.inr .chainKdfNext)) sa
  | .inl (.spqrInitSend p c), sa => H.qryEval (.inl (.inr (.spqrInitSend p c))) sa
  | .inl (.spqrInitRecv p c), sa => H.qryEval (.inl (.inr (.spqrInitRecv p c))) sa
  | .inl (.deriveMsgKeys s), sa => H.qryEval (.inl (.inr (.deriveMsgKeys s))) sa
  | .inl (.aeadEnc a m c), sa => H.qryEval (.inl (.inr (.aeadEnc a m c))) sa
  | .inl (.aeadDec a c m), sa => H.qryEval (.inl (.inr (.aeadDec a c m))) sa
  | .inr (.inl m), sa => H.qryEval (.inr (.inl m)) sa
  | .inr (.inr _), sa => H.qryEval (.inr (.inr ())) sa

/-- Query hook mapping legacy `pqGapDhIface` tags to atomic `SdI` hooks. -/
@[expose] def evalQryGdh (H : RIfHooks SdI) :
    (g : pqGapDhIface.Tag) → RShp (embedTy (pqGapDhIface.dom g)) →
      Option (RShp (embedTy (pqGapDhIface.cod g)) × WorkP)
  | .inl t, sa => evalQryCs H (.inl t) sa
  | .inr _, sa => H.qryEval (.inr (.inr ())) sa

theorem evalCompR_mapCs (H : RIfHooks SdI) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqSigAndDdhIface Γ t) :
    evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh c) =
      evalCompRPq pqSigAndDdhIface (evalSampAtomic aiAuthSigDdh H) (evalQryCs H) litNat ts ε c :=
  evalCompR_mapComp tlAuthSigDdh H (evalSampAtomic aiAuthSigDdh H) (evalQryCs H) litNat
    (fun ts ε s _ => evalCompR_mapSamp aiAuthSigDdh H litNat ts ε.toREnv s)
    (fun ts ε g e => by
      have hQ : evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (.query g e)) =
          (do let (se, we, ts1) ←
                PqAuthRegimeExpr.evalExprR litNat ts ε.toREnv
                  (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e)
              let (so, wq) ← evalQryCs H g se
              some (so, we.add wq, ts1)) := by
        rcases g with t | (m | ⟨⟩)
        · cases t <;> rfl
        · rfl
        · rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryCs H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e)))
    ts ε c

theorem evalCompRPq_liftGdh (H : RIfHooks SdI) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqGapDhIface Γ t),
      evalCompRPq pqSigAndDdhIface (evalSampAtomic aiAuthSigDdh H) (evalQryCs H) litNat ts ε
          (liftGdhComp c) =
        evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts ε c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query g _ => by rcases g with _ | ⟨⟩ <;> rfl
  | _, _, ts, ε, .bind c k => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      rw [evalCompRPq_liftGdh H litNat ts ε c]
      cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 ε c]
          cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftGdh H litNat ts2 ε d]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 ε n]
          cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftGdh H litNat ts2 (.cons ae ε) s]
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 (.cons al ε) l]
          cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftGdh H litNat ts2 (.cons ar ε) r]
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩
              dsimp only [Option.bind]
              have hB : ∀ x,
                  evalCompRPq pqSigAndDdhIface (evalSampAtomic aiAuthSigDdh H) (evalQryCs H)
                    litNat ts1 (.cons x ε) (liftGdhComp bd) =
                  evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H)
                    litNat ts1 (.cons x ε) bd := fun x =>
                evalCompRPq_liftGdh H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩
                  dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H)
                        litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩
                        dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          cases ε.noI with
                          | false => rfl
                          | true =>
                              simp only [↓reduceIte]
                              rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalCompRPq_liftGdh H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              have hP : ∀ x,
                  evalCompRPq pqSigAndDdhIface (evalSampAtomic aiAuthSigDdh H) (evalQryCs H)
                    litNat ts1 (.cons x ε) (liftGdhComp p) =
                  evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H)
                    litNat ts1 (.cons x ε) p := fun x =>
                evalCompRPq_liftGdh H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩
                  dsimp only [Option.bind]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x,
                      evalCompRPq pqSigAndDdhIface (evalSampAtomic aiAuthSigDdh H) (evalQryCs H)
                        litNat ts2 (.cons sl (.cons x ε)) (liftGdhComp f) =
                      evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H)
                        litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompRPq_liftGdh H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H)
                      litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H)
                            litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

theorem evalCompR_mapGdh (H : RIfHooks SdI) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqGapDhIface Γ t) :
    evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (liftGdhComp c)) =
      evalCompRPq pqGapDhIface (evalSampAtomic aiAuthSigDdh H) (evalQryGdh H) litNat ts ε c :=
  (evalCompR_mapCs H litNat ts ε (liftGdhComp c)).trans (evalCompRPq_liftGdh H litNat ts ε c)

/-! ## §3. Fast `Gdh` & `Cs` Query Hooks -/

/-- Fast worst-case domain query hook for `pqGapDhIface`. -/
@[expose] noncomputable def fGdhQryDom :
    (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP)
  | .inl .isCanonical, a => bGuard (fLinFitsOk a) (BoolAbs.top, ⟨80000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl .x25519, a =>
      let b := authPTagBitCap (.inl .x25519) a
      bGuard (fPTagDomChk .x25519 a) (ptagDeclOut .x25519,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .x25519) + 192 + 14755) (49 * b.aM))
  | .inl .x25519Base, a =>
      let b := authPTagBitCap (.inl .x25519Base) a
      bGuard (fPTagDomChk .x25519Base a) (ptagDeclOut .x25519Base,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .x25519Base) + 192 + 14755) (49 * b.aM))
  | .inl .pow8, a =>
      let b := authPTagBitCap (.inl .pow8) a
      bGuard (fPTagDomChk .pow8 a) (ptagDeclOut .pow8,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .pow8) + 192 + 14755) (49 * b.aM))
  | .inl .sigPkGen, a =>
      let b := authPTagBitCap (.inl .sigPkGen) a
      bGuard (fPTagDomChk .sigPkGen a) (ptagDeclOut .sigPkGen,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .sigPkGen) + 192 + 14755) (49 * b.aM))
  | .inl (.sigSign m), a =>
      let b := authPTagBitCap (.inl (.sigSign m)) a
      bGuard (fPTagDomChk (.sigSign m) a) (ptagDeclOut (.sigSign m),
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl (.sigSign m)) + 192 + 14755) (49 * b.aM))
  | .inl (.sigVerify m), a =>
      let b := authPTagBitCap (.inl (.sigVerify m)) a
      bGuard (fPTagDomChk (.sigVerify m) a) (ptagDeclOut (.sigVerify m),
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl (.sigVerify m)) + 192 + 14755) (49 * b.aM))
  | .inl .kemKeyGen, a =>
      let b := authPTagBitCap (.inl .kemKeyGen) a
      bGuard (fPTagDomChk .kemKeyGen a) (ptagDeclOut .kemKeyGen,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .kemKeyGen) + 192 + 14755) (49 * b.aM))
  | .inl .kemEncaps, a =>
      let b := authPTagBitCap (.inl .kemEncaps) a
      bGuard (fPTagDomChk .kemEncaps a) (ptagDeclOut .kemEncaps,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .kemEncaps) + 192 + 14755) (49 * b.aM))
  | .inl .kemDecaps, a =>
      let b := authPTagBitCap (.inl .kemDecaps) a
      bGuard (fPTagDomChk .kemDecaps a) (ptagDeclOut .kemDecaps,
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl .kemDecaps) + 192 + 14755) (49 * b.aM))
  | .inl (.hkdfDerive96 w), a =>
      let b := authPTagBitCap (.inl (.hkdfDerive96 w)) a
      bGuard (fPTagDomChk (.hkdfDerive96 w) a) (ptagDeclOut (.hkdfDerive96 w),
        WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl (.hkdfDerive96 w)) + 192 + 14755) (49 * b.aM))
  | .inl .rootCreateChain, a =>
      let b := authPTagBitCap (.inr .rootCreateChain) a
      bGuard (fPTagDomChk .rootCreateChain a) (authPTagWorstOut (.inr .rootCreateChain),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr .rootCreateChain) + 192 + 14375) (49 * b.aM))
  | .inl .chainKdfSeed, a =>
      let b := authPTagBitCap (.inr .chainKdfSeed) a
      bGuard (fPTagDomChk .chainKdfSeed a) (authPTagWorstOut (.inr .chainKdfSeed),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr .chainKdfSeed) + 192 + 14375) (49 * b.aM))
  | .inl .chainKdfNext, a =>
      let b := authPTagBitCap (.inr .chainKdfNext) a
      bGuard (fPTagDomChk .chainKdfNext a) (authPTagWorstOut (.inr .chainKdfNext),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr .chainKdfNext) + 192 + 14375) (49 * b.aM))
  | .inl (.spqrInitSend p c), a =>
      let b := authPTagBitCap (.inr (.spqrInitSend p c)) a
      bGuard (fPTagDomChk (.spqrInitSend p c) a) (authPTagWorstOut (.inr (.spqrInitSend p c)),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr (.spqrInitSend p c)) + 192 + 14375) (49 * b.aM))
  | .inl (.spqrInitRecv p c), a =>
      let b := authPTagBitCap (.inr (.spqrInitRecv p c)) a
      bGuard (fPTagDomChk (.spqrInitRecv p c) a) (authPTagWorstOut (.inr (.spqrInitRecv p c)),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr (.spqrInitRecv p c)) + 192 + 14375) (49 * b.aM))
  | .inl (.deriveMsgKeys s), a =>
      let b := authPTagBitCap (.inr (.deriveMsgKeys s)) a
      bGuard (fPTagDomChk (.deriveMsgKeys s) a) (authPTagWorstOut (.inr (.deriveMsgKeys s)),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr (.deriveMsgKeys s)) + 192 + 14375) (49 * b.aM))
  | .inl (.aeadEnc a' m c), a =>
      let b := authPTagBitCap (.inr (.aeadEnc a' m c)) a
      bGuard (fPTagDomChk (.aeadEnc a' m c) a) (authPTagWorstOut (.inr (.aeadEnc a' m c)),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr (.aeadEnc a' m c)) + 192 + 14375) (49 * b.aM))
  | .inl (.aeadDec a' c m), a =>
      let b := authPTagBitCap (.inr (.aeadDec a' c m)) a
      bGuard (fPTagDomChk (.aeadDec a' c m) a) (authPTagWorstOut (.inr (.aeadDec a' c m)),
        WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr (.aeadDec a' c m)) + 192 + 14375) (49 * b.aM))
  | .inr (), (ax, (ay, bz)) =>
      bGuard (bAnd (fLinFitsOk ax) (fLinFitsOk ay))
        (BoolAbs.top, ⟨Nat.add (Nat.mul 441 bz.c) 150000, Nat.mul 441 bz.aM, 0, 0, 0, 0, 0, 0, 0⟩)

/-- Fast short-answer query hook for `pqGapDhIface`. -/
@[expose] noncomputable def fGdhQryShort :
    (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP)
  | .inl .x25519, _ => some (ptagDeclOut .x25519, WorkP.zero)
  | .inl .x25519Base, _ => some (ptagDeclOut .x25519Base, WorkP.zero)
  | .inl .pow8, _ => some (ptagDeclOut .pow8, WorkP.zero)
  | .inl .isCanonical, _ => some (ptagDeclOut .isCanonical, WorkP.zero)
  | .inl .sigPkGen, _ => some (ptagDeclOut .sigPkGen, WorkP.zero)
  | .inl (.sigSign m), _ => some (ptagDeclOut (.sigSign m), WorkP.zero)
  | .inl (.sigVerify m), _ => some (ptagDeclOut (.sigVerify m), WorkP.zero)
  | .inl .kemKeyGen, _ => some (ptagDeclOut .kemKeyGen, WorkP.zero)
  | .inl .kemEncaps, _ => some (ptagDeclOut .kemEncaps, WorkP.zero)
  | .inl .kemDecaps, _ => some (ptagDeclOut .kemDecaps, WorkP.zero)
  | .inl (.hkdfDerive96 w), _ => some (ptagDeclOut (.hkdfDerive96 w), WorkP.zero)
  | .inl .rootCreateChain, _ => some (authPTagShortOut (.inr .rootCreateChain), WorkP.zero)
  | .inl .chainKdfSeed, _ => some (authPTagShortOut (.inr .chainKdfSeed), WorkP.zero)
  | .inl .chainKdfNext, _ => some (authPTagShortOut (.inr .chainKdfNext), WorkP.zero)
  | .inl (.spqrInitSend p c), a =>
      bGuard (fPTagShortChk 14563 260000 (.spqrInitSend p c) a)
        (authPTagShortOut (.inr (.spqrInitSend p c)), WorkP.zero)
  | .inl (.spqrInitRecv p c), a =>
      bGuard (fPTagShortChk 14563 260000 (.spqrInitRecv p c) a)
        (authPTagShortOut (.inr (.spqrInitRecv p c)), WorkP.zero)
  | .inl (.deriveMsgKeys s), _ => some (authPTagShortOut (.inr (.deriveMsgKeys s)), WorkP.zero)
  | .inl (.aeadEnc a' m c), a =>
      bGuard (fPTagShortChk 14563 260000 (.aeadEnc a' m c) a)
        (authPTagShortOut (.inr (.aeadEnc a' m c)), WorkP.zero)
  | .inl (.aeadDec a' c m), a =>
      bGuard (fPTagShortChk 14563 260000 (.aeadDec a' c m) a)
        (authPTagShortOut (.inr (.aeadDec a' c m)), WorkP.zero)
  | .inr (), _ => some (BoolAbs.top, WorkP.zero)

/-- Fast honest-run query hook for `pqGapDhIface`, delegating primitive tags to `fPrimQryHon`. -/
@[expose] noncomputable def fGdhQryHon :
    (g : pqGapDhIface.Tag) → LShp (pqGapDhIface.dom g) → Option (LShp (pqGapDhIface.cod g) × WorkP)
  | .inl t, a => fPrimQryHon t a
  | .inr (), _ => some (BoolAbs.top, WorkP.zero)

theorem fGdhQryDom_eq (g : pqGapDhIface.Tag) (a : LShp (pqGapDhIface.dom g)) :
    (fGdhQryDom g a).map (fun r => (lToR _ r.1, r.2)) = evalQryGdh pqSigDdhHooksDom g (lToR _ a) := by
  rcases g with t | ⟨⟩
  · have hc := fPTagDomChk_eq t a
    cases t with
    | isCanonical => exact optMap_guard _ (fLinFitsOk_eq a) rfl
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ | sigVerify _
    | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ =>
        exact optMap_guard _ (hc.trans (Bool.true_and _)) rfl
    | rootCreateChain | chainKdfSeed | chainKdfNext | spqrInitSend _ _
    | spqrInitRecv _ _ | deriveMsgKeys _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        exact optMap_guard _ hc rfl
  · rcases a with ⟨ax, ay, bz⟩
    exact optMap_guard _ (bAnd2_eq (fLinFitsOk_eq ax) (fLinFitsOk_eq ay)) rfl

theorem fGdhQryShort_eq (g : pqGapDhIface.Tag) (a : LShp (pqGapDhIface.dom g)) :
    (fGdhQryShort g a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryGdh pqSigDdhHooksShort g (lToR _ a) := by
  rcases g with t | ⟨⟩
  · have hc := fPTagShortChk_eq 14563 260000 t a
    cases t with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        exact optMap_guard _ hc rfl
    | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _
    | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed
    | chainKdfNext | deriveMsgKeys _ => rfl
  · rfl

theorem fGdhQryHon_eq (g : pqGapDhIface.Tag) (a : LShp (pqGapDhIface.dom g)) :
    (fGdhQryHon g a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryGdh pqSigDdhHooksHonest g (lToR _ a) := by
  rcases g with t | ⟨⟩
  · have h := fPrimQryHon_eq t a
    cases t <;> exact h
  · rfl

/-- Fast worst-case domain query hook for `pqSigAndDdhIface`. -/
@[expose] noncomputable def fCsQryDom :
    (g : pqSigAndDdhIface.Tag) → LShp (pqSigAndDdhIface.dom g) →
      Option (LShp (pqSigAndDdhIface.cod g) × WorkP)
  | .inl t, a => fGdhQryDom (.inl t) a
  | .inr (.inl _), a =>
      let bc := Nat.add (Nat.mul 9 a.c) 20
      let ba := Nat.mul 9 a.aM
      bGuard (fLinFitsOk a)
        (LinB.const 64, ⟨Nat.add (Nat.mul 49 bc) 10893923, Nat.mul 49 ba, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr (.inr ()), a => fGdhQryDom (.inr ()) a

/-- Fast short-answer query hook for `pqSigAndDdhIface`. -/
@[expose] noncomputable def fCsQryShort :
    (g : pqSigAndDdhIface.Tag) → LShp (pqSigAndDdhIface.dom g) →
      Option (LShp (pqSigAndDdhIface.cod g) × WorkP)
  | .inl t, a => fGdhQryShort (.inl t) a
  | .inr (.inl _), _ => some (LinB.const 64, WorkP.zero)
  | .inr (.inr ()), a => fGdhQryShort (.inr ()) a

/-- Fast honest-run query hook for `pqSigAndDdhIface`. -/
@[expose] noncomputable def fCsQryHon :
    (g : pqSigAndDdhIface.Tag) → LShp (pqSigAndDdhIface.dom g) →
      Option (LShp (pqSigAndDdhIface.cod g) × WorkP)
  | .inl t, a => fGdhQryHon (.inl t) a
  | .inr (.inl _), _ => some (LinB.const 64, WorkP.zero)
  | .inr (.inr ()), a => fGdhQryHon (.inr ()) a

theorem fCsQryDom_eq (g : pqSigAndDdhIface.Tag) (a : LShp (pqSigAndDdhIface.dom g)) :
    (fCsQryDom g a).map (fun r => (lToR _ r.1, r.2)) = evalQryCs pqSigDdhHooksDom g (lToR _ a) := by
  rcases g with t | (_ | ⟨⟩)
  · exact fGdhQryDom_eq (.inl t) a
  · refine optMap_guard _ (fLinFitsOk_eq a) ?_
    change (LinB.const 64,
        WorkP.lin (Nat.add (Nat.mul 49 (Nat.add (Nat.mul 9 a.c) 20)) 10893923)
          (Nat.mul 49 (Nat.mul 9 a.aM))) =
      (LinB.const 64, WorkP.lin (49 * (9 * a.c + 20) + 83 * 2 ^ 17 + 192 + 14755) (49 * (9 * a.aM)))
    exact congrArg (fun x => (LinB.const 64, WorkP.lin x (49 * (9 * a.aM))))
      (by simp only [nat_add_eq, nat_mul_eq]; omega)
  · exact fGdhQryDom_eq (.inr ()) a

theorem fCsQryShort_eq (g : pqSigAndDdhIface.Tag) (a : LShp (pqSigAndDdhIface.dom g)) :
    (fCsQryShort g a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryCs pqSigDdhHooksShort g (lToR _ a) := by
  rcases g with t | (_ | ⟨⟩)
  · exact fGdhQryShort_eq (.inl t) a
  · rfl
  · exact fGdhQryShort_eq (.inr ()) a

theorem fCsQryHon_eq (g : pqSigAndDdhIface.Tag) (a : LShp (pqSigAndDdhIface.dom g)) :
    (fCsQryHon g a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryCs pqSigDdhHooksHonest g (lToR _ a) := by
  rcases g with t | (_ | ⟨⟩)
  · exact fGdhQryHon_eq (.inl t) a
  · rfl
  · exact fGdhQryHon_eq (.inr ()) a

/-! ## §4. Certificate Transfer Drivers (`Gdh` & `Cs`) -/

theorem checkWp2_gdhDom {a b1 b2 : PT} (c : Comp pqxdhOps pqGapDhIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a))
    (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR b1 out1) (lOfR b2 out2) c0 c1 c2 c3
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryDom true c ts (lOfR a s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR (.prod b1 b2) r.1, r.2)) :=
    (evalCompR_mapGdh pqSigDdhHooksDom true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqGapDhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksDom rfl) fGdhQryDom fGdhQryDom_eq
        true c ts (.cons s .nil)).symm
  rw [heq, checkWp2_map_toR]
  exact h

theorem checkWp1Q_gdhDom {a b : PT} (c : Comp pqxdhOps pqGapDhIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (c0 cOn cOn2 cRo cCap : ℕ)
    (h : checkWp1QL (lOfR b outS) c0 cOn cOn2 cRo cCap
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryDom true c ts (lOfR a s, ())) = true) :
    (match evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c)) with
      | some (sr, wp, []) => RShp.le (embedTy b) sr outS && wpOkQ c0 cOn cOn2 cRo cCap wp
      | _ => false) = true := by
  have heq : evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
    (evalCompR_mapGdh pqSigDdhHooksDom true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqGapDhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksDom rfl) fGdhQryDom fGdhQryDom_eq
        true c ts (.cons s .nil)).symm
  rw [heq]
  exact (checkWp1Q_map_toR outS c0 cOn cOn2 cRo cCap _).trans h

theorem checkShort_gdhShort {a b : PT} (c : Comp pqxdhOps pqGapDhIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryShort true c ts (lOfR a s, ())) = true) :
    checkShort
      (evalCompR SdI pqSigDdhHooksShort true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksShort true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryShort true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
    (evalCompR_mapGdh pqSigDdhHooksShort true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqGapDhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksShort rfl) fGdhQryShort fGdhQryShort_eq
        true c ts (.cons s .nil)).symm
  rw [heq, checkShort_map_toR]
  exact h

theorem checkHon2_gdhHon {a b1 b2 : PT} (c : Comp pqxdhOps pqGapDhIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a))
    (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (h : checkHon2L (lOfR b1 out1) (lOfR b2 out2)
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryHon true c ts (lOfR a s, ())) = true) :
    checkHon2 out1 out2
      (evalCompR SdI pqSigDdhHooksHonest true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c))) = true := by
  have heq : evalCompR SdI pqSigDdhHooksHonest true ts (.cons s .nil)
        (mapComp tlAuthSigDdh (liftGdhComp c)) =
      (evalLegCompFast pqGapDhIface legSmpEval fGdhQryHon true c ts (lOfR a s, ())).map
        (fun r => (lToR (.prod b1 b2) r.1, r.2)) :=
    (evalCompR_mapGdh pqSigDdhHooksHonest true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqGapDhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksHonest rfl) fGdhQryHon fGdhQryHon_eq
        true c ts (.cons s .nil)).symm
  rw [heq, checkHon2_map_toR]
  exact h

theorem checkWp2_csDom {a b1 b2 : PT} (c : Comp pqxdhOps pqSigAndDdhIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a))
    (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR b1 out1) (lOfR b2 out2) c0 c1 c2 c3
      (evalLegCompFast pqSigAndDdhIface legSmpEval fCsQryDom true c ts (lOfR a s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil) (mapComp tlAuthSigDdh c)) = true := by
  have heq : evalCompR SdI pqSigDdhHooksDom true ts (.cons s .nil) (mapComp tlAuthSigDdh c) =
      (evalLegCompFast pqSigAndDdhIface legSmpEval fCsQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR (.prod b1 b2) r.1, r.2)) :=
    (evalCompR_mapCs pqSigDdhHooksDom true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqSigAndDdhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksDom rfl) fCsQryDom fCsQryDom_eq
        true c ts (.cons s .nil)).symm
  rw [heq, checkWp2_map_toR]
  exact h

theorem checkShort_csShort {a b : PT} (c : Comp pqxdhOps pqSigAndDdhIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompFast pqSigAndDdhIface legSmpEval fCsQryShort true c ts (lOfR a s, ())) = true) :
    checkShort
      (evalCompR SdI pqSigDdhHooksShort true ts (.cons s .nil) (mapComp tlAuthSigDdh c)) = true := by
  have heq : evalCompR SdI pqSigDdhHooksShort true ts (.cons s .nil) (mapComp tlAuthSigDdh c) =
      (evalLegCompFast pqSigAndDdhIface legSmpEval fCsQryShort true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
    (evalCompR_mapCs pqSigDdhHooksShort true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqSigAndDdhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksShort rfl) fCsQryShort fCsQryShort_eq
        true c ts (.cons s .nil)).symm
  rw [heq, checkShort_map_toR]
  exact h

theorem checkHon2_csHon {a b1 b2 : PT} (c : Comp pqxdhOps pqSigAndDdhIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a))
    (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (h : checkHon2L (lOfR b1 out1) (lOfR b2 out2)
      (evalLegCompFast pqSigAndDdhIface legSmpEval fCsQryHon true c ts (lOfR a s, ())) = true) :
    checkHon2 out1 out2
      (evalCompR SdI pqSigDdhHooksHonest true ts (.cons s .nil) (mapComp tlAuthSigDdh c)) = true := by
  have heq : evalCompR SdI pqSigDdhHooksHonest true ts (.cons s .nil) (mapComp tlAuthSigDdh c) =
      (evalLegCompFast pqSigAndDdhIface legSmpEval fCsQryHon true c ts (lOfR a s, ())).map
        (fun r => (lToR (.prod b1 b2) r.1, r.2)) :=
    (evalCompR_mapCs pqSigDdhHooksHonest true ts (.cons s .nil) c).trans
      (evalLegCompFast_eq pqSigAndDdhIface _ _ legSmpEval
        (legSmpEval_eq aiAuthSigDdh pqSigDdhHooksHonest rfl) fCsQryHon fCsQryHon_eq
        true c ts (.cons s .nil)).symm
  rw [heq, checkHon2_map_toR]
  exact h

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalGdh
