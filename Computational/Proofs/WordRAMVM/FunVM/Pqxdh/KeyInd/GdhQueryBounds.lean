/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveConstants
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan
public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Compile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Gdh` Transducer Definition & Sharp Query Bounds

Defines the pure `FunVM` one-key PQXDH `KeyInd` → `GapDhWithSign` transducer (`runGdhFunVM`) and
packaged adversary (`gdhFunVMAdv`), and proves sharp query bounds (`gdhFunVMAdv_bounded`):
- `q_ddh ≤ gdhQueryBudget S b`
- `q_sig ≤ 2 * min S.N_spk_tot S.N_recv`
- `q_prim ≤ gdhPrimQueryBudget S b`
-/

set_option maxHeartbeats 400000

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds

open _root_.SignalPqxdh (BoundedAdv Bytes DdhQuery DRKey GapDhWithSignAdv HandshakeHdr KeyIndAdversary KeyIndQuery KeyIndResponse OpkEntry PreKeyBundleInput PrimQuery QueryBudget SessionId Setup SigQuery gdhPrimQueryBudget gdhQueryBudget keyIndSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open MainSecurity (Fits routeUnifAssoc)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (runTransducer1)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FFunc FStmt)
open Computational.Proofs.WordRAMVM.FunVM.Compile (funcOwnRegs progMaxLocals progMaxOwnRegs progStepMult stmtOracleRegs)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (avlFns seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (NoOracleStmt SigDdhW ddhOp primSigDdhCryptoFns primSigDdhOp routeUnifAssoc_queryBound_ddh routeUnifAssoc_queryBound_prim routeUnifAssoc_queryBound_sig sigDdhOracleHandlerZero sigSignOp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib (QB array_foldl_max_le codeFit_of_bounds evalOk_support_exists foldl_max_init_le foldl_max_list_le isQB_sigDdh_right isSessQ isSigW keyInd_sess_bound qb_anyPow8 qb_checkBundleSigs qb_findHonestPrin qb_findPartner qb_guardDdh qb_prim qb_sampleBool qb_sampleBytes qb_sampleDRKey96 qb_sampleKemKeyGen qb_sig transducer1_loop_qb_budget transducer1_loop_qb_prim transducer1_qb_ddh_budget)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (isGameOpkSpec isGameSpkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg gdhFProg_fn_stats gdhFProg_nLocals_le gdhTailFnsRaw)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMState GdhVMStructInv SigDdhCostBounded)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (gdhKoskBundleOkSpec isAdvPowRegSpec lookupSpkLoopSpec lookupSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_gdhInitFn gdhHandleCorruptIKSpec gdhHandleInitPrinSpec gdhInitSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk (gdhHandleGenSPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers (gdhHandleGenOPKSpec gdhHandleRegisterKeySpec gdhHandleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers (gdhHandleRevealSessSpec gdhHandleTestSessSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (computePosSpec ddhEqOptSpec ddhEqSpec fgEntryMatchesSpec fgFindMatchSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery (gdhHandleRoQuerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (gdhInitFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake (gdhHandleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv gdhAcceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake (gdhAcceptPostSenderSpec gdhHandleAcceptSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle (eval_gdhHandleFn gdhHandleSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCdhScan (findDdhCandSpec scanInitDh1Spec spkPowsSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalFinish (gdhFinishSpec scanRespDh1Spec)

public section

/-! ## 1. Static `gdhFProg` Compile Bounds -/

section StaticProgBounds

private theorem stmtOracleRegs_eq_zero_of_noOracle :
    ∀ {s : FStmt}, NoOracleStmt s → stmtOracleRegs s = 0 := by
  intro s h; induction s with
  | seq _ _ ih1 ih2 => simp only [stmtOracleRegs, ih1 h.1, ih2 h.2, Nat.max_self]
  | ifTrue _ _ _ ihT ihE => simp only [stmtOracleRegs, ihT h.1, ihE h.2, Nat.max_self]
  | whileTrue _ _ ihB => simp only [stmtOracleRegs, ihB h]
  | oracle _ _ _ _ _ _ => exact False.elim h
  | _ => rfl

private theorem funcOwnRegs_le_of_noOracle {f : FFunc} (hL : f.nLocals ≤ 29) (hNo : NoOracleStmt f.body) :
    funcOwnRegs f ≤ 80 := by
  dsimp only [funcOwnRegs]; rw [stmtOracleRegs_eq_zero_of_noOracle hNo, Nat.add_zero]
  exact Nat.le_trans (Nat.add_le_add_right hL 8) (by decide)

private theorem avlFns_progMaxOwnRegs_le :
    (avlFns avlBaseId).toList.foldl (fun a f => max a (funcOwnRegs f)) 0 ≤ 80 := by decide

private theorem primSigDdhCryptoFns_progMaxOwnRegs_le :
    (primSigDdhCryptoFns cryptoBaseId).toList.foldl (fun a f => max a (funcOwnRegs f)) 0 ≤ 80 := by decide

private theorem gdhTailFnsRaw_forall_ownRegs (swapUV prinFlag dhFlag opkMode : Bool)
    (prinIdxEff spkIdxEff opkIdxEff ephIdxEff modeEff sigB : Nat) :
    ∀ f ∈ (gdhTailFnsRaw swapUV prinFlag dhFlag opkMode prinIdxEff spkIdxEff opkIdxEff ephIdxEff modeEff sigB).toList,
      funcOwnRegs f ≤ 80 := by
  intro f hf
  dsimp only [gdhTailFnsRaw] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    (refine funcOwnRegs_le_of_noOracle
       (by dsimp only [GdhProg.remapCallFn,
             GdhProg.gdhFindSessBySidFn, GdhProg.gdhMapCorruptPrinFn, GdhProg.gdhMapConsumeOpkFn, GdhProg.gdhMapMarkSessFn,
             GdhProg.findSkByPowFn, GdhProg.gdhKoskBundleOkFn, GdhProg.lookupSpkSkFn, GdhProg.computePosFn,
             GdhProg.ddhEqFn, GdhProg.fgEntryMatchesFn, GdhProg.fgFindMatchFn, GdhProg.extractSlice32Fn,
             GdhProg.spkPowsFn, GdhProg.findDdhCandFn, GdhProg.scanInitDh1Fn, GdhProg.scanRespDh1Fn,
             GdhProg.gdhHandleInitPrinFn, GdhProg.gdhHandleCorruptIKFn, GdhProg.gdhHandleGenSPKFn, GdhProg.gdhHandleGenOPKFn,
             GdhProg.gdhInitFinishFn, GdhProg.gdhHandleInitiateFn, GdhProg.gdhAcceptFinishFn, GdhProg.gdhHandleAcceptFn,
             GdhProg.gdhHandleTestSessFn, GdhProg.gdhHandleRevealSessFn, GdhProg.gdhHandleRoQueryFn,
             GdhProg.gdhHandleRegisterKeyFn, GdhProg.gdhHandleRevealSpkSkFn, GdhProg.gdhInitFn,
             GdhProg.gdhHandleFn, GdhProg.gdhFinishFn,
             ShcrProg.findSpkByKeyFn, ShcrProg.findOpkByKeyFn, ShcrProg.hasTripleFn, ShcrProg.hasSeenKyberFn,
             ShcrProg.findPrinByIdFn, ShcrProg.findHonestPrinFn, ShcrProg.isGameSpkFn, ShcrProg.isGameOpkFn,
             ShcrProg.revListFn, ShcrProg.sidEqFn, ShcrProg.sessionPartnerFn, ShcrProg.findPartnerFn,
             ShcrProg.evalRoFn]; decide) ?_;
     dsimp only [GdhProg.remapCallFn, GdhProg.remapCallStmt,
       GdhProg.gdhFindSessBySidFn, GdhProg.gdhMapCorruptPrinFn, GdhProg.gdhMapConsumeOpkFn, GdhProg.gdhMapMarkSessFn,
       GdhProg.findSkByPowFn, GdhProg.gdhKoskBundleOkFn, GdhProg.lookupSpkSkFn, GdhProg.computePosFn,
       GdhProg.ddhEqFn, GdhProg.fgEntryMatchesFn, GdhProg.fgFindMatchFn, GdhProg.extractSlice32Fn,
       GdhProg.spkPowsFn, GdhProg.findDdhCandFn, GdhProg.scanInitDh1Fn, GdhProg.scanRespDh1Fn,
       GdhProg.gdhHandleInitPrinFn, GdhProg.gdhHandleCorruptIKFn, GdhProg.gdhHandleGenSPKFn, GdhProg.gdhHandleGenOPKFn,
       GdhProg.gdhInitFinishFn, GdhProg.gdhHandleInitiateFn, GdhProg.gdhAcceptFinishFn, GdhProg.gdhHandleAcceptFn,
       GdhProg.gdhHandleTestSessFn, GdhProg.gdhHandleRevealSessFn, GdhProg.gdhHandleRoQueryFn,
       GdhProg.gdhHandleRegisterKeyFn, GdhProg.gdhHandleRevealSpkSkFn, GdhProg.gdhInitFn,
       GdhProg.gdhHandleFn, GdhProg.gdhFinishFn, GdhProg.mkGdhNone,
       ShcrProg.findSpkByKeyFn, ShcrProg.findOpkByKeyFn, ShcrProg.hasTripleFn, ShcrProg.hasSeenKyberFn,
       ShcrProg.findPrinByIdFn, ShcrProg.findHonestPrinFn, ShcrProg.isGameSpkFn, ShcrProg.isGameOpkFn,
       ShcrProg.revListFn, ShcrProg.sidEqFn, ShcrProg.sessionPartnerFn, ShcrProg.findPartnerFn,
       ShcrProg.evalRoFn,
       seqList, NoOracleStmt];
     repeat constructor)

theorem gdhFProg_progMaxLocals (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progMaxLocals (gdhFProg cfg S b) ≤ 29 :=
  array_foldl_max_le (gdhFProg cfg S b) FFunc.nLocals 29 (fun _ hi => gdhFProg_nLocals_le cfg S b (Array.getElem?_eq_getElem hi))

theorem gdhFProg_progStepMult (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progStepMult (gdhFProg cfg S b) ≤ 32 :=
  Nat.max_le.mpr ⟨by decide, Nat.add_le_add_right (gdhFProg_progMaxLocals cfg S b) 3⟩

theorem gdhFProg_progMaxOwnRegs (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progMaxOwnRegs (gdhFProg cfg S b) ≤ 80 := by
  dsimp only [progMaxOwnRegs, gdhFProg, GdhProg.gdhTailFns]
  rw [← Array.foldl_toList, Array.toList_append, Array.toList_append, List.foldl_append, List.foldl_append]
  refine foldl_max_list_le funcOwnRegs 80 _ _ ?_ (gdhTailFnsRaw_forall_ownRegs _ _ _ _ _ _ _ _ _ _)
  exact foldl_max_init_le funcOwnRegs 80 _ _ avlFns_progMaxOwnRegs_le primSigDdhCryptoFns_progMaxOwnRegs_le

theorem gdhFProg_codeFit {w : Nat} (hw : 64 ≤ w) (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ∀ i (hi : i < Array.size (gdhFProg cfg S b)),
      Fits w ((gdhFProg cfg S b)[i].nLocals + 50 * (gdhFProg cfg S b)[i].body.size + 1) := fun _ hi =>
  let h := gdhFProg_fn_stats cfg S b (Array.getElem?_eq_getElem hi)
  codeFit_of_bounds hw h.1 h.2.2

end StaticProgBounds

/-! ## 2. Transducer Execution & `gdhFunVMAdv` -/

/-- Pure `FunVM` transducer execution matching `gdhInitFn` (`78`) → loop of `gdhHandleFn` (`79`)
→ `gdhFinishFn` (`80`) over `SigDdhW`. -/
@[expose] def runGdhFunVM (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (x : Bytes × Bytes) :
    OracleComp (unifSpec + SigDdhW) Bytes :=
  runTransducer1
    (fun p => gdhInitSpec cfg S b p.1 p.2)
    (fun vs gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq)
    (fun vs _ => gdhFinishSpec primSigDdhOp ddhOp cfg vs)
    oa x

/-- `GapDhWithSignAdv` packaged from the pure `FunVM` `Gdh` transducer `runGdhFunVM` with sharp
query budgets `gdhQueryBudget S b`, `2 * min S.N_spk_tot S.N_recv`, and `gdhPrimQueryBudget S b`. -/
@[expose] def gdhFunVMAdv (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : GapDhWithSignAdv where
  run U V := simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (runGdhFunVM cfg S b A.1.run (U, V))
  q_ddh  := gdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

/-! ## 2. Support Invariants & Sharp Query Bounds (`gdhFunVMAdv_bounded`) -/

private theorem sigDdhCostBounded_zero :
    SigDdhCostBounded (fun _ _ _ _ => { q := 1 }) (fun _ _ _ _ => { q := 1 }) (fun _ _ _ _ => { q := 1 }) 0 0 0 :=
  ⟨fun _ _ _ _ => by simp only [Nat.zero_mul]; exact ⟨by decide, by decide, by decide, by decide⟩,
   fun _ _ _ _ => by simp only [Nat.zero_mul]; exact ⟨by decide, by decide, by decide, by decide⟩,
   fun _ _ _ _ => by simp only [Nat.zero_mul]; exact ⟨by decide, by decide, by decide, by decide⟩⟩

theorem gdhInitSpec_support_inv (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (U V : Bytes)
    {vs : GdhVMState S} (hMem : vs ∈ support (gdhInitSpec (W := SigDdhW) cfg S b U V)) :
    GdhVMStructInv S 0 0 vs ∧ GdhRespUsedInv vs ∧ vs.fgSessL.length = 0 ∧
      vs.stA.st1.sigBudget = activeSigBudget S b := by
  rcases evalOk_support_exists (eval_gdhInitFn (oracleSem := sigDdhOracleHandlerZero) cfg S b U V 0) hMem with ⟨_, _, _, hSt, _, _⟩
  dsimp only [gdhInitSpec] at hMem; simp only [mem_support_bind_iff, mem_support_pure_iff] at hMem
  rcases hMem with ⟨_, _, rfl⟩
  exact ⟨hSt, (fun _ hr => by cases hr), rfl, rfl⟩

theorem gdhHandleSpec_support_inv (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff : Nat} {vs : GdhVMState S} (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (gq : KeyIndQuery S) {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq)) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    GdhVMStructInv S mOn' mOff' res.2 ∧ GdhRespUsedInv res.2 := by
  rcases evalOk_support_exists
      (eval_gdhHandleFn (oracleSem := sigDdhOracleHandlerZero) Common.SigDdhLib.handlesSigDdhOracle_zero
        sigDdhCostBounded_zero cfg S b vs hSt hRU gq (Nat.le_refl _)) hMem with
    ⟨_, _, _, hSt', hRU', _, _⟩
  exact ⟨hSt', hRU'⟩

private theorem qb_fgFindMatch (p1 p2 p3 : FgPoS) (p4? : Option FgPoS) (ss : Bytes) :
    ∀ L : List FgPatchEntry, QB (fgFindMatchSpec ddhOp p1 p2 p3 p4? ss L) 0 0 (4 * L.length)
  | [] => QB.ret
  | e :: rest => by
    have hEq : ∀ a b, QB (ddhEqSpec ddhOp a b) 0 0 1 := by
      intro a b; cases a <;> cases b <;> dsimp only [ddhEqSpec] <;>
        first | exact QB.ret | (split <;> [exact qb_guardDdh _ _ _; exact QB.ret])
    have hOpt : ∀ o1 o2, QB (ddhEqOptSpec ddhOp o1 o2) 0 0 1 := by
      intro o1 o2; cases o1 <;> cases o2 <;> dsimp only [ddhEqOptSpec] <;>
        first | exact QB.ret | exact hEq _ _
    have hEnt : QB (fgEntryMatchesSpec ddhOp p1 p2 p3 p4? ss e) 0 0 4 := by
      dsimp only [fgEntryMatchesSpec]; split
      · exact QB.ret
      · exact QB.bind (hEq _ _) (fun _ _ => QB.bind (hEq _ _) (fun _ _ => QB.bind (hEq _ _) (fun _ _ => QB.bind (hOpt _ _) (fun _ _ => QB.pure))))
    dsimp only [fgFindMatchSpec, List.length_cons]
    exact (QB.bind hEnt (fun b _ => by cases b with | false => exact qb_fgFindMatch p1 p2 p3 p4? ss rest | true => exact QB.ret)).mono
      (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.mul_succ, Nat.add_comm])

private theorem qb_isAdvPowReg (advPows : List (Bytes × Bytes)) (pk : Bytes) :
    QB (isAdvPowRegSpec primSigDdhOp advPows pk) 1 0 0 :=
  QB.bind (qb_prim _) (fun _ _ => QB.pure)

private theorem qb_gdhKoskBundleOk (ps : List (Nat × SignalPqxdh.PrincipalEntry))
    (spks : List ((Nat × Nat) × SignalPqxdh.SpkBundleEntry)) (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (advPows : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    QB (gdhKoskBundleOkSpec primSigDdhOp ps spks opks advPows bundle)
      (2 * ps.length + 2 * spks.length + 2 * opks.length + 4) 0 0 := by
  dsimp only [gdhKoskBundleOkSpec]
  have hOpk : ∀ (ok2 : Bool),
      QB (if (!ok2) = true then pure false else
          match bundle.opkB? with
          | none => pure true
          | some (_, opkPk) => do
              let gOpk ← isGameOpkSpec primSigDdhOp opks opkPk
              if gOpk = true then pure true else isAdvPowRegSpec primSigDdhOp advPows opkPk)
        (2 * opks.length + 1) 0 0 := by
    intro ok2; cases ok2 with
    | false => exact QB.ret
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases bundle.opkB? with
      | none => exact QB.ret
      | some q =>
        dsimp only [isGameOpkSpec]
        refine QB.bindP (qb_anyPow8 _ q.2 opks) fun gOpk _ => ?_
        cases gOpk with
        | false => exact qb_isAdvPowReg _ q.2
        | true => exact QB.ret
  have hSpk : ∀ (ok1 : Bool),
      QB (if (!ok1) = true then pure false else do
          let gSpk ← isGameSpkSpec primSigDdhOp spks bundle.spkB
          let ok2 ← if gSpk = true then pure true else isAdvPowRegSpec primSigDdhOp advPows bundle.spkB
          if (!ok2) = true then pure false else
          match bundle.opkB? with
          | none => pure true
          | some (_, opkPk) => do
              let gOpk ← isGameOpkSpec primSigDdhOp opks opkPk
              if gOpk = true then pure true else isAdvPowRegSpec primSigDdhOp advPows opkPk)
        ((2 * spks.length + 1) + (2 * opks.length + 1)) 0 0 := by
    intro ok1; cases ok1 with
    | false => exact QB.ret
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [isGameSpkSpec]
      refine (QB.bindP (nP2 := 1 + (2 * opks.length + 1)) (qb_anyPow8 _ _ spks) fun gSpk _ => ?_).mono
        (Nat.le_of_eq (by ac_rfl)) (Nat.le_refl _) (Nat.le_refl _)
      cases gSpk with
      | false => exact QB.bindP (qb_isAdvPowReg _ _) fun ok2 _ => hOpk ok2
      | true => exact (QB.bind0 QB.pure fun ok2 _ => hOpk ok2).mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
  refine (QB.bindP (nP2 := 1 + ((2 * spks.length + 1) + (2 * opks.length + 1))) (qb_findHonestPrin _ ps) fun p? _ => ?_).mono ?_ (Nat.le_refl _) (Nat.le_refl _)
  · cases p? with
    | none => exact QB.bindP (qb_isAdvPowReg _ _) fun ok1 _ => hSpk ok1
    | some _ => exact (QB.bind0 QB.pure fun ok1 _ => hSpk ok1).mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
  · calc 2 * ps.length + (1 + ((2 * spks.length + 1) + (2 * opks.length + 1)))
          = 2 * ps.length + 2 * spks.length + 2 * opks.length + 3 := by
            rw [show (3 : Nat) = 1 + 1 + 1 from rfl]; ac_rfl
      _ ≤ _ := Nat.add_le_add_left (by decide) _

private theorem qb_lookupSpkSk (spks : List ((Nat × Nat) × SignalPqxdh.SpkBundleEntry))
    (advPows : List (Bytes × Bytes)) (spkPk : Bytes) :
    QB (lookupSpkSkSpec primSigDdhOp spks advPows spkPk) (spks.length + 1) 0 0 := by
  have hLoop : ∀ wT (xs : List ((Nat × Nat) × SignalPqxdh.SpkBundleEntry)), QB (lookupSpkLoopSpec primSigDdhOp wT xs) xs.length 0 0 := by
    intro wT xs; induction xs with
    | nil => exact QB.ret
    | cons _ rest ih =>
      exact (QB.bindP (qb_prim _) (fun _ _ => by split; swap; · exact ih
                                                 · exact QB.ret)).mono
        (by rw [List.length_cons, Nat.add_comm]) (Nat.le_refl _) (Nat.le_refl _)
  refine (QB.bindP (qb_prim _) fun w _ => QB.bindP (nP2 := 0) (hLoop w spks) fun o _ => ?_).mono
    (by rw [Nat.add_zero, Nat.add_comm]) (Nat.le_refl _) (Nat.le_refl _)
  cases o with
  | some _ => exact QB.pure
  | none => split <;> exact QB.pure

private theorem qb_computePos (sk1 sk2 pk1 pk2 : Bytes) :
    QB (computePosSpec primSigDdhOp sk1 sk2 pk1 pk2) 2 0 0 := by
  dsimp only [computePosSpec]
  split
  · exact QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_prim _) (fun _ _ => QB.pure))
  · split <;> exact QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_prim _) (fun _ _ => QB.pure))

private theorem qb_gdhInitFinish {S : Setup} (vs : GdhVMState S) (hasOpk : Bool) (sid : SessionId S)
    (pe : SignalPqxdh.PrincipalEntry) (bundle : PreKeyBundleInput) (ekASk ekAPk ss kemCt : Bytes)
    (isHonest fresh : Bool) :
    QB (gdhInitFinishSpec primSigDdhOp ddhOp vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh)
      (vs.stA.st1.sim.base.spkBundles.length + 8 * vs.stA.st1.sim.base.respSessions.length + 9) 0 (4 * vs.stA.st1.sim.fgL.length)
      (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + 1 ∧ res.2.stA.st1.sigBudget = vs.stA.st1.sigBudget) := by
  dsimp only [gdhInitFinishSpec]
  have hNum : vs.stA.st1.sim.base.spkBundles.length + 1 + (2 + (2 + (2 + (2 + 8 * vs.stA.st1.sim.base.respSessions.length)))) ≤
      vs.stA.st1.sim.base.spkBundles.length + 8 * vs.stA.st1.sim.base.respSessions.length + 9 := by
    rw [show (9 : Nat) = 1 + (2 + (2 + (2 + 2))) from rfl]; exact Nat.le_of_eq (by ac_rfl)
  refine (QB.bindP (qb_lookupSpkSk _ _ _) fun _ _ =>
    QB.bindP (qb_computePos _ _ _ _) fun p1 _ =>
    QB.bindP (qb_computePos _ _ _ _) fun p2 _ =>
    QB.bindP (nP2 := 2 + 8 * vs.stA.st1.sim.base.respSessions.length) (qb_computePos _ _ _ _) fun p3 _ => ?_).mono hNum (Nat.le_refl _) (Nat.le_refl _)
  cases bundle.opkB? <;>
    [refine (QB.bind0 QB.pure fun pos4? _ => ?_).mono (Nat.le_add_left _ 2) (Nat.le_refl _) (Nat.le_refl _);
     refine QB.bindP (qb_computePos _ _ _ _) fun _ _ => QB.bind0 QB.pure fun pos4? _ => ?_]
  all_goals
    refine (QB.bindD (nD2 := 0) (qb_fgFindMatch p1 p2 p3 pos4? ss _) fun hit? _ => ?_).mono
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero _))
    cases hit? <;>
      [refine QB.bind0 qb_sampleDRKey96 fun _ _ => QB.bind0 (QB.pureP (P := fun pr : DRKey × GdhVMState S =>
          pr.2.fgSessL.length ≤ vs.fgSessL.length + 1 ∧ pr.2.stA.st1.sigBudget = vs.stA.st1.sigBudget ∧
          pr.2.stA.st1.sim.base.respSessions = vs.stA.st1.sim.base.respSessions) ⟨Nat.le_refl _, rfl, rfl⟩) fun pr hPr => ?_;
       refine QB.bind0 (QB.pureP (P := fun pr : DRKey × GdhVMState S =>
          pr.2.fgSessL.length ≤ vs.fgSessL.length + 1 ∧ pr.2.stA.st1.sigBudget = vs.stA.st1.sigBudget ∧
          pr.2.stA.st1.sim.base.respSessions = vs.stA.st1.sim.base.respSessions) ⟨Nat.le_succ _, rfl, rfl⟩) fun pr hPr => ?_]
    all_goals
      refine (QB.bindP (nP2 := 0) (qb_findPartner _ _ _) fun o _ => ?_).mono
        (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_refl _) (Nat.le_refl _)
      cases o with
      | some _ => exact QB.bind0 QB.pure fun _ _ => by split <;> exact QB.pureP ⟨hPr.1, hPr.2.1⟩
      | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => by split <;> exact QB.pureP ⟨hPr.1, hPr.2.1⟩

private theorem qb_gdhAcceptFinish (opkMode : Bool) {S : Setup} (vs : GdhVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : SignalPqxdh.PrincipalEntry) (bEntry : SignalPqxdh.SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) (ss dh4Check : Bytes) (senderHonest : Bool) :
    QB (gdhAcceptFinishSpec primSigDdhOp ddhOp opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check senderHonest)
      (8 * vs.stA.st1.sim.base.sessions.length + 8) 0 (4 * vs.stA.st1.sim.fgL.length)
      (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + 1 ∧ res.2.stA.st1.sigBudget = vs.stA.st1.sigBudget) := by
  dsimp only [gdhAcceptFinishSpec]
  have hNum : 2 + (2 + (2 + (2 + 8 * vs.stA.st1.sim.base.sessions.length))) ≤
      8 * vs.stA.st1.sim.base.sessions.length + 8 := by
    rw [show (8 : Nat) = 2 + (2 + (2 + 2)) from rfl]; exact Nat.le_of_eq (by ac_rfl)
  refine (QB.bindP (qb_computePos _ _ _ _) fun p1 _ =>
    QB.bindP (qb_computePos _ _ _ _) fun p2 _ =>
    QB.bindP (nP2 := 2 + 8 * vs.stA.st1.sim.base.sessions.length) (qb_computePos _ _ _ _) fun p3 _ => ?_).mono hNum (Nat.le_refl _) (Nat.le_refl _)
  cases isOpk <;>
    [refine (QB.bind0 QB.pure fun pos4? _ => ?_).mono (Nat.le_add_left _ 2) (Nat.le_refl _) (Nat.le_refl _);
     cases opkMode <;>
       [refine (QB.bindP (qb_prim _) fun _ _ => QB.bind0 QB.pure fun pos4? _ => ?_).mono
          (Nat.add_le_add_right (by decide : 1 ≤ 2) _) (Nat.le_refl _) (Nat.le_refl _);
        refine QB.bindP (qb_computePos _ _ _ _) fun _ _ => QB.bind0 QB.pure fun pos4? _ => ?_]]
  all_goals
    refine (QB.bindD (nD2 := 0) (qb_fgFindMatch p1 p2 p3 pos4? ss _) fun hit? _ => ?_).mono
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero _))
    cases hit? <;>
      [refine QB.bind0 qb_sampleDRKey96 fun _ _ => QB.bind0 QB.pure fun pr _ => ?_;
       refine QB.bind0 QB.pure fun pr _ => ?_]
    all_goals
      have hLen : (GdhEvalInitTail.applyOptFgEntry vs pr.2).fgSessL.length ≤ vs.fgSessL.length + 1 := by
        cases pr.2 with | none => exact Nat.le_succ _ | some _ => exact Nat.le_refl _
      have hSig : (GdhEvalInitTail.applyOptFgEntry vs pr.2).stA.st1.sigBudget = vs.stA.st1.sigBudget := by
        cases pr.2 <;> rfl
      have hSessEq : (GdhEvalInitTail.applyOptFgEntry vs pr.2).stA.st1.sim.base.sessions = vs.stA.st1.sim.base.sessions := by
        cases pr.2 <;> rfl
      refine (QB.bindP (nP2 := 0) (by rw [hSessEq]; exact qb_findPartner _ _ _) fun o _ => ?_).mono
        (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_refl _) (Nat.le_refl _)
      cases o with
      | some _ => exact QB.bind0 QB.pure fun _ _ => QB.pureP ⟨hLen, hSig⟩
      | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.pureP ⟨hLen, hSig⟩

private def gdhSessPrimCost (S : Setup) : Nat := 16 * (5 * S.N_dh + S.N_sess_tot + 12)

private theorem gdhSessPrimCost_ge_32 (S : Setup) : 32 ≤ gdhSessPrimCost S := by
  unfold gdhSessPrimCost
  exact Nat.le_trans (by decide : 32 ≤ 16 * 12) (Nat.mul_le_mul_left 16 (Nat.le_add_left 12 _))

private theorem qb_gdhHandle {S : Setup} {mOn mOff : Nat} (cfg : GdhCfg) (b : QueryBudget)
    (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs) (gq : KeyIndQuery S) :
    ∃ d : Nat, d ≤ 2 * vs.stA.st1.sigBudget ∧
      QB (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq)
        (if isSessQ gq then gdhSessPrimCost S else 32) d
        (if isRoQuery gq then 4 * vs.fgSessL.length else if isSessQ gq then 4 * vs.stA.st1.sim.fgL.length else 0)
        (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + (if isSessQ gq then 1 else 0) ∧
          d + 2 * res.2.stA.st1.sigBudget ≤ 2 * vs.stA.st1.sigBudget) := by
  have hZ : ∀ {nP nD : Nat} {mx : OracleComp (unifSpec + SigDdhW) (KeyIndResponse × GdhVMState S)},
      QB mx nP 0 nD (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + (if isSessQ gq then 1 else 0) ∧
        res.2.stA.st1.sigBudget = vs.stA.st1.sigBudget) →
      nP ≤ (if isSessQ gq then gdhSessPrimCost S else 32) →
      nD ≤ (if isRoQuery gq then 4 * vs.fgSessL.length else if isSessQ gq then 4 * vs.stA.st1.sim.fgL.length else 0) →
      ∃ d : Nat, d ≤ 2 * vs.stA.st1.sigBudget ∧
        QB mx (if isSessQ gq then gdhSessPrimCost S else 32) d
          (if isRoQuery gq then 4 * vs.fgSessL.length else if isSessQ gq then 4 * vs.stA.st1.sim.fgL.length else 0)
          (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + (if isSessQ gq then 1 else 0) ∧
            d + 2 * res.2.stA.st1.sigBudget ≤ 2 * vs.stA.st1.sigBudget) :=
    fun h hP hD => ⟨0, Nat.zero_le _,
      (h.mono hP (Nat.le_refl 0) hD).weaken fun _ hr => ⟨hr.1, Nat.le_of_eq (by rw [Nat.zero_add, hr.2])⟩⟩
  have hCExpand : gdhSessPrimCost S = 80 * S.N_dh + 16 * S.N_sess_tot + 192 := by
    unfold gdhSessPrimCost; rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  cases gq with
  | initPrin u =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleInitPrinSpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split
      · exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
      · exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
          QB.bindP (nP2 := 31) (qb_prim _) fun _ _ => QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | corruptIK u =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleCorruptIKSpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split <;> exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | genSPK u j =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleGenSPKSpec]
      split; · exact ⟨0, Nat.zero_le _, QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩⟩
      split; · exact ⟨0, Nat.zero_le _, QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩⟩
      split; · exact ⟨0, Nat.zero_le _, QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩⟩
      rename_i hNotTgt
      cases hM : SignalPqxdh.Delta.KeyInd1KeyActiveShallow.optNatMatches vs.stA.resolvedPrin? u.val with
      | true =>
          have hPos : 1 ≤ vs.stA.st1.sigBudget := by
            cases hB : vs.stA.st1.sigBudget with
            | zero => exfalso; exact hNotTgt (by simp only [hM, hB, beq_self_eq_true, Bool.and_self])
            | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
          have hSub : 2 + 2 * (vs.stA.st1.sigBudget - 1) = 2 * vs.stA.st1.sigBudget := by
            rw [Nat.add_comm, show 2 * (vs.stA.st1.sigBudget - 1) + 2 = 2 * (vs.stA.st1.sigBudget - 1 + 1) from (Nat.mul_add 2 _ 1).symm,
              Nat.sub_add_cancel hPos]
          refine ⟨2, by rw [← hSub]; exact Nat.le_add_right 2 _, ?_⟩
          exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
            QB.bindP (nP2 := 31) (qb_prim _) fun _ _ => by
              simp only [↓reduceIte]
              exact QB.bindS (nS2 := 1) (qb_sig _) fun _ _ =>
                QB.bindP (nP2 := 30) qb_sampleKemKeyGen fun _ _ =>
                QB.bindS (nS2 := 0) (qb_sig _) fun _ _ =>
                  QB.retP ⟨Nat.le_refl _, Nat.le_of_eq hSub⟩
      | false =>
          refine ⟨0, Nat.zero_le _, ?_⟩
          exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
            QB.bindP (nP2 := 31) (qb_prim _) fun _ _ => by
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact QB.bind0 (qb_sampleBytes 64) fun _ _ =>
                QB.bindP (nP2 := 30) (qb_prim _) fun _ _ =>
                QB.bindP (nP2 := 29) qb_sampleKemKeyGen fun _ _ =>
                QB.bind0 (qb_sampleBytes 64) fun _ _ =>
                QB.bindP (nP2 := 28) (qb_prim _) fun _ _ =>
                  QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | genOPK u j o =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleGenOPKSpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split
      · exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
      · exact QB.bind0 (qb_sampleBytes 32) fun _ _ =>
          QB.bindP (nP2 := 31) (qb_prim _) fun _ _ => QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
      refine hZ ?_ (Nat.le_refl _) (Nat.le_refl _)
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, gdhHandleSpec, gdhHandleInitiateSpec]
      split; swap; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
      split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
      split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
      have hPLe : (2 * vs.stA.st1.sim.base.principals.length + 2 * vs.stA.st1.sim.base.spkBundles.length + 2 * vs.stA.st1.sim.base.opkEntries.length + 4) +
            (2 * vs.stA.st1.sim.base.principals.length + (2 + (1 + (1 + (vs.stA.st1.sim.base.spkBundles.length + 8 * vs.stA.st1.sim.base.respSessions.length + 9))))) ≤
          gdhSessPrimCost S := by
        have hP := hSt.prin_len_le_N_dh; have hS := hSt.spk_len_le_N_dh; have hO := hSt.opk_len_le_N_dh; have hR := hSt.resp_len_le_N_sess_tot
        rw [hCExpand]
        calc (2 * vs.stA.st1.sim.base.principals.length + 2 * vs.stA.st1.sim.base.spkBundles.length + 2 * vs.stA.st1.sim.base.opkEntries.length + 4) +
              (2 * vs.stA.st1.sim.base.principals.length + (2 + (1 + (1 + (vs.stA.st1.sim.base.spkBundles.length + 8 * vs.stA.st1.sim.base.respSessions.length + 9)))))
            = (4 * vs.stA.st1.sim.base.principals.length + 3 * vs.stA.st1.sim.base.spkBundles.length + 2 * vs.stA.st1.sim.base.opkEntries.length) +
              8 * vs.stA.st1.sim.base.respSessions.length + 17 := by
              rw [show (4 : Nat) = 2 + 2 from rfl, show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul,
                  show (17 : Nat) = (2 + 2) + (2 + (1 + (1 + 9))) from rfl]; ac_rfl
          _ ≤ (4 * S.N_dh + 3 * S.N_dh + 2 * S.N_dh) + 8 * S.N_sess_tot + 17 :=
              Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hP) (Nat.mul_le_mul_left 3 hS)) (Nat.mul_le_mul_left 2 hO)) (Nat.mul_le_mul_left 8 hR)) 17
          _ = 9 * S.N_dh + 8 * S.N_sess_tot + 17 := by rw [← Nat.add_mul, ← Nat.add_mul]
          _ ≤ 80 * S.N_dh + 16 * S.N_sess_tot + 192 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_right _ (by decide))) (by decide)
      refine (QB.bindP (qb_gdhKoskBundleOk _ _ _ _ _) fun ok _ => ?_).mono hPLe (Nat.le_refl _) (Nat.le_refl _)
      cases ok with
      | false => exact QB.retP ⟨Nat.le_succ _, rfl⟩
      | true =>
          refine QB.bind0 (qb_sampleBytes 32) fun _ _ => QB.bind0 (qb_sampleBytes 32) fun _ _ =>
            QB.bindP (qb_findHonestPrin _ _) fun _ _ => QB.bindP (qb_checkBundleSigs _ _ _ _ _) fun sOk _ => ?_
          cases sOk with
          | false => exact QB.retP ⟨Nat.le_succ _, rfl⟩
          | true =>
              refine QB.bindP (qb_prim _) fun enc? _ => ?_
              cases enc? with
              | none => exact QB.retP ⟨Nat.le_succ _, rfl⟩
              | some sc => exact QB.bindP (qb_prim _) fun _ _ => qb_gdhInitFinish vs _ _ _ _ _ _ sc.1 sc.2 _ _
  | acceptOPK k j o hdr | acceptNoOPK k j l hdr =>
      refine hZ ?_ (Nat.le_refl _) (Nat.le_refl _)
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, gdhHandleSpec, gdhHandleAcceptSpec]
      have hPost : ∀ {isOpk thirdVal sid senderHonest senderOk},
          QB (gdhAcceptPostSenderSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid hdr senderHonest senderOk)
            (1 + (1 + (1 + (1 + (1 + (8 * vs.stA.st1.sim.base.sessions.length + 8)))))) 0 (4 * vs.stA.st1.sim.fgL.length)
            (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + 1 ∧ res.2.stA.st1.sigBudget = vs.stA.st1.sigBudget) := by
        intro isOpk thirdVal sid senderHonest senderOk; dsimp only [gdhAcceptPostSenderSpec]
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        refine QB.bindP (qb_prim _) fun _ _ => ?_
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        refine QB.bindP (qb_prim _) fun _ _ => ?_
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        refine QB.bindP (qb_prim _) fun _ _ => ?_
        split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
        have hAfterDh4 : ∀ (kEntry : SignalPqxdh.PrincipalEntry) (bEntry : SignalPqxdh.SpkBundleEntry)
            (oEntry? : Option OpkEntry) (dh4Res : Bytes × Bool),
            QB (if (!dh4Res.2) = true then pure (KeyIndResponse.noneResp, vs)
                else do
                  let ss? ← primSigDdhOp (PrimQuery.kemDecaps bEntry.pqspkSk hdr.kemCt)
                  match ss? with
                  | none => pure (KeyIndResponse.noneResp, vs)
                  | some ss => gdhAcceptFinishSpec primSigDdhOp ddhOp cfg.opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Res.1 senderHonest)
              (1 + (8 * vs.stA.st1.sim.base.sessions.length + 8)) 0 (4 * vs.stA.st1.sim.fgL.length)
              (fun res => res.2.fgSessL.length ≤ vs.fgSessL.length + 1 ∧ res.2.stA.st1.sigBudget = vs.stA.st1.sigBudget) := by
          intro kEntry bEntry oEntry? dh4Res
          split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
          refine QB.bindP (qb_prim _) fun ss? _ => ?_
          cases ss? with
          | none => exact QB.retP ⟨Nat.le_succ _, rfl⟩
          | some ss => exact qb_gdhAcceptFinish cfg.opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Res.1 senderHonest
        split
        · split
          · exact QB.bindP (qb_prim _) fun _ _ => QB.bind0 QB.pure fun dh4Res _ => hAfterDh4 _ _ _ dh4Res
          · exact (QB.bind0 QB.pure fun dh4Res _ => hAfterDh4 _ _ _ dh4Res).mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
        · exact (QB.bind0 QB.pure fun dh4Res _ => hAfterDh4 _ _ _ dh4Res).mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
      split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
      split; · exact QB.retP ⟨Nat.le_succ _, rfl⟩
      have hPLe : 2 * vs.stA.st1.sim.base.principals.length + (1 + (1 + (1 + (1 + (1 + (1 + (8 * vs.stA.st1.sim.base.sessions.length + 8))))))) ≤
          gdhSessPrimCost S := by
        have hP := hSt.prin_len_le_N_dh; have hS := hSt.sess_len_le_N_dh
        rw [hCExpand]
        calc 2 * vs.stA.st1.sim.base.principals.length + (1 + (1 + (1 + (1 + (1 + (1 + (8 * vs.stA.st1.sim.base.sessions.length + 8)))))))
              = 2 * vs.stA.st1.sim.base.principals.length + 8 * vs.stA.st1.sim.base.sessions.length + 14 := by
                rw [show (14 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + 8))))) from rfl]; ac_rfl
          _ ≤ 2 * S.N_dh + 8 * S.N_dh + 14 := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hP) (Nat.mul_le_mul_left 8 hS)) 14
          _ = 10 * S.N_dh + 14 := by rw [← Nat.add_mul]
          _ ≤ 80 * S.N_dh + 16 * S.N_sess_tot + 192 := Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (Nat.le_add_right _ _)) (by decide)
      refine (QB.bindP (qb_findHonestPrin _ _) fun _ _ => ?_).mono hPLe (Nat.le_refl _) (Nat.le_refl _)
      split
      · exact (QB.bind0 QB.pure fun _ _ => hPost).mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
      · exact QB.bindP (qb_prim _) fun _ _ => QB.bind0 QB.pure fun _ _ => hPost
  | testSession sid =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleTestSessSpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split <;> [split; (split <;> [split; skip])] <;> exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | roQuery secrets =>
      refine hZ ?_ (Nat.le_refl _) (Nat.le_refl _)
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleRoQuerySpec]
      cases SignalPqxdh.Security.FgGapDh.parseRoSecrets secrets with
      | none =>
          dsimp only; split
          · exact QB.retP ⟨Nat.le_refl _, rfl⟩
          · exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.retP ⟨Nat.le_refl _, rfl⟩
      | some t =>
          rcases t with ⟨dh1, dh2, dh3, dh4?, ss⟩; dsimp only; split
          · exact QB.retP ⟨Nat.le_refl _, rfl⟩
          · refine QB.bindP (nP2 := 31) (qb_prim _) fun _ _ =>
              QB.bindP (nP2 := 30) (qb_prim _) fun _ _ =>
              QB.bindP (nP2 := 29) (qb_prim _) fun _ _ => ?_
            cases dh4? with
            | none =>
                exact QB.bind0 QB.pure fun pos4? _ =>
                  (QB.bindD (nD2 := 0) (qb_fgFindMatch _ _ _ pos4? ss _) fun hit? _ => by
                    cases hit? with
                    | some _ => exact QB.retP ⟨Nat.le_refl _, rfl⟩
                    | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.retP ⟨Nat.le_refl _, rfl⟩).mono
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero _))
            | some _ =>
                exact QB.bindP (nP2 := 28) (qb_prim _) fun _ _ =>
                  QB.bind0 QB.pure fun pos4? _ =>
                    (QB.bindD (nD2 := 0) (qb_fgFindMatch _ _ _ pos4? ss _) fun hit? _ => by
                      cases hit? with
                      | some _ => exact QB.retP ⟨Nat.le_refl _, rfl⟩
                      | none => exact QB.bind0 qb_sampleDRKey96 fun _ _ => QB.retP ⟨Nat.le_refl _, rfl⟩).mono
                      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_zero _))
  | revealDhSecrets =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec]
      exact ⟨0, Nat.zero_le _, QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩⟩
  | revealSessionKey sid =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleRevealSessSpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split <;> [split; (split <;> [split; skip])] <;> exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | registerKey sk =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleRegisterKeySpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split
      · exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
      · exact QB.bindP (nP2 := 31) (qb_prim _) fun _ _ =>
          QB.bindP (nP2 := 30) (qb_prim _) fun _ _ => QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩
  | revealSpkSk u j =>
      simp only [isSessQ, isRoQuery, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, gdhHandleSpec, gdhHandleRevealSpkSkSpec]
      refine ⟨0, Nat.zero_le _, ?_⟩
      split <;> exact QB.retP ⟨Nat.le_refl _, Nat.le_of_eq (Nat.zero_add _)⟩

private theorem qb_gdhFinish {S : Setup} {mOn mOff : Nat} (cfg : GdhCfg) (b : QueryBudget)
    (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs) (hOff : mOff ≤ b.q_total) :
    QB (gdhFinishSpec primSigDdhOp ddhOp cfg vs)
      (16 * (5 * S.N_dh + S.N_sess_tot + 12)) 0 (b.q_total + S.N_dh + S.N_sess_tot) := by
  have hFind : ∀ U V (zs : List Bytes), QB (findDdhCandSpec ddhOp U V zs) 0 0 zs.length := by
    intro U V zs; induction zs with
    | nil => exact QB.ret
    | cons _ rest ih =>
      exact (QB.bind (qb_guardDdh _ _ _) (fun c _ => by cases c with | false => exact ih | true => exact QB.ret)).mono
        (Nat.le_refl _) (Nat.le_refl _) (by rw [List.length_cons, Nat.add_comm])
  have hSpkP : ∀ xs : List ((Nat × Nat) × SignalPqxdh.SpkBundleEntry), QB (spkPowsSpec primSigDdhOp xs) xs.length 0 0 := by
    intro xs; induction xs with
    | nil => exact QB.ret
    | cons _ rest ih =>
      exact (QB.bind (qb_prim _) (fun _ _ => QB.bind ih (fun _ _ => QB.pure))).mono
        (by rw [List.length_cons, Nat.add_zero, Nat.add_comm]) (Nat.le_refl _) (Nat.le_refl _)
  have hInitS : ∀ spks adv U V (ss : List (SignalPqxdh.KeyIndInitiatorEntry S)),
      QB (scanInitDh1Spec primSigDdhOp ddhOp spks adv U V ss) (2 * ss.length) 0 ss.length := by
    intro spks adv U V ss; induction ss with
    | nil => exact QB.ret
    | cons _ rest ih =>
      exact (QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_guardDdh _ _ _) (fun c _ => by cases c with | false => exact ih | true => exact QB.ret)))).mono
        (by rw [List.length_cons, Nat.mul_succ, Nat.zero_add]; exact Nat.le_of_eq (by rw [show (2 : Nat) = 1 + 1 from rfl]; ac_rfl)) (Nat.le_refl _) (by rw [List.length_cons, Nat.zero_add, Nat.zero_add, Nat.add_comm])
  have hRespS : ∀ spks U V (rs : List (SignalPqxdh.KeyIndRespEntry S)),
      QB (scanRespDh1Spec primSigDdhOp ddhOp spks U V rs) rs.length 0 rs.length := by
    intro spks U V rs; induction rs with
    | nil => exact QB.ret
    | cons _ rest ih =>
      exact (QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_guardDdh _ _ _) (fun c _ => by cases c with | false => exact ih | true => exact QB.ret))).mono
        (by rw [List.length_cons, Nat.zero_add, Nat.add_comm]) (Nat.le_refl _) (by rw [List.length_cons, Nat.zero_add, Nat.add_comm])
  dsimp only [gdhFinishSpec]
  have hPLe : vs.stA.st1.sim.base.spkBundles.length + (2 * vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length) ≤
      16 * (5 * S.N_dh + S.N_sess_tot + 12) := by
    calc vs.stA.st1.sim.base.spkBundles.length + (2 * vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length)
          ≤ S.N_dh + (2 * S.N_dh + S.N_sess_tot) := Nat.add_le_add hSt.spk_len_le_N_dh (Nat.add_le_add (Nat.mul_le_mul_left 2 hSt.sess_len_le_N_dh) hSt.resp_len_le_N_sess_tot)
      _ = 3 * S.N_dh + S.N_sess_tot := by rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul]; ac_rfl
      _ ≤ 80 * S.N_dh + 16 * S.N_sess_tot + 192 := Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul S.N_sess_tot).symm) (Nat.mul_le_mul_right _ (by decide)))) (Nat.le_add_right _ _)
      _ = 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  have hDLe : vs.advCands.length + (vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length) ≤
      b.q_total + S.N_dh + S.N_sess_tot :=
    Nat.le_trans (Nat.add_le_add (Nat.le_trans hSt.advCandsLen hOff) hSt.sessSum_le_N_sess_tot) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  refine (QB.bindD (nP := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (nS := 0)
    (nD2 := vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length) (hFind _ _ _) fun o _ => ?_).mono (Nat.le_refl _) (Nat.le_refl _) hDLe
  cases o with
  | some _ => exact QB.ret
  | none =>
    dsimp only
    split
    · refine (QB.bindP (nP2 := 2 * vs.stA.st1.sim.base.sessions.length + vs.stA.st1.sim.base.respSessions.length) (hSpkP _) fun spkPows _ =>
        QB.bind (nP2 := vs.stA.st1.sim.base.respSessions.length) (nS2 := 0) (nD2 := vs.stA.st1.sim.base.respSessions.length) (hInitS spkPows _ _ _ _) fun o1 _ => ?_).mono hPLe (Nat.le_refl _) (Nat.le_refl _)
      cases o1 with
      | some _ => exact QB.ret
      | none =>
        refine (QB.bind (nP2 := 0) (nS2 := 0) (nD2 := 0) (hRespS _ _ _ _) fun o2 _ => ?_).mono (by rw [Nat.add_zero]) (Nat.le_refl _) (by rw [Nat.add_zero])
        cases o2 <;> exact QB.pure
    · exact QB.ret

private def GdhStepInv (S : Setup) (mOn mOff r s : Nat) (vs : GdhVMState S) : Prop :=
  GdhVMStructInv S mOn mOff vs ∧ GdhRespUsedInv vs ∧ mOff ≤ r ∧ vs.fgSessL.length ≤ s

private theorem gdhHandle_stepInv (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff r s : Nat} {vs : GdhVMState S} (hI : GdhStepInv S mOn mOff r s vs)
    (gq : KeyIndQuery S) {res : KeyIndResponse × GdhVMState S}
    (hm : res ∈ support (gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b vs gq)) :
    GdhStepInv S (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff)
      (if isRoQuery gq then r + 1 else r) (if isSessQ gq then s + 1 else s) res.2 := by
  have hInv := gdhHandleSpec_support_inv cfg S b hI.1 hI.2.1 gq hm
  rcases qb_gdhHandle cfg b vs hI.1 gq with ⟨_, _, hQ⟩
  refine ⟨hInv.1, hInv.2, ?_, ?_⟩
  · cases isRoQuery gq with
    | true => exact Nat.add_le_add_right hI.2.2.1 1
    | false => exact hI.2.2.1
  · have hFg := (hQ.2.2.2 res hm).1
    cases hS : isSessQ gq with
    | true =>
        simp only [hS, ↓reduceIte] at hFg ⊢
        exact Nat.le_trans hFg (Nat.add_le_add_right hI.2.2.2 1)
    | false =>
        simp only [hS, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hFg ⊢
        exact Nat.le_trans hFg hI.2.2.2

theorem runGdhFunVM_queryBound_ddh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (x : Bytes × Bytes) :
    (runGdhFunVM cfg S b A.1.run x).IsQueryBoundP
      (fun q => (match q with | .inr (.inr (.inr _)) => true | _ => false) = true)
      (gdhQueryBudget S b) := by
  dsimp only [runGdhFunVM, runTransducer1]
  refine (OracleComp.isQueryBoundP_bind (QB.bind qb_sampleBool (fun _ _ => QB.pure)).2.2.1 fun vs0 hMem => ?_).mono
    (Nat.le_of_eq (Nat.zero_add _))
  rcases gdhInitSpec_support_inv cfg S b x.1 x.2 hMem with ⟨hSt0, hRU0, hFg0, _⟩
  exact transducer1_qb_ddh_budget (GdhStepInv S) (b.q_total + S.N_dh + S.N_sess_tot) (Nat.le_refl _)
    (fun st gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b st gq)
    (fun p => gdhFinishSpec primSigDdhOp ddhOp cfg p.2)
    (fun _ _ _ _ st _ hI hR => (qb_gdhFinish cfg b st hI.1 (Nat.le_trans hI.2.2.1 hR)).2.2.1)
    (fun _ _ r s st gq hI => by
      rcases qb_gdhHandle cfg b st hI.1 gq with ⟨_, _, hQ⟩
      refine hQ.2.2.1.mono ?_
      split
      · exact Nat.mul_le_mul_left 4 hI.2.2.2
      · split
        · exact Nat.mul_le_mul_left 4 (Nat.le_trans hI.1.fgLLen (Nat.add_le_add hI.2.2.1 hI.2.2.2))
        · exact Nat.le_refl 0)
    (fun _ _ _ _ _ gq hI _ hm => gdhHandle_stepInv cfg S b hI gq hm)
    A vs0 ⟨hSt0, hRU0, Nat.le_refl 0, Nat.le_of_eq hFg0⟩

theorem runGdhFunVM_queryBound_sig (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (x : Bytes × Bytes) :
    (runGdhFunVM cfg S b A.1.run x).IsQueryBoundP
      (fun q => (match q with | .inr (.inr (.inl _)) => true | _ => false) = true)
      (2 * min S.N_spk_tot S.N_recv) := by
  dsimp only [runGdhFunVM, runTransducer1]
  refine (OracleComp.isQueryBoundP_bind (QB.bind qb_sampleBool (fun _ _ => QB.pure)).2.1 fun vs0 hMem => ?_).mono
    (Nat.le_of_eq (Nat.zero_add _))
  rcases gdhInitSpec_support_inv cfg S b x.1 x.2 hMem with ⟨hSt0, hRU0, _, hSig0⟩
  have hLoop := transducer1_loop_qb_budget (P := fun x => isSigW x = true)
    (fun _ h => Bool.noConfusion h)
    (Inv := fun mOn mOff vs => GdhVMStructInv S mOn mOff vs ∧ GdhRespUsedInv vs)
    (B := fun vs => 2 * vs.stA.st1.sigBudget)
    (fun st gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b st gq)
    (fun p => gdhFinishSpec primSigDdhOp ddhOp cfg p.2)
    (fun _ mOff st _ hI => (qb_gdhFinish cfg { b with q_total := mOff } st hI.1 (Nat.le_refl _)).2.1)
    (fun _ _ st gq hI k hk => by
      rcases qb_gdhHandle cfg b st hI.1 gq with ⟨d, hdLe, hQ⟩
      refine (OracleComp.isQueryBoundP_bind (m := 2 * st.stA.st1.sigBudget - d) hQ.2.1 fun res hm => ?_).mono
        (Nat.le_of_eq (Nat.add_sub_of_le hdLe))
      exact (hk res hm (gdhHandleSpec_support_inv cfg S b hI.1 hI.2 gq hm)).mono
        (Nat.le_sub_of_add_le' (hQ.2.2.2 res hm).2))
    A.1.run vs0 ⟨hSt0, hRU0⟩
  exact hLoop.mono (by rw [hSig0]; exact Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))

theorem runGdhFunVM_queryBound_prim (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (x : Bytes × Bytes) :
    (runGdhFunVM cfg S b A.1.run x).IsQueryBoundP
      (fun q => (match q with | .inr (.inl _) => true | _ => false) = true)
      (gdhPrimQueryBudget S b) := by
  dsimp only [runGdhFunVM, runTransducer1]
  refine (OracleComp.isQueryBoundP_bind (QB.bind qb_sampleBool (fun _ _ => QB.pure)).1 fun vs0 hMem => ?_).mono
    (Nat.le_of_eq (Nat.zero_add _))
  rcases gdhInitSpec_support_inv cfg S b x.1 x.2 hMem with ⟨hSt0, hRU0, _, _⟩
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  have hLoop := transducer1_loop_qb_prim
    (fun mOn mOff vs => GdhVMStructInv S mOn mOff vs ∧ GdhRespUsedInv vs)
    (gdhSessPrimCost S) (gdhSessPrimCost S) (gdhSessPrimCost_ge_32 S)
    (fun st gq => gdhHandleSpec primSigDdhOp sigSignOp ddhOp cfg b st gq)
    (fun p => gdhFinishSpec primSigDdhOp ddhOp cfg p.2)
    (fun _ mOff st _ hI => (qb_gdhFinish cfg { b with q_total := mOff } st hI.1 (Nat.le_refl _)).1)
    (fun _ _ st gq hI => by rcases qb_gdhHandle cfg b st hI.1 gq with ⟨_, _, hQ⟩; exact hQ.1)
    (fun _ _ st gq hI _ hm => gdhHandleSpec_support_inv cfg S b hI.1 hI.2 gq hm)
    A.1.run vs0 ⟨hSt0, hRU0⟩
    A.2.2.2.2.1 (keyInd_sess_bound A) (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  refine hLoop.mono ?_
  unfold gdhPrimQueryBudget gdhSessPrimCost; dsimp only
  rw [Nat.add_assoc, ← Nat.mul_succ, Nat.mul_right_comm 16 (M_sess + 1) _]

theorem runGdhFunVM_queryBound_right (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (x : Bytes × Bytes) :
    (runGdhFunVM cfg S b A.1.run x).IsQueryBoundP (fun q => q.isRight = true)
      (2 * min S.N_spk_tot S.N_recv + gdhQueryBudget S b + gdhPrimQueryBudget S b) :=
  isQB_sigDdh_right
    (runGdhFunVM_queryBound_sig cfg S b A x)
    (runGdhFunVM_queryBound_ddh cfg S b A x)
    (runGdhFunVM_queryBound_prim cfg S b A x)

/-- `gdhFunVMAdv` satisfies its sharp `GapDhWithSignAdv.Bounded` budgets:
`q_ddh ≤ gdhQueryBudget S b`, `q_sig ≤ 2 * min S.N_spk_tot S.N_recv`, and
`q_prim ≤ gdhPrimQueryBudget S b`. -/
theorem gdhFunVMAdv_bounded (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (gdhFunVMAdv cfg S b A).Bounded ∧
    (gdhFunVMAdv cfg S b A).q_ddh ≤ gdhQueryBudget S b ∧
    (gdhFunVMAdv cfg S b A).q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
    (gdhFunVMAdv cfg S b A).q_prim ≤ gdhPrimQueryBudget S b :=
  ⟨⟨fun U V => routeUnifAssoc_queryBound_ddh _ (runGdhFunVM_queryBound_ddh cfg S b A (U, V)),
    fun U V => routeUnifAssoc_queryBound_sig _ (runGdhFunVM_queryBound_sig cfg S b A (U, V)),
    fun U V => routeUnifAssoc_queryBound_prim _ (runGdhFunVM_queryBound_prim cfg S b A (U, V))⟩,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds
