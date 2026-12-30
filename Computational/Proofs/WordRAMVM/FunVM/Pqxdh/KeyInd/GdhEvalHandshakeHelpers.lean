/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers

/-! # Shared Call Wrappers & Prefix Lemmas for `Gdh` Handshake Handlers

Provides shared pure/oracle call wrappers and option-tag prefix lemmas reused across
`GdhEvalInitHandshake`, `GdhEvalAcceptTail`, `GdhEvalAcceptFinish`, and `GdhEvalAcceptHandshake`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers

open _root_.SignalPqxdh (Bytes KeyIndInitiatorEntry KeyIndResponse OpkEntry PreKeyBundleInput
  PrimQuery DdhQuery SigQuery PrincipalEntry QueryBudget SessionId Setup SpkBundleEntry primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal FVar OracleHandler
  evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idCheckBundleSigs optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal
  preKeyBundleToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk bundleBytesLe
  evalPureBlock evalPurePrefix initSessToFVal opkEntryToFVal prinEntryToFVal seenKyberToFVal
  spkEntryToFVal tripleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  eval_findOpkByKeyFn eval_findPrinByIdFn eval_findSpkByKeyFn eval_hasSeenKyberFn eval_hasTripleFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  checkBundleSigsSpec fcost_add_q findHonestPrinSpec primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg idFindSkByPow
  idGdhFindHonestPrin idGdhFindOpkByKey idGdhFindPrinById idGdhFindSessBySid idGdhFindSpkByKey
  idGdhHasSeenKyber idGdhHasTriple idGdhKoskBundleOk idGdhMapConsumeOpk mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded gdhFProg_get_checkBundleSigs gdhFProg_get_findHonestPrin
  gdhFProg_get_findOpkByKey gdhFProg_get_findPrinById gdhFProg_get_findSessBySid
  gdhFProg_get_findSkByPow gdhFProg_get_findSpkByKey gdhFProg_get_hasSeenKyber
  gdhFProg_get_hasTriple gdhFProg_get_koskBundleOk gdhFProg_get_mapConsumeOpk gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_checkBundleSigs_gdh
  eval_findHonestPrin_gdh eval_gdhFindInitSessFn eval_gdhMapConsumeOpkFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe
  eval_findSkByPowFn eval_gdhKoskBundleOkFn gdhKoskBundleOkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_mkGdhNone)

public section

section HandshakeHelpers

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

theorem costLe_zero_any (q s b h : Nat) : CostLe {} q s b h :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem costLe_none_to {c : FCost} (hc : CostLe c 0 6 0 12) (q s b h : Nat)
    (hs : 6 ≤ s) (hh : 12 ≤ h) : CostLe c q s b h :=
  hc.mono (Nat.zero_le _) hs (Nat.zero_le _) hh

/-- Shared `EvalOk` wrapper for `mkGdhNone 0 0 t1 t2` rejection paths. -/
theorem eval_mkGdhNone_ok (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs)
    {t1 t2 : FVar} {env : FEnv} (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht12 : t1 ≠ t2)
    (h0 : env 0 = gdhVMStateToFVal vs) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (mkGdhNone 0 0 t1 t2) env (pure (.noneResp, vs))
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c 0 6 0 12) := by
  rcases eval_mkGdhNone ht1 ht2 ht12 h0 with ⟨e', c, hBlk, he'0, hc⟩
  refine EvalOk.of_evalPureBlock hBlk ⟨he'0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), ?_, hc⟩
  intro maxB hInv
  exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _), trivial⟩

/-- Shared 2-step prefix testing `x.isSome` via `.getTag vTag vSrc; .natOp vDst .eq vTag vOne`. -/
theorem eval_optIsSome_prefix {α : Type} (enc : α → FVal) (x : Option α)
    (vTag vSrc vDst vOne : FVar) (sRest : FStmt) {e : FEnv}
    (hSrc : e vSrc = optToFVal enc x) (hOne : e vOne = .nat 1) (hOneTag : vOne ≠ vTag) :
    evalPurePrefix 2 (.seq (.getTag vTag vSrc) (.seq (.natOp vDst .eq vTag vOne) sRest)) e {} =
      some (sRest,
        Function.update (Function.update e vTag (.nat (if x.isSome then 1 else 0)))
          vDst (.bool x.isSome), { steps := 2, heap := 4 }) := by
  cases x <;> simp only [evalPurePrefix, evalPureBlock, evalPureAtom, hSrc, hOne, optToFVal,
    Option.isSome_none, Option.isSome_some, Function.update_apply, hOneTag, ↓reduceIte,
    FBinOp.eval, HAdd.hAdd, Add.add, FCost.add] <;> rfl

/-- Shared 2-step prefix testing `x.isNone` via `.getTag vTag vSrc; .natOp vDst .eq vTag vZero`. -/
theorem eval_optIsNone_prefix {α : Type} (enc : α → FVal) (x : Option α)
    (vTag vSrc vDst vZero : FVar) (sRest : FStmt) {e : FEnv}
    (hSrc : e vSrc = optToFVal enc x) (hZero : e vZero = .nat 0) (hZeroTag : vZero ≠ vTag) :
    evalPurePrefix 2 (.seq (.getTag vTag vSrc) (.seq (.natOp vDst .eq vTag vZero) sRest)) e {} =
      some (sRest,
        Function.update (Function.update e vTag (.nat (if x.isSome then 1 else 0)))
          vDst (.bool x.isNone), { steps := 2, heap := 4 }) := by
  cases x <;> simp only [evalPurePrefix, evalPureBlock, evalPureAtom, hSrc, hZero, optToFVal,
    Option.isSome_none, Option.isSome_some, Option.isNone_none, Option.isNone_some,
    Function.update_apply, hZeroTag, ↓reduceIte, FBinOp.eval, HAdd.hAdd, Add.add, FCost.add] <;> rfl

/-- Pure call wrapper for `findPrinByIdFn` (`42`). -/
theorem eval_call_findPrinById_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPs vU : FVar} {ps : List (Nat × PrincipalEntry)} {u : Nat} {env : FEnv} {fuel : Nat}
    (hFuel : ps.length + 1 ≤ fuel)
    (hPs : env vPs = .list (ps.map fun e => prinEntryToFVal e.1 e.2)) (hU : env vU = .nat u) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhFindPrinById [vPs, vU]) env =
      pure (some (Function.update env dst
        (optToFVal (fun e => prinEntryToFVal e.1 e.2) (ps.find? fun e => e.1 == u)), c)) ∧
      CostLe c 0 (10 * ps.length + 14) 0 (12 * ps.length + 12) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  rcases eval_findPrinByIdFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) ps u
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c0, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vPs, vU].map env = [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .nat u] := by
    simp only [List.map_cons, List.map_nil, hPs, hU]
  refine ⟨{ steps := 4 } + c0, ?_, ?_⟩
  · have hC := evalFStmt_call_pure (dst := dst) (gdhFProg_get_findPrinById cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hC; exact hC
  · exact (CostLe.add_call (k := 4) (⟨Nat.le_of_eq hq, hs, Nat.le_of_eq hb, hh⟩ :
      CostLe c0 0 (10 * ps.length + 10) 0 (12 * ps.length + 12))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Call wrapper for `findHonestPrinFn` (`43`). -/
theorem eval_call_findHonestPrin_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPs vIk : FVar} {ps : List (Nat × PrincipalEntry)} {ikB : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : ps.length + 3 ≤ fuel)
    (hPs : env vPs = .list (ps.map fun e => prinEntryToFVal e.1 e.2)) (hIk : env vIk = .bytes ikB) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhFindHonestPrin [vPs, vIk]) env
      (findHonestPrinSpec emitPrim ps ikB)
      (fun res e' c =>
        e' = Function.update env dst (optToFVal (fun e => prinEntryToFVal e.1 e.2) res) ∧
        (∀ e, res = some e → e ∈ ps) ∧ c.q ≤ 2 * ps.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ikB.length ≤ maxB →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          CostLe c (2 * ps.length)
            (ps.length * (2 * primUnitStep (cS + 2) maxB + 20) + 16)
            (ps.length * (2 * primUnitBulk cB maxB + maxB))
            (ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 3)
    (Nat.le_trans (Nat.le_add_left 3 _) hFuel))
  refine EvalOk.call (gdhFProg_get_findHonestPrin cfg S b) rfl ?_
  have hArgs : [vPs, vIk].map env = [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .bytes ikB] := by
    simp only [List.map_cons, List.map_nil, hPs, hIk]
  rw [hArgs]
  refine (eval_findHonestPrin_gdh (oracleSem := oracleSem) hO hC cfg S b ps ikB
    (Nat.le_of_succ_le_succ hFuel)).conseq rfl ?_
  intro res e0 c0 ⟨he0, hMem, hq, hCost⟩
  refine ⟨by rw [he0], hMem, by simpa only [fcost_add_q, Nat.zero_add] using hq, ?_⟩
  intro maxB hES hB hIkB hPsB
  rcases hCost hES hB hIkB hPsB with ⟨hs, hb, hh⟩
  exact (CostLe.add_call (k := 4) (⟨hq, hs, hb, hh⟩ : CostLe c0 _ _ _ _)).mono
    (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Pure call wrapper for `gdhFindSessBySidFn` (`50`) on initiator sessions. -/
theorem eval_call_findInitSess_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vSs vSid : FVar} {xs : List (KeyIndInitiatorEntry S)}
    {sid : SessionId S} {env : FEnv} {fuel : Nat}
    (hFuel : xs.length + 2 ≤ fuel)
    (hSs : env vSs = .list (xs.map initSessToFVal)) (hSid : env vSid = sessionIdToFVal sid) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhFindSessBySid [vSs, vSid]) env =
      pure (some (Function.update env dst (optToFVal initSessToFVal (xs.find? fun s => s.sid == sid)), c)) ∧
      CostLe c 0 (40 * xs.length + 14) 0 (32 * xs.length + 12) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  rcases eval_gdhFindInitSessFn (oracleSem := oracleSem) cfg S b xs sid
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c0, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vSs, vSid].map env = [.list (xs.map initSessToFVal), sessionIdToFVal sid] := by
    simp only [List.map_cons, List.map_nil, hSs, hSid]
  refine ⟨{ steps := 4 } + c0, ?_, ?_⟩
  · have hC := evalFStmt_call_pure (dst := dst) (gdhFProg_get_findSessBySid cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hC; exact hC
  · exact (CostLe.add_call (k := 4) (⟨Nat.le_of_eq hq, hs, Nat.le_of_eq hb, hh⟩ :
      CostLe c0 0 (40 * xs.length + 10) 0 (32 * xs.length + 12))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Call wrapper for `gdhKoskBundleOkFn` (`54`). -/
theorem eval_call_koskBundleOk_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPs vSpk vOpk vAdv vBun : FVar} {mOn fuel : Nat}
    {ps : List (Nat × PrincipalEntry)} {spks : List ((Nat × Nat) × SpkBundleEntry)}
    {opks : List ((Nat × Nat × Nat) × OpkEntry)} {advPows : List (Bytes × Bytes)}
    {bundle : PreKeyBundleInput} {env : FEnv}
    (hPsL : ps.length ≤ mOn) (hSpkL : spks.length ≤ mOn)
    (hOpkL : opks.length ≤ mOn) (hAdvL : advPows.length ≤ mOn)
    (hFuel : mOn + 4 ≤ fuel)
    (hPs : env vPs = .list (ps.map fun e => prinEntryToFVal e.1 e.2))
    (hSpk : env vSpk = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (hOpk : env vOpk = .list (opks.map fun e => opkEntryToFVal e.1 e.2))
    (hAdv : env vAdv = .list (advPows.map bytesPairToFVal))
    (hBun : env vBun = preKeyBundleToFVal bundle) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.call dst idGdhKoskBundleOk [vPs, vSpk, vOpk, vAdv, vBun]) env
      (gdhKoskBundleOkSpec emitPrim ps spks opks advPows bundle)
      (fun ok e' c =>
        e' = Function.update env dst (.bool ok) ∧ c.q ≤ 6 * mOn + 3 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) → (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          CostLe c (6 * mOn + 3)
            ((12 * mOn + 6) * primUnitStep (cS + 2) maxB + 240 * mOn + 310)
            ((12 * mOn + 6) * primUnitBulk cB maxB + 6 * mOn * maxB + 3 * maxB)
            ((12 * mOn + 6) * primUnitHeap (cH + 3) maxB + 240 * mOn + 300))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 4)
    (Nat.le_trans (Nat.le_add_left 4 _) hFuel))
  have hfK : max ps.length (max spks.length (max opks.length advPows.length)) + 3 ≤ f0 :=
    Nat.le_trans (Nat.add_le_add_right
      (Nat.max_le.mpr ⟨hPsL, Nat.max_le.mpr ⟨hSpkL, Nat.max_le.mpr ⟨hOpkL, hAdvL⟩⟩⟩) 3)
      (Nat.le_of_succ_le_succ hFuel)
  refine EvalOk.call (gdhFProg_get_koskBundleOk cfg S b) rfl ?_
  have hArgs : [vPs, vSpk, vOpk, vAdv, vBun].map env =
      [.list (ps.map fun e => prinEntryToFVal e.1 e.2),
       .list (spks.map fun e => spkEntryToFVal e.1 e.2),
       .list (opks.map fun e => opkEntryToFVal e.1 e.2),
       .list (advPows.map bytesPairToFVal), preKeyBundleToFVal bundle] := by
    simp only [List.map_cons, List.map_nil, hPs, hSpk, hOpk, hAdv, hBun]
  rw [hArgs]
  have hSum3 : ps.length + spks.length + opks.length ≤ 3 * mOn :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add hPsL hSpkL) hOpkL)
      (Nat.le_of_eq (by rw [← Nat.two_mul, ← Nat.succ_mul]))
  have hQLe : 2 * (ps.length + spks.length + opks.length) + 3 ≤ 6 * mOn + 3 :=
    Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 2 hSum3) (by rw [← Nat.mul_assoc])) 3
  refine (eval_gdhKoskBundleOkFn (oracleSem := oracleSem) hO hC cfg S b ps spks opks advPows bundle
    hfK).conseq rfl ?_
  intro ok e0 c0 ⟨he0, hq0, hCost0⟩
  refine ⟨by rw [he0], by simpa only [fcost_add_q, Nat.zero_add] using Nat.le_trans hq0 hQLe, ?_⟩
  intro maxB hES hB hBunB hPsB hSpkB hOpkB
  have hC := CostLe.add_call (k := 7) (hCost0 hES hB hBunB hPsB hSpkB hOpkB)
  have hNLe : ps.length + spks.length + opks.length + 3 * advPows.length + 3 ≤ 6 * mOn + 3 :=
    Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add hSum3 (Nat.mul_le_mul_left 3 hAdvL))
      (by rw [← Nat.add_mul])) 3
  exact (hC.mono hQLe
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hNLe) 180) 7)
    (Nat.mul_le_mul_right _ hNLe)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hNLe) 180)).poly_mono
    [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 6 * nv 0 + 3) (q2 := 6 * nv 0 + 3)
    (s1 := (6 * nv 0 + 3) * (2 * nv 2 + 40) + 180 + 7)
    (s2 := (12 * nv 0 + 6) * nv 2 + 240 * nv 0 + 310)
    (b1 := (6 * nv 0 + 3) * (2 * nv 3 + nv 1))
    (b2 := (12 * nv 0 + 6) * nv 3 + 6 * nv 0 * nv 1 + 3 * nv 1)
    (h1 := (6 * nv 0 + 3) * (2 * nv 4 + 40) + 180)
    (h2 := (12 * nv 0 + 6) * nv 4 + 240 * nv 0 + 300)

/-- Call wrapper for `checkBundleSigsFn`. -/
theorem eval_call_checkBundleSigs_gdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPk vSpk vSpkSig vPq vPqSig : FVar} {sigPkB spkB spkSig pqspkB pqspkSig : Bytes}
    {env : FEnv} {fuel : Nat} (hFuel : 2 ≤ fuel)
    (h1 : env vPk = .bytes sigPkB) (h2 : env vSpk = .bytes spkB)
    (h3 : env vSpkSig = .bytes spkSig) (h4 : env vPq = .bytes pqspkB)
    (h5 : env vPqSig = .bytes pqspkSig) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.call dst (cryptoBaseId + idCheckBundleSigs) [vPk, vSpk, vSpkSig, vPq, vPqSig]) env
      (checkBundleSigsSpec emitPrim sigPkB spkB spkSig pqspkB pqspkSig)
      (fun ok e' c =>
        e' = Function.update env dst (.bool ok) ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sigPkB.length ≤ maxB → spkB.length ≤ maxB →
          spkSig.length ≤ maxB → pqspkB.length ≤ maxB → pqspkSig.length ≤ maxB →
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 7)
            (2 * primUnitBulk cB maxB + 2 * maxB)
            (2 * primUnitHeap (cH + 3) maxB + 2 * maxB))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 2) hFuel)
  refine EvalOk.call (gdhFProg_get_checkBundleSigs cfg S b) rfl ?_
  have hArgs : [vPk, vSpk, vSpkSig, vPq, vPqSig].map env =
      [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig] := by
    simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5]
  rw [hArgs]
  refine (eval_checkBundleSigs_gdh (oracleSem := oracleSem) hO hC cfg S b
    (Nat.le_of_succ_le_succ hFuel) sigPkB spkB spkSig pqspkB pqspkSig).conseq rfl ?_
  intro ok e0 c0 ⟨he0, hq, hCost⟩
  refine ⟨by rw [he0], by simpa only [fcost_add_q, Nat.zero_add] using hq, ?_⟩
  intro maxB hB h1' h2' h3' h4' h5'
  rcases hCost hB h1' h2' h3' h4' h5' with ⟨hs, hb, hh⟩
  exact CostLe.add_call (k := 7) (⟨hq, hs, hb, hh⟩ : CostLe c0 _ _ _ _)

/-- Pure call wrapper for `hasTripleFn` (`40`). -/
theorem eval_call_hasTriple_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vTs vA vB vC : FVar} {ts : List (Nat × Nat × Nat)} {a b0 c0 : Nat}
    {env : FEnv} {fuel : Nat} (hFuel : ts.length + 1 ≤ fuel)
    (hTs : env vTs = .list (ts.map tripleToFVal))
    (hA : env vA = .nat a) (hB : env vB = .nat b0) (hC : env vC = .nat c0) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhHasTriple [vTs, vA, vB, vC]) env =
      pure (some (Function.update env dst (.bool (decide ((a, b0, c0) ∈ ts))), c)) ∧
      CostLe c 0 (18 * ts.length + 16) 0 (20 * ts.length + 12) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  rcases eval_hasTripleFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) ts a b0 c0
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c1, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vTs, vA, vB, vC].map env = [.list (ts.map tripleToFVal), .nat a, .nat b0, .nat c0] := by
    simp only [List.map_cons, List.map_nil, hTs, hA, hB, hC]
  refine ⟨{ steps := 6 } + c1, ?_, ?_⟩
  · have hCall := evalFStmt_call_pure (dst := dst) (gdhFProg_get_hasTriple cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hCall; exact hCall
  · exact (CostLe.add_call (k := 6) (⟨Nat.le_of_eq hq, hs, Nat.le_of_eq hb, hh⟩ :
      CostLe c1 0 (18 * ts.length + 10) 0 (20 * ts.length + 12))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Pure call wrapper for `findSpkByKeyFn` (`38`). -/
theorem eval_call_findSpkByKey_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vSpk vU vJ : FVar} {spks : List ((Nat × Nat) × SpkBundleEntry)} {u j : Nat}
    {env : FEnv} {fuel : Nat} (hFuel : spks.length + 1 ≤ fuel)
    (hSpk : env vSpk = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (hU : env vU = .nat u) (hJ : env vJ = .nat j) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhFindSpkByKey [vSpk, vU, vJ]) env =
      pure (some (Function.update env dst
        (optToFVal (fun e => spkEntryToFVal e.1 e.2) (spks.find? fun e => e.1 == (u, j))), c)) ∧
      CostLe c 0 (14 * spks.length + 15) 0 (16 * spks.length + 12) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  rcases eval_findSpkByKeyFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) spks u j
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c1, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vSpk, vU, vJ].map env = [.list (spks.map fun e => spkEntryToFVal e.1 e.2), .nat u, .nat j] := by
    simp only [List.map_cons, List.map_nil, hSpk, hU, hJ]
  refine ⟨{ steps := 5 } + c1, ?_, ?_⟩
  · have hCall := evalFStmt_call_pure (dst := dst) (gdhFProg_get_findSpkByKey cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hCall; exact hCall
  · exact (CostLe.add_call (k := 5) (⟨Nat.le_of_eq hq, hs, Nat.le_of_eq hb, hh⟩ :
      CostLe c1 0 (14 * spks.length + 10) 0 (16 * spks.length + 12))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Pure call wrapper for `findOpkByKeyFn` (`39`). -/
theorem eval_call_findOpkByKey_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vOpk vU vJ vO : FVar} {opks : List ((Nat × Nat × Nat) × OpkEntry)} {u j o : Nat}
    {env : FEnv} {fuel : Nat} (hFuel : opks.length + 1 ≤ fuel)
    (hOpk : env vOpk = .list (opks.map fun e => opkEntryToFVal e.1 e.2))
    (hU : env vU = .nat u) (hJ : env vJ = .nat j) (hO : env vO = .nat o) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhFindOpkByKey [vOpk, vU, vJ, vO]) env =
      pure (some (Function.update env dst
        (optToFVal (fun e => opkEntryToFVal e.1 e.2) (opks.find? fun e => e.1 == (u, j, o))), c)) ∧
      CostLe c 0 (18 * opks.length + 16) 0 (20 * opks.length + 12) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  rcases eval_findOpkByKeyFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) opks u j o
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c1, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vOpk, vU, vJ, vO].map env =
      [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .nat u, .nat j, .nat o] := by
    simp only [List.map_cons, List.map_nil, hOpk, hU, hJ, hO]
  refine ⟨{ steps := 6 } + c1, ?_, ?_⟩
  · have hCall := evalFStmt_call_pure (dst := dst) (gdhFProg_get_findOpkByKey cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hCall; exact hCall
  · exact (CostLe.add_call (k := 6) (⟨Nat.le_of_eq hq, hs, Nat.le_of_eq hb, hh⟩ :
      CostLe c1 0 (18 * opks.length + 10) 0 (20 * opks.length + 12))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Pure call wrapper for `hasSeenKyberFn` (`41`). -/
theorem eval_call_hasSeenKyber_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vKs vU vS vO vCt : FVar} {ks : List (Nat × UInt32 × UInt32 × Bytes)}
    {u : Nat} {s o : UInt32} {ct : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : ks.length + 1 ≤ fuel)
    (hKs : env vKs = .list (ks.map seenKyberToFVal))
    (hU : env vU = .nat u) (hS : env vS = .nat s.toNat) (hO : env vO = .nat o.toNat)
    (hCt : env vCt = .bytes ct) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhHasSeenKyber [vKs, vU, vS, vO, vCt]) env =
      pure (some (Function.update env dst (.bool (decide ((u, s, o, ct) ∈ ks))), c)) ∧
      CostLe c 0 (22 * ks.length + 17) (ks.length * ct.length) (24 * ks.length + 12) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  rcases eval_hasSeenKyberFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) ks u s o ct
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c1, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vKs, vU, vS, vO, vCt].map env =
      [.list (ks.map seenKyberToFVal), .nat u, .nat s.toNat, .nat o.toNat, .bytes ct] := by
    simp only [List.map_cons, List.map_nil, hKs, hU, hS, hO, hCt]
  refine ⟨{ steps := 7 } + c1, ?_, ?_⟩
  · have hCall := evalFStmt_call_pure (dst := dst) (gdhFProg_get_hasSeenKyber cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hCall; exact hCall
  · exact (CostLe.add_call (k := 7) (⟨Nat.le_of_eq hq, hs, hb, hh⟩ :
      CostLe c1 0 (22 * ks.length + 10) (ks.length * ct.length) (24 * ks.length + 12))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Pure call wrapper for `findSkByPowFn` (`53`). -/
theorem eval_call_findSkByPow_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vAdv vW : FVar} {advPows : List (Bytes × Bytes)} {wPk : Bytes}
    {env : FEnv} {fuel : Nat} (hFuel : advPows.length + 1 ≤ fuel)
    (hAdv : env vAdv = .list (advPows.map bytesPairToFVal)) (hW : env vW = .bytes wPk) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idFindSkByPow [vAdv, vW]) env =
      pure (some (Function.update env dst
        (optToFVal FVal.bytes ((advPows.find? fun q => q.2 == wPk).map Prod.fst)), c)) ∧
      CostLe c 0 (11 * advPows.length + 14) (advPows.length * wPk.length) (11 * advPows.length + 10) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) hFuel)
  rcases eval_findSkByPowFn (oracleSem := oracleSem) (p := gdhFProg cfg S b) advPows wPk
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c1, hEv, he0, hc1⟩
  have hArgs : [vAdv, vW].map env = [.list (advPows.map bytesPairToFVal), .bytes wPk] := by
    simp only [List.map_cons, List.map_nil, hAdv, hW]
  refine ⟨{ steps := 4 } + c1, ?_, ?_⟩
  · have hCall := evalFStmt_call_pure (dst := dst) (gdhFProg_get_findSkByPow cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hCall; exact hCall
  · exact (CostLe.add_call (k := 4) hc1).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

/-- Pure call wrapper for `gdhMapConsumeOpkFn` (`52`). -/
theorem eval_call_mapConsumeOpk_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vOpks vU vJ vO : FVar} {opks : List ((Nat × Nat × Nat) × OpkEntry)} {u j o : Nat}
    {env : FEnv} {fuel : Nat} (hFuel : opks.length + 2 ≤ fuel)
    (hOpks : env vOpks = .list (opks.map fun e => opkEntryToFVal e.1 e.2))
    (hU : env vU = .nat u) (hJ : env vJ = .nat j) (hO : env vO = .nat o) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel (.call dst idGdhMapConsumeOpk [vOpks, vU, vJ, vO]) env =
      pure (some (Function.update env dst (.list ((opks.map fun e =>
        if e.1 == (u, j, o) then (e.1, { e.2 with consumed := true }) else e).map
        fun e => opkEntryToFVal e.1 e.2)), c)) ∧
      CostLe c 0 (32 * opks.length + 26) (6 * opks.length) (36 * opks.length + 16) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  rcases eval_gdhMapConsumeOpkFn (oracleSem := oracleSem) cfg S b opks u j o
    (Nat.le_of_succ_le_succ hFuel) with ⟨e0, c1, hEv, he0, hs, hb, hq, hh⟩
  have hArgs : [vOpks, vU, vJ, vO].map env =
      [.list (opks.map fun e => opkEntryToFVal e.1 e.2), .nat u, .nat j, .nat o] := by
    simp only [List.map_cons, List.map_nil, hOpks, hU, hJ, hO]
  refine ⟨{ steps := 6 } + c1, ?_, ?_⟩
  · have hCall := evalFStmt_call_pure (dst := dst) (gdhFProg_get_mapConsumeOpk cfg S b) rfl
      (by rw [hArgs]; exact hEv)
    rw [he0] at hCall; exact hCall
  · exact (CostLe.add_call (k := 6) (⟨Nat.le_of_eq hq, hs, hb, hh⟩ :
      CostLe c1 0 (32 * opks.length + 20) (6 * opks.length) (36 * opks.length + 16))).mono
      (Nat.le_refl _) (by rw [Nat.add_assoc]) (Nat.le_refl _) (Nat.le_refl _)

end HandshakeHelpers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandshakeHelpers
