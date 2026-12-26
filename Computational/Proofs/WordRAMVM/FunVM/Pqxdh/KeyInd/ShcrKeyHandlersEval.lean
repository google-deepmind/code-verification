/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` Key-Management Query Handlers (`55..58`) Evaluation & Coupling

Provides pure `OracleComp` specs (`handle*Spec`), `EvalOk` + `FCost` + invariant preservation
theorems (`eval_handle*Fn`), and `simulateQ (primBaseImpl P)` `EvalDistEq` coupling against
`pqxdhKeyIndShCrActivePrimImpl1Key true S` (`evalDistEq_handle*Spec`) for the 4 key-management
SH-CR handlers (`55..58`):
1. `handleInitPrinFn` (fn 55) — 1-key principal initialization (`secIKAsign = secIKA0`, `ikSignPk = ikAPk`).
2. `handleCorruptIKFn` (fn 56) — identity-key corruption.
3. `handleGenSPKFn` (fn 57) — SPK/PQSPK bundle generation with `effHasTb`/`effTbVal` clamping.
4. `handleGenOPKFn` (fn 58) — OPK generation.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKeyHandlersEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
  KeyIndResponse QueryBudget PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl
  encodeEC encodeKEM sampleScalar32 sampleRandom64)
open _root_.SignalPqxdh.Security (embedUnif primQ sampleKemKeyGenPrim pqxdhKeyIndImplPrim)
open _root_.SignalPqxdh.Security.RoKem (ShCrState KeyIndShCrState liftShCrBasePrim
  genSpkTargetKeyIndPrim pqxdhKeyIndShCrPrimImpl pqxdhKeyIndImpl1KeyRoPrim)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (runKeyIndShCrActiveGenSPKPrim pqxdhKeyIndShCrActivePrimImpl1Key)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FVal FVar FStmt FFunc FProg FEnv FCost OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (HandlesPrimOracle CryptoInstalled primQueryOp optToFVal bytesPairToFVal
   idPrimX25519Base idPrimSigSign idEncodeEC idEncodeKEM idSampleKemKeyGen seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (cryptoBaseId effHasTb effTbVal idRevList idFindPrinById idFindSpkByKey idFindOpkByKey
   idMapCorruptPrin revListFn findPrinByIdFn findSpkByKeyFn findOpkByKeyFn mapCorruptPrinFn
   mkRespNone handleInitPrinFn handleCorruptIKFn handleGenSPKFn handleGenOPKFn
   preKeyBundleToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (EvalOk PrimCostBounded ShcrVMState ShcrVMInv
   prinEntryToFVal spkEntryToFVal opkEntryToFVal shcrVMStateToFVal
   shortAns_x25519Base_len evalDistEq_simulateQ_sampleBytes_32 evalDistEq_simulateQ_sampleBytes_64
   fuel_succ_of_add_le le_maxB_of_le_pow14 le_maxB_of_eq_32 le_maxB_of_eq_64
   RegMap rmGet rmSet rmGetList EnvAgrees envAgrees_mkCalleeEnv
   evalOk_peel_regs evalOk_block_regs evalOk_seq_call_pure_regs evalOk_seq_randBytes_regs
   evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs NExpr nv nle_trans nadd_le)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
  (EvalOk.call_pure eval_findPrinByIdFn eval_findSpkByKeyFn eval_findOpkByKeyFn eval_mapCorruptPrinFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap EmitShort
   primUnitStep primUnitBulk primUnitHeap crypto_get_sampleKemKeyGen sampleKemKeyGenSpec
   eval_sampleKemKeyGen_ok encodeEC_length encodeKEM_length
   simulateQ_primQueryOp_x25519Base simulateQ_primQueryOp_sigSign
   simulateQ_primQ_x25519Base simulateQ_primQ_sigSign
   simulateQ_primBaseImpl_embedUnif evalDistEq_simulateQ_sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
  (stripProvHst eval_call_x25519Base eval_call_sigSign eval_call_encodeEC eval_call_encodeKEM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval (PausedFresh)

/-! ## 0. Shared Private Helper Lemmas -/

private theorem list_find?_isSome_eq_any {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.find? p).isSome = xs.any p
  | [] => rfl
  | x :: xs => by
    simp only [List.find?_cons, List.any_cons]
    cases p x <;> simp [list_find?_isSome_eq_any p xs]

private theorem not_mem_map_fst_of_find?_none {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} (h : xs.find? (fun e => e.1 == k) = none) :
    k ∉ xs.map Prod.fst := by
  intro hm
  rcases List.mem_map.mp hm with ⟨⟨a, b⟩, hmem, rfl⟩
  have := List.find?_eq_none.mp h (a, b) hmem
  simp at this

private theorem liftShCrBasePrim_run {S : Setup} {Base α : Type}
    (m : StateT Base (OracleComp PrimBaseSpec) α) (hst : ShCrState S Base) :
    (liftShCrBasePrim m).run hst =
      (m.run hst.base >>= fun p => pure (p.1, { hst with base := p.2 })) := rfl

private theorem stateT_run_get {σ : Type} {m : Type → Type} [Monad m] (s : σ) :
    (StateT.get : StateT σ m σ).run s = pure (s, s) := rfl

private theorem stateT_run_set {σ : Type} {m : Type → Type} [Monad m] (s' s : σ) :
    (StateT.set s' : StateT σ m PUnit).run s = pure (PUnit.unit, s') := rfl

private theorem stateT_run_pure {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α).run s = pure (a, s) := rfl

private theorem stateT_run_lift {σ α : Type} {m : Type → Type} [Monad m] (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem mkReg {env : FEnv} {m m' : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v) (hA' : EnvAgrees env m') : EnvAgrees env ((r, v) :: m') :=
  EnvAgrees.cons (hA.get r hr) hA'

private theorem eval_call_sampleKemKeyGen {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p) {fuel : Nat} (hFuel : 2 ≤ fuel)
    (dst : FVar) (env : FEnv) :
    EvalOk oracleSem p fuel (.call dst (cryptoBaseId + idSampleKemKeyGen) []) env
      (sampleKemKeyGenSpec emitPrim)
      (fun kp e' c =>
        e' = Function.update env dst (bytesPairToFVal kp) ∧
        c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          kp.1.length ≤ 2 ^ 14 ∧ kp.2.length ≤ 2 ^ 14 ∧
          c.steps ≤ primUnitStep cS maxB + 70 ∧
          c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap cH maxB + 64)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hf⟩
  refine (EvalOk.call (crypto_get_sampleKemKeyGen hInst) rfl ?_)
  exact (eval_sampleKemKeyGen_ok hO hC hInst (fuel := f) hf).conseq rfl
    (fun kp e0 c0 h => by
      rcases h with ⟨hret, hq, hbd⟩
      refine ⟨by rw [hret], by simpa only [fcost_add_q, Nat.zero_add] using hq, fun {maxB} hSh hB => ?_⟩
      obtain ⟨h1, h2, hs, hb, hh⟩ := hbd hSh hB
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_nil, Nat.zero_add]
      exact ⟨h1, h2,
        nle_trans [primUnitStep cS maxB] (Nat.add_le_add_left hs 2) (e1 := 2 + (nv 0 + 64)) (e2 := nv 0 + 70),
        hb, nle_trans [primUnitHeap cH maxB] hh (e1 := nv 0 + 64) (e2 := nv 0 + 64)⟩)

/-! ## 1. `handleInitPrinFn` (fn 55) -/

/-- Pure `OracleComp` specification for `handleInitPrinFn` (fn 55). -/
@[expose] def handleInitPrinSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (u : Fin S.N_id) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | some _ => pure (.noneResp, vs.hst)
  | none =>
    sampleBytes 32 >>= fun secIKA0 =>
    emitPrim (.x25519Base secIKA0) >>= fun ikAPk =>
    let entry : PrincipalEntry := PrincipalEntry.mk secIKA0 ikAPk secIKA0 ikAPk false
    let hst' : KeyIndShCrState S :=
      { vs.hst with base := { vs.hst.base with principals := (u.val, entry) :: vs.hst.base.principals } }
    pure (.initPrinResp ikAPk ikAPk, hst')

theorem eval_handleInitPrinFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hFPB : p[idFindPrinById]? = some findPrinByIdFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 1 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (u : Fin S.N_id) :
    EvalOk oracleSem p fuel handleInitPrinFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .nat u.val])
      (handleInitPrinSpec emitPrim vs u)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ primUnitStep cS maxB + 10 * mOn + 100 ∧
          c.bulk ≤ primUnitBulk cB maxB + 64 ∧
          c.heap ≤ primUnitHeap cH maxB + 12 * mOn + 120)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hf⟩
  have hfPrin : vs.hst.base.principals.length ≤ f := Nat.le_trans hSt.prinLen hf
  obtain ⟨eFP, cFP, hEvalFP, hRetFP, hStFP, hBkFP, hQFP, hHpFP⟩ :=
    eval_findPrinByIdFn (oracleSem := oracleSem) (p := p) vs.hst.base.principals u.val hfPrin
  dsimp only [handleInitPrinFn, seqList]
  refine evalOk_peel_regs (n := 1) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  refine evalOk_seq_call_pure_regs (args := [2, 1]) hFPB rfl hA1 rfl hEvalFP hRetFP ?_; intro _ hA2
  cases hFind : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | some pEnt =>
    dsimp only [handleInitPrinSpec]; rw [hFind]
    have hA2' := hA2.rebind 3 (optToFVal (fun e => prinEntryToFVal e.1 e.2) (some pEnt)) (by rw [hA2.get 3 rfl, hFind])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_true_regs hA3 rfl rfl ?_
    refine evalOk_block_regs hA3 rfl rfl ?_; intro _ hA4
    refine ⟨hA4.get 0 rfl, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
      by simp only [fcost_add_q, hQFP, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFP, Nat.zero_add, Nat.add_zero]
    have hFP_s := Nat.le_trans hStFP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)
    have hFP_h := Nat.le_trans hHpFP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
    exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
      nle_trans [primUnitStep cS maxB, mOn]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFP_s 4) (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl)) 1)
        (e1 := 1 + ((4 + (10 * nv 1 + 10)) + 20)) (e2 := nv 0 + 10 * nv 1 + 100),
      Nat.zero_le _,
      nle_trans [primUnitHeap cH maxB, mOn]
        (Nat.add_le_add hFP_h (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl))
        (e1 := (12 * nv 1 + 12) + 25) (e2 := nv 0 + 12 * nv 1 + 120)⟩
  | none =>
    dsimp only [handleInitPrinSpec]; rw [hFind]
    have hA2' := hA2.rebind 3 (optToFVal (fun e : Nat × PrincipalEntry => prinEntryToFVal e.1 e.2) none) (by rw [hA2.get 3 rfl, hFind])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_false_regs hA3 rfl rfl ?_
    dsimp only [seqList]
    refine evalOk_seq_randBytes_regs hA3 fun secIKA0 hSkLen e4 hA4 => ?_
    refine ShcrEvalBase.EvalOk.seq_step (eval_call_x25519Base hO hC hInst (fuel := f + 1) (Nat.succ_pos f) 4 3 e4 secIKA0 (hA4.get 3 rfl)) ?_
    intro ikAPk e5 c2 h
    rcases h with ⟨he2, hSuppPk, hq2, hbd2⟩
    subst he2
    have hA5 := hA4.update 4 (.bytes ikAPk)
    refine evalOk_block_regs hA5 rfl rfl ?_; intro _ hA6
    let entry : PrincipalEntry := PrincipalEntry.mk secIKA0 ikAPk secIKA0 ikAPk false
    let vs' : ShcrVMState S :=
      { vs with hst := { vs.hst with base :=
          { vs.hst.base with principals := (u.val, entry) :: vs.hst.base.principals } } }
    have hNotMem : u.val ∉ vs.hst.base.principals.map Prod.fst :=
      not_mem_map_fst_of_find?_none hFind
    have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      { hSt.mono (Nat.le_succ _) (le_refl _) with
        oneKey := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨rfl, rfl⟩
          · exact hSt.oneKey q hq
        prinKeys := ⟨List.nodup_cons.mpr ⟨hNotMem, hSt.prinKeys.1⟩, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact u.isLt
          · exact hSt.prinKeys.2 q hq⟩
        prinLen := Nat.succ_le_succ hSt.prinLen }
    refine ⟨hA6.get 0 rfl, hSt', id, rfl, rfl,
      by simpa only [fcost_add_q, hQFP, Nat.zero_add, Nat.add_zero] using hq2, fun {maxB} hSh hInv => ?_⟩
    have hPkLen : ikAPk.length ≤ 2 ^ 14 :=
      shortAns_x25519Base_len (hSh (.x25519Base secIKA0) ikAPk hSuppPk)
    have hB := hInv.maxBGe
    obtain ⟨hs2, hb2, hh2⟩ := hbd2 hB (le_maxB_of_eq_32 hB hSkLen)
    have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
      { hInv.mono (Nat.le_succ _) (le_refl _) with
        oneKey := hSt'.oneKey, prinKeys := hSt'.prinKeys, prinLen := hSt'.prinLen
        prinBytes := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · dsimp only [entry]; exact ⟨le_maxB_of_eq_32 hB hSkLen, le_maxB_of_le_pow14 hB hPkLen⟩
          · exact hInv.prinBytes q hq }
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFP, Nat.zero_add, Nat.add_zero]
    have hFP_s := Nat.le_trans hStFP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)
    have hFP_h := Nat.le_trans hHpFP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
    exact ⟨hInv',
      nle_trans [primUnitStep cS maxB, mOn]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFP_s 4)
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs2 (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl)) 33) 1) 3)) 1)
        (e1 := 1 + ((4 + (10 * nv 1 + 10)) + (3 + (1 + (33 + (nv 0 + 25)))))) (e2 := nv 0 + 10 * nv 1 + 100),
      Nat.add_le_add hb2 (Nat.le_of_ble_eq_true rfl),
      nle_trans [primUnitHeap cH maxB, mOn]
        (Nat.add_le_add hFP_h (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh2 (show _ ≤ 40 from Nat.le_of_ble_eq_true rfl)) 34) 6))
        (e1 := (12 * nv 1 + 12) + (6 + (34 + (nv 0 + 40)))) (e2 := nv 0 + 12 * nv 1 + 120)⟩
theorem evalDistEq_handleInitPrinSpec {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (u : Fin S.N_id) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleInitPrinSpec primQueryOp vs u))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.initPrin u)).run hst)) := by
  have hPrinEq : vs.hst.base.principals = hst.base.principals := by rw [hEq]; rfl
  have hAny : (hst.base.principals.any fun e => e.1 == u.val) =
      (vs.hst.base.principals.find? fun e => e.1 == u.val).isSome := by
    rw [hPrinEq, list_find?_isSome_eq_any]
  simp only [handleInitPrinSpec, pqxdhKeyIndShCrActivePrimImpl1Key, liftShCrBasePrim_run,
    pqxdhKeyIndImpl1KeyRoPrim, StateT.run_bind, stateT_run_get, get, getThe, MonadStateOf.get,
    set, MonadStateOf.set, liftM, monadLift, MonadLift.monadLift, pure_bind, hAny]
  cases hFind : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | some _ => simp [hEq]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, 
      stateT_run_lift, stateT_run_set, stateT_run_pure, simulateQ_bind, simulateQ_pure,
      map_bind, map_pure, pure_bind, bind_assoc, simulateQ_primBaseImpl_embedUnif,
      simulateQ_primQueryOp_x25519Base, simulateQ_primQ_x25519Base]
    refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_32 P) (fun secIKA0 => ?_)
    simp [hEq, stripProvHst]

/-! ## 2. `handleCorruptIKFn` (fn 56) -/

/-- Pure `OracleComp` specification for `handleCorruptIKFn` (fn 56). -/
@[expose] def handleCorruptIKSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (vs : ShcrVMState S) (u : Fin S.N_id) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | none => pure (.noneResp, vs.hst)
  | some (_, entry) =>
    let principals' := vs.hst.base.principals.map fun e =>
      if e.1 == u.val then (e.1, { e.2 with corrupted := true }) else e
    pure (.corrResp entry.secIKA0 entry.secIKA0,
      { vs.hst with base := { vs.hst.base with principals := principals' } })

theorem eval_handleCorruptIKFn {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (hRev : p[idRevList]? = some revListFn)
    (hFPB : p[idFindPrinById]? = some findPrinByIdFn)
    (hMCP : p[idMapCorruptPrin]? = some mapCorruptPrinFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs) (u : Fin S.N_id) :
    EvalOk oracleSem p fuel handleCorruptIKFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .nat u.val])
      (handleCorruptIKSpec (W := W) vs u)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q = 0 ∧
        (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 34 * mOn + 80 ∧
          c.bulk ≤ 4 * mOn + 32 ∧
          c.heap ≤ 40 * mOn + 80)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hf⟩
  have hfPrin : vs.hst.base.principals.length + 1 ≤ f := Nat.le_trans (Nat.succ_le_succ hSt.prinLen) hf
  obtain ⟨eFP, cFP, hEvalFP, hRetFP, hStFP, hBkFP, hQFP, hHpFP⟩ :=
    eval_findPrinByIdFn (oracleSem := oracleSem) (p := p) vs.hst.base.principals u.val (fuel := f)
      (Nat.le_trans (Nat.le_succ _) hfPrin)
  dsimp only [handleCorruptIKFn, seqList]
  refine evalOk_peel_regs (n := 1) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  refine evalOk_seq_call_pure_regs (args := [2, 1]) hFPB rfl hA1 rfl hEvalFP hRetFP ?_; intro _ hA2
  cases hFind : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | none =>
    dsimp only [handleCorruptIKSpec]; rw [hFind]
    have hA2' := hA2.rebind 3 (optToFVal (fun e : Nat × PrincipalEntry => prinEntryToFVal e.1 e.2) none) (by rw [hA2.get 3 rfl, hFind])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_true_regs hA3 rfl rfl ?_
    refine evalOk_block_regs hA3 rfl rfl ?_; intro _ hA4
    refine ⟨hA4.get 0 rfl, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
      by simp only [fcost_add_q, hQFP, Nat.zero_add], fun hInv => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFP, Nat.zero_add, Nat.add_zero]
    have hFP_s := Nat.le_trans hStFP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)
    have hFP_h := Nat.le_trans hHpFP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
    exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
      nle_trans [mOn] (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFP_s 4) (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl)) 1)
        (e1 := 1 + ((4 + (10 * nv 0 + 10)) + 20)) (e2 := 34 * nv 0 + 80),
      Nat.zero_le _,
      nle_trans [mOn] (Nat.add_le_add hFP_h (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl))
        (e1 := (12 * nv 0 + 12) + 25) (e2 := 40 * nv 0 + 80)⟩
  | some pEntry =>
    dsimp only [handleCorruptIKSpec]; rw [hFind]
    obtain ⟨eMC, cMC, hEvalMC, hRetMC, hStMC, hBkMC, hQMC, hHpMC⟩ :=
      eval_mapCorruptPrinFn (oracleSem := oracleSem) hRev vs.hst.base.principals u.val hfPrin
    have hA2' := hA2.rebind 3 (optToFVal (fun e => prinEntryToFVal e.1 e.2) (some pEntry)) (by rw [hA2.get 3 rfl, hFind])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_false_regs hA3 rfl rfl ?_
    refine evalOk_peel_regs (n := 2) hA3 rfl ?_; intro _ hA4
    refine evalOk_seq_call_pure_regs (args := [2, 1]) hMCP rfl hA4 rfl hEvalMC hRetMC ?_; intro _ hA5
    refine evalOk_block_regs hA5 rfl rfl ?_; intro _ hA6
    let principals' := vs.hst.base.principals.map fun e =>
      if e.1 == u.val then (e.1, { e.2 with corrupted := true }) else e
    let vs' : ShcrVMState S :=
      { vs with hst := { vs.hst with base := { vs.hst.base with principals := principals' } } }
    have hFst : principals'.map Prod.fst = vs.hst.base.principals.map Prod.fst := by
      simp only [principals', List.map_map]; congr 1; funext e
      simp only [Function.comp_apply]; split_ifs <;> rfl
    have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      { hSt.mono (Nat.le_succ _) (le_refl _) with
        oneKey := fun q hq => by
          rcases List.mem_map.mp hq with ⟨e, he, rfl⟩; split_ifs <;> exact hSt.oneKey e he
        prinKeys := ⟨by rw [hFst]; exact hSt.prinKeys.1, fun q hq => by
          rcases List.mem_map.mp hq with ⟨e, he, rfl⟩; split_ifs <;> exact hSt.prinKeys.2 e he⟩
        prinLen := by simp only [vs', principals', List.length_map]; exact Nat.le_trans hSt.prinLen (Nat.le_succ _) }
    refine ⟨hA6.get 0 rfl, hSt', id, rfl, rfl, by simp only [fcost_add_q, hQFP, hQMC, Nat.zero_add], fun {maxB} hInv => ?_⟩
    have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
      { hInv.mono (Nat.le_succ _) (le_refl _) with
        oneKey := hSt'.oneKey, prinKeys := hSt'.prinKeys, prinLen := hSt'.prinLen
        prinBytes := fun q hq => by
          rcases List.mem_map.mp hq with ⟨e, he, rfl⟩; split_ifs <;> exact hInv.prinBytes e he }
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFP, Nat.zero_add, Nat.add_zero]
    have hFP_s := Nat.le_trans hStFP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)
    have hFP_h := Nat.le_trans hHpFP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
    have hMC_s := Nat.le_trans hStMC (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hSt.prinLen) 20)
    have hMC_b := Nat.le_trans hBkMC (Nat.mul_le_mul_left 4 hSt.prinLen)
    have hMC_h := Nat.le_trans hHpMC (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hSt.prinLen) 16)
    exact ⟨hInv',
      nle_trans [mOn]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFP_s 4)
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hMC_s 4)
            (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl)) 2) 1) 3)) 1)
        (e1 := 1 + ((4 + (10 * nv 0 + 10)) + (3 + (1 + (2 + ((4 + (24 * nv 0 + 20)) + 25)))))) (e2 := 34 * nv 0 + 80),
      nle_trans [mOn] (Nat.add_le_add hMC_b (show _ ≤ 32 from Nat.le_of_ble_eq_true rfl))
        (e1 := 4 * nv 0 + 32) (e2 := 4 * nv 0 + 32),
      nle_trans [mOn]
        (Nat.add_le_add hFP_h (Nat.add_le_add_left (Nat.add_le_add hMC_h (show _ ≤ 35 from Nat.le_of_ble_eq_true rfl)) 6))
        (e1 := (12 * nv 0 + 12) + (6 + ((28 * nv 0 + 16) + 35))) (e2 := 40 * nv 0 + 80)⟩
theorem evalDistEq_handleCorruptIKSpec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst) (u : Fin S.N_id) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleCorruptIKSpec (W := primSpec) vs u))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.corruptIK u)).run hst)) := by
  have hPrinEq : vs.hst.base.principals = hst.base.principals := by rw [hEq]; rfl
  simp only [handleCorruptIKSpec, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl,
    liftShCrBasePrim_run, pqxdhKeyIndImplPrim, StateT.run_bind, stateT_run_get, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, pure_bind, ← hPrinEq]
  cases hFind : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
  | none => simp [hEq]
  | some pEntry =>
    have hMem : pEntry ∈ vs.hst.base.principals := List.mem_of_find?_eq_some hFind
    have hSign : pEntry.2.secIKAsign = pEntry.2.secIKA0 := (hSt.oneKey pEntry hMem).1
    simp [StateT.run_map, stateT_run_set, hSign, hEq, stripProvHst]

/-! ## 3. `handleGenSPKFn` (fn 57) -/

/-- Pure `OracleComp` specification for `handleGenSPKFn` (fn 57). -/
@[expose] def handleGenSPKSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (hasTb : Bool) (tbVal : Nat) (vs : ShcrVMState S) (u : Fin S.N_id) (j : Fin S.N_recv) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | some _ => pure (.noneResp, vs.hst)
  | none =>
    match vs.hst.base.principals.find? (fun e => e.1 == u.val) with
    | none => pure (.noneResp, vs.hst)
    | some (_, uEntry) =>
      sampleBytes 32 >>= fun spkSk =>
      emitPrim (.x25519Base spkSk) >>= fun spkPk =>
      sampleBytes 64 >>= fun rSpk =>
      emitPrim (.sigSign uEntry.secIKA0 (encodeEC spkPk) rSpk) >>= fun spkSig =>
      (if hasTb && (vs.hst.base.spkBundles.length == tbVal) then
        pure (vs.hst.targetPk, vs.hst.targetSk)
      else
        sampleKemKeyGenSpec emitPrim) >>= fun kp =>
      sampleBytes 64 >>= fun rPq =>
      emitPrim (.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq) >>= fun pqspkSig =>
      let bEntry : SpkBundleEntry := SpkBundleEntry.mk spkSk spkPk spkSig kp.2 kp.1 pqspkSig false
      let bundleOut : PreKeyBundleInput :=
        PreKeyBundleInput.mk uEntry.ikAPk (UInt32.ofNat j.val) spkPk spkSig none
          (UInt32.ofNat j.val) kp.1 pqspkSig
      let hst' : KeyIndShCrState S :=
        { vs.hst with base :=
            { vs.hst.base with spkBundles := ((u.val, j.val), bEntry) :: vs.hst.base.spkBundles } }
      pure (.bundleResp bundleOut, hst')

private theorem eval_handleGenSPK_tail {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {S : Setup} {mOn mOff f : Nat} (hf : 1 ≤ f)
    (hasTb : Bool) (tbVal : Nat) (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (uEntry : PrincipalEntry)
    (spkSk spkPk spkSig : Bytes)
    (hFindS : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) = none)
    {env : FEnv}
    (hA : EnvAgrees env [(0, shcrVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
      (3, .list (vs.hst.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
      (6, .bytes uEntry.secIKA0), (7, .bytes uEntry.ikAPk), (8, .bytes spkSk),
      (9, .bytes spkPk), (12, .bytes spkSig)]) :
    EvalOk oracleSem p (f + 1)
      (FStmt.seq (.constBool 13 hasTb) (FStmt.seq
        (.ifTrue 13 (seqList [.getField 14 0 11, .constNat 15 tbVal, .natOp 13 .eq 14 15]) .skip)
        (FStmt.seq (.ifTrue 13 (seqList [.getField 14 0 14, .getField 15 14 0, .getField 16 14 1])
          (seqList [.call 14 (cryptoBaseId + idSampleKemKeyGen) [], .getField 15 14 0, .getField 16 14 1]))
        (FStmt.seq (.randBytes 17 64)
        (FStmt.seq (.call 18 (cryptoBaseId + idEncodeKEM) [15])
        (FStmt.seq (.call 19 (cryptoBaseId + idPrimSigSign) [6, 18, 17])
        (seqList [.mkTuple 20 [1, 2, 8, 9, 16, 15], .mkCons 3 20 3, .setField 0 0 2 3,
          .getField 20 0 11, .constNat 21 1, .natOp 20 .add 20 21, .setField 0 0 11 20,
          .constNat 21 (2 ^ 32), .natOp 22 .mod 2 21, .constUnit 21, .mkTag 21 0 21,
          .mkTuple 23 [15, 19], .mkTuple 23 [22, 23], .mkTuple 23 [21, 23],
          .mkTuple 23 [12, 23], .mkTuple 23 [9, 23], .mkTuple 23 [22, 23], .mkTuple 23 [7, 23],
          .mkTag 23 4 23, .mkTuple 0 [0, 23]]))))))) env
      ((if hasTb && (vs.hst.base.spkBundles.length == tbVal) then
          pure (vs.hst.targetPk, vs.hst.targetSk)
        else sampleKemKeyGenSpec emitPrim) >>= fun kp =>
       sampleBytes 64 >>= fun rPq =>
       emitPrim (.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq) >>= fun pqspkSig =>
       let bEntry := SpkBundleEntry.mk spkSk spkPk spkSig kp.2 kp.1 pqspkSig false
       let bundleOut := PreKeyBundleInput.mk uEntry.ikAPk (UInt32.ofNat j.val) spkPk spkSig none
         (UInt32.ofNat j.val) kp.1 pqspkSig
       pure (.bundleResp bundleOut,
         { vs.hst with base :=
             { vs.hst.base with spkBundles := ((u.val, j.val), bEntry) :: vs.hst.base.spkBundles } }))
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          uEntry.secIKA0.length ≤ maxB → spkSk.length ≤ maxB → spkPk.length ≤ maxB →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 2 * primUnitStep cS maxB + 280 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB + maxB + 120 ∧
          c.heap ≤ 2 * primUnitHeap cH maxB + maxB + 300)) := by
  let isTgt : Bool := hasTb && (vs.hst.base.spkBundles.length == tbVal)
  have hAfterTb : ∀ (eTb : FEnv) (cTb : FCost), cTb.q = 0 → cTb.steps ≤ 10 → cTb.bulk = 0 → cTb.heap ≤ 10 →
      EnvAgrees eTb [(0, shcrVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
        (3, .list (vs.hst.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
        (6, .bytes uEntry.secIKA0), (7, .bytes uEntry.ikAPk), (8, .bytes spkSk),
        (9, .bytes spkPk), (12, .bytes spkSig), (13, .bool isTgt)] →
      EvalOk oracleSem p (f + 1)
        (FStmt.seq (.ifTrue 13 (seqList [.getField 14 0 14, .getField 15 14 0, .getField 16 14 1])
          (seqList [.call 14 (cryptoBaseId + idSampleKemKeyGen) [], .getField 15 14 0, .getField 16 14 1]))
        (FStmt.seq (.randBytes 17 64)
        (FStmt.seq (.call 18 (cryptoBaseId + idEncodeKEM) [15])
        (FStmt.seq (.call 19 (cryptoBaseId + idPrimSigSign) [6, 18, 17])
        (seqList [.mkTuple 20 [1, 2, 8, 9, 16, 15], .mkCons 3 20 3, .setField 0 0 2 3,
          .getField 20 0 11, .constNat 21 1, .natOp 20 .add 20 21, .setField 0 0 11 20,
          .constNat 21 (2 ^ 32), .natOp 22 .mod 2 21, .constUnit 21, .mkTag 21 0 21,
          .mkTuple 23 [15, 19], .mkTuple 23 [22, 23], .mkTuple 23 [21, 23],
          .mkTuple 23 [12, 23], .mkTuple 23 [9, 23], .mkTuple 23 [22, 23], .mkTuple 23 [7, 23],
          .mkTag 23 4 23, .mkTuple 0 [0, 23]]))))) eTb
        ((if isTgt then pure (vs.hst.targetPk, vs.hst.targetSk) else sampleKemKeyGenSpec emitPrim) >>= fun kp =>
         sampleBytes 64 >>= fun rPq =>
         emitPrim (.sigSign uEntry.secIKA0 (encodeKEM kp.1) rPq) >>= fun pqspkSig =>
         let bEntry := SpkBundleEntry.mk spkSk spkPk spkSig kp.2 kp.1 pqspkSig false
         let bundleOut := PreKeyBundleInput.mk uEntry.ikAPk (UInt32.ofNat j.val) spkPk spkSig none
           (UInt32.ofNat j.val) kp.1 pqspkSig
         pure (.bundleResp bundleOut,
           { vs.hst with base :=
               { vs.hst.base with spkBundles := ((u.val, j.val), bEntry) :: vs.hst.base.spkBundles } }))
        (fun res e' c =>
          let vs' : ShcrVMState S := { vs with hst := res.2 }
          e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
          ShcrVMStructInv S (mOn + 1) mOff vs' ∧ (PausedFresh vs → PausedFresh vs') ∧
          vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
          vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
          (cTb + c).q ≤ 2 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
            uEntry.secIKA0.length ≤ maxB → spkSk.length ≤ maxB → spkPk.length ≤ maxB →
            ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
            (cTb + c).steps ≤ 2 * primUnitStep cS maxB + 280 ∧
            (cTb + c).bulk ≤ 2 * primUnitBulk cB maxB + maxB + 120 ∧
            (cTb + c).heap ≤ 2 * primUnitHeap cH maxB + maxB + 300)) := by
    intro eTb cTb hQTb hStTb hBkTb hHpTb hATb
    have hKem : EvalOk oracleSem p (f + 1)
        (.ifTrue 13 (seqList [.getField 14 0 14, .getField 15 14 0, .getField 16 14 1])
          (seqList [.call 14 (cryptoBaseId + idSampleKemKeyGen) [],
            .getField 15 14 0, .getField 16 14 1]))
        eTb (if isTgt then pure (vs.hst.targetPk, vs.hst.targetSk) else sampleKemKeyGenSpec emitPrim)
        (fun kp e6 c6 =>
          EnvAgrees e6 [(0, shcrVMStateToFVal vs), (1, .nat u.val), (2, .nat j.val),
            (3, .list (vs.hst.base.spkBundles.map fun e => spkEntryToFVal e.1 e.2)),
            (6, .bytes uEntry.secIKA0), (7, .bytes uEntry.ikAPk), (8, .bytes spkSk),
            (9, .bytes spkPk), (12, .bytes spkSig), (15, .bytes kp.1), (16, .bytes kp.2)] ∧ c6.q ≤ 1 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
            kp.1.length ≤ maxB ∧ kp.2.length ≤ maxB ∧
            c6.steps ≤ primUnitStep cS maxB + 80 ∧ c6.bulk ≤ primUnitBulk cB maxB ∧
            c6.heap ≤ primUnitHeap cH maxB + 80)) := by
      cases hIsT : isTgt with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine evalOk_ifTrue_false_regs hATb rfl hIsT ?_
        dsimp only [seqList]
        refine (ShcrEvalBase.EvalOk.seq_step (eval_call_sampleKemKeyGen hO hC hInst (fuel := f + 1) (Nat.succ_le_succ hf) 14 eTb)
          (fun kp eK cK h => ?_)).conseq (bind_pure _) (fun _ _ _ h => h)
        rcases h with ⟨heK, hqK, hbdK⟩
        subst heK
        have hAK := hATb.update 14 (bytesPairToFVal kp)
        refine evalOk_block_regs hAK rfl rfl ?_; intro _ hA6
        refine ⟨mkReg hA6 0 rfl <| mkReg hA6 1 rfl <| mkReg hA6 2 rfl <| mkReg hA6 3 rfl <|
            mkReg hA6 6 rfl <| mkReg hA6 7 rfl <| mkReg hA6 8 rfl <| mkReg hA6 9 rfl <|
            mkReg hA6 12 rfl <| mkReg hA6 15 rfl <| mkReg hA6 16 rfl <| .nil,
          by simpa only [fcost_add_q, Nat.zero_add, Nat.add_zero] using hqK, fun {maxB} hSh hInv => ?_⟩
        obtain ⟨hl1, hl2, hsK, hbK, hhK⟩ := hbdK hSh hInv.maxBGe
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
        exact ⟨le_maxB_of_le_pow14 hInv.maxBGe hl1, le_maxB_of_le_pow14 hInv.maxBGe hl2,
          nle_trans [primUnitStep cS maxB] (Nat.add_le_add_left (Nat.add_le_add hsK (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl)) 1)
            (e1 := 1 + ((nv 0 + 70) + 6)) (e2 := nv 0 + 80),
          hbK,
          nle_trans [primUnitHeap cH maxB] hhK (e1 := nv 0 + 64) (e2 := nv 0 + 80)⟩
      | true =>
        simp only [↓reduceIte]
        refine evalOk_ifTrue_true_regs hATb rfl hIsT ?_
        refine evalOk_block_regs hATb rfl rfl ?_; intro _ hA6
        refine ⟨mkReg hA6 0 rfl <| mkReg hA6 1 rfl <| mkReg hA6 2 rfl <| mkReg hA6 3 rfl <|
            mkReg hA6 6 rfl <| mkReg hA6 7 rfl <| mkReg hA6 8 rfl <| mkReg hA6 9 rfl <|
            mkReg hA6 12 rfl <| mkReg hA6 15 rfl <| mkReg hA6 16 rfl <| .nil,
          Nat.zero_le _, fun _ hInv =>
          ⟨hInv.metaBytes.1, hInv.metaBytes.2.1,
           Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _), Nat.zero_le _,
           Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left _ _)⟩⟩
    refine ShcrEvalBase.EvalOk.seq_step hKem (fun kp _ c6 h => ?_)
    rcases h with ⟨hA6, hq6, hbd6⟩
    refine evalOk_seq_randBytes_regs hA6 fun rPq hR2Len e7 hA7 => ?_
    refine ShcrEvalBase.EvalOk.seq_step_pure (eval_call_encodeKEM (oracleSem := oracleSem) hInst (fuel := f + 1) (Nat.succ_pos f)
      18 15 e7 kp.1 (hA7.get 15 rfl)) (fun ekPk e8 c8 h => ?_)
    rcases h with ⟨hEkEq, he8, hqEk, hStEk, hBkEk, hHpEk⟩
    subst hEkEq; subst he8
    have hA8 := hA7.update 18 (.bytes (encodeKEM kp.1))
    refine ShcrEvalBase.EvalOk.seq_step (eval_call_sigSign hO hC hInst (fuel := f + 1) (Nat.succ_pos f) 19 6 18 17 _
      uEntry.secIKA0 (encodeKEM kp.1) rPq (hA8.get 6 rfl) (hA8.get 18 rfl) (hA8.get 17 rfl))
      (fun pqspkSig e9 c9 h => ?_)
    rcases h with ⟨he9, _hSuppSg2, hqSg2, hbdSg2⟩
    subst he9
    have hA9 := hA8.update 19 (.bytes pqspkSig)
    let bEntry := SpkBundleEntry.mk spkSk spkPk spkSig kp.2 kp.1 pqspkSig false
    let vs' : ShcrVMState S :=
      { vs with hst := { vs.hst with base :=
          { vs.hst.base with spkBundles := ((u.val, j.val), bEntry) :: vs.hst.base.spkBundles } } }
    refine evalOk_peel_regs (n := 9) hA9 rfl ?_; intro _ hA10
    have hA10' : EnvAgrees _ [(0, shcrVMStateToFVal vs'), (7, .bytes uEntry.ikAPk), (9, .bytes spkPk),
        (12, .bytes spkSig), (15, .bytes kp.1), (19, .bytes pqspkSig), (22, .nat (UInt32.ofNat j.val).toNat)] :=
      EnvAgrees.cons (hA10.get 0 rfl) <| EnvAgrees.cons (hA10.get 7 rfl) <| EnvAgrees.cons (hA10.get 9 rfl) <|
      EnvAgrees.cons (hA10.get 12 rfl) <| EnvAgrees.cons (hA10.get 15 rfl) <| EnvAgrees.cons (hA10.get 19 rfl) <|
      EnvAgrees.cons (by rw [hA10.get 22 rfl]; exact congrArg FVal.nat UInt32.toNat_ofNat.symm) .nil
    refine evalOk_block_regs hA10' rfl rfl ?_; intro _ hA11
    have hNotMem : (u.val, j.val) ∉ vs.hst.base.spkBundles.map Prod.fst :=
      not_mem_map_fst_of_find?_none hFindS
    have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      { hSt.mono (Nat.le_succ _) (le_refl _) with
        spkKeys := ⟨List.nodup_cons.mpr ⟨hNotMem, hSt.spkKeys.1⟩, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨u.isLt, j.isLt⟩
          · exact hSt.spkKeys.2 q hq⟩
        spkLen := Nat.succ_le_succ hSt.spkLen }
    refine ⟨hA11.get 0 rfl, hSt', id, rfl, rfl,
      by simp only [fcost_add_q, hQTb, hqEk, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hq6 hqSg2,
      fun {maxB} hSh hInv hSecL hSkL hPkL => ?_⟩
    have hB := hInv.maxBGe
    obtain ⟨hKp1, hKp2, hs6, hb6, hh6⟩ := hbd6 hSh hInv
    obtain ⟨hsSg2, hbSg2, hhSg2⟩ :=
      hbdSg2 hB hSecL (by rw [encodeKEM_length]; exact Nat.add_le_add_right hKp1 1) (le_maxB_of_eq_64 hB hR2Len)
    have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
      { hInv.mono (Nat.le_succ _) (le_refl _) with
        spkKeys := hSt'.spkKeys, spkLen := hSt'.spkLen
        spkBytes := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · dsimp only [bEntry]; exact ⟨hSkL, hPkL, hKp2, hKp1⟩
          · exact hInv.spkBytes q hq }
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hBkTb, Nat.zero_add, Nat.add_zero]
    exact ⟨hInv',
      nle_trans [primUnitStep cS maxB]
        (Nat.add_le_add hStTb (Nat.add_le_add hs6 (Nat.add_le_add_left (Nat.add_le_add hStEk
          (Nat.add_le_add hsSg2 (show _ ≤ 50 from Nat.le_of_ble_eq_true rfl))) 65)))
        (e1 := 10 + ((nv 0 + 80) + (65 + (8 + (nv 0 + 50))))) (e2 := 2 * nv 0 + 280),
      nle_trans [primUnitBulk cB maxB, maxB]
        (Nat.add_le_add hb6 (Nat.add_le_add (Nat.le_trans hBkEk (Nat.add_le_add_right hKp1 1))
          (Nat.add_le_add hbSg2 (show _ ≤ 40 from Nat.le_of_ble_eq_true rfl))))
        (e1 := nv 0 + ((nv 1 + 1) + (nv 0 + 40))) (e2 := 2 * nv 0 + nv 1 + 120),
      nle_trans [primUnitHeap cH maxB, maxB]
        (Nat.add_le_add hHpTb (Nat.add_le_add hh6 (Nat.add_le_add_left
          (Nat.add_le_add (Nat.le_trans hHpEk (Nat.add_le_add_right hKp1 8))
            (Nat.add_le_add hhSg2 (show _ ≤ 100 from Nat.le_of_ble_eq_true rfl))) 66)))
        (e1 := 10 + ((nv 0 + 80) + (66 + ((nv 1 + 8) + (nv 0 + 100))))) (e2 := 2 * nv 0 + nv 1 + 300)⟩
  cases hasTb with
  | false =>
    refine evalOk_peel_regs (n := 2) hA rfl ?_; intro eTb hATb
    exact hAfterTb eTb _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
      (mkReg hATb 0 rfl <| mkReg hATb 1 rfl <| mkReg hATb 2 rfl <| mkReg hATb 3 rfl <|
        mkReg hATb 6 rfl <| mkReg hATb 7 rfl <| mkReg hATb 8 rfl <| mkReg hATb 9 rfl <|
        mkReg hATb 12 rfl <| mkReg hATb 13 rfl <| .nil)
  | true =>
    refine evalOk_peel_regs (n := 2) hA rfl ?_; intro eTb hATb
    have hATb' := hATb.rebind 13 (.bool isTgt) (by
      rw [hATb.get 13 rfl]; dsimp only [isTgt, ShcrEvalBase.runBinOp]; simp only [Bool.true_and]
      cases h : (vs.hst.base.spkBundles.length == tbVal)
      · exact congrArg FVal.bool (decide_eq_false (Nat.ne_of_beq_eq_false h))
      · exact congrArg FVal.bool (decide_eq_true (Nat.eq_of_beq_eq_true h)))
    exact hAfterTb eTb _ rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
      (mkReg hATb' 0 rfl <| mkReg hATb' 1 rfl <| mkReg hATb' 2 rfl <| mkReg hATb' 3 rfl <|
        mkReg hATb' 6 rfl <| mkReg hATb' 7 rfl <| mkReg hATb' 8 rfl <| mkReg hATb' 9 rfl <|
        mkReg hATb' 12 rfl <| mkReg hATb' 13 rfl <| .nil)

theorem eval_handleGenSPKFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hFSB : p[idFindSpkByKey]? = some findSpkByKeyFn)
    (hFPB : p[idFindPrinById]? = some findPrinByIdFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel)
    (hasTb : Bool) (tbVal : Nat)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalOk oracleSem p fuel (handleGenSPKFn hasTb tbVal).body
      (mkCalleeEnv [shcrVMStateToFVal vs, .nat u.val, .nat j.val])
      (handleGenSPKSpec emitPrim hasTb tbVal vs u j)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q ≤ 4 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ 4 * primUnitStep cS maxB + 24 * mOn + 560 ∧
          c.bulk ≤ 4 * primUnitBulk cB maxB + 2 * maxB + 240 ∧
          c.heap ≤ 4 * primUnitHeap cH maxB + 28 * mOn + 2 * maxB + 640)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hf⟩
  have hf1 : 1 ≤ f := Nat.le_trans (Nat.le_add_left 1 mOn) hf
  have hfSpk : vs.hst.base.spkBundles.length ≤ f :=
    Nat.le_trans hSt.spkLen (Nat.le_trans (Nat.le_succ mOn) hf)
  have hfPrin : vs.hst.base.principals.length ≤ f :=
    Nat.le_trans hSt.prinLen (Nat.le_trans (Nat.le_succ mOn) hf)
  obtain ⟨eFS, cFS, hEvalFS, hRetFS, hStFS, hBkFS, hQFS, hHpFS⟩ :=
    eval_findSpkByKeyFn (oracleSem := oracleSem) (p := p) vs.hst.base.spkBundles u.val j.val hfSpk
  dsimp only [handleGenSPKFn, seqList]
  refine evalOk_peel_regs (n := 1) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  refine evalOk_seq_call_pure_regs (args := [3, 1, 2]) hFSB rfl hA1 rfl hEvalFS hRetFS ?_; intro _ hA2
  cases hFindS : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | some sEnt =>
    dsimp only [handleGenSPKSpec]; rw [hFindS]
    have hA2' := hA2.rebind 4 (optToFVal (fun e => spkEntryToFVal e.1 e.2) (some sEnt)) (by rw [hA2.get 4 rfl, hFindS])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_true_regs hA3 rfl rfl ?_
    refine evalOk_block_regs hA3 rfl rfl ?_; intro _ hA4
    refine ⟨hA4.get 0 rfl, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
      by simp only [fcost_add_q, hQFS, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFS, Nat.zero_add, Nat.add_zero]
    have hFS_s := Nat.le_trans hStFS (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spkLen) 10)
    have hFS_h := Nat.le_trans hHpFS (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spkLen) 12)
    exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
      nle_trans [primUnitStep cS maxB, mOn]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFS_s 5) (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl)) 1)
        (e1 := 1 + ((5 + (14 * nv 1 + 10)) + 20)) (e2 := 4 * nv 0 + 24 * nv 1 + 560),
      Nat.zero_le _,
      nle_trans [primUnitHeap cH maxB, mOn, maxB]
        (Nat.add_le_add hFS_h (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl))
        (e1 := (16 * nv 1 + 12) + 25) (e2 := 4 * nv 0 + 28 * nv 1 + 2 * nv 2 + 640)⟩
  | none =>
    dsimp only [handleGenSPKSpec]; rw [hFindS]
    have hA2' := hA2.rebind 4 (optToFVal (fun e : (Nat × Nat) × SpkBundleEntry => spkEntryToFVal e.1 e.2) none) (by rw [hA2.get 4 rfl, hFindS])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_false_regs hA3 rfl rfl ?_
    obtain ⟨eFP, cFP, hEvalFP, hRetFP, hStFP, hBkFP, hQFP, hHpFP⟩ :=
      eval_findPrinByIdFn (oracleSem := oracleSem) (p := p) vs.hst.base.principals u.val hfPrin
    refine evalOk_peel_regs (n := 1) hA3 rfl ?_; intro _ hA4
    refine evalOk_seq_call_pure_regs (args := [4, 1]) hFPB rfl hA4 rfl hEvalFP hRetFP ?_; intro _ hA5
    cases hFindP : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
    | none =>
      have hA5' := hA5.rebind 5 (optToFVal (fun e : Nat × PrincipalEntry => prinEntryToFVal e.1 e.2) none) (by rw [hA5.get 5 rfl, hFindP])
      refine evalOk_peel_regs (n := 3) hA5' rfl ?_; intro _ hA6
      refine evalOk_ifTrue_true_regs hA6 rfl rfl ?_
      refine evalOk_block_regs hA6 rfl rfl ?_; intro _ hA7
      refine ⟨hA7.get 0 rfl, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
        by simp only [fcost_add_q, hQFS, hQFP, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv => ?_⟩
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFS, hBkFP, Nat.zero_add, Nat.add_zero]
      have hFS_s := Nat.le_trans hStFS (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spkLen) 10)
      have hFP_s := Nat.le_trans hStFP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)
      have hFS_h := Nat.le_trans hHpFS (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spkLen) 12)
      have hFP_h := Nat.le_trans hHpFP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
      exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
        nle_trans [primUnitStep cS maxB, mOn]
          (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFS_s 5)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFP_s 4)
              (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl)) 1) 1) 3)) 1)
          (e1 := 1 + ((5 + (14 * nv 1 + 10)) + (3 + (1 + (1 + ((4 + (10 * nv 1 + 10)) + 20)))))) (e2 := 4 * nv 0 + 24 * nv 1 + 560),
        Nat.zero_le _,
        nle_trans [primUnitHeap cH maxB, mOn, maxB]
          (Nat.add_le_add hFS_h (Nat.add_le_add_left (Nat.add_le_add hFP_h (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl)) 6))
          (e1 := (16 * nv 1 + 12) + (6 + ((12 * nv 1 + 12) + 25))) (e2 := 4 * nv 0 + 28 * nv 1 + 2 * nv 2 + 640)⟩
    | some uPair =>
      have hMemU : uPair ∈ vs.hst.base.principals := List.mem_of_find?_eq_some hFindP
      have hA5' := hA5.rebind 5 (optToFVal (fun e => prinEntryToFVal e.1 e.2) (some uPair)) (by rw [hA5.get 5 rfl, hFindP])
      refine evalOk_peel_regs (n := 3) hA5' rfl ?_; intro _ hA6
      refine evalOk_ifTrue_false_regs hA6 rfl rfl ?_
      refine evalOk_peel_regs (n := 3) hA6 rfl ?_; intro _ hA7
      refine evalOk_seq_randBytes_regs hA7 fun spkSk hSpkSkLen e8 hA8 => ?_
      refine ShcrEvalBase.EvalOk.seq_step (eval_call_x25519Base hO hC hInst (fuel := f + 1) (Nat.succ_pos f) 9 8 e8 spkSk (hA8.get 8 rfl))
        (fun spkPk e9 c2 h => ?_)
      rcases h with ⟨he2, hSuppSpkPk, hqPk, hbdPk⟩
      subst he2
      have hA9 := hA8.update 9 (.bytes spkPk)
      refine evalOk_seq_randBytes_regs hA9 fun rSpk hR1Len e10 hA10 => ?_
      refine ShcrEvalBase.EvalOk.seq_step_pure (eval_call_encodeEC (oracleSem := oracleSem) hInst (fuel := f + 1) (Nat.succ_pos f)
        11 9 e10 spkPk (hA10.get 9 rfl))
        (fun ecPk e11 c4 h => ?_)
      rcases h with ⟨hEcEq, he4, hqEc, hStEc, hBkEc, hHpEc⟩
      subst hEcEq; subst he4
      have hA11 := hA10.update 11 (.bytes (encodeEC spkPk))
      refine ShcrEvalBase.EvalOk.seq_step (eval_call_sigSign hO hC hInst (fuel := f + 1) (Nat.succ_pos f) 12 6 11 10 _
        uPair.2.secIKA0 (encodeEC spkPk) rSpk (hA11.get 6 rfl) (hA11.get 11 rfl) (hA11.get 10 rfl))
        (fun spkSig e12 c5 h => ?_)
      rcases h with ⟨he5, _hSuppSg1, hqSg1, hbdSg1⟩
      subst he5
      have hA12 := hA11.update 12 (.bytes spkSig)
      refine (eval_handleGenSPK_tail hO hC hInst (f := f) hf1 hasTb tbVal vs hSt u j uPair.2 spkSk spkPk spkSig hFindS
        (mkReg hA12 0 rfl <| mkReg hA12 1 rfl <| mkReg hA12 2 rfl <| mkReg hA12 3 rfl <|
          mkReg hA12 6 rfl <| mkReg hA12 7 rfl <| mkReg hA12 8 rfl <| mkReg hA12 9 rfl <|
          mkReg hA12 12 rfl <| .nil)).conseq rfl
        (fun res eFin cFin h => ?_)
      rcases h with ⟨hRet0, hSt', hPF, hOpk, hNoOpk, hqTail, hbdTail⟩
      refine ⟨hRet0, hSt', hPF, hOpk, hNoOpk,
        by simp only [fcost_add_q, hQFS, hQFP, hqEc, Nat.zero_add, Nat.add_zero]
           exact Nat.add_le_add hqPk (Nat.add_le_add hqSg1 hqTail),
        fun {maxB} hSh hInv => ?_⟩
      have hB := hInv.maxBGe; have hUBytes := hInv.prinBytes uPair hMemU
      have hSpkPkLen : spkPk.length ≤ 2 ^ 14 :=
        shortAns_x25519Base_len (hSh (.x25519Base spkSk) spkPk hSuppSpkPk)
      have hSpkPkB : spkPk.length ≤ maxB := le_maxB_of_le_pow14 hB hSpkPkLen
      obtain ⟨hsPk, hbPk, hhPk⟩ := hbdPk hB (le_maxB_of_eq_32 hB hSpkSkLen)
      obtain ⟨hsSg1, hbSg1, hhSg1⟩ :=
        hbdSg1 hB hUBytes.1 (by rw [encodeEC_length]; exact Nat.add_le_add_right hSpkPkB 1) (le_maxB_of_eq_64 hB hR1Len)
      obtain ⟨hInv', hsTail, hbTail, hhTail⟩ :=
        hbdTail hSh hInv hUBytes.1 (le_maxB_of_eq_32 hB hSpkSkLen) hSpkPkB
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
        hBkFS, hBkFP, Nat.zero_add, Nat.add_zero]
      have hFS_s := Nat.le_trans hStFS (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spkLen) 10)
      have hFP_s := Nat.le_trans hStFP (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10)
      have hFS_h := Nat.le_trans hHpFS (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spkLen) 12)
      have hFP_h := Nat.le_trans hHpFP (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)
      have hTailS : _ ≤ 4 * primUnitStep cS maxB + 393 :=
        nle_trans [primUnitStep cS maxB]
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add hsPk (Nat.add_le_add_left (Nat.add_le_add hStEc (Nat.add_le_add hsSg1 hsTail)) 65)) 33) 3) 1) 3)
          (e1 := 3 + (1 + (3 + (33 + (nv 0 + (65 + (8 + (nv 0 + (2 * nv 0 + 280)))))))))
          (e2 := 4 * nv 0 + 393)
      have hTailH : _ ≤ 4 * primUnitHeap cH maxB + 2 * maxB + 408 :=
        nle_trans [primUnitHeap cH maxB, maxB]
          (Nat.add_le_add_left (Nat.add_le_add hhPk
            (Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans hHpEc (Nat.add_le_add_right hSpkPkB 8))
              (Nat.add_le_add hhSg1 hhTail)) 66)) 34)
          (e1 := 34 + (nv 0 + (66 + ((nv 1 + 8) + (nv 0 + (2 * nv 0 + nv 1 + 300))))))
          (e2 := 4 * nv 0 + 2 * nv 1 + 408)
      exact ⟨hInv',
        nle_trans [primUnitStep cS maxB, mOn]
          (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFS_s 5)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.add_le_add (Nat.add_le_add_left hFP_s 4) hTailS) 1) 1) 3)) 1)
          (e1 := 1 + ((5 + (14 * nv 1 + 10)) + (3 + (1 + (1 + ((4 + (10 * nv 1 + 10)) + (4 * nv 0 + 393)))))))
          (e2 := 4 * nv 0 + 24 * nv 1 + 560),
        nle_trans [primUnitBulk cB maxB, maxB]
          (Nat.add_le_add hbPk (Nat.add_le_add (Nat.le_trans hBkEc (Nat.add_le_add_right hSpkPkB 1)) (Nat.add_le_add hbSg1 hbTail)))
          (e1 := nv 0 + ((nv 1 + 1) + (nv 0 + (2 * nv 0 + nv 1 + 120))))
          (e2 := 4 * nv 0 + 2 * nv 1 + 240),
        nle_trans [primUnitHeap cH maxB, mOn, maxB]
          (Nat.add_le_add hFS_h (Nat.add_le_add_left (Nat.add_le_add hFP_h (Nat.add_le_add_left hTailH 6)) 6))
          (e1 := (16 * nv 1 + 12) + (6 + ((12 * nv 1 + 12) + (6 + (4 * nv 0 + 2 * nv 2 + 408)))))
          (e2 := 4 * nv 0 + 28 * nv 1 + 2 * nv 2 + 640)⟩
theorem evalDistEq_handleGenSPKSpec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (tb? : Option Nat) (b : QueryBudget) (hM : mOn ≤ b.q_total)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst) (hTb : hst.targetBIdx? = tb?)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleGenSPKSpec primQueryOp (effHasTb tb? b) (effTbVal tb? b) vs u j))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.genSPK u j)).run hst)) := by
  subst hTb
  have hSpkEq : vs.hst.base.spkBundles = hst.base.spkBundles := by rw [hEq]; rfl
  have hPrinEq : vs.hst.base.principals = hst.base.principals := by rw [hEq]; rfl
  have hTgtPkEq : vs.hst.targetPk = hst.targetPk := by rw [hEq]; rfl
  have hTgtSkEq : vs.hst.targetSk = hst.targetSk := by rw [hEq]; rfl
  have hLenLe : hst.base.spkBundles.length ≤ b.q_total := by
    rw [← hSpkEq]; exact Nat.le_trans hSt.spkLen hM
  have hClamp : (effHasTb hst.targetBIdx? b && (vs.hst.base.spkBundles.length == effTbVal hst.targetBIdx? b)) =
      (match hst.targetBIdx? with | none => false | some spkOrd => hst.base.spkBundles.length == spkOrd) := by
    rw [hSpkEq]
    cases hst.targetBIdx? with
    | none => rfl
    | some spkOrd =>
      simp only [effHasTb, effTbVal]
      by_cases hLe : spkOrd ≤ b.q_total
      · simp [hLe]
      · simp only [hLe, decide_false, Bool.false_and]
        exact (beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hLenLe (Nat.gt_of_not_le hLe)))).symm
  have hAnySpk : (hst.base.spkBundles.any fun e => e.1 == (u.val, j.val)) =
      (vs.hst.base.spkBundles.find? fun e => e.1 == (u.val, j.val)).isSome := by
    rw [hSpkEq, list_find?_isSome_eq_any]
  have hRun : (pqxdhKeyIndShCrActivePrimImpl1Key true S (.genSPK u j)).run hst =
      if (effHasTb hst.targetBIdx? b && (vs.hst.base.spkBundles.length == effTbVal hst.targetBIdx? b)) then
        (genSpkTargetKeyIndPrim S u j).run hst
      else (liftShCrBasePrim (pqxdhKeyIndImplPrim true S (.genSPK u j))).run hst := by
    rw [hClamp]
    dsimp only [pqxdhKeyIndShCrActivePrimImpl1Key, runKeyIndShCrActiveGenSPKPrim, StateT.run]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hst.targetBIdx? <;> simp
  rw [hRun]; dsimp only [handleGenSPKSpec]
  cases hTgt : (effHasTb hst.targetBIdx? b && (vs.hst.base.spkBundles.length == effTbVal hst.targetBIdx? b)) with
  | true =>
    simp only [↓reduceIte, genSpkTargetKeyIndPrim, StateT.run, hAnySpk, ← hPrinEq]
    cases hFindS : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
    | some _ => simp [hEq]
    | none =>
      cases hFindP : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
      | none => simp [hEq]
      | some uPair =>
        have hSign : uPair.2.secIKAsign = uPair.2.secIKA0 :=
          (hSt.oneKey uPair (List.mem_of_find?_eq_some hFindP)).1
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSign, hTgtPkEq, hTgtSkEq,
          simulateQ_bind, simulateQ_pure, pure_bind, map_bind, map_pure,
          simulateQ_primBaseImpl_embedUnif, simulateQ_primQueryOp_x25519Base,
          simulateQ_primQ_x25519Base, simulateQ_primQueryOp_sigSign, simulateQ_primQ_sigSign]
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_32 P) (fun spkSk => ?_)
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_64 P) (fun rSpk => ?_)
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_64 P) (fun rPq => ?_)
        simp [hEq, stripProvHst]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, liftShCrBasePrim_run, pqxdhKeyIndImplPrim,
      StateT.run_bind, stateT_run_get, get, getThe, MonadStateOf.get, set, MonadStateOf.set,
      liftM, monadLift, MonadLift.monadLift, pure_bind, hAnySpk, ← hPrinEq]
    cases hFindS : vs.hst.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
    | some _ => simp [hEq]
    | none =>
      cases hFindP : vs.hst.base.principals.find? (fun e => e.1 == u.val) with
      | none => simp [hEq]
      | some uPair =>
        have hSign : uPair.2.secIKAsign = uPair.2.secIKA0 :=
          (hSt.oneKey uPair (List.mem_of_find?_eq_some hFindP)).1
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSign,
          StateT.run_bind, stateT_run_lift, stateT_run_set, stateT_run_pure,
          simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc, map_bind, map_pure,
          simulateQ_primBaseImpl_embedUnif, simulateQ_primQueryOp_x25519Base,
          simulateQ_primQ_x25519Base, simulateQ_primQueryOp_sigSign, simulateQ_primQ_sigSign]
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_32 P) (fun spkSk => ?_)
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_64 P) (fun rSpk => ?_)
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleKemKeyGenSpec P) (fun kp => ?_)
        refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_64 P) (fun rPq => ?_)
        simp [hEq, stripProvHst]

/-! ## 4. `handleGenOPKFn` (fn 58) -/

/-- Pure `OracleComp` specification for `handleGenOPKFn` (fn 58). -/
@[expose] def handleGenOPKSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) :=
  match vs.hst.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
  | some _ => pure (.noneResp, vs.hst)
  | none =>
    sampleBytes 32 >>= fun opkSk =>
    emitPrim (.x25519Base opkSk) >>= fun opkPk =>
    let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
    let hst' : KeyIndShCrState S :=
      { vs.hst with base :=
          { vs.hst.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.hst.base.opkEntries } }
    pure (.pkResp opkPk, hst')

theorem eval_handleGenOPKFn {ι : Type} {W : OracleSpec ι}
    {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
    {oracleSem : OracleHandler W}
    {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost} {cS cB cH : Nat}
    (hO : HandlesPrimOracle emitPrim oracleSem qCost) (hC : PrimCostBounded qCost cS cB cH)
    {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hFOB : p[idFindOpkByKey]? = some findOpkByKeyFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 1 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    EvalOk oracleSem p fuel handleGenOPKFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .nat u.val, .nat j.val, .nat o.val])
      (handleGenOPKSpec emitPrim vs u j o)
      (fun res e' c =>
        let vs' : ShcrVMState S := { vs with hst := res.2 }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (PausedFresh vs → PausedFresh vs') ∧
        vs'.hst.base.usedRecvOPK = vs.hst.base.usedRecvOPK ∧
        vs'.hst.base.usedRecvNoOPK = vs.hst.base.usedRecvNoOPK ∧
        c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ primUnitStep cS maxB + 18 * mOn + 100 ∧
          c.bulk ≤ primUnitBulk cB maxB + 64 ∧
          c.heap ≤ primUnitHeap cH maxB + 20 * mOn + 120)) := by
  rcases fuel_succ_of_add_le hFuel with ⟨f, rfl, hf⟩
  have hfOpk : vs.hst.base.opkEntries.length ≤ f := Nat.le_trans hSt.opkLen hf
  obtain ⟨eFO, cFO, hEvalFO, hRetFO, hStFO, hBkFO, hQFO, hHpFO⟩ :=
    eval_findOpkByKeyFn (oracleSem := oracleSem) (p := p)
      vs.hst.base.opkEntries u.val j.val o.val hfOpk
  dsimp only [handleGenOPKFn, seqList]
  refine evalOk_peel_regs (n := 1) (envAgrees_mkCalleeEnv _) rfl ?_; intro _ hA1
  refine evalOk_seq_call_pure_regs (args := [4, 1, 2, 3]) hFOB rfl hA1 rfl hEvalFO hRetFO ?_; intro _ hA2
  cases hFind : vs.hst.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
  | some oEnt =>
    dsimp only [handleGenOPKSpec]; rw [hFind]
    have hA2' := hA2.rebind 5 (optToFVal (fun e => opkEntryToFVal e.1 e.2) (some oEnt)) (by rw [hA2.get 5 rfl, hFind])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_true_regs hA3 rfl rfl ?_
    refine evalOk_block_regs hA3 rfl rfl ?_; intro _ hA4
    refine ⟨hA4.get 0 rfl, hSt.mono (Nat.le_succ _) (le_refl _), id, rfl, rfl,
      by simp only [fcost_add_q, hQFO, Nat.zero_add]; exact Nat.zero_le _, fun {maxB} _ hInv => ?_⟩
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFO, Nat.zero_add, Nat.add_zero]
    have hFO_s := Nat.le_trans hStFO (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hSt.opkLen) 10)
    have hFO_h := Nat.le_trans hHpFO (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hSt.opkLen) 12)
    exact ⟨hInv.mono (Nat.le_succ _) (le_refl _),
      nle_trans [primUnitStep cS maxB, mOn]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFO_s 6) (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl)) 1)
        (e1 := 1 + ((6 + (18 * nv 1 + 10)) + 20)) (e2 := nv 0 + 18 * nv 1 + 100),
      Nat.zero_le _,
      nle_trans [primUnitHeap cH maxB, mOn]
        (Nat.add_le_add hFO_h (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl))
        (e1 := (20 * nv 1 + 12) + 25) (e2 := nv 0 + 20 * nv 1 + 120)⟩
  | none =>
    dsimp only [handleGenOPKSpec]; rw [hFind]
    have hA2' := hA2.rebind 5 (optToFVal (fun e : (Nat × Nat × Nat) × OpkEntry => opkEntryToFVal e.1 e.2) none) (by rw [hA2.get 5 rfl, hFind])
    refine evalOk_peel_regs (n := 3) hA2' rfl ?_; intro _ hA3
    refine evalOk_ifTrue_false_regs hA3 rfl rfl ?_
    dsimp only [seqList]
    refine evalOk_seq_randBytes_regs hA3 fun opkSk hSkLen e4 hA4 => ?_
    refine ShcrEvalBase.EvalOk.seq_step (eval_call_x25519Base hO hC hInst (fuel := f + 1) (Nat.succ_pos f) 6 5 e4 opkSk (hA4.get 5 rfl))
      (fun opkPk e5 c2 h => ?_)
    rcases h with ⟨he2, hSuppPk, hq2, hbd2⟩
    subst he2
    have hA5 := hA4.update 6 (.bytes opkPk)
    refine evalOk_block_regs hA5 rfl rfl ?_; intro _ hA6
    let oEntry : OpkEntry := OpkEntry.mk opkSk opkPk false
    let vs' : ShcrVMState S :=
      { vs with hst := { vs.hst with base :=
          { vs.hst.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.hst.base.opkEntries } } }
    have hNotMem : (u.val, j.val, o.val) ∉ vs.hst.base.opkEntries.map Prod.fst :=
      not_mem_map_fst_of_find?_none hFind
    have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      { hSt.mono (Nat.le_succ _) (le_refl _) with
        opkKeys := ⟨List.nodup_cons.mpr ⟨hNotMem, hSt.opkKeys.1⟩, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨u.isLt, j.isLt, o.isLt⟩
          · exact hSt.opkKeys.2 q hq⟩
        opkLen := Nat.succ_le_succ hSt.opkLen }
    refine ⟨hA6.get 0 rfl, hSt', id, rfl, rfl,
      by simpa only [fcost_add_q, hQFO, Nat.zero_add, Nat.add_zero] using hq2, fun {maxB} hSh hInv => ?_⟩
    have hB := hInv.maxBGe
    have hPkLen : opkPk.length ≤ 2 ^ 14 :=
      shortAns_x25519Base_len (hSh (.x25519Base opkSk) opkPk hSuppPk)
    obtain ⟨hs2, hb2, hh2⟩ := hbd2 hB (le_maxB_of_eq_32 hB hSkLen)
    have hInv' : ShcrVMInv S (mOn + 1) mOff maxB vs' :=
      { hInv.mono (Nat.le_succ _) (le_refl _) with
        opkKeys := hSt'.opkKeys, opkLen := hSt'.opkLen
        opkBytes := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · dsimp only [oEntry]; exact ⟨le_maxB_of_eq_32 hB hSkLen, le_maxB_of_le_pow14 hB hPkLen⟩
          · exact hInv.opkBytes q hq }
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, hBkFO, Nat.zero_add, Nat.add_zero]
    have hFO_s := Nat.le_trans hStFO (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hSt.opkLen) 10)
    have hFO_h := Nat.le_trans hHpFO (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hSt.opkLen) 12)
    exact ⟨hInv',
      nle_trans [primUnitStep cS maxB, mOn]
        (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFO_s 6)
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs2 (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl)) 33) 1) 3)) 1)
        (e1 := 1 + ((6 + (18 * nv 1 + 10)) + (3 + (1 + (33 + (nv 0 + 25)))))) (e2 := nv 0 + 18 * nv 1 + 100),
      Nat.add_le_add hb2 (Nat.le_of_ble_eq_true rfl),
      nle_trans [primUnitHeap cH maxB, mOn]
        (Nat.add_le_add hFO_h (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh2 (show _ ≤ 40 from Nat.le_of_ble_eq_true rfl)) 34) 6))
        (e1 := (20 * nv 1 + 12) + (6 + (34 + (nv 0 + 40)))) (e2 := nv 0 + 20 * nv 1 + 120)⟩
theorem evalDistEq_handleGenOPKSpec {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (handleGenOPKSpec primQueryOp vs u j o))
      (Prod.map id stripProvHst <$>
        simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S (.genOPK u j o)).run hst)) := by
  have hOpkEq : vs.hst.base.opkEntries = hst.base.opkEntries := by rw [hEq]; rfl
  have hAny : (hst.base.opkEntries.any fun e => e.1 == (u.val, j.val, o.val)) =
      (vs.hst.base.opkEntries.find? fun e => e.1 == (u.val, j.val, o.val)).isSome := by
    rw [hOpkEq, list_find?_isSome_eq_any]
  simp only [handleGenOPKSpec, pqxdhKeyIndShCrActivePrimImpl1Key, pqxdhKeyIndShCrPrimImpl,
    liftShCrBasePrim_run, pqxdhKeyIndImplPrim, StateT.run_bind, stateT_run_get, get, getThe,
    MonadStateOf.get, set, MonadStateOf.set, liftM, monadLift, MonadLift.monadLift,
    pure_bind, hAny]
  cases hFind : vs.hst.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
  | some _ => simp [hEq]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, 
      stateT_run_lift, stateT_run_set, stateT_run_pure, simulateQ_bind, simulateQ_pure,
      map_bind, map_pure, pure_bind, bind_assoc, simulateQ_primBaseImpl_embedUnif,
      simulateQ_primQueryOp_x25519Base, simulateQ_primQ_x25519Base]
    refine EvalDistEq.bind_congr (evalDistEq_simulateQ_sampleBytes_32 P) (fun opkSk => ?_)
    simp [hEq, stripProvHst]

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKeyHandlersEval
