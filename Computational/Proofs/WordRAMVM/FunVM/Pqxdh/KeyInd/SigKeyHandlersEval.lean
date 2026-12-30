/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval

/-!
# FunVM KeyInd `Sig` Key-Management Handlers Evaluation (`InitPrin`, `CorruptIK`, `GenOPK`)

Symbolic evaluation (`EvalOk`) and invariant preservation (`SigVMStructInv` / `SigVMInv`
with `mOn → mOn + 1`) for `sigHandleInitPrinFn`, `sigHandleCorruptIKFn`, and `sigHandleGenOPKFn`.
(`sigHandleGenSPKFn` lives in sibling module `SigGenSpkEval`.)
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval

public section

open _root_.SignalPqxdh (Bytes KeyIndResponse OpkEntry PrimQuery PrincipalEntry
  QueryBudget Setup SigQuery DdhQuery primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal
  OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idPrimX25519Base optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idFindOpkByKey
  keyIndRespToFVal mkRespNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  evalFStmt_of_evalPureBlock evalPureBlock opkEntryToFVal prinEntryToFVal shortAns_x25519Base_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  eval_findOpkByKeyFn eval_findPrinByIdFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort primUnitBulk
  primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (effTargetOrd idSigFindPrinById
  idSigMapCorruptPrin sigFProg sigHandleCorruptIKFn sigHandleGenOPKFn sigHandleInitPrinFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (SigVMInv SigVMState
  SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel le_maxB_of_le_2pow14
  le_maxB_of_le_32 linLe_sound ls lv nat_le_ble sigFProg_get_findOpkByKey sigFProg_get_findPrinById
  sigFProg_get_mapCorruptPrin sigFProg_get_revList sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_sigMapCorruptPrinFn
  fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (evalOk_seq_k)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_x25519Base_sig)

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-! ## Shared Helpers -/

theorem not_mem_map_fst_of_find?_none {κ α : Type} [BEq κ] [LawfulBEq κ]
    {xs : List (κ × α)} {k : κ} (h : xs.find? (fun e => e.1 == k) = none) :
    k ∉ xs.map Prod.fst := by
  intro hMem
  rcases List.mem_map.mp hMem with ⟨e, heMem, heEq⟩
  have hF := List.find?_eq_none.mp h e heMem
  simp [heEq] at hF

theorem eval_mkRespNone_pure {S : Setup} {env : FEnv} {d1 d2 : Nat} {vs : SigVMState S}
    (h0 : env 0 = sigVMStateToFVal vs) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    ∃ e' c, evalPureBlock (mkRespNone 0 0 d1 d2) env = some (e', c) ∧
      e' 0 = .tuple [sigVMStateToFVal vs, keyIndRespToFVal .noneResp] ∧
      c.q = 0 ∧ c.steps = 5 ∧ c.bulk = 0 ∧ c.heap = 8 := by
  simp only [evalPureBlock, mkRespNone, seqList, FunVM.Syntax.evalPureAtom, Function.update,
    h0, hd1.symm, hd2.symm, dite_false, dite_true, List.map]
  exact ⟨_, _, rfl, by simp [keyIndRespToFVal], rfl, rfl, rfl, rfl⟩

theorem evalOk_of_pureBlock {p : FProg} {fuel : Nat} {s : FStmt} {env e' : FEnv} {c : FCost}
    {α : Type} {a : α} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hB : evalPureBlock s env = some (e', c)) (hComp : comp = pure a) (hPost : post a e' c) :
    EvalOk oracleSem p fuel s env comp post :=
  (EvalOk.of_evalFStmt_pure (evalFStmt_of_evalPureBlock fuel hB) (a := a)
    (post := fun r e c' => r = a ∧ e = e' ∧ c' = c) ⟨rfl, rfl, rfl⟩).conseq hComp.symm
    fun _ _ _ ⟨hr, he, hc⟩ => hr ▸ he ▸ hc ▸ hPost

/-! ## 1. `sigHandleInitPrinFn` -/

@[expose] def sigHandleInitPrinSpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (targetOrdEff : Nat) (vs : SigVMState S) (u : Fin S.N_id) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := do
  if (vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val)).isSome then
    return (vs, .noneResp)
  let secRaw ← sampleBytes 32
  let ikAPkRaw ← emitPrim (.x25519Base secRaw)
  let isTarget : Bool := vs.st.inner.fg.base.principals.length == targetOrdEff
  let sec := if isTarget then [] else secRaw
  let pk := if isTarget then vs.st.inner.targetPk else ikAPkRaw
  let tp' := if isTarget then some u.val else vs.st.resolvedPrin?
  let entry : PrincipalEntry := {
    secIKA0 := sec, ikAPk := pk, secIKAsign := sec, ikSignPk := pk, corrupted := false }
  let base' := { vs.st.inner.fg.base with
    principals := (u.val, entry) :: vs.st.inner.fg.base.principals }
  let vs' : SigVMState S := { vs with
    st := { resolvedPrin? := tp'
            inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
  return (vs', .initPrinResp pk pk)

private theorem sigInitPrin_struct_cons {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (u : Fin S.N_id)
    (hNone : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) = none)
    (isTarget : Bool) (sec pk : Bytes) :
    let entry : PrincipalEntry := {
      secIKA0 := sec, ikAPk := pk, secIKAsign := sec, ikSignPk := pk, corrupted := false }
    let base' := { vs.st.inner.fg.base with
      principals := (u.val, entry) :: vs.st.inner.fg.base.principals }
    let vs' : SigVMState S := { vs with
      st := { resolvedPrin? := if isTarget then some u.val else vs.st.resolvedPrin?
              inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    prin_nodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_find?_none hNone, hSt.prin_nodup⟩
    prin_lt := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ u.isLt) (hSt.prin_lt e)
    prin_len_on := Nat.succ_le_succ hSt.prin_len_on
    prin_sig_eq := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl⟩) (hSt.prin_sig_eq e)
    resolved_lt := fun v hv => by cases isTarget; exact hSt.resolved_lt v hv; cases hv; exact u.isLt }

theorem eval_sigHandleInitPrinFn {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (u : Fin S.N_id) :
    EvalOk oracleSem (sigFProg tO S b) fuel (sigHandleInitPrinFn (effTargetOrd tO b)).body
      (mkCalleeEnv [sigVMStateToFVal vs, .nat u.val])
      (sigHandleInitPrinSpec emitPrim (effTargetOrd tO b) vs u)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 10 * mOn + primUnitStep cS maxB + 100 ∧
          c.bulk ≤ primUnitBulk cB maxB + 64 ∧
          c.heap ≤ 12 * mOn + primUnitHeap cH maxB + 180)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuelPrin : vs.st.inner.fg.base.principals.length ≤ fuel' :=
    Nat.le_trans hSt.prin_len_on (Nat.le_trans (Nat.le_succ mOn) (Nat.le_of_succ_le_succ hFuel))
  dsimp only [sigHandleInitPrinFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .nat u.val]) rfl fun e1 hA1 => ?_
  obtain ⟨eF, cF, hFBody, hF0, hFSteps, hFBulk, hFQ, hFHeap⟩ :=
    eval_findPrinByIdFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.principals u.val hFuelPrin
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findPrinById tO S b) rfl
    (by simp only [List.map, hA1.get 2 rfl, hA1.get 1 rfl]; exact hFBody)) ?_
  have hFStepsM : cF.steps ≤ 10 * mOn + 10 := Nat.le_trans hFSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prin_len_on) 10)
  have hFHeapM : cF.heap ≤ 12 * mOn + 12 := Nat.le_trans hFHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prin_len_on) 12)
  cases hFind : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
  | some p =>
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF 0)).rebind 3 (.tagged 1 (prinEntryToFVal p.1 p.2)) (by rw [Function.update_self, hF0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 6 rfl) (evalOk_block hA3 rfl (by dsimp only [sigHandleInitPrinSpec]; rw [hFind]; rfl) fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hFQ, hFBulk, Nat.zero_add, Nat.add_zero]
        exact ⟨hA4.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), Nat.zero_le 1,
          fun _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hFStepsM 4) 9) 1)
              (linLe_sound [mOn, primUnitStep cS _] (1 + (4 + (ls 10 0 + 10) + 9)) (ls 10 0 + lv 1 + 100) rfl),
            Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add_right hFHeapM 14)
              (linLe_sound [mOn, primUnitHeap cH _] (ls 12 0 + 12 + 14) (ls 12 0 + lv 1 + 180) rfl)⟩⟩)
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF 0)).rebind 3 (.tagged 0 .unit) (by rw [Function.update_self, hF0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 6 rfl) ?_
    dsimp only [sigHandleInitPrinSpec]; rw [hFind]; dsimp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
    refine evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
        bs.length = 32 ∧ e = Function.update e3 7 (.bytes bs) ∧ c = { steps := 33, heap := 34 })
        (fun _ hLen => ⟨hLen, rfl, rfl⟩)) fun secRaw e4 c4 ⟨hSecLen, he4Eq, hc4Eq⟩ => ?_
    subst he4Eq hc4Eq; have hA4 := hA3.update 7 (.bytes secRaw)
    refine evalOk_seq_k (eval_call_x25519Base_sig hO hC tO S b 8 7 _ secRaw (hA4.get 7 rfl))
      fun ikAPkRaw e5 c5 ⟨he5Eq, hPkMem, hc5q, hc5Cost⟩ => ?_
    subst he5Eq; have hA5 := hA4.update 8 (.bytes ikAPkRaw)
    let isTarget := vs.st.inner.fg.base.principals.length == effTargetOrd tO b
    let sec := if isTarget then [] else secRaw
    let pk := if isTarget then vs.st.inner.targetPk else ikAPkRaw
    let tp' := if isTarget then some u.val else vs.st.resolvedPrin?
    let entry : PrincipalEntry := { secIKA0 := sec, ikAPk := pk, secIKAsign := sec, ikSignPk := pk, corrupted := false }
    let base' := { vs.st.inner.fg.base with principals := (u.val, entry) :: vs.st.inner.fg.base.principals }
    let vs' : SigVMState S := { vs with st := { resolvedPrin? := tp', inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    have hSt' := sigInitPrin_struct_cons vs hSt u hFind isTarget sec pk
    cases hT : isTarget with
    | false =>
      refine evalOk_peel (n := 3) hA5 rfl fun e5a hA5a =>
        evalOk_block (hA5a.rebind 11 (.bool false) (by rw [hA5a.get 11 rfl]; dsimp only [SigEvalBase.runBinOp]; exact congrArg FVal.bool hT)) rfl rfl fun e6 hA6 => by
          have he60 : e6 0 = .tuple [sigVMStateToFVal vs', keyIndRespToFVal (.initPrinResp pk pk)] := by
            rw [hA6.get 0 rfl]; dsimp only [sigVMStateToFVal, vs', base', entry, tp', pk, sec, List.set]; rw [hT]; rfl
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
            hFQ, hFBulk, Nat.zero_add, Nat.add_zero, List.length_set, List.length_cons, List.length_nil]
          refine ⟨he60, trivial, trivial, hSt', hc5q, fun {maxB} hShort hMax hInv => by
            have hSecLe := le_maxB_of_le_32 (Nat.le_of_eq hSecLen) hMax
            have hPkRawLe := le_maxB_of_le_2pow14 (shortAns_x25519Base_len (hShort _ _ hPkMem)) hMax
            have hSecF : sec.length ≤ maxB := by dsimp only [sec]; rw [hT]; exact hSecLe
            have hPkF : pk.length ≤ maxB := by dsimp only [pk]; rw [hT]; exact hPkRawLe
            obtain ⟨hc5s, hc5b, hc5h⟩ := hc5Cost hMax hSecLe
            exact ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
              (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hSecF, hPkF⟩) (hInv.prin_bytes e))
              hInv.spk_bytes hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes
              hInv.targetPk_le hInv.forgery_bytes, ⟨hPkF, hPkF⟩,
              Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFStepsM 4)
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hc5s (nat_le_ble rfl : _ ≤ 30)) 33) 1) 3)) 1)
                (linLe_sound [mOn, primUnitStep cS maxB] (1 + (4 + (ls 10 0 + 10) + (3 + (1 + (33 + (lv 1 + 30)))))) (ls 10 0 + lv 1 + 100) rfl),
              Nat.add_le_add hc5b (nat_le_ble rfl),
              Nat.le_trans (Nat.add_le_add hFHeapM (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hc5h (nat_le_ble rfl : _ ≤ 120)) 34) 6))
                (linLe_sound [mOn, primUnitHeap cH maxB] (ls 12 0 + 12 + (6 + (34 + (lv 1 + 120)))) (ls 12 0 + lv 1 + 180) rfl)⟩⟩
    | true =>
      refine evalOk_peel (n := 3) hA5 rfl fun e5a hA5a =>
        evalOk_block (hA5a.rebind 11 (.bool true) (by rw [hA5a.get 11 rfl]; dsimp only [SigEvalBase.runBinOp]; exact congrArg FVal.bool hT)) rfl rfl fun e6 hA6 => by
          have he60 : e6 0 = .tuple [sigVMStateToFVal vs', keyIndRespToFVal (.initPrinResp pk pk)] := by
            rw [hA6.get 0 rfl]; dsimp only [sigVMStateToFVal, vs', base', entry, tp', pk, sec, List.set]; rw [hT]; rfl
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
            hFQ, hFBulk, Nat.zero_add, Nat.add_zero, List.length_set, List.length_cons, List.length_nil]
          refine ⟨he60, trivial, trivial, hSt', hc5q, fun {maxB} hShort hMax hInv => by
            have hSecLe := le_maxB_of_le_32 (Nat.le_of_eq hSecLen) hMax
            have hSecF : sec.length ≤ maxB := by dsimp only [sec]; rw [hT]; exact Nat.zero_le _
            have hPkF : pk.length ≤ maxB := by dsimp only [pk]; rw [hT]; exact hInv.targetPk_le
            obtain ⟨hc5s, hc5b, hc5h⟩ := hc5Cost hMax hSecLe
            exact ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
              (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hSecF, hPkF⟩) (hInv.prin_bytes e))
              hInv.spk_bytes hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes
              hInv.targetPk_le hInv.forgery_bytes, ⟨hPkF, hPkF⟩,
              Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFStepsM 4)
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hc5s (nat_le_ble rfl : _ ≤ 30)) 33) 1) 3)) 1)
                (linLe_sound [mOn, primUnitStep cS maxB] (1 + (4 + (ls 10 0 + 10) + (3 + (1 + (33 + (lv 1 + 30)))))) (ls 10 0 + lv 1 + 100) rfl),
              Nat.add_le_add hc5b (nat_le_ble rfl),
              Nat.le_trans (Nat.add_le_add hFHeapM (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hc5h (nat_le_ble rfl : _ ≤ 120)) 34) 6))
                (linLe_sound [mOn, primUnitHeap cH maxB] (ls 12 0 + 12 + (6 + (34 + (lv 1 + 120)))) (ls 12 0 + lv 1 + 180) rfl)⟩⟩

/-! ## 2. `sigHandleCorruptIKFn` -/

@[expose] def sigHandleCorruptIKSpec {S : Setup} (vs : SigVMState S) (u : Fin S.N_id) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  match vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
  | none => pure (vs, .noneResp)
  | some (_, entry) =>
    let ps' := vs.st.inner.fg.base.principals.map fun e =>
      if e.1 == u.val then (e.1, { e.2 with corrupted := true }) else e
    let base' := { vs.st.inner.fg.base with principals := ps' }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    pure (vs', .corrResp entry.secIKA0 entry.secIKAsign)

private theorem map_corrupt_fst_eq (ps : List (Nat × PrincipalEntry)) (u : Nat) :
    (ps.map fun e => if e.1 == u then (e.1, { e.2 with corrupted := true }) else e).map Prod.fst =
      ps.map Prod.fst := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro e _
  dsimp only [Function.comp]
  split <;> rfl

private theorem sigCorruptIK_struct {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (u : Nat) :
    let ps' := vs.st.inner.fg.base.principals.map fun e =>
      if e.1 == u then (e.1, { e.2 with corrupted := true }) else e
    let base' := { vs.st.inner.fg.base with principals := ps' }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    prin_nodup := by rw [map_corrupt_fst_eq]; exact hSt.prin_nodup
    prin_lt := fun e he => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; split <;> exact hSt.prin_lt e0 he0
    prin_len_on := by rw [List.length_map]; exact Nat.le_succ_of_le hSt.prin_len_on
    prin_sig_eq := fun e he => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; split <;> exact hSt.prin_sig_eq e0 he0 }

theorem eval_sigHandleCorruptIKFn {S : Setup}
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (u : Fin S.N_id) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleCorruptIKFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .nat u.val])
      (sigHandleCorruptIKSpec (W := W) vs u)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q = 0 ∧
        c.steps ≤ 34 * mOn + 60 ∧
        c.bulk ≤ 5 * mOn + 24 ∧
        c.heap ≤ 40 * mOn + 64 ∧
        (∀ {maxB : Nat}, SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuelMap : vs.st.inner.fg.base.principals.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.succ_le_succ hSt.prin_len_on) (Nat.le_of_succ_le_succ hFuel)
  dsimp only [sigHandleCorruptIKFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .nat u.val]) rfl fun e1 hA1 => ?_
  obtain ⟨eF, cF, hFBody, hF0, hFSteps, hFBulk, hFQ, hFHeap⟩ :=
    eval_findPrinByIdFn (oracleSem := oracleSem) (p := sigFProg tO S b)
      vs.st.inner.fg.base.principals u.val (Nat.le_trans (Nat.le_succ _) hFuelMap)
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findPrinById tO S b) rfl
    (by simp only [List.map, hA1.get 2 rfl, hA1.get 1 rfl]; exact hFBody)) ?_
  have hFStepsM : cF.steps ≤ 10 * mOn + 10 := Nat.le_trans hFSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prin_len_on) 10)
  have hFHeapM : cF.heap ≤ 12 * mOn + 12 := Nat.le_trans hFHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prin_len_on) 12)
  cases hFind : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF 0)).rebind 3 (.tagged 0 .unit) (by rw [Function.update_self, hF0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 6 rfl) (evalOk_block hA3 rfl (by dsimp only [sigHandleCorruptIKSpec]; rw [hFind]) fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hFQ, hFBulk, Nat.zero_add, Nat.add_zero]
        exact ⟨hA4.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hFStepsM 4) 9) 1)
            (linLe_sound [mOn] (1 + (4 + (ls 10 0 + 10) + 9)) (ls 34 0 + 60) rfl),
          Nat.zero_le _,
          Nat.le_trans (Nat.add_le_add_right hFHeapM 14) (linLe_sound [mOn] (ls 12 0 + 12 + 14) (ls 40 0 + 64) rfl),
          fun hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩⟩)
  | some p =>
    rcases p with ⟨uid, entry⟩
    have hMemP : (uid, entry) ∈ vs.st.inner.fg.base.principals := List.mem_of_find?_eq_some hFind
    have hSigEq : entry.secIKAsign = entry.secIKA0 := (hSt.prin_sig_eq _ hMemP).1
    refine evalOk_peel (n := 3) ((hA1.update 3 (eF 0)).rebind 3 (.tagged 1 (prinEntryToFVal uid entry)) (by rw [Function.update_self, hF0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 6 rfl) (evalOk_peel (n := 2) hA3 rfl fun e4 hA4 => ?_)
    obtain ⟨eM, cM, hMBody, hM0, hMQ, hMBulk, hMSteps, hMHeap⟩ :=
      eval_sigMapCorruptPrinFn (oracleSem := oracleSem) (sigFProg_get_revList tO S b)
        vs.st.inner.fg.base.principals u.val hFuelMap
    refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_mapCorruptPrin tO S b) rfl
      (by simp only [List.map, hA4.get 2 rfl, hA4.get 1 rfl]; exact hMBody)) ?_
    let ps' := vs.st.inner.fg.base.principals.map fun e => if e.1 == u.val then (e.1, { e.2 with corrupted := true }) else e
    let base' := { vs.st.inner.fg.base with principals := ps' }
    let vs' : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    have hSt' := sigCorruptIK_struct vs hSt u.val
    refine evalOk_block ((hA4.update 2 (eM 0)).rebind 2 (.list (ps'.map fun e => prinEntryToFVal e.1 e.2)) (by rw [Function.update_self, hM0])) rfl (by dsimp only [sigHandleCorruptIKSpec]; rw [hFind]) fun e5 hA5 => by
      have he50 : e5 0 = .tuple [sigVMStateToFVal vs', keyIndRespToFVal (.corrResp entry.secIKA0 entry.secIKAsign)] := by
        rw [hA5.get 0 rfl, hSigEq]; dsimp only [sigVMStateToFVal, vs', base', ps', keyIndRespToFVal, List.set]; rw [List.length_map]
      have hMStepsM : cM.steps ≤ 24 * mOn + 16 := Nat.le_trans hMSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hSt.prin_len_on) 16)
      have hMBulkM : cM.bulk ≤ 5 * mOn := Nat.le_trans hMBulk (Nat.mul_le_mul_left 5 hSt.prin_len_on)
      have hMHeapM : cM.heap ≤ 28 * mOn + 8 := Nat.le_trans hMHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hSt.prin_len_on) 8)
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
        hFQ, hMQ, hFBulk, Nat.zero_add, Nat.add_zero]
      exact ⟨he50, trivial, trivial, hSt', trivial,
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFStepsM 4)
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hMStepsM 4) 8) 2) 1) 3)) 1)
          (linLe_sound [mOn] (1 + (4 + (ls 10 0 + 10) + (3 + (1 + (2 + (4 + (ls 24 0 + 16) + 8)))))) (ls 34 0 + 60) rfl),
        Nat.add_le_add hMBulkM (nat_le_ble rfl),
        Nat.le_trans (Nat.add_le_add hFHeapM (Nat.add_le_add_left (Nat.add_le_add_right hMHeapM 33) 6))
          (linLe_sound [mOn] (ls 12 0 + 12 + (6 + (ls 28 0 + 8 + 33))) (ls 40 0 + 64) rfl),
        fun hInv => ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
          (fun e he => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; split <;> exact hInv.prin_bytes e0 he0)
          hInv.spk_bytes hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes
          hInv.targetPk_le hInv.forgery_bytes,
          by dsimp only [respBytesLe]; rw [hSigEq]; exact ⟨(hInv.prin_bytes _ hMemP).1, (hInv.prin_bytes _ hMemP).1⟩⟩⟩

/-! ## 3. `sigHandleGenOPKFn` -/

@[expose] def sigHandleGenOPKSpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : SigVMState S) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := do
  if (vs.st.inner.fg.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val))).isSome then
    return (vs, .noneResp)
  let opkSk ← sampleBytes 32
  let opkPk ← emitPrim (.x25519Base opkSk)
  let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
  let base' := { vs.st.inner.fg.base with
    opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.st.inner.fg.base.opkEntries }
  let vs' : SigVMState S := { vs with
    st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
  return (vs', .pkResp opkPk)

private theorem sigGenOpk_struct_cons {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hNone : vs.st.inner.fg.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) = none)
    (oEntry : OpkEntry) :
    let base' := { vs.st.inner.fg.base with
      opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.st.inner.fg.base.opkEntries }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    opk_nodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_find?_none hNone, hSt.opk_nodup⟩
    opk_lt := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt, o.isLt⟩) (hSt.opk_lt e)
    opk_len_on := Nat.succ_le_succ hSt.opk_len_on }

theorem eval_sigHandleGenOPKFn {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleGenOPKFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .nat u.val, .nat j.val, .nat o.val])
      (sigHandleGenOPKSpec emitPrim vs u j o)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 18 * mOn + primUnitStep cS maxB + 100 ∧
          c.bulk ≤ primUnitBulk cB maxB + 24 ∧
          c.heap ≤ 20 * mOn + primUnitHeap cH maxB + 120)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuelOpk : vs.st.inner.fg.base.opkEntries.length ≤ fuel' :=
    Nat.le_trans hSt.opk_len_on (Nat.le_trans (Nat.le_succ mOn) (Nat.le_of_succ_le_succ hFuel))
  dsimp only [sigHandleGenOPKFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .nat u.val, .nat j.val, .nat o.val]) rfl fun e1 hA1 => ?_
  obtain ⟨eF, cF, hFBody, hF0, hFSteps, hFBulk, hFQ, hFHeap⟩ :=
    eval_findOpkByKeyFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.opkEntries u.val j.val o.val hFuelOpk
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findOpkByKey tO S b) rfl
    (by simp only [List.map, hA1.get 4 rfl, hA1.get 1 rfl, hA1.get 2 rfl, hA1.get 3 rfl]; exact hFBody)) ?_
  have hFStepsM : cF.steps ≤ 18 * mOn + 10 := Nat.le_trans hFSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hSt.opk_len_on) 10)
  have hFHeapM : cF.heap ≤ 20 * mOn + 12 := Nat.le_trans hFHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hSt.opk_len_on) 12)
  cases hFind : vs.st.inner.fg.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
  | some p =>
    refine evalOk_peel (n := 3) ((hA1.update 5 (eF 0)).rebind 5 (.tagged 1 (opkEntryToFVal p.1 p.2)) (by rw [Function.update_self, hF0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 8 rfl) (evalOk_block hA3 rfl (by dsimp only [sigHandleGenOPKSpec]; rw [hFind]; rfl) fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hFQ, hFBulk, Nat.zero_add, Nat.add_zero]
        exact ⟨hA4.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), Nat.zero_le 1,
          fun _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hFStepsM 6) 9) 1)
              (linLe_sound [mOn, primUnitStep cS _] (1 + (6 + (ls 18 0 + 10) + 9)) (ls 18 0 + lv 1 + 100) rfl),
            Nat.zero_le _,
            Nat.le_trans (Nat.add_le_add_right hFHeapM 14)
              (linLe_sound [mOn, primUnitHeap cH _] (ls 20 0 + 12 + 14) (ls 20 0 + lv 1 + 120) rfl)⟩⟩)
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 5 (eF 0)).rebind 5 (.tagged 0 .unit) (by rw [Function.update_self, hF0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 8 rfl) ?_
    dsimp only [sigHandleGenOPKSpec]; rw [hFind]; dsimp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
    refine evalOk_seq_k (EvalOk.randBytes (post := fun bs e c =>
        bs.length = 32 ∧ e = Function.update e3 9 (.bytes bs) ∧ c = { steps := 33, heap := 34 })
        (fun _ hLen => ⟨hLen, rfl, rfl⟩)) fun opkSk e4 c4 ⟨hSkLen, he4Eq, hc4Eq⟩ => ?_
    subst he4Eq hc4Eq; have hA4 := hA3.update 9 (.bytes opkSk)
    refine evalOk_seq_k (eval_call_x25519Base_sig hO hC tO S b 10 9 _ opkSk (hA4.get 9 rfl))
      fun opkPk e5 c5 ⟨he5Eq, hPkMem, hc5q, hc5Cost⟩ => ?_
    subst he5Eq; have hA5 := hA4.update 10 (.bytes opkPk)
    let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
    let base' := { vs.st.inner.fg.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.st.inner.fg.base.opkEntries }
    let vs' : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    have hSt' := sigGenOpk_struct_cons vs hSt u j o hFind oEntry
    refine evalOk_block hA5 rfl rfl fun e6 hA6 => by
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
        hFQ, hFBulk, Nat.zero_add, Nat.add_zero]
      exact ⟨hA6.get 0 rfl, trivial, trivial, hSt', hc5q, fun {maxB} hShort hMax hInv => by
        have hSkLe := le_maxB_of_le_32 (Nat.le_of_eq hSkLen) hMax
        have hPkLe := le_maxB_of_le_2pow14 (shortAns_x25519Base_len (hShort _ _ hPkMem)) hMax
        obtain ⟨hc5s, hc5b, hc5h⟩ := hc5Cost hMax hSkLe
        exact ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes hInv.prin_bytes hInv.spk_bytes
          (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hSkLe, hPkLe⟩) (hInv.opk_bytes e))
          hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes, hPkLe,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hFStepsM 6)
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hc5s 14) 33) 1) 3)) 1)
            (linLe_sound [mOn, primUnitStep cS maxB] (1 + (6 + (ls 18 0 + 10) + (3 + (1 + (33 + (lv 1 + 14)))))) (ls 18 0 + lv 1 + 100) rfl),
          Nat.add_le_add hc5b (nat_le_ble rfl),
          Nat.le_trans (Nat.add_le_add hFHeapM (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hc5h 42) 34) 6))
            (linLe_sound [mOn, primUnitHeap cH maxB] (ls 20 0 + 12 + (6 + (34 + (lv 1 + 42)))) (ls 20 0 + lv 1 + 120) rfl)⟩⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
