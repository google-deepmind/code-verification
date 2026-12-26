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
# FunVM KeyInd `Sig` Misc Online Handlers (`RegisterKey`, `RevealSpkSk`)

Evaluation proofs for the remaining two non-handshake online handlers of `sigFProg`:
- `sigHandleRegisterKeyFn` (`idSigHandleRegisterKey`)
- `sigHandleRevealSpkSkFn` (`idSigHandleRevealSpkSk`)
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval

public section

open _root_.SignalPqxdh (Bytes KeyIndResponse PrimQuery QueryBudget Setup SigQuery DdhQuery
  SpkBundleEntry primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal
  OracleHandler mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  shortAns_pow8_len shortAns_x25519Base_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure
  eval_findSpkByKeyFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort primUnitBulk
  primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (sigFProg
  sigHandleRegisterKeyFn sigHandleRevealSpkSkFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMInv
  SigVMState SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel le_maxB_of_le_2pow14
  le_maxB_of_le_32 linLe_sound ls lv nat_le_ble sigFProg_get_findSpkByKey sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_call_pow8_sig
  fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (evalOk_seq_k)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_x25519Base_sig
  primUnitHeap_mono primUnitStep_mono)

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-! ## 1. `sigHandleRegisterKeyFn` -/

@[expose] def sigHandleRegisterKeySpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : SigVMState S) (sk : Bytes) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := do
  if sk.length != 32 then
    return (vs, .noneResp)
  let pk ← emitPrim (.x25519Base sk)
  let wPk ← emitPrim (.pow8 pk)
  let base' := { vs.st.inner.fg.base with advKeys := (sk, pk) :: vs.st.inner.fg.base.advKeys }
  let fg' := { vs.st.inner.fg with base := base', advKeyPows := (sk, wPk) :: vs.st.inner.fg.advKeyPows }
  let vs' : SigVMState S := { vs with
    st := { vs.st with inner := { vs.st.inner with fg := fg' } } }
  return (vs', .pkResp pk)

private theorem sigRegKey_struct {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (sk pk wPk : Bytes) :
    let base' := { vs.st.inner.fg.base with advKeys := (sk, pk) :: vs.st.inner.fg.base.advKeys }
    let fg' := { vs.st.inner.fg with base := base', advKeyPows := (sk, wPk) :: vs.st.inner.fg.advKeyPows }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := fg' } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    advKeyPows_len := Nat.succ_le_succ hSt.advKeyPows_len }

theorem eval_sigHandleRegisterKeyFn {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (hFuel : 1 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (sk : Bytes) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleRegisterKeyFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bytes sk])
      (sigHandleRegisterKeySpec emitPrim vs sk)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 40 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB + 44 ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 80)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  dsimp only [sigHandleRegisterKeyFn, seqList]
  refine evalOk_peel (n := 3) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .bytes sk]) rfl fun e1 hA1 => ?_
  cases hLen : (sk.length == 32) with
  | false =>
    refine EvalOk.ifTrue_false (by rw [hA1.get 4 rfl]; dsimp only [SigEvalBase.runBinOp]; exact congrArg FVal.bool hLen)
      (evalOk_block hA1 rfl (by dsimp only [sigHandleRegisterKeySpec]; simp only [bne, hLen]; rfl) fun e2 hA2 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, List.length_cons, List.length_nil]
        exact ⟨hA2.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), Nat.zero_le 2,
          fun _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
            Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _), Nat.zero_le _,
            Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)⟩⟩)
  | true =>
    have hSkLen : sk.length = 32 := by simpa using hLen
    refine EvalOk.ifTrue_true (by rw [hA1.get 4 rfl]; dsimp only [SigEvalBase.runBinOp]; exact congrArg FVal.bool hLen) ?_
    dsimp only [sigHandleRegisterKeySpec]; simp only [bne, hLen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine evalOk_seq_k (eval_call_x25519Base_sig hO hC tO S b 5 1 e1 sk (hA1.get 1 rfl))
      fun pk e2 c2 ⟨he2Eq, hPkMem, hc2q, hc2Cost⟩ => ?_
    subst he2Eq
    refine evalOk_seq_k (eval_call_pow8_sig hO hC tO S b 6 5 _ pk (by simp))
      fun wPk e3 c3 ⟨he3Eq, hWPkMem, hc3q, hc3Cost⟩ => ?_
    subst he3Eq
    have hA30 := (hA1.update 5 (.bytes pk)).update 6 (.bytes wPk)
    have hA3 : EnvAgrees _ [(0, sigVMStateToFVal vs), (1, .bytes sk), (5, .bytes pk), (6, .bytes wPk)] :=
      .cons (hA30.get 0 rfl) (.cons (hA30.get 1 rfl) (.cons (hA30.get 5 rfl) (.cons (hA30.get 6 rfl) .nil)))
    let base' := { vs.st.inner.fg.base with advKeys := (sk, pk) :: vs.st.inner.fg.base.advKeys }
    let fg' := { vs.st.inner.fg with base := base', advKeyPows := (sk, wPk) :: vs.st.inner.fg.advKeyPows }
    let vs' : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := fg' } } }
    have hSt' := sigRegKey_struct vs hSt sk pk wPk
    refine evalOk_block hA3 rfl rfl fun e4 hA4 => by
      have he40 : e4 0 = .tuple [sigVMStateToFVal vs', keyIndRespToFVal (.pkResp pk)] := by
        rw [hA4.get 0 rfl]; dsimp only [sigVMStateToFVal, SigEvalBase.advKeyPowToFVal, keyIndRespToFVal, vs', fg', base', List.set]; rfl
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
        Nat.zero_add, Nat.add_zero, List.length_set, List.length_cons, List.length_nil]
      refine ⟨he40, trivial, trivial, hSt', Nat.add_le_add hc2q hc3q, fun {maxB} hShort hMax hInv => ?_⟩
      have hSkLe := le_maxB_of_le_32 (Nat.le_of_eq hSkLen) hMax
      have hPkLe := le_maxB_of_le_2pow14 (shortAns_x25519Base_len (hShort _ _ hPkMem)) hMax
      have hWPkLe := le_maxB_of_le_2pow14 (shortAns_pow8_len (hShort _ _ hWPkMem)) hMax
      obtain ⟨hc2s, hc2b, hc2h⟩ := hc2Cost hMax hSkLe
      obtain ⟨hc3s, hc3b, hc3h⟩ := hc3Cost hMax hPkLe
      have h2s := Nat.le_trans hc2s (primUnitStep_mono (maxB := maxB) (Nat.le_add_right cS 2))
      have h2h := Nat.le_trans hc2h (primUnitHeap_mono (maxB := maxB) (Nat.le_add_right cH 3))
      exact ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes hInv.prin_bytes hInv.spk_bytes
          hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hSkLe, hWPkLe⟩) (hInv.advKeyPows_bytes p))
          hInv.targetPk_le hInv.forgery_bytes, hPkLe,
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add h2s (Nat.add_le_add hc3s (nat_le_ble rfl : _ ≤ 20))) 1) 3)
          (linLe_sound [primUnitStep (cS + 2) maxB] (3 + (1 + (lv 0 + (lv 0 + 2 + 20)))) (ls 2 0 + 40) rfl),
        Nat.le_trans (Nat.add_le_add hc2b (Nat.add_le_add hc3b (nat_le_ble rfl : _ ≤ 44)))
          (linLe_sound [primUnitBulk cB maxB] (lv 0 + (lv 0 + 44)) (ls 2 0 + 44) rfl),
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add h2h (Nat.add_le_add hc3h (nat_le_ble rfl : _ ≤ 70))) 6)
          (linLe_sound [primUnitHeap (cH + 3) maxB] (6 + (lv 0 + (lv 0 + 2 + 70))) (ls 2 0 + 80) rfl)⟩

/-! ## 2. `sigHandleRevealSpkSkFn` -/

@[expose] def sigHandleRevealSpkSkSpec {S : Setup} (vs : SigVMState S)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  match vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | none => pure (vs, .noneResp)
  | some (_, bEntry) =>
    let spks' := vs.st.inner.fg.base.spkBundles.map fun e =>
      if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e
    let base' := { vs.st.inner.fg.base with spkBundles := spks' }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    pure (vs', .spkSkResp bEntry.spkSk)

private theorem map_revealSpk_fst_eq (spks : List ((Nat × Nat) × SpkBundleEntry)) (k : Nat × Nat) :
    (spks.map fun e => if e.1 == k then (e.1, { e.2 with revealed := true }) else e).map Prod.fst =
      spks.map Prod.fst := by
  simp only [List.map_map]; apply List.map_congr_left; intro e _; dsimp only [Function.comp]; split <;> rfl

private theorem sigRevealSpk_struct {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (k : Nat × Nat) :
    let spks' := vs.st.inner.fg.base.spkBundles.map fun e =>
      if e.1 == k then (e.1, { e.2 with revealed := true }) else e
    let base' := { vs.st.inner.fg.base with spkBundles := spks' }
    let vs' : SigVMState S := { vs with
      st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    spk_nodup := by rw [map_revealSpk_fst_eq]; exact hSt.spk_nodup
    spk_lt := fun e he => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; split <;> exact hSt.spk_lt e0 he0
    spk_len_on := by rw [List.length_map]; exact Nat.le_succ_of_le hSt.spk_len_on }

theorem eval_sigHandleRevealSpkSkFn {S : Setup}
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleRevealSpkSkFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .nat u.val, .nat j.val])
      (sigHandleRevealSpkSkSpec (W := W) vs u j)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q = 0 ∧
        c.steps ≤ 14 * mOn + 40 ∧
        c.bulk = 0 ∧
        c.heap ≤ 16 * mOn + 40 ∧
        (∀ {maxB : Nat}, SigVMInv S mOn mOff maxB vs →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 mOn)) hFuel)
  have hFuelSpk : vs.st.inner.fg.base.spkBundles.length ≤ fuel' :=
    Nat.le_trans hSt.spk_len_on (Nat.le_trans (Nat.le_succ mOn) (Nat.le_of_succ_le_succ hFuel))
  dsimp only [sigHandleRevealSpkSkFn, seqList]
  refine evalOk_peel (n := 1) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .nat u.val, .nat j.val]) rfl fun e1 hA1 => ?_
  obtain ⟨eS, cS1, hSBody, hS0, hSSteps, hSBulk, hSQ, hSHeap⟩ :=
    eval_findSpkByKeyFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.spkBundles u.val j.val hFuelSpk
  refine evalOk_seq_pureStmt (evalFStmt_call_pure (sigFProg_get_findSpkByKey tO S b) rfl
    (by simp only [List.map, hA1.get 3 rfl, hA1.get 1 rfl, hA1.get 2 rfl]; exact hSBody)) ?_
  have hSStepsM : cS1.steps ≤ 14 * mOn + 10 := Nat.le_trans hSSteps (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spk_len_on) 10)
  have hSHeapM : cS1.heap ≤ 16 * mOn + 12 := Nat.le_trans hSHeap (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spk_len_on) 12)
  cases hFind : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | none =>
    refine evalOk_peel (n := 3) ((hA1.update 4 (eS 0)).rebind 4 (.tagged 0 .unit) (by rw [Function.update_self, hS0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_false (hA3.get 7 rfl) (evalOk_block hA3 rfl (by dsimp only [sigHandleRevealSpkSkSpec]; rw [hFind]) fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hSQ, hSBulk, Nat.zero_add, Nat.add_zero, List.length_cons, List.length_nil]
        exact ⟨hA4.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hSStepsM 5) 9) 1)
            (linLe_sound [mOn] (1 + (5 + (ls 14 0 + 10) + 9)) (ls 14 0 + 40) rfl),
          trivial,
          Nat.le_trans (Nat.add_le_add_right hSHeapM 14) (linLe_sound [mOn] (ls 16 0 + 12 + 14) (ls 16 0 + 40) rfl),
          fun hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial⟩⟩)
  | some p =>
    rcases p with ⟨key, bEntry⟩
    have hMemB : (key, bEntry) ∈ vs.st.inner.fg.base.spkBundles := List.mem_of_find?_eq_some hFind
    let spks' := vs.st.inner.fg.base.spkBundles.map fun e => if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e
    let base' := { vs.st.inner.fg.base with spkBundles := spks' }
    let vs' : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base' } } } }
    have hStateEq : sigVMStateToFVal vs' = sigVMStateToFVal vs := by
      dsimp only [sigVMStateToFVal, vs', base', spks']
      rw [show (vs.st.inner.fg.base.spkBundles.map fun e =>
          if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e).map
          (fun e => spkEntryToFVal e.1 e.2) = vs.st.inner.fg.base.spkBundles.map (fun e => spkEntryToFVal e.1 e.2) by
        simp only [List.map_map]; apply List.map_congr_left; intro e _; dsimp only [Function.comp]; split <;> rfl]
    have hSt' := sigRevealSpk_struct vs hSt (u.val, j.val)
    refine evalOk_peel (n := 3) ((hA1.update 4 (eS 0)).rebind 4 (.tagged 1 (spkEntryToFVal key bEntry)) (by rw [Function.update_self, hS0, hFind]; rfl)) rfl fun e3 hA3 =>
      EvalOk.ifTrue_true (hA3.get 7 rfl) (evalOk_block hA3 rfl (by dsimp only [sigHandleRevealSpkSkSpec]; rw [hFind]) fun e4 hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hSQ, hSBulk, Nat.zero_add, Nat.add_zero, List.length_cons, List.length_nil]
        exact ⟨by rw [hA4.get 0 rfl, hStateEq]; rfl, trivial, trivial, hSt', trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hSStepsM 5) 10) 1)
            (linLe_sound [mOn] (1 + (5 + (ls 14 0 + 10) + 10)) (ls 14 0 + 40) rfl),
          trivial,
          Nat.le_trans (Nat.add_le_add_right hSHeapM 13) (linLe_sound [mOn] (ls 16 0 + 12 + 13) (ls 16 0 + 40) rfl),
          fun hInv => ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hInv.roVal_le hInv.fgL_bytes hInv.prin_bytes
            (fun e he => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; split <;> exact hInv.spk_bytes e0 he0)
            hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes
            hInv.targetPk_le hInv.forgery_bytes, (hInv.spk_bytes _ hMemB).1⟩⟩)

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigMiscHandlersEval
