/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigKeyHandlersEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers

/-!
# FunVM KeyInd `Sig` Initiate Evaluation (`sigHandleInitiateFn`)

Symbolic evaluation (`EvalOk`) and invariant preservation (`SigVMStructInv` / `SigVMInv`
with `mOn → mOn + 1`) for `sigHandleInitiateFn` (`idSigHandleInitiate`), covering forgery
extraction, bundle mode / session / principal / KOSK checks, signature verification, KEM
encapsulation, and delegation to `sigInitiateFinishFn`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval

public section

open _root_.SignalPqxdh (Bytes KeyIndResponse PreKeyBundleInput PrimQuery PrincipalEntry QueryBudget SessionId Setup SigQuery DdhQuery primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal FVar OracleHandler evalFStmt mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idCheckBundleSigs idPrimKemEncaps optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idFindHonestPrin idKoskBundleOk keyIndRespToFVal mkRespNone preKeyBundleToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded bundleBytesLe initSessToFVal opkEntryToFVal prinEntryToFVal shortAns_kemEncaps_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort checkBundleSigsSpec findHonestPrinSpec koskBundleOkSpec primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigExtractForgery idSigFindPrinById idSigFindSessBySid idSigInitiateFinish sigFProg sigHandleInitiateFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMInv SigVMState SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel le_maxB_of_le_2pow14 le_maxB_of_le_32 linLe_sound ls lv nat_le_ble sigFProg_get_findPrinById sigFProg_get_findSessBySid sigFProg_get_initiateFinish sigFProg_get_sidEq sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_sigFindSessBySidFn fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap ddhUnitStep evalOk_seq_k)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_checkBundleSigs_sig eval_call_findHonestPrin_sig eval_call_kemEncaps_sig eval_call_koskBundleOk_sig primUnitHeap_mono primUnitStep_mono)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigExtractForgeryEval (eval_call_extractForgery_sig sigExtractForgerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval (eval_sigInitiateFinishFn sigInitiateFinishSpec)

/-! ## 1. Pure Helpers & State Updates (Zero `omega`) -/

private theorem bind_seq_4 {ι : Type} {W : OracleSpec ι} {α β γ δ ρ : Type}
    (m1 : OracleComp (unifSpec + W) α) (m2 : α → OracleComp (unifSpec + W) β)
    (m3 : α → β → OracleComp (unifSpec + W) γ) (m4 : α → β → γ → OracleComp (unifSpec + W) δ)
    (k : α → β → γ → δ → OracleComp (unifSpec + W) ρ) :
    ((m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => (fun d => (a, b, c, d)) <$> m4 a b c) >>=
      fun x => k x.1 x.2.1 x.2.2.1 x.2.2.2) =
    (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => k a b c d) := by
  simp only [bind_assoc, bind_map_left]

private theorem not_mem_sessions_of_find?_none {S : Setup} {xs : List (SignalPqxdh.KeyIndInitiatorEntry S)}
    {sid : SessionId S} (h : xs.find? (fun s => s.sid == sid) = none) : sid ∉ xs.map (·.sid) := by
  intro hMem; rcases List.mem_map.mp hMem with ⟨x, hxMem, hxSid⟩
  have hNe := List.find?_eq_none.mp h x hxMem; simp only [hxSid, beq_self_eq_true, not_true_eq_false] at hNe

private theorem optSplit {α : Type} (o : Option α) : o = none ∨ ∃ a, o = some a := by cases o <;> simp

private theorem evalOk_seq_unit {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {e : FEnv} {α : Type}
    {m : OracleComp (unifSpec + W) α} {P1 : Unit → FEnv → FCost → Prop} {post : α → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 e (pure ()) P1)
    (h2 : ∀ u e1 c1, P1 u e1 c1 → EvalOk oracleSem p fuel s2 e1 m (fun a e2 c2 => post a e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) e m post :=
  (evalOk_seq_k h1 h2).conseq (pure_bind () fun _ => m) (fun _ _ _ h => h)

/-- Record an extracted signature forgery in slot 19 of `SigVMState`. -/
@[expose] def sigSetForgery {S : Setup} (vs : SigVMState S) (fg : Bytes × Bytes) : SigVMState S :=
  { vs with st := { vs.st with inner := { vs.st.inner with forgery := some fg } } }

theorem sigSetForgery_struct {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (hSt : SigVMStructInv S mOn mOff vs) (fg : Bytes × Bytes) :
    SigVMStructInv S (mOn + 1) mOff (sigSetForgery vs fg) :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with }

theorem sigSetForgery_inv {S : Setup} {mOn mOff maxB : Nat} {vs : SigVMState S}
    (hInv : SigVMInv S mOn mOff maxB vs) {fg : Bytes × Bytes} (hFg : fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB) :
    SigVMInv S (mOn + 1) mOff maxB (sigSetForgery vs fg) :=
  SigVMInv.ofStruct (sigSetForgery_struct hInv.toStruct fg) hInv.roKey_le hInv.roVal_le hInv.fgL_bytes
    hInv.prin_bytes hInv.spk_bytes hInv.opk_bytes hInv.sess_bytes hInv.resp_bytes hInv.seenKyber_lt
    hInv.advKeyPows_bytes hInv.targetPk_le (fun _ hEq => by cases hEq; exact hFg)

/-! ## 2. Specifications (`sigInitSigPkB`, `sigHandleInitiatePostKoskSpec`, `sigHandleInitiateSpec`) -/

/-- Verification key selected for bundle signatures: honest peer's `ikAPk` if found, else `bundle.ikB`. -/
@[expose] def sigInitSigPkB (bundle : PreKeyBundleInput) : Option (Nat × PrincipalEntry) → Bytes
  | some (_, pe) => pe.ikAPk | none => bundle.ikB

/-- Post-KOSK phase of `sigHandleInitiateFn`: sample `ekASk`/`kemCoins`, look up honest peer,
    verify bundle signatures, run KEM encaps, and call `sigInitiateFinishSpec`. -/
@[expose] def sigHandleInitiatePostKoskSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  sampleBytes (W := W) 32 >>= fun ekASk => sampleBytes (W := W) 32 >>= fun kemCoins =>
  findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals bundle.ikB >>= fun peer? =>
  checkBundleSigsSpec emitPrim (sigInitSigPkB bundle peer?) bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig >>= fun sigOk =>
  if sigOk then
    emitPrim (.kemEncaps bundle.pqspkB kemCoins) >>= fun enc? =>
    match enc? with
    | some (ss, kemCt) => sigInitiateFinishSpec emitPrim emitDdh vs sid uEntry bundle peer? ekASk ss kemCt
    | none => pure (vs, .noneResp)
  else pure (vs, .noneResp)

/-- Complete `FunVM` specification for `sigHandleInitiateFn` (`idSigHandleInitiate`). -/
@[expose] def sigHandleInitiateSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  let b := vs.st.inner.fg.base
  sigExtractForgerySpec emitPrim vs.st.resolvedPrin? vs.st.inner.targetPk b.principals b.spkBundles bundle >>= fun fg? =>
  match fg? with
  | some fg => pure (sigSetForgery vs fg, .noneResp)
  | none =>
      if (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) then
        match b.sessions.find? (fun s => s.sid == sid) with
        | some _ => pure (vs, .noneResp)
        | none =>
            match b.principals.find? (fun e => e.1 == u.val) with
            | none => pure (vs, .noneResp)
            | some (_, uEntry) =>
                koskBundleOkSpec emitPrim b.principals b.spkBundles b.opkEntries
                  (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) bundle >>= fun koskOk =>
                if koskOk then sigHandleInitiatePostKoskSpec emitPrim emitDdh vs sid uEntry bundle
                else pure (vs, .noneResp)
      else pure (vs, .noneResp)

/-! ## 3. Cost Caps & Shared Early-Return Helpers (Zero `omega`) -/

section Eval

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat} {S : Setup}

private def postKoskQCap (mOn mOff : Nat) : Nat := 11 * mOn + 4 * (mOff + mOn) + 13
private def postKoskStepCap (cS mOn mOff maxB : Nat) : Nat :=
  (12 * mOn + 13) * primUnitStep (cS + 2) maxB + 171 * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 720
private def postKoskBulkCap (cB mOn mOff maxB : Nat) : Nat :=
  (12 * mOn + 13) * primUnitBulk cB maxB + (10 * mOn + 3) * maxB + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 120
private def postKoskHeapCap (cH mOn mOff maxB : Nat) : Nat :=
  (12 * mOn + 13) * primUnitHeap (cH + 3) maxB + 171 * mOn + 2 * maxB + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 800
private def postSessQCap (mOn mOff : Nat) : Nat := 17 * mOn + 4 * (mOff + mOn) + 16
private def postSessStepCap (cS mOn mOff maxB : Nat) : Nat :=
  (18 * mOn + 16) * primUnitStep (cS + 2) maxB + 271 * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 920
private def postSessBulkCap (cB mOn mOff maxB : Nat) : Nat :=
  (18 * mOn + 16) * primUnitBulk cB maxB + (16 * mOn + 3) * maxB + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 120
private def postSessHeapCap (cH mOn mOff maxB : Nat) : Nat :=
  (18 * mOn + 16) * primUnitHeap (cH + 3) maxB + 279 * mOn + 2 * maxB + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 1000
private def fullInitQCap (mOn mOff : Nat) : Nat := 19 * mOn + 4 * (mOff + mOn) + 18
private def fullInitStepCap (cS mOn mOff maxB : Nat) : Nat :=
  (20 * mOn + 18) * primUnitStep (cS + 2) maxB + 370 * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 1200
private def fullInitBulkCap (cB mOn mOff maxB : Nat) : Nat :=
  (20 * mOn + 18) * primUnitBulk cB maxB + (19 * mOn + 3) * maxB + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 3500
private def fullInitHeapCap (cH mOn mOff maxB : Nat) : Nat :=
  (20 * mOn + 18) * primUnitHeap (cH + 3) maxB + 360 * mOn + 2 * maxB + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 4600

private abbrev InitPost (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    {S : Setup} (vs : SigVMState S) (bundle : PreKeyBundleInput) (mOn mOff : Nat)
    (capQ : Nat) (capS capB capH : Nat → Nat)
    (r : SigVMState S × KeyIndResponse) (e' : FEnv) (c : FCost) : Prop :=
  e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
  r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
  r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
  SigVMStructInv S (mOn + 1) mOff r.1 ∧ c.q ≤ capQ ∧
  (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
    SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
    SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
    c.steps ≤ capS maxB ∧ c.bulk ≤ capB maxB ∧ c.heap ≤ capH maxB)

private theorem eval_mkNone_of {tO mOn mOff fuel : Nat} {b : QueryBudget}
    {vs : SigVMState S} (hSt : SigVMStructInv S mOn mOff vs) {bundle : PreKeyBundleInput}
    {env : FEnv} (h0 : env 0 = sigVMStateToFVal vs)
    (capQ : Nat) (capS capB capH : Nat → Nat) (f : FCost → FCost)
    (hfQ : ∀ c : FCost, c.q = 0 → (f c).q ≤ capQ)
    (hfB : ∀ {maxB : Nat} (c : FCost), c.steps = 5 → c.bulk = 0 → c.heap = 8 →
      EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
      (f c).steps ≤ capS maxB ∧ (f c).bulk ≤ capB maxB ∧ (f c).heap ≤ capH maxB) :
    EvalOk oracleSem (sigFProg tO S b) fuel (mkRespNone 0 0 27 28) env
      (pure (vs, KeyIndResponse.noneResp))
      (fun r e' c => InitPost emitPrim vs bundle mOn mOff capQ capS capB capH r e' (f c)) :=
  evalOk_block (m := [(0, sigVMStateToFVal vs)]) (.cons h0 .nil) rfl rfl fun _ hA' =>
    ⟨by rw [hA'.get 0 rfl]; rfl, rfl, rfl, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
      hfQ _ rfl, fun hES hMB hInv hBun =>
        let ⟨hs, hb, hh⟩ := hfB _ rfl rfl rfl hES hMB hInv hBun
        ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial, hs, hb, hh⟩⟩

private theorem eval_init_unpack {tO fuel : Nat} {b : QueryBudget}
    (vs : SigVMState S) (isOpk : Bool) (u : Fin S.N_id) (iVal : Nat) (bundle : PreKeyBundleInput)
    (e1 : FEnv) (hA : EnvAgrees e1 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val),
      (3, .nat iVal), (4, preKeyBundleToFVal bundle),
      (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
      (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)), (11, .nat 1)]) :
    EvalOk oracleSem (sigFProg tO S b) fuel (seqList [
      .getField 13 4 0, .getField 21 4 1, .getField 21 21 1,
      .getField 15 21 0, .getField 21 21 1, .getField 16 21 0, .getField 21 21 1,
      .getField 17 21 0, .getField 21 21 1, .getField 21 21 1,
      .getField 19 21 0, .getField 20 21 1, .getTag 22 17, .natOp 23 .eq 22 11,
      .ifTrue 1 (.mov 24 23) (.boolNot 24 23) ]) e1 (pure ())
      (fun _ e2 c2 =>
        EnvAgrees e2 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val), (3, .nat iVal),
          (4, preKeyBundleToFVal bundle),
          (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
          (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
          (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
          (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig),
          (24, .bool (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome))] ∧
        c2.q = 0 ∧ c2.bulk = 0 ∧ c2.steps ≤ 16 ∧ c2.heap ≤ 6) := by
  have mkB : ∀ (v : FVal), optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB? = v →
      e1 4 = .tuple [.bytes bundle.ikB, .tuple [.nat bundle.spkId.toNat, .tuple [.bytes bundle.spkB,
        .tuple [.bytes bundle.spkSig, .tuple [v, .tuple [.nat bundle.pqspkId.toNat,
          .tuple [.bytes bundle.pqspkB, .bytes bundle.pqspkSig]]]]]]] := fun v hv => by
    rw [hA.get 4 rfl]; dsimp only [preKeyBundleToFVal]; rw [hv]
  rcases optSplit bundle.opkB? with hOpk | ⟨op, hOpk⟩ <;> cases isOpk
  · refine evalOk_block (hA.rebind 4 _ (mkB (.tagged 0 .unit) (by rw [hOpk]; rfl))) rfl rfl fun _ hA2 =>
      ⟨.cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (by rw [hA2.get 4 rfl]; dsimp only [preKeyBundleToFVal]; rw [hOpk]; rfl)
        (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl) (.cons (hA2.get 11 rfl) (.cons (hA2.get 13 rfl)
        (.cons (hA2.get 15 rfl) (.cons (hA2.get 16 rfl) (.cons (hA2.get 19 rfl) (.cons (hA2.get 20 rfl)
        (.cons (by rw [hA2.get 24 rfl, hOpk]; rfl) .nil))))))))))))), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  · refine evalOk_block (hA.rebind 4 _ (mkB (.tagged 0 .unit) (by rw [hOpk]; rfl))) rfl rfl fun _ hA2 =>
      ⟨.cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (by rw [hA2.get 4 rfl]; dsimp only [preKeyBundleToFVal]; rw [hOpk]; rfl)
        (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl) (.cons (hA2.get 11 rfl) (.cons (hA2.get 13 rfl)
        (.cons (hA2.get 15 rfl) (.cons (hA2.get 16 rfl) (.cons (hA2.get 19 rfl) (.cons (hA2.get 20 rfl)
        (.cons (by rw [hA2.get 24 rfl, hOpk]; rfl) .nil))))))))))))), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  · refine evalOk_block (hA.rebind 4 _ (mkB (.tagged 1 (.tuple [.nat op.1.toNat, .bytes op.2])) (by rw [hOpk]; rfl))) rfl rfl fun _ hA2 =>
      ⟨.cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (by rw [hA2.get 4 rfl]; dsimp only [preKeyBundleToFVal]; rw [hOpk]; rfl)
        (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl) (.cons (hA2.get 11 rfl) (.cons (hA2.get 13 rfl)
        (.cons (hA2.get 15 rfl) (.cons (hA2.get 16 rfl) (.cons (hA2.get 19 rfl) (.cons (hA2.get 20 rfl)
        (.cons (by rw [hA2.get 24 rfl, hOpk]; rfl) .nil))))))))))))), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  · refine evalOk_block (hA.rebind 4 _ (mkB (.tagged 1 (.tuple [.nat op.1.toNat, .bytes op.2])) (by rw [hOpk]; rfl))) rfl rfl fun _ hA2 =>
      ⟨.cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (by rw [hA2.get 4 rfl]; dsimp only [preKeyBundleToFVal]; rw [hOpk]; rfl)
        (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl) (.cons (hA2.get 11 rfl) (.cons (hA2.get 13 rfl)
        (.cons (hA2.get 15 rfl) (.cons (hA2.get 16 rfl) (.cons (hA2.get 19 rfl) (.cons (hA2.get 20 rfl)
        (.cons (by rw [hA2.get 24 rfl, hOpk]; rfl) .nil))))))))))))), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩

private theorem eval_init_findSess {tO mOn mOff fuel' : Nat} {b : QueryBudget}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (isOpk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (iVal : Nat)
    (hSid : sessionIdToFVal sid = .tagged (if isOpk then 0 else 1) (.tuple [.nat u.val, .nat iVal]))
    (bundle : PreKeyBundleInput) (hFuelSess : vs.st.inner.fg.base.sessions.length + 1 ≤ fuel')
    (e2 : FEnv) (hA2 : EnvAgrees e2 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val),
      (3, .nat iVal), (4, preKeyBundleToFVal bundle),
      (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
      (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
      (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
      (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig)]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
      (seqList [.mkTuple 25 [2, 3], .ifTrue 1 (.mkTag 25 0 25) (.mkTag 25 1 25), .getField 26 0 4,
        .call 27 idSigFindSessBySid [26, 25], .getTag 22 27, .natOp 23 .eq 22 11]) e2 (pure ())
      (fun _ e4 c4 =>
        EnvAgrees e4 [(0, sigVMStateToFVal vs), (2, .nat u.val), (4, preKeyBundleToFVal bundle),
          (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
          (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
          (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
          (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig), (25, sessionIdToFVal sid),
          (23, .bool (vs.st.inner.fg.base.sessions.find? (fun s => s.sid == sid)).isSome)] ∧
        c4.q = 0 ∧ c4.bulk = 0 ∧ c4.steps ≤ 40 * mOn + 22 ∧ c4.heap ≤ 32 * mOn + 19) := by
  dsimp only [seqList]
  have hAfter : ∀ {e3 : FEnv} {c3 : FCost},
      EnvAgrees e3 [(0, sigVMStateToFVal vs), (2, .nat u.val), (4, preKeyBundleToFVal bundle),
        (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
        (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
        (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
        (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig), (25, sessionIdToFVal sid),
        (26, .list (vs.st.inner.fg.base.sessions.map initSessToFVal))] →
      c3.q = 0 → c3.bulk = 0 → c3.steps ≤ 6 → c3.heap ≤ 7 →
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
        (.seq (.call 27 idSigFindSessBySid [26, 25]) (.seq (.getTag 22 27) (.natOp 23 .eq 22 11))) e3 (pure ())
        (fun _ e4 cRest =>
          let c4 := c3 + cRest
          EnvAgrees e4 [(0, sigVMStateToFVal vs), (2, .nat u.val), (4, preKeyBundleToFVal bundle),
            (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
            (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
            (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
            (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig), (25, sessionIdToFVal sid),
            (23, .bool (vs.st.inner.fg.base.sessions.find? (fun s => s.sid == sid)).isSome)] ∧
          c4.q = 0 ∧ c4.bulk = 0 ∧ c4.steps ≤ 40 * mOn + 22 ∧ c4.heap ≤ 32 * mOn + 19) := by
    intro e3 c3 hA3 hc3q hc3b hc3s hc3h
    rcases eval_sigFindSessBySidFn (oracleSem := oracleSem) (sigFProg_get_sidEq tO S b)
      (·.sid) initSessToFVal (fun s => ⟨_, rfl, rfl⟩) vs.st.inner.fg.base.sessions sid hFuelSess with
      ⟨eFS, cFS, hFS, heFS0, hcFSq, hcFSb, hcFSs, hcFSh⟩
    have hCallFS := ShcrPureHelpers.evalFStmt_call_pure (oracleSem := oracleSem) (dst := 27) (args := [26, 25])
      (env := e3) (sigFProg_get_findSessBySid tO S b) rfl
      (by simp only [List.map_cons, List.map_nil, hA3.get 26 rfl, hA3.get 25 rfl]; exact hFS)
    refine evalOk_seq_pureStmt hCallFS ?_
    have hA3' := hA3.update 27 (eFS 0)
    have hFsS := Nat.le_trans hcFSs (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hSt.sess_len_on) 10)
    have hFsH := Nat.le_trans hcFSh (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.sess_len_on) 8)
    rcases optSplit (vs.st.inner.fg.base.sessions.find? fun s => s.sid == sid) with hF | ⟨s, hF⟩
    · refine evalOk_block (hA3'.rebind 27 (.tagged 0 .unit) (by rw [Function.update_self, heFS0, hF]; rfl)) rfl rfl fun _ hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hc3q, hc3b, hcFSq, hcFSb, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero]
        exact ⟨.cons (hA4.get 0 rfl) (.cons (hA4.get 2 rfl) (.cons (hA4.get 4 rfl) (.cons (hA4.get 7 rfl)
          (.cons (hA4.get 8 rfl) (.cons (hA4.get 11 rfl) (.cons (hA4.get 13 rfl) (.cons (hA4.get 15 rfl)
          (.cons (hA4.get 16 rfl) (.cons (hA4.get 19 rfl) (.cons (hA4.get 20 rfl) (.cons (hA4.get 25 rfl)
          (.cons (by rw [hA4.get 23 rfl, hF]; rfl) .nil)))))))))))), trivial, trivial,
          Nat.le_trans (Nat.add_le_add hc3s (Nat.add_le_add_right (Nat.add_le_add_left hFsS _) _))
            (linLe_sound [mOn] (6 + (2 + 2 + (ls 40 0 + 10) + (1 + 1))) (ls 40 0 + 22) rfl),
          Nat.le_trans (Nat.add_le_add hc3h (Nat.add_le_add_right hFsH _))
            (linLe_sound [mOn] (7 + (ls 32 0 + 8 + (2 + 2))) (ls 32 0 + 19) rfl)⟩
    · refine evalOk_block (hA3'.rebind 27 (.tagged 1 (initSessToFVal s)) (by rw [Function.update_self, heFS0, hF]; rfl)) rfl rfl fun _ hA4 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hc3q, hc3b, hcFSq, hcFSb, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero]
        exact ⟨.cons (hA4.get 0 rfl) (.cons (hA4.get 2 rfl) (.cons (hA4.get 4 rfl) (.cons (hA4.get 7 rfl)
          (.cons (hA4.get 8 rfl) (.cons (hA4.get 11 rfl) (.cons (hA4.get 13 rfl) (.cons (hA4.get 15 rfl)
          (.cons (hA4.get 16 rfl) (.cons (hA4.get 19 rfl) (.cons (hA4.get 20 rfl) (.cons (hA4.get 25 rfl)
          (.cons (by rw [hA4.get 23 rfl, hF]; rfl) .nil)))))))))))), trivial, trivial,
          Nat.le_trans (Nat.add_le_add hc3s (Nat.add_le_add_right (Nat.add_le_add_left hFsS _) _))
            (linLe_sound [mOn] (6 + (2 + 2 + (ls 40 0 + 10) + (1 + 1))) (ls 40 0 + 22) rfl),
          Nat.le_trans (Nat.add_le_add hc3h (Nat.add_le_add_right hFsH _))
            (linLe_sound [mOn] (7 + (ls 32 0 + 8 + (2 + 2))) (ls 32 0 + 19) rfl)⟩
  cases isOpk <;>
    · refine evalOk_peel (n := 3) hA2 rfl fun _ hA3 => by
        refine hAfter (.cons (hA3.get 0 rfl) (.cons (hA3.get 2 rfl) (.cons (hA3.get 4 rfl) (.cons (hA3.get 7 rfl)
          (.cons (hA3.get 8 rfl) (.cons (hA3.get 11 rfl) (.cons (hA3.get 13 rfl) (.cons (hA3.get 15 rfl)
          (.cons (hA3.get 16 rfl) (.cons (hA3.get 19 rfl) (.cons (hA3.get 20 rfl)
          (.cons (by rw [hA3.get 25 rfl, hSid]; rfl) (.cons (hA3.get 26 rfl) .nil))))))))))))) ?_ ?_ ?_ ?_
        all_goals rfl

/-! ## 4. Post-KOSK Evaluation (`initPostKoskStmt`) -/

private def initFinStmt : FStmt :=
  seqList [.getPay 23 23, .getField 16 23 0, .getField 20 23 1, .mkTuple 23 [5, 16, 20],
    .call 0 idSigInitiateFinish [0, 25, 27, 4, 9, 23] ]

private def initPostKoskStmt : FStmt :=
  .seq (seqList [.randBytes 5 32, .randBytes 6 32, .call 9 idFindHonestPrin [7, 13], .getTag 10 9, .natOp 12 .eq 10 11,
    .ifTrue 12 (seqList [.getPay 21 9, .getField 21 21 2]) (.mov 21 13),
    .call 22 (cryptoBaseId + idCheckBundleSigs) [21, 15, 16, 19, 20] ])
    (.ifTrue 22 (seqList [.call 23 (cryptoBaseId + idPrimKemEncaps) [19, 6], .getTag 10 23, .natOp 12 .eq 10 11,
      .ifTrue 12 initFinStmt (mkRespNone 0 0 27 28) ]) (mkRespNone 0 0 27 28))

private theorem eval_initPostKosk
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (hFuel : mOff + mOn + 5 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (sid : SessionId S) (hNotMem : sid ∉ vs.st.inner.fg.base.sessions.map (·.sid))
    (uIdx : Nat) (uEntry : PrincipalEntry) (hUIn : (uIdx, uEntry) ∈ vs.st.inner.fg.base.principals)
    (bundle : PreKeyBundleInput) (env : FEnv)
    (hA0 : EnvAgrees env [(0, sigVMStateToFVal vs), (4, preKeyBundleToFVal bundle),
      (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
      (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
      (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
      (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig),
      (25, sessionIdToFVal sid), (27, prinEntryToFVal uIdx uEntry)]) :
    EvalOk oracleSem (sigFProg tO S b) fuel initPostKoskStmt env
      (sigHandleInitiatePostKoskSpec emitPrim emitDdh vs sid uEntry bundle)
      (InitPost emitPrim vs bundle mOn mOff (postKoskQCap mOn mOff)
        (postKoskStepCap cS mOn mOff) (postKoskBulkCap cB mOn mOff) (postKoskHeapCap cH mOn mOff)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 (mOff + mOn + 4)) hFuel)
  have hFuel' : mOff + mOn + 4 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hFuelFP : vs.st.inner.fg.base.principals.length + 2 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add_right hSt.prin_len_on 2)
      (Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (nat_le_ble rfl)) hFuel')
  have hFuel1 : 1 ≤ fuel' := Nat.le_trans (Nat.le_add_left 1 (mOff + mOn + 3)) hFuel'
  dsimp only [initPostKoskStmt, sigHandleInitiatePostKoskSpec, seqList]
  have hLeft :
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
        (.seq (.randBytes 5 32) (.seq (.randBytes 6 32) (.seq (.call 9 idFindHonestPrin [7, 13])
          (.seq (.getTag 10 9) (.seq (.natOp 12 .eq 10 11)
            (.seq (.ifTrue 12 (.seq (.getPay 21 9) (.getField 21 21 2)) (.mov 21 13))
              (.call 22 (cryptoBaseId + idCheckBundleSigs) [21, 15, 16, 19, 20]))))))) env
        (sampleBytes (W := W) 32 >>= fun ekASk => sampleBytes (W := W) 32 >>= fun kemCoins =>
         findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals bundle.ikB >>= fun peer? =>
         (fun sigOk => (ekASk, kemCoins, peer?, sigOk)) <$>
           checkBundleSigsSpec emitPrim (sigInitSigPkB bundle peer?) bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig)
        (fun x e1 c1 =>
          let (ekASk, kemCoins, peer?, sigOk) := x
          ekASk.length = 32 ∧ kemCoins.length = 32 ∧ (∀ p, peer? = some p → p ∈ vs.st.inner.fg.base.principals) ∧
          EnvAgrees e1 [(0, sigVMStateToFVal vs), (4, preKeyBundleToFVal bundle), (5, .bytes ekASk), (6, .bytes kemCoins),
            (9, optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?), (11, .nat 1), (19, .bytes bundle.pqspkB),
            (22, .bool sigOk), (25, sessionIdToFVal sid), (27, prinEntryToFVal uIdx uEntry)] ∧ c1.q ≤ 2 * mOn + 2 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
            c1.steps ≤ 2 * (mOn * primUnitStep (cS + 2) maxB) + 2 * primUnitStep (cS + 2) maxB + 20 * mOn + 95 ∧
            c1.bulk ≤ 2 * (mOn * primUnitBulk cB maxB) + 2 * primUnitBulk cB maxB + mOn * maxB + 2 * maxB ∧
            c1.heap ≤ 2 * (mOn * primUnitHeap (cH + 3) maxB) + 2 * primUnitHeap (cH + 3) maxB + 20 * mOn + 2 * maxB + 90)) := by
    refine evalOk_seq_k (EvalOk.randBytes (dst := 5) (nBytes := 32) (env := env)
      (post := fun bs e c => e = Function.update env 5 (.bytes bs) ∧ bs.length = 32 ∧ c = { steps := 33, heap := 34 }) (fun _ hbs => ⟨rfl, hbs, rfl⟩))
      fun ekASk e1 c1 ⟨he1, hEkLen, hc1⟩ => ?_
    subst he1; have hA1 := hA0.update 5 (.bytes ekASk)
    refine evalOk_seq_k (EvalOk.randBytes (dst := 6) (nBytes := 32) (env := _)
      (post := fun bs e c => e = Function.update _ 6 (.bytes bs) ∧ bs.length = 32 ∧ c = { steps := 33, heap := 34 }) (fun _ hbs => ⟨rfl, hbs, rfl⟩))
      fun kemCoins e2 c2 ⟨he2, hKcLen, hc2⟩ => ?_
    subst he2; have hA2 := hA1.update 6 (.bytes kemCoins)
    refine evalOk_seq_k (eval_call_findHonestPrin_sig hO hC tO S b 9 7 13 _ vs.st.inner.fg.base.principals bundle.ikB
      (hA2.get 7 rfl) (hA2.get 13 rfl) hFuelFP) fun peer? e3 c3 ⟨he3, hPeerMem, hc3q, hc3b⟩ => ?_
    subst he3; have hA3 := hA2.update 9 (optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?)
    have hAfterSig : ∀ {e4 : FEnv} {c4 : FCost},
        EnvAgrees e4 [(0, sigVMStateToFVal vs), (4, preKeyBundleToFVal bundle), (5, .bytes ekASk), (6, .bytes kemCoins),
          (9, optToFVal (fun e => prinEntryToFVal e.1 e.2) peer?), (11, .nat 1), (15, .bytes bundle.spkB),
          (16, .bytes bundle.spkSig), (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig),
          (21, .bytes (sigInitSigPkB bundle peer?)), (25, sessionIdToFVal sid), (27, prinEntryToFVal uIdx uEntry)] →
        c4.q = 0 → c4.bulk = 0 → c4.steps ≤ 6 → c4.heap ≤ 4 →
        EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
          (.call 22 (cryptoBaseId + idCheckBundleSigs) [21, 15, 16, 19, 20]) e4
          ((fun sigOk => (ekASk, kemCoins, peer?, sigOk)) <$>
            checkBundleSigsSpec emitPrim (sigInitSigPkB bundle peer?) bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig)
          (fun x e5 c5 =>
            let c := c1 + (c2 + (c3 + (c4 + c5)))
            x.1.length = 32 ∧ x.2.1.length = 32 ∧ (∀ p, x.2.2.1 = some p → p ∈ vs.st.inner.fg.base.principals) ∧
            EnvAgrees e5 [(0, sigVMStateToFVal vs), (4, preKeyBundleToFVal bundle), (5, .bytes x.1), (6, .bytes x.2.1),
              (9, optToFVal (fun e => prinEntryToFVal e.1 e.2) x.2.2.1), (11, .nat 1), (19, .bytes bundle.pqspkB),
              (22, .bool x.2.2.2), (25, sessionIdToFVal sid), (27, prinEntryToFVal uIdx uEntry)] ∧ c.q ≤ 2 * mOn + 2 ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
              c.steps ≤ 2 * (mOn * primUnitStep (cS + 2) maxB) + 2 * primUnitStep (cS + 2) maxB + 20 * mOn + 95 ∧
              c.bulk ≤ 2 * (mOn * primUnitBulk cB maxB) + 2 * primUnitBulk cB maxB + mOn * maxB + 2 * maxB ∧
              c.heap ≤ 2 * (mOn * primUnitHeap (cH + 3) maxB) + 2 * primUnitHeap (cH + 3) maxB + 20 * mOn + 2 * maxB + 90)) := by
      intro e4 c4 hA4 hc4q hc4b hc4s hc4h
      refine (eval_call_checkBundleSigs_sig hO hC tO S b hFuel1 22 21 15 16 19 20 e4 (sigInitSigPkB bundle peer?)
        bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig (hA4.get 21 rfl) (hA4.get 15 rfl)
        (hA4.get 16 rfl) (hA4.get 19 rfl) (hA4.get 20 rfl)).map_comp (fun sigOk => (ekASk, kemCoins, peer?, sigOk))
        fun sigOk e5 c5 ⟨he5, hc5q, hc5b⟩ => ?_
      subst he5; have hA5 := hA4.update 22 (.bool sigOk)
      refine ⟨hEkLen, hKcLen, hPeerMem, .cons (hA5.get 0 rfl) (.cons (hA5.get 4 rfl) (.cons (hA5.get 5 rfl)
        (.cons (hA5.get 6 rfl) (.cons (hA5.get 9 rfl) (.cons (hA5.get 11 rfl) (.cons (hA5.get 19 rfl)
        (.cons (hA5.get 22 rfl) (.cons (hA5.get 25 rfl) (.cons (hA5.get 27 rfl) .nil))))))))),
        by simp only [fcost_add_q_eq, hc1, hc2, hc4q, Nat.zero_add]
           exact Nat.add_le_add (Nat.le_trans hc3q (Nat.mul_le_mul_left 2 hSt.prin_len_on)) hc5q,
        fun {maxB} hES hMB hInv hBun => ?_⟩
      rcases hBun with ⟨hIkB, hSpkB, hSpkSig, _, hPqB, hPqSig⟩
      have hSigPkLen : (sigInitSigPkB bundle peer?).length ≤ maxB := by
        cases peer? with | none => exact hIkB | some p => exact (hInv.prin_bytes p (hPeerMem p rfl)).2
      obtain ⟨hs3, hb3, hh3⟩ := hc3b hES hMB hIkB (fun e he => (hInv.prin_bytes e he).2)
      obtain ⟨hs5, hb5, hh5⟩ := hc5b hMB hSigPkLen hSpkB hSpkSig hPqB hPqSig
      have hs3' := Nat.le_trans hs3 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prin_len_on) 16)
      have hb3' := Nat.le_trans hb3 (Nat.mul_le_mul_right _ hSt.prin_len_on)
      have hh3' := Nat.le_trans hh3 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prin_len_on) 12)
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc1, hc2, hc4b, Nat.zero_add]
      refine ⟨?_, ?_, ?_⟩
      · have hL := Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs3' (Nat.add_le_add hc4s hs5)) 33) 33
        rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_comm mOn 20] at hL
        exact Nat.le_trans hL (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn]
          (33 + (33 + (ls 2 0 + ls 20 2 + 16 + (6 + (ls 2 1 + 7))))) (ls 2 0 + ls 2 1 + ls 20 2 + 95) rfl)
      · have hL := Nat.add_le_add hb3' hb5
        rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn] at hL
        exact Nat.le_trans hL (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB]
          (ls 2 0 + lv 2 + (ls 2 1 + ls 2 3)) (ls 2 0 + ls 2 1 + lv 2 + ls 2 3) rfl)
      · have hL := Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh3' (Nat.add_le_add hc4h hh5)) 34) 34
        rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_comm mOn 20] at hL
        exact Nat.le_trans hL (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB]
          (34 + (34 + (ls 2 0 + ls 20 2 + 12 + (4 + (ls 2 1 + ls 2 3))))) (ls 2 0 + ls 2 1 + ls 20 2 + ls 2 3 + 90) rfl)
    rcases optSplit peer? with hP | ⟨p, hP⟩
    · refine evalOk_peel (n := 3) (hA3.rebind 9 (.tagged 0 .unit) (by rw [hA3.get 9 rfl, hP]; rfl)) rfl fun _ hA4 => by
        refine hAfterSig (.cons (hA4.get 0 rfl) (.cons (hA4.get 4 rfl) (.cons (hA4.get 5 rfl) (.cons (hA4.get 6 rfl)
          (.cons (by rw [hA4.get 9 rfl, hP]; rfl) (.cons (hA4.get 11 rfl) (.cons (hA4.get 15 rfl)
          (.cons (hA4.get 16 rfl) (.cons (hA4.get 19 rfl) (.cons (hA4.get 20 rfl)
          (.cons (by rw [hA4.get 21 rfl, hP]; rfl) (.cons (hA4.get 25 rfl) (.cons (hA4.get 27 rfl) .nil))))))))))))) ?_ ?_ ?_ ?_
        all_goals first | rfl | exact nat_le_ble rfl
    · refine evalOk_peel (n := 3) (hA3.rebind 9 (.tagged 1 (prinEntryToFVal p.1 p.2)) (by rw [hA3.get 9 rfl, hP]; rfl)) rfl fun _ hA4 => by
        refine hAfterSig (.cons (hA4.get 0 rfl) (.cons (hA4.get 4 rfl) (.cons (hA4.get 5 rfl) (.cons (hA4.get 6 rfl)
          (.cons (by rw [hA4.get 9 rfl, hP]; rfl) (.cons (hA4.get 11 rfl) (.cons (hA4.get 15 rfl)
          (.cons (hA4.get 16 rfl) (.cons (hA4.get 19 rfl) (.cons (hA4.get 20 rfl)
          (.cons (by rw [hA4.get 21 rfl, hP]; rfl) (.cons (hA4.get 25 rfl) (.cons (hA4.get 27 rfl) .nil))))))))))))) ?_ ?_ ?_ ?_
        all_goals first | rfl | exact nat_le_ble rfl
  have hBindEq := bind_seq_4 (sampleBytes (W := W) 32) (fun _ => sampleBytes (W := W) 32)
    (fun _ _ => findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals bundle.ikB)
    (fun _ _ peer? => checkBundleSigsSpec emitPrim (sigInitSigPkB bundle peer?) bundle.spkB bundle.spkSig bundle.pqspkB bundle.pqspkSig)
    (fun ekASk kemCoins peer? sigOk => if sigOk then emitPrim (.kemEncaps bundle.pqspkB kemCoins) >>= fun enc? =>
        match enc? with | some (ss, kemCt) => sigInitiateFinishSpec emitPrim emitDdh vs sid uEntry bundle peer? ekASk ss kemCt | none => pure (vs, .noneResp)
      else pure (vs, .noneResp))
  refine (evalOk_seq_k hLeft ?_).conseq hBindEq (fun _ _ _ h => h)
  intro ⟨ekASk, kemCoins, peer?, sigOk⟩ e1 c1 ⟨hEkLen, hKcLen, _, hA1, hc1q, hc1b⟩
  cases sigOk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; refine EvalOk.ifTrue_false (hA1.get 22 rfl) ?_
    refine eval_mkNone_of (emitPrim := emitPrim) (bundle := bundle) hSt (hA1.get 0 rfl)
      (postKoskQCap mOn mOff) (postKoskStepCap cS mOn mOff) (postKoskBulkCap cB mOn mOff) (postKoskHeapCap cH mOn mOff)
      (fun c => c1 + ({ steps := 1 } + c))
      (fun _ hq => by simp only [fcost_add_q_eq, hq, Nat.add_zero, postKoskQCap]
                      exact Nat.le_trans hc1q (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2) (ls 11 0 + ls 4 1 + 13) rfl))
      (fun {maxB} _ hcs hcb hch hES hMB hInv hBun => by
        obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv hBun
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hcs, hcb, hch, Nat.zero_add, Nat.add_zero,
          postKoskStepCap, postKoskBulkCap, postKoskHeapCap]
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn]
          exact Nat.le_trans (Nat.add_le_add_right hs1 _) (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
            (ls 2 0 + ls 2 1 + ls 20 2 + 95 + (1 + 5)) (ls 12 0 + ls 13 1 + ls 171 2 + lv 3 + 720) rfl)
        · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn, Nat.add_mul (10 * mOn) 3, Nat.mul_assoc 10 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
          exact Nat.le_trans hb1 (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
            (ls 2 0 + ls 2 1 + lv 2 + ls 2 3) (ls 12 0 + ls 13 1 + (ls 10 2 + ls 3 3) + lv 4 + 120) rfl)
        · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn]
          exact Nat.le_trans (Nat.add_le_add_right hh1 _) (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
            (ls 2 0 + ls 2 1 + ls 20 2 + ls 2 3 + 90 + 8) (ls 12 0 + ls 13 1 + ls 171 2 + ls 2 3 + lv 4 + 800) rfl))
  | true =>
    simp only [↓reduceIte]; refine EvalOk.ifTrue_true (hA1.get 22 rfl) ?_
    refine evalOk_seq_k (eval_call_kemEncaps_sig hO hC tO S b 23 19 6 e1 bundle.pqspkB kemCoins (hA1.get 19 rfl) (hA1.get 6 rfl))
      fun enc? e2 c2 ⟨he2, hEncSupp, hc2q, hc2b⟩ => ?_
    subst he2; have hA2 := hA1.update 23 (optToFVal bytesPairToFVal enc?)
    cases hEnc : enc? with
    | none =>
      simp only [hEnc] at hA2
      refine evalOk_peel (n := 2) (hA2.rebind 23 (.tagged 0 .unit) (by rw [hA2.get 23 rfl]; rfl)) rfl fun e3 hA3 =>
        EvalOk.ifTrue_false (hA3.get 12 rfl)
          (eval_mkNone_of (emitPrim := emitPrim) (bundle := bundle) hSt (hA3.get 0 rfl)
            (postKoskQCap mOn mOff) (postKoskStepCap cS mOn mOff) (postKoskBulkCap cB mOn mOff) (postKoskHeapCap cH mOn mOff)
            (fun c => c1 + ({ steps := 1 } + (c2 + ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + ({ steps := 1 } + c)))))
            (fun _ hq => by simp only [fcost_add_q_eq, hq, Nat.zero_add, Nat.add_zero, postKoskQCap]
                            exact Nat.le_trans (Nat.add_le_add hc1q hc2q) (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2 + 1) (ls 11 0 + ls 4 1 + 13) rfl))
            (fun {maxB} _ hcs hcb hch hES hMB hInv hBun => by
              obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv hBun
              obtain ⟨hs2, hb2, hh2⟩ := hc2b hMB hBun.2.2.2.2.1 (le_maxB_of_le_32 (Nat.le_of_eq hKcLen) hMB)
              have hs2' := Nat.le_trans hs2 (primUnitStep_mono (Nat.le_add_right cS 2))
              have hh2' := Nat.le_trans hh2 (primUnitHeap_mono (Nat.le_add_right cH 3))
              simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hcs, hcb, hch, Nat.zero_add, Nat.add_zero,
                postKoskStepCap, postKoskBulkCap, postKoskHeapCap]
              refine ⟨?_, ?_, ?_⟩
              · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn]
                exact Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add_right hs2' _) 1))
                  (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                    (ls 2 0 + ls 2 1 + ls 20 2 + 95 + (1 + (lv 1 + (1 + 1 + (1 + 5))))) (ls 12 0 + ls 13 1 + ls 171 2 + lv 3 + 720) rfl)
              · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn, Nat.add_mul (10 * mOn) 3, Nat.mul_assoc 10 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
                exact Nat.le_trans (Nat.add_le_add hb1 hb2)
                  (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
                    (ls 2 0 + ls 2 1 + lv 2 + ls 2 3 + lv 1) (ls 12 0 + ls 13 1 + (ls 10 2 + ls 3 3) + lv 4 + 120) rfl)
              · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn]
                exact Nat.le_trans (Nat.add_le_add hh1 (Nat.add_le_add_right hh2' _))
                  (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                    (ls 2 0 + ls 2 1 + ls 20 2 + ls 2 3 + 90 + (lv 1 + (2 + 2 + 8))) (ls 12 0 + ls 13 1 + ls 171 2 + ls 2 3 + lv 4 + 800) rfl)))
    | some p =>
      simp only [hEnc] at hA2
      rcases p with ⟨ss, kemCt⟩
      refine evalOk_peel (n := 2) (hA2.rebind 23 (.tagged 1 (.tuple [.bytes ss, .bytes kemCt])) (by rw [hA2.get 23 rfl]; rfl)) rfl fun e3 hA3 =>
        EvalOk.ifTrue_true (hA3.get 12 rfl) (evalOk_peel (n := 4) hA3 rfl fun e4 hA4 => ?_)
      refine EvalOk.call (sigFProg_get_initiateFinish tO S b) rfl ?_
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        hA4.get 0 rfl, hA4.get 25 rfl, hA4.get 27 rfl, hA4.get 4 rfl, hA4.get 9 rfl, hA4.get 23 rfl]
      refine (eval_sigInitiateFinishFn hO hC hDdh tO b hFuel' vs hSt sid hNotMem uIdx uEntry bundle peer? ekASk ss kemCt).conseq rfl
        fun r e5 c5 ⟨he5_0, hTp, hSb, hSt', hc5q, hc5b⟩ => ?_
      refine ⟨by simpa only [Function.update_self] using he5_0, hTp, hSb, hSt', ?_, fun {maxB} hES hMB hInv hBun => ?_⟩
      · simp only [fcost_add_q_eq, Nat.zero_add, postKoskQCap]
        exact Nat.le_trans (Nat.add_le_add hc1q (Nat.add_le_add hc2q hc5q))
          (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2 + (1 + (ls 9 0 + ls 4 1 + 10))) (ls 11 0 + ls 4 1 + 13) rfl)
      · obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv hBun
        obtain ⟨hs2, hb2, hh2⟩ := hc2b hMB hBun.2.2.2.2.1 (le_maxB_of_le_32 (Nat.le_of_eq hKcLen) hMB)
        have hs2' := Nat.le_trans hs2 (primUnitStep_mono (Nat.le_add_right cS 2))
        have hh2' := Nat.le_trans hh2 (primUnitHeap_mono (Nat.le_add_right cH 3))
        have hUBytes := hInv.prin_bytes (uIdx, uEntry) hUIn
        have hKemShort := shortAns_kemEncaps_len (hES (.kemEncaps bundle.pqspkB kemCoins) _ (hEnc ▸ hEncSupp))
        obtain ⟨hInv', hRespB, hs5, hb5, hh5⟩ := hc5b hES hMB hInv hBun hUBytes.1 hUBytes.2
          (Nat.le_of_eq hEkLen) hKemShort.1 (le_maxB_of_le_2pow14 hKemShort.2 hMB)
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, postKoskStepCap, postKoskBulkCap, postKoskHeapCap]
        rw [Nat.add_mul (10 * mOn) 10, Nat.mul_assoc 10 mOn] at hs5 hb5 hh5
        rw [Nat.add_mul (9 * mOn) 1, Nat.one_mul, Nat.mul_assoc 9 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hb5
        refine ⟨hInv', hRespB, ?_, ?_, ?_⟩
        · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn]
          exact Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hs2' (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hs5 _) _) _) _)) 1))
            (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
              (ls 2 0 + ls 2 1 + ls 20 2 + 95 + (1 + (lv 1 + (1 + 1 + (1 + (1 + 1 + 1 + (3 + 1) + (2 + 6 + (ls 10 0 + ls 10 1 + ls 151 2 + lv 3 + 560))))))))
              (ls 12 0 + ls 13 1 + ls 171 2 + lv 3 + 720) rfl)
        · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn, Nat.add_mul (10 * mOn) 3, Nat.mul_assoc 10 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
          exact Nat.le_trans (Nat.add_le_add hb1 (Nat.add_le_add hb2 hb5))
            (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 2 0 + ls 2 1 + lv 2 + ls 2 3 + (lv 1 + (ls 10 0 + ls 10 1 + (ls 9 2 + lv 3) + lv 4 + 100)))
              (ls 12 0 + ls 13 1 + (ls 10 2 + ls 3 3) + lv 4 + 120) rfl)
        · rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn]
          exact Nat.le_trans (Nat.add_le_add hh1 (Nat.add_le_add hh2' (Nat.add_le_add_left (Nat.add_le_add_left hh5 _) _)))
            (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
              (ls 2 0 + ls 2 1 + ls 20 2 + ls 2 3 + 90 + (lv 1 + (2 + 2 + (2 + 3 + (ls 10 0 + ls 10 1 + ls 151 2 + lv 4 + 650)))))
              (ls 12 0 + ls 13 1 + ls 171 2 + ls 2 3 + lv 4 + 800) rfl)

/-! ## 5. Forgery-Extract, Post-Session, & Full `sigHandleInitiateFn` Evaluation -/

private def initEfStmt : FStmt :=
  seqList [.getField 5 0 16, .getField 6 0 17, .getField 7 0 1, .getField 8 0 2,
    .call 9 idSigExtractForgery [5, 6, 7, 8, 4], .getTag 10 9, .constNat 11 1, .natOp 12 .eq 10 11]

private def initKoskStmt : FStmt :=
  seqList [.getPay 27 27, .getField 21 0 3, .getField 22 0 10,
    .call 24 idKoskBundleOk [7, 8, 21, 22, 4], .ifTrue 24 initPostKoskStmt (mkRespNone 0 0 27 28)]

private theorem eval_init_extractForgery
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (isOpk : Bool) (u : Fin S.N_id) (iVal : Nat) (bundle : PreKeyBundleInput)
    (hFuelEF : max (vs.st.inner.fg.base.principals.length + 3) (vs.st.inner.fg.base.spkBundles.length + 1) ≤ fuel') :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) initEfStmt
      (mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .nat u.val, .nat iVal, preKeyBundleToFVal bundle])
      (sigExtractForgerySpec emitPrim vs.st.resolvedPrin? vs.st.inner.targetPk
        vs.st.inner.fg.base.principals vs.st.inner.fg.base.spkBundles bundle)
      (fun fg? e1 c1 =>
        EnvAgrees e1 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val), (3, .nat iVal),
          (4, preKeyBundleToFVal bundle),
          (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
          (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
          (9, optToFVal bytesPairToFVal fg?), (11, .nat 1), (12, .bool fg?.isSome)] ∧
        c1.q ≤ 2 * mOn + 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → ∀ fg, fg? = some fg → fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs →
          c1.steps ≤ 2 * (mOn * primUnitStep (cS + 2) maxB) + 2 * primUnitStep (cS + 2) maxB + 56 * mOn + 174 ∧
          c1.bulk ≤ 2 * (mOn * primUnitBulk cB maxB) + 2 * primUnitBulk cB maxB + 3 * (mOn * maxB) + 3240 ∧
          c1.heap ≤ 2 * (mOn * primUnitHeap (cH + 3) maxB) + 2 * primUnitHeap (cH + 3) maxB + 36 * mOn + 3366)) := by
  dsimp only [initEfStmt, seqList]
  refine evalOk_peel (n := 4) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .nat u.val, .nat iVal, preKeyBundleToFVal bundle]) rfl fun e0 hA0 => ?_
  refine (evalOk_seq_k (eval_call_extractForgery_sig hO hC tO S b 9 5 6 7 8 4 e0 vs.st.resolvedPrin?
    vs.st.inner.targetPk vs.st.inner.fg.base.principals vs.st.inner.fg.base.spkBundles bundle
    (hA0.get 5 rfl) (hA0.get 6 rfl) (hA0.get 7 rfl) (hA0.get 8 rfl) (hA0.get 4 rfl) hFuelEF) ?_).conseq (bind_pure _) (fun _ _ _ h => h)
  intro fg? e1 c1 ⟨he1, hc1q, hFgB, hc1b⟩
  subst he1; have hA1 := hA0.update 9 (optToFVal bytesPairToFVal fg?)
  have hTail : ∀ {e2 : FEnv} {c2 : FCost},
      EnvAgrees e2 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val), (3, .nat iVal),
        (4, preKeyBundleToFVal bundle),
        (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
        (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
        (9, optToFVal bytesPairToFVal fg?), (11, .nat 1), (12, .bool fg?.isSome)] →
      c2.q = 0 → c2.bulk = 0 → c2.steps = 3 → c2.heap = 6 →
      EnvAgrees e2 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val), (3, .nat iVal),
        (4, preKeyBundleToFVal bundle),
        (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
        (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
        (9, optToFVal bytesPairToFVal fg?), (11, .nat 1), (12, .bool fg?.isSome)] ∧
      ({ } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + (c1 + c2)).q ≤ 2 * mOn + 2 ∧
      (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → ∀ fg, fg? = some fg → fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB) ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs →
        ({ } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + (c1 + c2)).steps ≤
          2 * (mOn * primUnitStep (cS + 2) maxB) + 2 * primUnitStep (cS + 2) maxB + 56 * mOn + 174 ∧
        ({ } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + (c1 + c2)).bulk ≤
          2 * (mOn * primUnitBulk cB maxB) + 2 * primUnitBulk cB maxB + 3 * (mOn * maxB) + 3240 ∧
        ({ } + { steps := 1 } + { steps := 1 } + { steps := 1 } + { steps := 1 } + (c1 + c2)).heap ≤
          2 * (mOn * primUnitHeap (cH + 3) maxB) + 2 * primUnitHeap (cH + 3) maxB + 36 * mOn + 3366) := by
    intro e2 c2 hA2 hc2q hc2b hc2s hc2h
    refine ⟨hA2, by simp only [fcost_add_q_eq, hc2q, Nat.zero_add, Nat.add_zero]
                    exact Nat.le_trans hc1q (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hSt.prin_len_on) 2),
      hFgB, fun {maxB} hES hMB hInv => ?_⟩
    obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv.targetPk_le (fun e he => (hInv.prin_bytes e he).2)
      (fun e he => ⟨(hInv.spk_bytes e he).2.1, (hInv.spk_bytes e he).2.2.2⟩)
    have hs1' := Nat.le_trans hs1 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ hSt.prin_len_on) (Nat.mul_le_mul_left 2 (primUnitStep_mono (Nat.le_add_right cS 2))))
      (Nat.mul_le_mul_left 36 hSt.spk_len_on)) 167)
    have hb1' := Nat.le_trans hb1 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ hSt.prin_len_on) (Nat.le_refl _))
      (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 2 hSt.spk_len_on))) 3240)
    have hh1' := Nat.le_trans hh1 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ hSt.prin_len_on) (Nat.mul_le_mul_left 2 (primUnitHeap_mono (Nat.le_add_right cH 3))))
      (Nat.mul_le_mul_left 16 hSt.spk_len_on)) 3360)
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc2s, hc2b, hc2h, Nat.zero_add, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · have hL := Nat.add_le_add_left (Nat.add_le_add_right hs1' 3) (1 + 1 + 1 + 1)
      rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_comm mOn 20] at hL
      exact Nat.le_trans hL (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn]
        (1 + 1 + 1 + 1 + (ls 2 0 + ls 20 2 + ls 2 1 + ls 36 2 + 167 + 3)) (ls 2 0 + ls 2 1 + ls 56 2 + 174) rfl)
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_assoc 2 mOn] at hb1'
      exact Nat.le_trans hb1' (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB]
        (ls 2 0 + lv 2 + ls 2 1 + ls 2 2 + 3240) (ls 2 0 + ls 2 1 + ls 3 2 + 3240) rfl)
    · have hL := Nat.add_le_add_right hh1' 6
      rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_comm mOn 20] at hL
      exact Nat.le_trans hL (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn]
        (ls 2 0 + ls 20 2 + ls 2 1 + ls 16 2 + 3360 + 6) (ls 2 0 + ls 2 1 + ls 36 2 + 3366) rfl)
  rcases optSplit fg? with hFg | ⟨fg, hFg⟩
  · refine evalOk_block (hA1.rebind 9 (.tagged 0 .unit) (by rw [hA1.get 9 rfl, hFg]; rfl)) rfl rfl fun _ hA2 =>
      hTail (.cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (hA2.get 4 rfl) (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl)
        (.cons (by rw [hA2.get 9 rfl, hFg]; rfl) (.cons (hA2.get 11 rfl) (.cons (by rw [hA2.get 12 rfl, hFg]; rfl) .nil)))))))))) rfl rfl rfl rfl
  · refine evalOk_block (hA1.rebind 9 (.tagged 1 (.tuple [.bytes fg.1, .bytes fg.2])) (by rw [hA1.get 9 rfl, hFg]; rfl)) rfl rfl fun _ hA2 =>
      hTail (.cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (hA2.get 4 rfl) (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl)
        (.cons (by rw [hA2.get 9 rfl, hFg]; rfl) (.cons (hA2.get 11 rfl) (.cons (by rw [hA2.get 12 rfl, hFg]; rfl) .nil)))))))))) rfl rfl rfl rfl

private theorem eval_init_postSess
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat} (hFuel : mOff + mOn + 5 ≤ fuel' + 1)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (sid : SessionId S) (hNotMem : sid ∉ vs.st.inner.fg.base.sessions.map (·.sid))
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (e4 : FEnv)
    (hA4 : EnvAgrees e4 [(0, sigVMStateToFVal vs), (2, .nat u.val), (4, preKeyBundleToFVal bundle),
      (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
      (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
      (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
      (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig), (25, sessionIdToFVal sid)]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
      (seqList [.call 27 idSigFindPrinById [7, 2], .getTag 22 27, .natOp 23 .eq 22 11,
        .ifTrue 23 initKoskStmt (mkRespNone 0 0 27 28)]) e4
      (match vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
       | none => pure (vs, KeyIndResponse.noneResp)
       | some (_, uEntry) =>
           koskBundleOkSpec emitPrim vs.st.inner.fg.base.principals vs.st.inner.fg.base.spkBundles
             vs.st.inner.fg.base.opkEntries (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) bundle >>= fun koskOk =>
           if koskOk then sigHandleInitiatePostKoskSpec emitPrim emitDdh vs sid uEntry bundle
           else pure (vs, KeyIndResponse.noneResp))
      (InitPost emitPrim vs bundle mOn mOff (postSessQCap mOn mOff)
        (postSessStepCap cS mOn mOff) (postSessBulkCap cB mOn mOff) (postSessHeapCap cH mOn mOff)) := by
  have hFuel' : mOff + mOn + 4 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hOnFuel3 : mOn + 3 ≤ fuel' := Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (nat_le_ble rfl)) hFuel'
  have hFuelPrin : vs.st.inner.fg.base.principals.length ≤ fuel' := Nat.le_trans hSt.prin_len_on (Nat.le_trans (Nat.le_add_right mOn 3) hOnFuel3)
  have hFuelKosk : max (max vs.st.inner.fg.base.principals.length
      (max vs.st.inner.fg.base.spkBundles.length vs.st.inner.fg.base.opkEntries.length))
      (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)).length + 3 ≤ fuel' := by
    rw [List.length_map]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hSt.prin_len_on, Nat.max_le.mpr ⟨hSt.spk_len_on, hSt.opk_len_on⟩⟩, hSt.advKeyPows_len⟩) 3) hOnFuel3
  dsimp only [seqList]
  rcases ShcrPureHelpers.eval_findPrinByIdFn (oracleSem := oracleSem) (p := sigFProg tO S b)
    vs.st.inner.fg.base.principals u.val hFuelPrin with ⟨eFP, cFP, hFP, heFP0, hcFPs, hcFPb, hcFPq, hcFPh⟩
  have hCallFP := ShcrPureHelpers.evalFStmt_call_pure (oracleSem := oracleSem) (dst := 27) (args := [7, 2])
    (env := e4) (sigFProg_get_findPrinById tO S b) rfl
    (by simp only [List.map_cons, List.map_nil, hA4.get 7 rfl, hA4.get 2 rfl]; exact hFP)
  have hFPs' := Nat.le_trans hcFPs (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prin_len_on) 10)
  have hFPh' := Nat.le_trans hcFPh (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prin_len_on) 12)
  refine evalOk_seq_pureStmt hCallFP ?_
  have hA5 := hA4.update 27 (eFP 0)
  cases hPrin : vs.st.inner.fg.base.principals.find? (fun e => e.1 == u.val) with
  | none =>
    refine evalOk_peel (n := 2) (hA5.rebind 27 (.tagged 0 .unit) (by rw [Function.update_self, heFP0, hPrin]; rfl)) rfl fun e6 hA6 =>
      EvalOk.ifTrue_false (hA6.get 23 rfl)
        (eval_mkNone_of (emitPrim := emitPrim) (bundle := bundle) hSt (hA6.get 0 rfl)
          (postSessQCap mOn mOff) (postSessStepCap cS mOn mOff) (postSessBulkCap cB mOn mOff) (postSessHeapCap cH mOn mOff)
          (fun c => ({ steps := 2 + [7, 2].length } + cFP) + ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + ({ steps := 1 } + c)))
          (fun _ hq => by simp only [fcost_add_q_eq, hcFPq, hq, Nat.zero_add]; exact Nat.zero_le _)
          (fun {maxB} _ hcs hcb hch _ _ _ _ => by
            simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hcFPb, hcs, hcb, hch,
              List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, postSessStepCap, postSessBulkCap, postSessHeapCap]
            exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hFPs' _) _)
                (linLe_sound [(18 * mOn + 16) * primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                  (2 + 2 + (ls 10 1 + 10) + (1 + 1 + (1 + 5))) (lv 0 + ls 271 1 + lv 2 + 920) rfl),
              Nat.zero_le _,
              Nat.le_trans (Nat.add_le_add_right hFPh' _)
                (linLe_sound [(18 * mOn + 16) * primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                  (ls 12 1 + 12 + (2 + 2 + 8)) (lv 0 + ls 279 1 + ls 2 2 + lv 3 + 1000) rfl)⟩))
  | some pU =>
    rcases pU with ⟨uIdx, uEntry⟩; have hUIn := List.mem_of_find?_eq_some hPrin
    refine evalOk_peel (n := 2) (hA5.rebind 27 (.tagged 1 (prinEntryToFVal uIdx uEntry)) (by rw [Function.update_self, heFP0, hPrin]; rfl)) rfl fun e6 hA6 =>
      EvalOk.ifTrue_true (hA6.get 23 rfl) (evalOk_peel (n := 3) hA6 rfl fun e7 hA7 => ?_)
    have hK := eval_call_koskBundleOk_sig hO hC tO S b 24 7 8 21 22 4 e7 vs.st.inner.fg.base.principals
      vs.st.inner.fg.base.spkBundles vs.st.inner.fg.base.opkEntries (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1))
      bundle (hA7.get 7 rfl) (hA7.get 8 rfl) (hA7.get 21 rfl)
      (by rw [hA7.get 22 rfl, List.map_map]; rfl) (hA7.get 4 rfl) hFuelKosk
    refine evalOk_seq_k hK fun koskOk e8 c8 ⟨he8, hc8q, hc8b⟩ => ?_
    subst he8; have hA8 := hA7.update 24 (.bool koskOk)
    have hSum3M : vs.st.inner.fg.base.principals.length + vs.st.inner.fg.base.spkBundles.length +
        vs.st.inner.fg.base.opkEntries.length ≤ 3 * mOn :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add hSt.prin_len_on hSt.spk_len_on) hSt.opk_len_on)
        (linLe_sound [mOn] (lv 0 + lv 0 + lv 0) (ls 3 0) rfl)
    have hc8q' : c8.q ≤ 6 * mOn + 3 :=
      Nat.le_trans hc8q (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hSum3M) 3)
        (by rw [← Nat.mul_assoc]))
    have hKoskBnd : ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
        c8.steps ≤ 6 * (mOn * primUnitStep (cS + 2) maxB) + 3 * primUnitStep (cS + 2) maxB + 90 * mOn + 167 ∧
        c8.bulk ≤ 6 * (mOn * primUnitBulk cB maxB) + 3 * primUnitBulk cB maxB + 6 * (mOn * maxB) ∧
        c8.heap ≤ 6 * (mOn * primUnitHeap (cH + 3) maxB) + 3 * primUnitHeap (cH + 3) maxB + 96 * mOn + 160 := by
      intro maxB hES hMB hInv hBun
      obtain ⟨hs8, hb8, hh8⟩ := hc8b hES hMB hBun (fun e he => (hInv.prin_bytes e he).2)
        (fun e he => (hInv.spk_bytes e he).2.1) (fun e he => (hInv.opk_bytes e he).2)
      rw [List.length_map] at hs8 hb8 hh8
      have hs8' := Nat.le_trans hs8 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hSum3M) (Nat.le_refl _)) (Nat.mul_le_mul_left 30 hSt.advKeyPows_len)) 167)
      have hb8' := Nat.le_trans hb8 (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hSum3M) (Nat.le_refl _)) (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 3 hSt.advKeyPows_len)))
      have hh8' := Nat.le_trans hh8 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hSum3M) (Nat.le_refl _)) (Nat.mul_le_mul_left 36 hSt.advKeyPows_len)) 160)
      rw [Nat.mul_add (3 * mOn), Nat.mul_assoc 3 mOn, Nat.mul_left_comm mOn 2, ← Nat.mul_assoc 3 2, Nat.mul_right_comm 3 mOn 20] at hs8' hh8'
      rw [Nat.mul_add (3 * mOn), Nat.mul_assoc 3 mOn, Nat.mul_left_comm mOn 2, ← Nat.mul_assoc 3 2, Nat.mul_assoc 3 mOn] at hb8'
      exact ⟨Nat.le_trans hs8' (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn] (ls 6 0 + ls 60 2 + ls 3 1 + ls 30 2 + 167) (ls 6 0 + ls 3 1 + ls 90 2 + 167) rfl),
        Nat.le_trans hb8' (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB] (ls 6 0 + ls 3 2 + ls 3 1 + ls 3 2) (ls 6 0 + ls 3 1 + ls 6 2) rfl),
        Nat.le_trans hh8' (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn] (ls 6 0 + ls 60 2 + ls 3 1 + ls 36 2 + 160) (ls 6 0 + ls 3 1 + ls 96 2 + 160) rfl)⟩
    cases koskOk with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; refine EvalOk.ifTrue_false (hA8.get 24 rfl) ?_
      refine eval_mkNone_of (emitPrim := emitPrim) (bundle := bundle) hSt (hA8.get 0 rfl)
        (postSessQCap mOn mOff) (postSessStepCap cS mOn mOff) (postSessBulkCap cB mOn mOff) (postSessHeapCap cH mOn mOff)
        (fun c => ({ steps := 2 + [7, 2].length } + cFP) + ({ } + { steps := 1, heap := 2 } + { steps := 1, heap := 2 } + ({ steps := 1 } + ({ } + { steps := 1 } + { steps := 1 } + { steps := 1 } + (c8 + ({ steps := 1 } + c))))))
        (fun _ hq => by simp only [fcost_add_q_eq, hcFPq, hq, Nat.zero_add, Nat.add_zero, postSessQCap]
                        exact Nat.le_trans hc8q' (linLe_sound [mOn, mOff + mOn] (ls 6 0 + 3) (ls 17 0 + ls 4 1 + 16) rfl))
        (fun {maxB} _ hcs hcb hch hES hMB hInv hBun => by
          obtain ⟨hs8', hb8', hh8'⟩ := hKoskBnd hES hMB hInv hBun
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hcFPb, hcs, hcb, hch,
            List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, postSessStepCap, postSessBulkCap, postSessHeapCap]
          refine ⟨?_, ?_, ?_⟩
          · rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn]
            exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hFPs' _) (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hs8' _) _) 1) _))
              (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                (2 + 2 + (ls 10 2 + 10) + (1 + 1 + (1 + (1 + 1 + 1 + (ls 6 0 + ls 3 1 + ls 90 2 + 167 + (1 + 5))))))
                (ls 18 0 + ls 16 1 + ls 271 2 + lv 3 + 920) rfl)
          · rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn, Nat.add_mul (16 * mOn) 3, Nat.mul_assoc 16 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
            exact Nat.le_trans hb8' (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 6 0 + ls 3 1 + ls 6 2) (ls 18 0 + ls 16 1 + (ls 16 2 + ls 3 3) + lv 4 + 120) rfl)
          · rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn]
            exact Nat.le_trans (Nat.add_le_add hFPh' (Nat.add_le_add_left (Nat.add_le_add_right hh8' _) _))
              (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                (ls 12 2 + 12 + (2 + 2 + (ls 6 0 + ls 3 1 + ls 96 2 + 160 + 8)))
                (ls 18 0 + ls 16 1 + ls 279 2 + ls 2 3 + lv 4 + 1000) rfl))
    | true =>
      simp only [↓reduceIte]; refine EvalOk.ifTrue_true (hA8.get 24 rfl) ?_
      have hA8pk : EnvAgrees (Function.update e7 24 (.bool true)) [(0, sigVMStateToFVal vs), (4, preKeyBundleToFVal bundle),
          (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
          (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
          (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
          (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig), (25, sessionIdToFVal sid), (27, prinEntryToFVal uIdx uEntry)] :=
        .cons (hA8.get 0 rfl) (.cons (hA8.get 4 rfl) (.cons (hA8.get 7 rfl) (.cons (hA8.get 8 rfl)
        (.cons (hA8.get 11 rfl) (.cons (hA8.get 13 rfl) (.cons (hA8.get 15 rfl) (.cons (hA8.get 16 rfl)
        (.cons (hA8.get 19 rfl) (.cons (hA8.get 20 rfl) (.cons (hA8.get 25 rfl) (.cons (hA8.get 27 rfl) .nil)))))))))))
      refine (eval_initPostKosk hO hC hDdh tO b hFuel vs hSt sid hNotMem uIdx uEntry hUIn bundle _ hA8pk).conseq rfl
        fun r e9 c9 ⟨he9_0, hTp, hSb, hSt', hc9q, hc9b⟩ => ?_
      refine ⟨he9_0, hTp, hSb, hSt', ?_, fun {maxB} hES hMB hInv hBun => ?_⟩
      · simp only [fcost_add_q_eq, hcFPq, Nat.zero_add, postSessQCap, postKoskQCap] at hc9q ⊢
        exact Nat.le_trans (Nat.add_le_add hc8q' hc9q)
          (linLe_sound [mOn, mOff + mOn] (ls 6 0 + 3 + (ls 11 0 + ls 4 1 + 13)) (ls 17 0 + ls 4 1 + 16) rfl)
      · obtain ⟨hs8', hb8', hh8'⟩ := hKoskBnd hES hMB hInv hBun
        obtain ⟨hInv', hRespB, hs9, hb9, hh9⟩ := hc9b hES hMB hInv hBun
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hcFPb,
          List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
          postSessStepCap, postSessBulkCap, postSessHeapCap, postKoskStepCap, postKoskBulkCap, postKoskHeapCap] at hs9 hb9 hh9 ⊢
        rw [Nat.add_mul (12 * mOn) 13, Nat.mul_assoc 12 mOn] at hs9 hb9 hh9
        rw [Nat.add_mul (10 * mOn) 3, Nat.mul_assoc 10 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hb9
        refine ⟨hInv', hRespB, ?_, ?_, ?_⟩
        · rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn]
          exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hFPs' _) (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs8' (Nat.add_le_add_left hs9 1)) _) 1) _))
            (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
              (2 + 2 + (ls 10 2 + 10) + (1 + 1 + (1 + (1 + 1 + 1 + (ls 6 0 + ls 3 1 + ls 90 2 + 167 + (1 + (ls 12 0 + ls 13 1 + ls 171 2 + lv 3 + 720)))))))
              (ls 18 0 + ls 16 1 + ls 271 2 + lv 3 + 920) rfl)
        · rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn, Nat.add_mul (16 * mOn) 3, Nat.mul_assoc 16 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
          exact Nat.le_trans (Nat.add_le_add hb8' hb9)
            (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 6 0 + ls 3 1 + ls 6 2 + (ls 12 0 + ls 13 1 + (ls 10 2 + ls 3 3) + lv 4 + 120))
              (ls 18 0 + ls 16 1 + (ls 16 2 + ls 3 3) + lv 4 + 120) rfl)
        · rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn]
          exact Nat.le_trans (Nat.add_le_add hFPh' (Nat.add_le_add_left (Nat.add_le_add hh8' hh9) _))
            (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
              (ls 12 2 + 12 + (2 + 2 + (ls 6 0 + ls 3 1 + ls 96 2 + 160 + (ls 12 0 + ls 13 1 + ls 171 2 + ls 2 3 + lv 4 + 800))))
              (ls 18 0 + ls 16 1 + ls 279 2 + ls 2 3 + lv 4 + 1000) rfl)

theorem eval_sigHandleInitiateFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (hFuel : mOff + mOn + 5 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (iVal : Nat)
    (hSid : sessionIdToFVal sid = .tagged (if isOpk then 0 else 1) (.tuple [.nat u.val, .nat iVal]))
    (bundle : PreKeyBundleInput) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleInitiateFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .nat u.val, .nat iVal, preKeyBundleToFVal bundle])
      (sigHandleInitiateSpec emitPrim emitDdh vs isOpk sid u bundle)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 19 * mOn + 4 * (mOff + mOn) + 18 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ (20 * mOn + 18) * primUnitStep (cS + 2) maxB + 370 * mOn +
            (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 1200 ∧
          c.bulk ≤ (20 * mOn + 18) * primUnitBulk cB maxB + (19 * mOn + 3) * maxB +
            (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 3500 ∧
          c.heap ≤ (20 * mOn + 18) * primUnitHeap (cH + 3) maxB + 360 * mOn + 2 * maxB +
            (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 4600)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 (mOff + mOn + 4)) hFuel)
  have hFuel' : mOff + mOn + 4 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hOnFuel3 : mOn + 3 ≤ fuel' := Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (nat_le_ble rfl)) hFuel'
  have hFuelEF : max (vs.st.inner.fg.base.principals.length + 3) (vs.st.inner.fg.base.spkBundles.length + 1) ≤ fuel' :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_right hSt.prin_len_on 3) hOnFuel3,
      Nat.le_trans (Nat.add_le_add hSt.spk_len_on (nat_le_ble rfl)) hOnFuel3⟩
  have hFuelSess : vs.st.inner.fg.base.sessions.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add hSt.sess_len_on (nat_le_ble rfl)) hOnFuel3
  dsimp only [sigHandleInitiateFn, sigHandleInitiateSpec, seqList]
  refine evalOk_seq_k (eval_init_extractForgery hO hC tO b vs hSt isOpk u iVal bundle hFuelEF)
    fun fg? e1 c1 ⟨hA1, hc1q, hFgB, hc1b⟩ => ?_
  cases fg? with
  | some fg =>
    refine EvalOk.ifTrue_true (hA1.get 12 rfl) (evalOk_block hA1 rfl rfl fun _ hA2 => by
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
        List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
      refine ⟨by rw [hA2.get 0 rfl]; dsimp only [sigVMStateToFVal, sigSetForgery, keyIndRespToFVal, List.set],
        rfl, rfl, sigSetForgery_struct hSt fg,
        Nat.le_trans hc1q (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2) (ls 19 0 + ls 4 1 + 18) rfl),
        fun {maxB} hES hMB hInv _ => ?_⟩
      obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv
      refine ⟨sigSetForgery_inv hInv (hFgB hMB fg rfl), trivial, ?_, ?_, ?_⟩
      · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
        exact Nat.le_trans (Nat.add_le_add_right hs1 _) (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
          (ls 2 0 + ls 2 1 + ls 56 2 + 174 + 7) (ls 20 0 + ls 18 1 + ls 370 2 + lv 3 + 1200) rfl)
      · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn, Nat.add_mul (19 * mOn) 3, Nat.mul_assoc 19 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
        exact Nat.le_trans (Nat.add_le_add_right hb1 _) (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
          (ls 2 0 + ls 2 1 + ls 3 2 + 3240 + 20) (ls 20 0 + ls 18 1 + (ls 19 2 + ls 3 3) + lv 4 + 3500) rfl)
      · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
        exact Nat.le_trans (Nat.add_le_add_right hh1 _) (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
          (ls 2 0 + ls 2 1 + ls 36 2 + 3366 + 30) (ls 20 0 + ls 18 1 + ls 360 2 + ls 2 3 + lv 4 + 4600) rfl))
  | none =>
    dsimp only
    refine EvalOk.ifTrue_false (hA1.get 12 rfl) ?_
    have hA1u : EnvAgrees e1 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val), (3, .nat iVal),
        (4, preKeyBundleToFVal bundle),
        (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
        (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)), (11, .nat 1)] :=
      .cons (hA1.get 0 rfl) (.cons (hA1.get 1 rfl) (.cons (hA1.get 2 rfl) (.cons (hA1.get 3 rfl)
      (.cons (hA1.get 4 rfl) (.cons (hA1.get 7 rfl) (.cons (hA1.get 8 rfl) (.cons (hA1.get 11 rfl) .nil)))))))
    refine evalOk_seq_unit (eval_init_unpack vs isOpk u iVal bundle e1 hA1u) fun _ e2 c2 ⟨hA2, hc2q, hc2b, hc2s, hc2h⟩ => ?_
    cases hMode : (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine EvalOk.ifTrue_false (by rw [hA2.get 24 rfl, hMode]) ?_
      refine eval_mkNone_of (emitPrim := emitPrim) (bundle := bundle) hSt (hA2.get 0 rfl)
        (fullInitQCap mOn mOff) (fullInitStepCap cS mOn mOff) (fullInitBulkCap cB mOn mOff) (fullInitHeapCap cH mOn mOff)
        (fun c => c1 + ({ steps := 1 } + (c2 + ({ steps := 1 } + c))))
        (fun _ hq => by simp only [fcost_add_q_eq, hc2q, hq, Nat.add_zero, fullInitQCap]
                        exact Nat.le_trans hc1q (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2) (ls 19 0 + ls 4 1 + 18) rfl))
        (fun {maxB} _ hcs hcb hch hES hMB hInv _ => by
          obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc2b, hcs, hcb, hch, Nat.zero_add, Nat.add_zero,
            fullInitStepCap, fullInitBulkCap, fullInitHeapCap]
          refine ⟨?_, ?_, ?_⟩
          · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
            exact Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add_right hc2s _) 1))
              (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                (ls 2 0 + ls 2 1 + ls 56 2 + 174 + (1 + (16 + (1 + 5)))) (ls 20 0 + ls 18 1 + ls 370 2 + lv 3 + 1200) rfl)
          · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn, Nat.add_mul (19 * mOn) 3, Nat.mul_assoc 19 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
            exact Nat.le_trans hb1 (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 2 0 + ls 2 1 + ls 3 2 + 3240) (ls 20 0 + ls 18 1 + (ls 19 2 + ls 3 3) + lv 4 + 3500) rfl)
          · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
            exact Nat.le_trans (Nat.add_le_add hh1 (Nat.add_le_add_right hc2h 8))
              (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                (ls 2 0 + ls 2 1 + ls 36 2 + 3366 + (6 + 8)) (ls 20 0 + ls 18 1 + ls 360 2 + ls 2 3 + lv 4 + 4600) rfl))
    | true =>
      simp only [↓reduceIte]; refine EvalOk.ifTrue_true (by rw [hA2.get 24 rfl, hMode]) ?_
      have hA2f : EnvAgrees e2 [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat u.val), (3, .nat iVal),
          (4, preKeyBundleToFVal bundle),
          (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
          (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
          (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
          (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig)] :=
        .cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (hA2.get 4 rfl) (.cons (hA2.get 7 rfl) (.cons (hA2.get 8 rfl) (.cons (hA2.get 11 rfl)
        (.cons (hA2.get 13 rfl) (.cons (hA2.get 15 rfl) (.cons (hA2.get 16 rfl) (.cons (hA2.get 19 rfl)
        (.cons (hA2.get 20 rfl) .nil))))))))))))
      refine evalOk_seq_unit (eval_init_findSess vs hSt isOpk sid u iVal hSid bundle hFuelSess e2 hA2f) fun _ e4 c4 ⟨hA4, hc4q, hc4b, hc4s, hc4h⟩ => ?_
      cases hSess : vs.st.inner.fg.base.sessions.find? (fun s => s.sid == sid) with
      | some _ =>
        refine EvalOk.ifTrue_true (by rw [hA4.get 23 rfl, hSess]; rfl) ?_
        refine eval_mkNone_of (emitPrim := emitPrim) (bundle := bundle) hSt (hA4.get 0 rfl)
          (fullInitQCap mOn mOff) (fullInitStepCap cS mOn mOff) (fullInitBulkCap cB mOn mOff) (fullInitHeapCap cH mOn mOff)
          (fun c => c1 + ({ steps := 1 } + (c2 + ({ steps := 1 } + (c4 + ({ steps := 1 } + c))))))
          (fun _ hq => by simp only [fcost_add_q_eq, hc2q, hc4q, hq, Nat.add_zero, fullInitQCap]
                          exact Nat.le_trans hc1q (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2) (ls 19 0 + ls 4 1 + 18) rfl))
          (fun {maxB} _ hcs hcb hch hES hMB hInv _ => by
            obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv
            simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc2b, hc4b, hcs, hcb, hch, Nat.zero_add, Nat.add_zero,
              fullInitStepCap, fullInitBulkCap, fullInitHeapCap]
            refine ⟨?_, ?_, ?_⟩
            · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
              exact Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hc2s (Nat.add_le_add_left (Nat.add_le_add_right hc4s _) 1)) 1))
                (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                  (ls 2 0 + ls 2 1 + ls 56 2 + 174 + (1 + (16 + (1 + (ls 40 2 + 22 + (1 + 5)))))) (ls 20 0 + ls 18 1 + ls 370 2 + lv 3 + 1200) rfl)
            · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn, Nat.add_mul (19 * mOn) 3, Nat.mul_assoc 19 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
              exact Nat.le_trans hb1 (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
                (ls 2 0 + ls 2 1 + ls 3 2 + 3240) (ls 20 0 + ls 18 1 + (ls 19 2 + ls 3 3) + lv 4 + 3500) rfl)
            · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
              exact Nat.le_trans (Nat.add_le_add hh1 (Nat.add_le_add hc2h (Nat.add_le_add_right hc4h 8)))
                (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                  (ls 2 0 + ls 2 1 + ls 36 2 + 3366 + (6 + (ls 32 2 + 19 + 8))) (ls 20 0 + ls 18 1 + ls 360 2 + ls 2 3 + lv 4 + 4600) rfl))
      | none =>
        refine EvalOk.ifTrue_false (by rw [hA4.get 23 rfl, hSess]; rfl) ?_
        have hA4p : EnvAgrees e4 [(0, sigVMStateToFVal vs), (2, .nat u.val), (4, preKeyBundleToFVal bundle),
            (7, .list (vs.st.inner.fg.base.principals.map fun p => prinEntryToFVal p.1 p.2)),
            (8, .list (vs.st.inner.fg.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2)),
            (11, .nat 1), (13, .bytes bundle.ikB), (15, .bytes bundle.spkB), (16, .bytes bundle.spkSig),
            (19, .bytes bundle.pqspkB), (20, .bytes bundle.pqspkSig), (25, sessionIdToFVal sid)] :=
          .cons (hA4.get 0 rfl) (.cons (hA4.get 2 rfl) (.cons (hA4.get 4 rfl) (.cons (hA4.get 7 rfl)
          (.cons (hA4.get 8 rfl) (.cons (hA4.get 11 rfl) (.cons (hA4.get 13 rfl) (.cons (hA4.get 15 rfl)
          (.cons (hA4.get 16 rfl) (.cons (hA4.get 19 rfl) (.cons (hA4.get 20 rfl) (.cons (hA4.get 25 rfl) .nil)))))))))))
        refine (eval_init_postSess hO hC hDdh tO b hFuel vs hSt sid (not_mem_sessions_of_find?_none hSess) u bundle e4 hA4p).conseq rfl
          fun r e5 c5 ⟨he5_0, hTp, hSb, hSt', hc5q, hc5b⟩ => ?_
        refine ⟨he5_0, hTp, hSb, hSt', ?_, fun {maxB} hES hMB hInv hBun => ?_⟩
        · simp only [fcost_add_q_eq, hc2q, hc4q, Nat.zero_add, postSessQCap] at hc5q ⊢
          exact Nat.le_trans (Nat.add_le_add hc1q hc5q)
            (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 2 + (ls 17 0 + ls 4 1 + 16)) (ls 19 0 + ls 4 1 + 18) rfl)
        · obtain ⟨hs1, hb1, hh1⟩ := hc1b hES hMB hInv
          obtain ⟨hInv', hRespB, hs5, hb5, hh5⟩ := hc5b hES hMB hInv hBun
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc2b, hc4b, Nat.zero_add,
            postSessStepCap, postSessBulkCap, postSessHeapCap] at hs5 hb5 hh5 ⊢
          rw [Nat.add_mul (18 * mOn) 16, Nat.mul_assoc 18 mOn] at hs5 hb5 hh5
          rw [Nat.add_mul (16 * mOn) 3, Nat.mul_assoc 16 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hb5
          refine ⟨hInv', hRespB, ?_, ?_, ?_⟩
          · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
            exact Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hc2s (Nat.add_le_add_left (Nat.add_le_add hc4s (Nat.add_le_add_left hs5 1)) 1)) 1))
              (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                (ls 2 0 + ls 2 1 + ls 56 2 + 174 + (1 + (16 + (1 + (ls 40 2 + 22 + (1 + (ls 18 0 + ls 16 1 + ls 271 2 + lv 3 + 920)))))))
                (ls 20 0 + ls 18 1 + ls 370 2 + lv 3 + 1200) rfl)
          · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn, Nat.add_mul (19 * mOn) 3, Nat.mul_assoc 19 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
            exact Nat.le_trans (Nat.add_le_add hb1 hb5)
              (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
                (ls 2 0 + ls 2 1 + ls 3 2 + 3240 + (ls 18 0 + ls 16 1 + (ls 16 2 + ls 3 3) + lv 4 + 120))
                (ls 20 0 + ls 18 1 + (ls 19 2 + ls 3 3) + lv 4 + 3500) rfl)
          · rw [Nat.add_mul (20 * mOn) 18, Nat.mul_assoc 20 mOn]
            exact Nat.le_trans (Nat.add_le_add hh1 (Nat.add_le_add hc2h (Nat.add_le_add hc4h hh5)))
              (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, maxB, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                (ls 2 0 + ls 2 1 + ls 36 2 + 3366 + (6 + (ls 32 2 + 19 + (ls 18 0 + ls 16 1 + ls 279 2 + ls 2 3 + lv 4 + 1000))))
                (ls 20 0 + ls 18 1 + ls 360 2 + ls 2 3 + lv 4 + 4600) rfl)

end Eval

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateEval
