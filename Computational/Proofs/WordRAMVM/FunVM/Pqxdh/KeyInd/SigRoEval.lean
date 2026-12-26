/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import

/-!
# Shadow-AVL `.roQuery` Handler Evaluation for `SigProg`

Evaluates `sigHandleRoQueryFn` over `sigFProg`:
* Unparsed `.roQuery`: `c.q = 0`, `steps/heap ≤ O(roH + 1)`, `bulk ≤ O((roH + 1) * maxB)`.
* Parsed `.roQuery`: `c.q ≤ 4 * fgSess.length + 4` (`0` sig, `≤ 4` prim, `≤ 4 * fgSess.length` ddh),
  and **zero `maxB` multiplier** in steps, bulk, and heap.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval

public section

open _root_.SignalPqxdh (Bytes DRKey F_X25519 KeyIndResponse PrimQuery QueryBudget Setup
  SigQuery DdhQuery primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS extractDh1 extractDh2 extractDh3
  extractDh4 extractKemSsNoOPK extractKemSsOPK parseRoSecrets)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal OracleHandler
  mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree avlGetHeapConst avlGetId
  avlGetStepConst avlInsertHeapConst avlInsertId avlInsertStepConst eval_call_avlGet
  eval_call_avlInsert)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idSampleDRKey96 optToFVal
  sampleDRKey96VM seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId
  keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  evalPureBlock)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigMkSecretPos sigFProg
  sigFProg_hasAvlFns sigHandleRoQueryFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees IsParsedEntry
  SigVMInv SigVMState SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_of_runBlock
  evalOk_peel evalOk_peel_regs fgPatchEntryBytesLe fgPatchEntryToFVal fgPoSToFVal fgSessEntryToFVal
  linLe_sound ls lv nat_add_const_le nat_le_ble nat_le_const_add roTreeValToFVal runBlock_sound
  sigFProg_get_mkSecretPos sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_bulk_eq
  fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap
  ddhUnitStep evalOk_seq_k eval_call_sampleDRKey96_sig eval_sigMkSecretPosFn fgMatchBulkCap
  fgMatchBulkCap_le_ro32 sigMkSecretPosSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval (roTreeValToFVal_inj)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow (RoLoopPost avlLookup_allKV
  decodeRoTreeHit decodeRoTreeHit_some_roTreeVal eval_roLoop roLoopStmt sigRoLookupShadowSpec
  sigRoLoopSpec_fallback sigShadowInv_insertParsed sigShadowInv_insertUnparsed)

private theorem f_x25519_len : F_X25519.length = 32 := rfl

theorem evalOk_seq_pureStmt {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env env1 : FEnv} {c1 : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h1 : FunVM.Syntax.evalFStmt oracleSem p fuel s1 env = pure (some (env1, c1)))
    (h2 : EvalOk oracleSem p fuel s2 env1 comp (fun a e c2 => post a e (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env comp post :=
  (evalOk_seq_k (comp1 := pure ()) (comp2 := fun _ => comp)
    (EvalOk.of_evalFStmt_pure h1 (a := ()) (post := fun _ e c => e = env1 ∧ c = c1) ⟨rfl, rfl⟩)
    (fun _ _ _ ⟨he, hc⟩ => by subst he hc; exact h2)).conseq (pure_bind () _) (fun _ _ _ h => h)

private theorem evalPureBlock_slice32 {env : FEnv} {dst rOff : Nat} {secrets : Bytes} {off : Nat}
    (h1 : env 1 = .bytes secrets) (h6 : env 6 = .nat 32) (hOff : env rOff = .nat off)
    (hLe : off + 32 ≤ secrets.length) :
    evalPureBlock (.bytesSlice dst 1 rOff 6) env =
      some (Function.update env dst (.bytes ((secrets.drop off).take 32)),
        { steps := 1, bulk := 32, heap := 34 }) := by
  simp [evalPureBlock, FunVM.Syntax.evalPureAtom, h1, h6, hOff, hLe]

private def pos4Matches : Option Bytes → Option FgPoS → Prop
  | none, none => True
  | some d4, some (.secret z4 _) => z4 = d4
  | _, _ => False

private theorem parseRoSecrets_parts {secrets d1 d2 d3 ss : Bytes} {d4? : Option Bytes}
    (hParse : parseRoSecrets secrets = some (d1, d2, d3, d4?, ss)) :
    (secrets.length = 160 ∧ d4? = none ∧ d1 = extractDh1 secrets ∧
      d2 = extractDh2 secrets ∧ d3 = extractDh3 secrets ∧ ss = extractKemSsNoOPK secrets) ∨
    (secrets.length = 192 ∧ d4? = some (extractDh4 secrets) ∧ d1 = extractDh1 secrets ∧
      d2 = extractDh2 secrets ∧ d3 = extractDh3 secrets ∧ ss = extractKemSsOPK secrets) := by
  dsimp only [parseRoSecrets] at hParse
  split at hParse; · cases hParse
  split at hParse
  · rename_i hL; rw [Option.some.injEq] at hParse
    rcases Prod.mk.inj hParse with ⟨hd1, hP⟩; rcases Prod.mk.inj hP with ⟨hd2, hP⟩
    rcases Prod.mk.inj hP with ⟨hd3, hP⟩; rcases Prod.mk.inj hP with ⟨hd4, hss⟩
    exact Or.inl ⟨by simpa using hL, hd4.symm, hd1.symm, hd2.symm, hd3.symm, hss.symm⟩
  · split at hParse
    · rename_i hL; rw [Option.some.injEq] at hParse
      rcases Prod.mk.inj hParse with ⟨hd1, hP⟩; rcases Prod.mk.inj hP with ⟨hd2, hP⟩
      rcases Prod.mk.inj hP with ⟨hd3, hP⟩; rcases Prod.mk.inj hP with ⟨hd4, hss⟩
      exact Or.inr ⟨by simpa using hL, hd4.symm, hd1.symm, hd2.symm, hd3.symm, hss.symm⟩
    · cases hParse

section WithSigDdh

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-- Specification of `sigHandleRoQueryFn` over `SigVMState S`. -/
@[expose] def sigHandleRoQuerySpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (secrets : Bytes) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  match parseRoSecrets secrets with
  | some (d1, d2, d3, d4?, ss) => do
      let pos1 ← sigMkSecretPosSpec emitPrim d1
      let pos2 ← sigMkSecretPosSpec emitPrim d2
      let pos3 ← sigMkSecretPosSpec emitPrim d3
      let pos4? ← match d4? with
        | none => pure none
        | some d4 => some <$> sigMkSecretPosSpec emitPrim d4
      let hit? := decodeRoTreeHit (vs.roTree.lookup secrets)
      match ← sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss hit? vs.fgSess with
      | some dk => pure (vs, .drKeyResp dk)
      | none =>
          let dk ← sampleDRKey96VM (W := W)
          let e : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
          let vs' : SigVMState S := {
            st := { vs.st with inner := { vs.st.inner with fg :=
              { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } }
            roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk))
            fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }
          pure (vs', .drKeyResp dk)
  | none =>
      match decodeRoTreeHit (vs.roTree.lookup secrets) with
      | some (_, dk) => pure (vs, .drKeyResp dk)
      | none => do
          let dk ← sampleDRKey96VM (W := W)
          let vs' : SigVMState S := {
            st := { vs.st with inner := { vs.st.inner with fg :=
              { vs.st.inner.fg with rawRoCache := (secrets, dk) :: vs.st.inner.fg.rawRoCache } } }
            roTree := vs.roTree.insert secrets (roTreeValToFVal (0, dk))
            fgSess := vs.fgSess, fgCtr := vs.fgCtr }
          pure (vs', .drKeyResp dk)

private def roBranchAStmt : FStmt :=
  seqList [
    .getField 15 0 9, .call 16 (avlGetId avlBaseId) [15, 1],
    .getTag 17 16, .constNat 18 1, .natOp 17 .eq 17 18,
    .ifTrue 17
      (seqList [.getPay 18 16, .getField 23 18 1, .mkTag 7 8 23, .mkTuple 0 [0, 7]])
      (seqList [
        .call 23 (cryptoBaseId + idSampleDRKey96) [],
        .constNat 7 0, .mkTuple 8 [7, 23],
        .call 15 (avlInsertId avlBaseId) [15, 1, 8],
        .setField 0 0 9 15, .mkTag 7 8 23, .mkTuple 0 [0, 7] ]) ]

private theorem eval_roBranchA {S : Setup} (tO : Nat) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (secrets : Bytes) (hUnp : parseRoSecrets secrets = none)
    (hFuel : vs.roTree.height + 3 ≤ fuel) (env : FEnv)
    (h0 : env 0 = sigVMStateToFVal vs) (h1 : env 1 = .bytes secrets) :
    EvalOk oracleSem (sigFProg tO S b) fuel roBranchAStmt env
      (match decodeRoTreeHit (vs.roTree.lookup secrets) with
       | some (_, dk) => pure (vs, .drKeyResp dk)
       | none => do
           let dk ← sampleDRKey96VM (W := W)
           let vs' : SigVMState S := {
             st := { vs.st with inner := { vs.st.inner with fg :=
               { vs.st.inner.fg with rawRoCache := (secrets, dk) :: vs.st.inner.fg.rawRoCache } } }
             roTree := vs.roTree.insert secrets (roTreeValToFVal (0, dk))
             fgSess := vs.fgSess, fgCtr := vs.fgCtr }
           pure (vs', .drKeyResp dk))
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S mOn (mOff + 1) r.1 ∧
        (∀ {maxB : Nat}, 32 ≤ maxB → secrets.length ≤ maxB → SigVMInv S mOn mOff maxB vs →
          SigVMInv S mOn (mOff + 1) maxB r.1 ∧ respBytesLe maxB r.2) ∧
        c.q = 0 ∧
        c.steps ≤ 200 * (vs.roTree.height + 1) + 140 ∧
        c.bulk ≤ 4 * (vs.roTree.height + 1) * secrets.length + 24 ∧
        c.heap ≤ 140 * (vs.roTree.height + 1) + 170) := by
  dsimp only [roBranchAStmt, seqList]
  have hA0 : EnvAgrees env [(0, sigVMStateToFVal vs), (1, .bytes secrets)] := .cons h0 (.cons h1 .nil)
  refine evalOk_peel (n := 1) hA0 rfl fun e1 hA1 => ?_
  have hGetFuel : vs.roTree.height + 1 ≤ fuel := Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) _) hFuel
  rcases eval_call_avlGet oracleSem (sigFProg tO S b) (sigFProg_hasAvlFns tO S b) fuel 16 15 1 e1
      vs.roTree secrets (hA1.get 15 rfl) (hA1.get 1 rfl) hSt.shadow.roTree_wf hGetFuel with
    ⟨cGet, hGetEval, hGetS, hGetB, hGetQ, hGetH⟩
  refine evalOk_seq_pureStmt hGetEval ?_
  cases hLk : vs.roTree.lookup secrets with
  | some v =>
      rcases avlLookup_allKV hSt.roVal_form hLk with ⟨ctr, dk, rfl, _⟩
      rw [decodeRoTreeHit_some_roTreeVal]
      refine evalOk_block (hA1.update 16 (FunVM.Lib.Avl.optToFVal (some (roTreeValToFVal (ctr, dk))))) rfl rfl fun e3 hA3 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, hGetQ]
        refine ⟨hA3.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_refl _) (Nat.le_succ _), ?_, trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hGetS 10) 1)
            (linLe_sound [vs.roTree.height + 1] (1 + (ls avlGetStepConst 0 + 10)) (ls 200 0 + 140) rfl),
          Nat.le_trans hGetB (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_le_ble rfl))) (Nat.le_add_right _ _)),
          Nat.le_trans (Nat.add_le_add_right hGetH 13)
            (linLe_sound [vs.roTree.height + 1] (ls avlGetHeapConst 0 + 13) (ls 140 0 + 170) rfl)⟩
        intro maxB _ _ hInv
        rcases avlLookup_allKV hInv.roVal_le hLk with ⟨_, dk', hEq, _, hr1, hr2, hr3⟩
        have hDk : dk = dk' := congrArg Prod.snd (roTreeValToFVal_inj hEq)
        subst hDk; exact ⟨hInv.mono (Nat.le_refl _) (Nat.le_succ _), hr1, hr2, hr3⟩
  | none =>
      dsimp only [decodeRoTreeHit, Option.bind]
      refine evalOk_peel (n := 3) (hA1.update 16 (FunVM.Lib.Avl.optToFVal none)) rfl fun e3 hA3 => ?_
      refine EvalOk.ifTrue_false (hA3.get 17 rfl) ?_
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (nat_le_ble rfl : 1 ≤ 3)
        (Nat.le_trans (Nat.le_add_left 3 vs.roTree.height) hFuel))
      refine evalOk_seq_k (eval_call_sampleDRKey96_sig tO S b (fuel := f) 23 e3)
        fun dk e4 c4 ⟨he4, hr1, hr2, hr3, hq4, hbk4, hs4, hh4⟩ => ?_
      subst he4
      refine evalOk_peel (n := 2) (hA3.update 23 (drKeyToFVal dk)) rfl fun e5 hA5 => ?_
      rcases eval_call_avlInsert oracleSem (sigFProg tO S b) (sigFProg_hasAvlFns tO S b) (f + 1)
          15 15 1 8 e5 vs.roTree secrets (roTreeValToFVal (0, dk))
          (hA5.get 15 rfl) (hA5.get 1 rfl) (hA5.get 8 rfl) hSt.shadow.roTree_wf hFuel with
        ⟨cIns, hInsEval, hInsS, hInsB, hInsQ, hInsH⟩
      refine evalOk_seq_pureStmt hInsEval ?_
      let vs' : SigVMState S := {
        st := { vs.st with inner := { vs.st.inner with fg :=
          { vs.st.inner.fg with rawRoCache := (secrets, dk) :: vs.st.inner.fg.rawRoCache } } }
        roTree := vs.roTree.insert secrets (roTreeValToFVal (0, dk))
        fgSess := vs.fgSess, fgCtr := vs.fgCtr }
      refine evalOk_block (hA5.update 15 vs'.roTree.toFVal) rfl rfl fun e7 hA7 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, hGetQ, hq4, hbk4, hInsQ]
        have hSt' : SigVMStructInv S mOn (mOff + 1) vs' := {
          hSt.mono (Nat.le_refl _) (Nat.le_succ _) with
          shadow := sigShadowInv_insertUnparsed hSt.shadow hUnp dk
          roSize := Nat.le_trans (AvlTree.size_insert_le vs.roTree secrets _) (Nat.add_le_add_right hSt.roSize 1)
          roVal_form := AvlTree.AllKV_insert hSt.roVal_form ⟨0, dk, rfl, Nat.zero_le _⟩ }
        refine ⟨hA7.get 0 rfl, trivial, trivial, hSt', ?_, trivial,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hGetS (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs4 (Nat.add_le_add_left (Nat.add_le_add_right hInsS 5) 4)) 1) 3)) 1)
            (linLe_sound [vs.roTree.height + 1] (1 + (ls avlGetStepConst 0 + (3 + (1 + (112 + (4 + (ls avlInsertStepConst 0 + 5))))))) (ls 200 0 + 140) rfl),
          (by rw [Nat.mul_assoc] at hGetB hInsB ⊢
              exact Nat.le_trans (Nat.add_le_add hGetB (Nat.add_le_add_right hInsB 20))
                (linLe_sound [(vs.roTree.height + 1) * secrets.length] (ls 2 0 + (ls 2 0 + 20)) (ls 4 0 + 24) rfl)),
          Nat.le_trans (Nat.add_le_add hGetH (Nat.add_le_add_left (Nat.add_le_add hh4 (Nat.add_le_add_left (Nat.add_le_add_right hInsH 29) 6)) 6))
            (linLe_sound [vs.roTree.height + 1] (ls avlGetHeapConst 0 + (6 + (116 + (6 + (ls avlInsertHeapConst 0 + 29))))) (ls 140 0 + 170) rfl)⟩
        intro maxB h32 hSecB hInv
        have hdk1 : dk.rootKey.length ≤ maxB := by rw [hr1]; exact h32
        have hdk2 : dk.chainKey.length ≤ maxB := by rw [hr2]; exact h32
        have hdk3 : dk.pqrKey.length ≤ maxB := by rw [hr3]; exact h32
        refine ⟨{ hInv.mono (Nat.le_refl _) (Nat.le_succ _) with
          shadow := hSt'.shadow, roSize := hSt'.roSize
          roKey_le := AvlTree.AllKV_insert hInv.roKey_le hSecB
          roVal_le := AvlTree.AllKV_insert hInv.roVal_le ⟨0, dk, rfl, Nat.zero_le _, hdk1, hdk2, hdk3⟩ },
          hdk1, hdk2, hdk3⟩

private def roBranchBPrefixStmt : FStmt :=
  seqList [
    .constNat 5 32, .constNat 6 32, .bytesSlice 7 1 5 6,
    .constNat 5 64, .bytesSlice 8 1 5 6, .constNat 5 96, .bytesSlice 9 1 5 6,
    .call 10 idSigMkSecretPos [7], .call 11 idSigMkSecretPos [8], .call 12 idSigMkSecretPos [9],
    .constNat 3 160, .natOp 5 .eq 2 3,
    .ifTrue 5
      (seqList [.constUnit 7, .mkTag 13 0 7, .constNat 7 128, .bytesSlice 14 1 7 6])
      (seqList [.constNat 7 128, .bytesSlice 8 1 7 6, .call 9 idSigMkSecretPos [8],
        .mkTag 13 1 9, .constNat 7 160, .bytesSlice 14 1 7 6]),
    .getField 15 0 9, .call 16 (avlGetId avlBaseId) [15, 1],
    .getTag 17 16, .constNat 18 1, .natOp 17 .eq 17 18,
    .ifTrue 17
      (seqList [.getPay 18 16, .getField 19 18 0, .getField 20 18 1])
      (seqList [.constNat 19 0, .constUnit 20]) ]

private def roBranchBSuffixStmt : FStmt :=
  seqList [
    .getField 21 0 13, .constBool 22 false, .constUnit 23, .isNil 24 21, .boolNot 24 24,
    roLoopStmt,
    .ifTrue 22 .skip (.ifTrue 17 (seqList [.mov 23 20, .constBool 22 true]) .skip),
    .ifTrue 22
      (seqList [.mkTag 7 8 23, .mkTuple 0 [0, 7]])
      (seqList [
        .call 23 (cryptoBaseId + idSampleDRKey96) [],
        .getField 7 0 14, .mkTuple 8 [7, 23],
        .call 15 (avlInsertId avlBaseId) [15, 1, 8],
        .mkTuple 9 [10, 11, 12, 13, 14, 23],
        .getField 21 0 12, .mkCons 21 9 21, .constNat 22 1, .natOp 7 .add 7 22,
        .setField 0 0 9 15, .setField 0 0 12 21, .setField 0 0 14 7,
        .mkTag 7 8 23, .mkTuple 0 [0, 7] ]) ]

private theorem eval_call_mkSecretPos32
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 2 ≤ fuel)
    (dst arg : Nat) (env : FEnv) (z : Bytes) (hArg : env arg = .bytes z) (hz : z.length ≤ 32) :
    EvalOk oracleSem (sigFProg tO S b) fuel (.call dst idSigMkSecretPos [arg]) env
      (sigMkSecretPosSpec emitPrim z)
      (fun pos e' c =>
        e' = Function.update env dst (fgPoSToFVal pos) ∧ (∃ ok, pos = .secret z ok) ∧
        c.q ≤ 1 ∧ c.steps ≤ 132000 * cS + 24 ∧ c.bulk ≤ 132000 * cB ∧
        c.heap ≤ 132000 * cH + 28) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  refine EvalOk.call (sigFProg_get_mkSecretPos tO S b) rfl ?_
  rw [show [arg].map env = [.bytes z] by simp [hArg]]
  refine (eval_sigMkSecretPosFn hO hC tO S b z (fuel := f + 1) (Nat.le_add_left 1 f)).conseq rfl ?_
  intro pos e0 c0 ⟨hRet, hSec, hq, _, _, _, h32, _⟩
  rcases h32 hz with ⟨hs, hbk, hh⟩
  simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
    Nat.zero_add, List.length_cons, List.length_nil]
  rw [Nat.add_comm 19] at hs; rw [Nat.add_comm 27] at hh
  exact ⟨by rw [hRet], hSec, hq, nat_add_const_le (Nat.le_refl 3) hs rfl, hbk,
    Nat.le_trans hh (Nat.add_le_add_left (nat_le_ble rfl) _)⟩

private structure RoBranchBPrePost {S : Setup} (vs : SigVMState S) (secrets d1 d2 d3 : Bytes)
    (d4? : Option Bytes) (ss : Bytes) (cS cB cH : Nat)
    (t : FgPoS × FgPoS × FgPoS × Option FgPoS) (e : FEnv) (c : FCost) : Prop where
  v0 : e 0 = sigVMStateToFVal vs
  v1 : e 1 = .bytes secrets
  v10 : e 10 = fgPoSToFVal t.1
  v11 : e 11 = fgPoSToFVal t.2.1
  v12 : e 12 = fgPoSToFVal t.2.2.1
  v13 : e 13 = optToFVal fgPoSToFVal t.2.2.2
  v14 : e 14 = .bytes ss
  v15 : e 15 = vs.roTree.toFVal
  v17 : e 17 = .bool (decodeRoTreeHit (vs.roTree.lookup secrets)).isSome
  v1920 : ∀ ts dk, decodeRoTreeHit (vs.roTree.lookup secrets) = some (ts, dk) →
    e 19 = .nat ts ∧ e 20 = drKeyToFVal dk
  hp1 : ∃ ok, t.1 = .secret d1 ok
  hp2 : ∃ ok, t.2.1 = .secret d2 ok
  hp3 : ∃ ok, t.2.2.1 = .secret d3 ok
  hp4 : pos4Matches d4? t.2.2.2
  hq : c.q ≤ 4
  hs : c.steps ≤ 4 * 132000 * cS + avlGetStepConst * (vs.roTree.height + 1) + 140
  hbk : c.bulk ≤ 4 * 132000 * cB + 384 * (vs.roTree.height + 1) + 160
  hh : c.heap ≤ 4 * 132000 * cH + avlGetHeapConst * (vs.roTree.height + 1) + 340

private def roBranchBPreSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (d1 d2 d3 : Bytes) (d4? : Option Bytes) :
    OracleComp (unifSpec + W) (FgPoS × FgPoS × FgPoS × Option FgPoS) :=
  sigMkSecretPosSpec emitPrim d1 >>= fun pos1 =>
  sigMkSecretPosSpec emitPrim d2 >>= fun pos2 =>
  sigMkSecretPosSpec emitPrim d3 >>= fun pos3 =>
  (match d4? with | none => pure none | some d4 => some <$> sigMkSecretPosSpec emitPrim d4) >>=
    fun pos4? => pure (pos1, pos2, pos3, pos4?)

private theorem eval_roBranchBPrefix {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (vs : SigVMState S)
    (hSt : SigVMStructInv S mOn mOff vs)
    (secrets d1 d2 d3 : Bytes) (d4? : Option Bytes) (ss : Bytes)
    (hParse : parseRoSecrets secrets = some (d1, d2, d3, d4?, ss))
    (hFuel : vs.roTree.height + 3 ≤ fuel) (env : FEnv)
    (h0 : env 0 = sigVMStateToFVal vs) (h1 : env 1 = .bytes secrets)
    (h2 : env 2 = .nat secrets.length) :
    EvalOk oracleSem (sigFProg tO S b) fuel roBranchBPrefixStmt env
      (roBranchBPreSpec emitPrim d1 d2 d3 d4?)
      (RoBranchBPrePost vs secrets d1 d2 d3 d4? ss cS cB cH) := by
  dsimp only [roBranchBPreSpec]
  have hFuel2 : 2 ≤ fuel := Nat.le_trans (nat_le_ble rfl : 2 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 _) hFuel)
  have hGetFuel : vs.roTree.height + 1 ≤ fuel := Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) _) hFuel
  have hParsed := parseRoSecrets_parts hParse
  have hSecGe160 : 160 ≤ secrets.length := by
    rcases hParsed with ⟨hL, _⟩ | ⟨hL, _⟩; · rw [hL]
    · rw [hL]; exact nat_le_ble rfl
  have hSecLe192 : secrets.length ≤ 192 := by
    rcases hParsed with ⟨hL, _⟩ | ⟨hL, _⟩; · rw [hL]; exact nat_le_ble rfl
    · rw [hL]
  have hd1Eq : d1 = (secrets.drop 32).take 32 := by rcases hParsed with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
  have hd2Eq : d2 = (secrets.drop 64).take 32 := by rcases hParsed with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> exact h
  have hd3Eq : d3 = (secrets.drop 96).take 32 := by rcases hParsed with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
  unfold roBranchBPrefixStmt; dsimp only [seqList]
  have hA0 : EnvAgrees env [(0, sigVMStateToFVal vs), (1, .bytes secrets), (2, .nat secrets.length)] :=
    .cons h0 (.cons h1 (.cons h2 .nil))
  refine evalOk_peel (n := 2) hA0 rfl fun ea hAa => ?_
  refine EvalOk.seq_pureBlock (evalPureBlock_slice32 (hAa.get 1 rfl) (hAa.get 6 rfl) (hAa.get 5 rfl) (Nat.le_trans (nat_le_ble rfl) hSecGe160)) ?_
  refine evalOk_peel (n := 1) ((hAa.update 7 (.bytes ((secrets.drop 32).take 32))).rebind 7 (.bytes d1) (by rw [Function.update_self, ← hd1Eq])) rfl fun eb hAb => ?_
  refine EvalOk.seq_pureBlock (evalPureBlock_slice32 (hAb.get 1 rfl) (hAb.get 6 rfl) (hAb.get 5 rfl) (Nat.le_trans (nat_le_ble rfl) hSecGe160)) ?_
  refine evalOk_peel (n := 1) ((hAb.update 8 (.bytes ((secrets.drop 64).take 32))).rebind 8 (.bytes d2) (by rw [Function.update_self, ← hd2Eq])) rfl fun ec hAc => ?_
  refine EvalOk.seq_pureBlock (evalPureBlock_slice32 (hAc.get 1 rfl) (hAc.get 6 rfl) (hAc.get 5 rfl) (Nat.le_trans (nat_le_ble rfl) hSecGe160)) ?_
  have hA1 := (hAc.update 9 (.bytes ((secrets.drop 96).take 32))).rebind 9 (.bytes d3) (by rw [Function.update_self, ← hd3Eq])
  refine evalOk_seq_k (eval_call_mkSecretPos32 hO hC tO S b hFuel2 10 7 _ d1
      (hA1.get 7 rfl) (by rw [hd1Eq]; exact List.length_take_le _ _))
    fun pos1 e2 c2 ⟨he2, hp1, hq2, hs2, hbk2, hh2⟩ => ?_
  subst he2
  have hA2 := hA1.update 10 (fgPoSToFVal pos1)
  refine evalOk_seq_k (eval_call_mkSecretPos32 hO hC tO S b hFuel2 11 8 _ d2 (hA2.get 8 rfl) (by rw [hd2Eq]; exact List.length_take_le _ _))
    fun pos2 e3 c3 ⟨he3, hp2, hq3, hs3, hbk3, hh3⟩ => ?_
  subst he3
  have hA3 := hA2.update 11 (fgPoSToFVal pos2)
  refine evalOk_seq_k (eval_call_mkSecretPos32 hO hC tO S b hFuel2 12 9 _ d3 (hA3.get 9 rfl) (by rw [hd3Eq]; exact List.length_take_le _ _))
    fun pos3 e4 c4 ⟨he4, hp3, hq4, hs4, hbk4, hh4⟩ => ?_
  subst he4
  refine evalOk_peel (n := 2) (hA3.update 12 (fgPoSToFVal pos3)) rfl fun e5 hA5 => ?_
  have hOpt4 : EvalOk oracleSem (sigFProg tO S b) fuel
      (.ifTrue 5
        (seqList [.constUnit 7, .mkTag 13 0 7, .constNat 7 128, .bytesSlice 14 1 7 6])
        (seqList [.constNat 7 128, .bytesSlice 8 1 7 6, .call 9 idSigMkSecretPos [8],
          .mkTag 13 1 9, .constNat 7 160, .bytesSlice 14 1 7 6])) e5
      (match d4? with | none => pure none | some d4 => some <$> sigMkSecretPosSpec emitPrim d4)
      (fun pos4? e6 c6 =>
        e6 0 = sigVMStateToFVal vs ∧ e6 1 = .bytes secrets ∧
        e6 10 = fgPoSToFVal pos1 ∧ e6 11 = fgPoSToFVal pos2 ∧ e6 12 = fgPoSToFVal pos3 ∧
        e6 13 = optToFVal fgPoSToFVal pos4? ∧ e6 14 = .bytes ss ∧
        pos4Matches d4? pos4? ∧
        c6.q ≤ 1 ∧ c6.steps ≤ 132000 * cS + 32 ∧ c6.bulk ≤ 132000 * cB + 64 ∧
        c6.heap ≤ 132000 * cH + 104) := by
    rcases hParsed with ⟨hL, rfl, _, _, _, hss⟩ | ⟨hL, rfl, _, _, _, hss⟩
    · refine EvalOk.ifTrue_true (hA5.get_bool 5 rfl (by rw [hL]; rfl)) ?_
      dsimp only [seqList]
      refine evalOk_peel (n := 3) hA5 rfl fun e5' hA5' => ?_
      refine EvalOk.of_evalPureBlock (evalPureBlock_slice32 (hA5'.get 1 rfl) (hA5'.get 6 rfl) (hA5'.get 7 rfl) (by rw [hL])) ?_
      have hA6 := hA5'.update 14 (.bytes ((secrets.drop 128).take 32))
      exact ⟨hA6.get 0 rfl, hA6.get 1 rfl, hA6.get 10 rfl, hA6.get 11 rfl, hA6.get 12 rfl, hA6.get 13 rfl,
        by rw [hss, extractKemSsNoOPK]; exact hA6.get 14 rfl, trivial, Nat.zero_le 1,
        nat_le_const_add (Nat.le_refl _) rfl, nat_le_const_add (Nat.le_refl _) rfl, nat_le_const_add (Nat.le_refl _) rfl⟩
    · refine EvalOk.ifTrue_false (hA5.get_bool 5 rfl (by rw [hL]; rfl)) ?_
      dsimp only [seqList]
      refine evalOk_peel (n := 1) hA5 rfl fun e5a hA5a => ?_
      refine EvalOk.seq_pureBlock (evalPureBlock_slice32 (hA5a.get 1 rfl) (hA5a.get 6 rfl) (hA5a.get 7 rfl) (by rw [hL]; exact nat_le_ble rfl)) ?_
      have hA5b := hA5a.update 8 (.bytes (extractDh4 secrets))
      rw [map_eq_bind_pure_comp]
      refine evalOk_seq_k (eval_call_mkSecretPos32 hO hC tO S b hFuel2 9 8 _ (extractDh4 secrets)
          (hA5b.get 8 rfl) (List.length_take_le _ _))
        fun pos4 e5c c5c ⟨he5c, ⟨ok4, hPos4⟩, hq5b, hs5b, hbk5b, hh5b⟩ => ?_
      subst he5c hPos4
      refine evalOk_peel (n := 2) (hA5b.update 9 (fgPoSToFVal (.secret (extractDh4 secrets) ok4))) rfl fun e5d hA5d => ?_
      refine EvalOk.of_evalPureBlock (evalPureBlock_slice32 (hA5d.get 1 rfl) (hA5d.get 6 rfl) (hA5d.get 7 rfl) (by rw [hL])) ?_
      have hA6 := hA5d.update 14 (.bytes ((secrets.drop 160).take 32))
      exact ⟨hA6.get 0 rfl, hA6.get 1 rfl, hA6.get 10 rfl, hA6.get 11 rfl, hA6.get 12 rfl, hA6.get 13 rfl,
        by rw [hss, extractKemSsOPK]; exact hA6.get 14 rfl, rfl,
        by simpa [fcost_add_q_eq] using hq5b,
        by simp only [fcost_add_steps_eq]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hs5b 3) 1) 1) 1)
             (linLe_sound [132000 * cS] (1 + (1 + (1 + (lv 0 + 24 + 3)))) (lv 0 + 32) rfl),
        by simp only [fcost_add_bulk_eq, Nat.zero_add]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hbk5b 32) 32)
             (linLe_sound [132000 * cB] (32 + (lv 0 + 32)) (lv 0 + 64) rfl),
        by simp only [fcost_add_heap_eq, Nat.zero_add]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hh5b 39) 34) 2)
             (linLe_sound [132000 * cH] (2 + (34 + (lv 0 + 28 + 39))) (lv 0 + 104) rfl)⟩
  refine evalOk_seq_k hOpt4 fun pos4? e6 c6 ⟨k0, k1, k10, k11, k12, k13, k14, hp4, hq6, hs6, hbk6, hh6⟩ => ?_
  have hA6 : EnvAgrees e6 [(0, sigVMStateToFVal vs), (1, .bytes secrets), (10, fgPoSToFVal pos1),
      (11, fgPoSToFVal pos2), (12, fgPoSToFVal pos3), (13, optToFVal fgPoSToFVal pos4?), (14, .bytes ss)] :=
    .cons k0 (.cons k1 (.cons k10 (.cons k11 (.cons k12 (.cons k13 (.cons k14 .nil))))))
  refine evalOk_peel (n := 1) hA6 rfl fun e6a hA6a => ?_
  rcases eval_call_avlGet oracleSem (sigFProg tO S b) (sigFProg_hasAvlFns tO S b) fuel 16 15 1 e6a
      vs.roTree secrets (hA6a.get 15 rfl) (hA6a.get 1 rfl) hSt.shadow.roTree_wf hGetFuel with
    ⟨cGet, hGetEval, hGetS, hGetB, hGetQ, hGetH⟩
  refine evalOk_seq_pureStmt hGetEval ?_
  let endBlk : FStmt := .seq (.getTag 17 16) (.seq (.constNat 18 1) (.seq (.natOp 17 .eq 17 18)
    (.ifTrue 17 (seqList [.getPay 18 16, .getField 19 18 0, .getField 20 18 1])
      (seqList [.constNat 19 0, .constUnit 20]))))
  have hEnd : ∃ e8 c8, evalPureBlock endBlk
      (Function.update e6a 16 (FunVM.Lib.Avl.optToFVal (vs.roTree.lookup secrets))) = some (e8, c8) ∧
      e8 0 = sigVMStateToFVal vs ∧ e8 1 = .bytes secrets ∧
      e8 10 = fgPoSToFVal pos1 ∧ e8 11 = fgPoSToFVal pos2 ∧ e8 12 = fgPoSToFVal pos3 ∧
      e8 13 = optToFVal fgPoSToFVal pos4? ∧ e8 14 = .bytes ss ∧ e8 15 = vs.roTree.toFVal ∧
      e8 17 = .bool (decodeRoTreeHit (vs.roTree.lookup secrets)).isSome ∧
      (∀ ts dk, decodeRoTreeHit (vs.roTree.lookup secrets) = some (ts, dk) →
        e8 19 = .nat ts ∧ e8 20 = drKeyToFVal dk) ∧
      c8.q = 0 ∧ c8.bulk = 0 ∧ c8.steps ≤ 7 ∧ c8.heap ≤ 9 := by
    cases hLk : vs.roTree.lookup secrets with
    | none =>
        rcases runBlock_sound (s := endBlk) (hA6a.update 16 (FunVM.Lib.Avl.optToFVal none)) rfl with ⟨e8, hB, hA8, _⟩
        exact ⟨e8, _, hB, hA8.get 0 rfl, hA8.get 1 rfl, hA8.get 10 rfl, hA8.get 11 rfl, hA8.get 12 rfl,
          hA8.get 13 rfl, hA8.get 14 rfl, hA8.get 15 rfl, hA8.get 17 rfl, (fun _ _ h => by cases h),
          rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
    | some v =>
        rcases avlLookup_allKV hSt.roVal_form hLk with ⟨ts, dk, rfl, _⟩
        rw [decodeRoTreeHit_some_roTreeVal]
        rcases runBlock_sound (s := endBlk) (hA6a.update 16 (FunVM.Lib.Avl.optToFVal (some (roTreeValToFVal (ts, dk))))) rfl with ⟨e8, hB, hA8, _⟩
        exact ⟨e8, _, hB, hA8.get 0 rfl, hA8.get 1 rfl, hA8.get 10 rfl, hA8.get 11 rfl, hA8.get 12 rfl,
          hA8.get 13 rfl, hA8.get 14 rfl, hA8.get 15 rfl, hA8.get 17 rfl,
          (fun _ _ h => by cases h; exact ⟨hA8.get 19 rfl, hA8.get 20 rfl⟩),
          rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  rcases hEnd with ⟨e8, c8, hEnd, z0, z1, z10, z11, z12, z13, z14, z15, z17, z1920,
    hc8q, hc8bk, hc8s, hc8h⟩
  refine EvalOk.of_evalPureBlock hEnd
    ⟨z0, z1, z10, z11, z12, z13, z14, z15, z17, z1920, hp1, hp2, hp3, hp4, ?_, ?_, ?_, ?_⟩
  · simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero, hGetQ, hc8q]
    exact Nat.add_le_add hq2 (Nat.add_le_add hq3 (Nat.add_le_add hq4 hq6))
  · simp only [fcost_add_steps_eq, Nat.zero_add]; rw [Nat.mul_assoc 4 132000 cS]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs2 (Nat.add_le_add hs3 (Nat.add_le_add hs4 (Nat.add_le_add_left (Nat.add_le_add hs6 (Nat.add_le_add_left (Nat.add_le_add hGetS hc8s) 1)) 2)))) 1) 1) 1) 1) 1) 2)
      (linLe_sound [132000 * cS, avlGetStepConst * (vs.roTree.height + 1)]
        (2 + (1 + (1 + (1 + (1 + (1 + (lv 0 + 24 + (lv 0 + 24 + (lv 0 + 24 + (2 + (lv 0 + 32 + (1 + (lv 1 + 7))))))))))))) (ls 4 0 + lv 1 + 140) rfl)
  · simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, hc8bk]; rw [Nat.mul_assoc 4 132000 cB]
    have hGetB' : cGet.bulk ≤ 384 * (vs.roTree.height + 1) := by
      have h1 := Nat.le_trans hGetB (Nat.mul_le_mul_left _ hSecLe192); rw [Nat.mul_right_comm] at h1; exact h1
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hbk2 (Nat.add_le_add hbk3 (Nat.add_le_add hbk4 (Nat.add_le_add hbk6 hGetB')))) 32) 32) 32)
      (linLe_sound [132000 * cB, 384 * (vs.roTree.height + 1)] (32 + (32 + (32 + (lv 0 + (lv 0 + (lv 0 + (lv 0 + 64 + lv 1))))))) (ls 4 0 + lv 1 + 160) rfl)
  · simp only [fcost_add_heap_eq, Nat.zero_add]; rw [Nat.mul_assoc 4 132000 cH]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh2 (Nat.add_le_add hh3 (Nat.add_le_add hh4 (Nat.add_le_add_left (Nat.add_le_add hh6 (Nat.add_le_add hGetH hc8h)) 4)))) 34) 2) 34) 2) 34) 4)
      (linLe_sound [132000 * cH, avlGetHeapConst * (vs.roTree.height + 1)]
        (4 + (34 + (2 + (34 + (2 + (34 + (lv 0 + 28 + (lv 0 + 28 + (lv 0 + 28 + (4 + (lv 0 + 104 + (lv 1 + 9)))))))))))) (ls 4 0 + lv 1 + 340) rfl)

private theorem eval_roBranchBSuffix {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (vs : SigVMState S)
    (hSt : SigVMStructInv S mOn mOff vs)
    (secrets d1 d2 d3 : Bytes) (d4? : Option Bytes) (ss : Bytes)
    (hParse : parseRoSecrets secrets = some (d1, d2, d3, d4?, ss))
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS)
    (hFuel : max (vs.fgSess.length + 3) (vs.roTree.height + 3) ≤ fuel)
    (env : FEnv) (hPre : RoBranchBPrePost vs secrets d1 d2 d3 d4? ss cS cB cH (pos1, pos2, pos3, pos4?) env {}) :
    EvalOk oracleSem (sigFProg tO S b) fuel roBranchBSuffixStmt env
      (let hit? := decodeRoTreeHit (vs.roTree.lookup secrets)
       do
         match ← sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss hit? vs.fgSess with
         | some dk => pure (vs, .drKeyResp dk)
         | none =>
             let dk ← sampleDRKey96VM (W := W)
             let e : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
             let vs' : SigVMState S := {
               st := { vs.st with inner := { vs.st.inner with fg :=
                 { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } }
               roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk))
               fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }
             pure (vs', .drKeyResp dk))
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S mOn (mOff + 1) r.1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs →
          SigVMInv S mOn (mOff + 1) maxB r.1 ∧ respBytesLe maxB r.2) ∧
        c.q ≤ 4 * vs.fgSess.length ∧
        c.steps ≤ vs.fgSess.length * (4 * ddhUnitStep cS + 78) + avlInsertStepConst * (vs.roTree.height + 1) + 170 ∧
        c.bulk ≤ vs.fgSess.length * (4 * ddhUnitBulk cB + 160) + 384 * (vs.roTree.height + 1) + 64 ∧
        c.heap ≤ vs.fgSess.length * (4 * ddhUnitHeap cH + 44) + avlInsertHeapConst * (vs.roTree.height + 1) + 230) := by
  have hLoopFuel : vs.fgSess.length + 3 ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) hFuel
  have hInsFuel : vs.roTree.height + 3 ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hFuel
  have hLens : secrets.length ≤ 192 ∧ d1.length ≤ 32 ∧ d2.length ≤ 32 ∧ d3.length ≤ 32 ∧
      ss.length ≤ 32 ∧ (∀ d4, d4? = some d4 → d4.length ≤ 32) := by
    rcases parseRoSecrets_parts hParse with ⟨hL, rfl, rfl, rfl, rfl, rfl⟩ | ⟨hL, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨Nat.le_trans (Nat.le_of_eq hL) (nat_le_ble rfl), List.length_take_le _ _,
        List.length_take_le _ _, List.length_take_le _ _, List.length_take_le _ _, fun _ h => nomatch h⟩
    · exact ⟨Nat.le_of_eq hL, List.length_take_le _ _, List.length_take_le _ _,
        List.length_take_le _ _, List.length_take_le _ _, fun d4 h => by cases h; exact List.length_take_le _ _⟩
  rcases hLens with ⟨hSecLe192, hd1L, hd2L, hd3L, hssL, hd4L⟩
  have hBulkCap : fgMatchBulkCap pos1 pos2 pos3 pos4? ss ≤ 160 := by
    rcases hPre.hp1 with ⟨c1, hp1⟩; rcases hPre.hp2 with ⟨c2, hp2⟩; rcases hPre.hp3 with ⟨c3, hp3⟩
    dsimp only at hp1 hp2 hp3; subst hp1 hp2 hp3
    refine fgMatchBulkCap_le_ro32 hd1L hd2L hd3L hssL fun p4 hp4 => ?_
    have h4 := hPre.hp4; dsimp only at h4; rw [hp4] at h4
    cases d4? with
    | none => cases h4
    | some d4 => cases p4 with | pair _ _ _ _ => cases h4 | secret z4 _ => dsimp only [pos4Matches] at h4; subst h4; exact hd4L z4 rfl
  let hit? := decodeRoTreeHit (vs.roTree.lookup secrets)
  unfold roBranchBSuffixStmt; dsimp only [seqList]
  have hA0 : EnvAgrees env [(0, sigVMStateToFVal vs)] := .cons hPre.v0 .nil
  refine evalOk_peel_regs (n := 5) hA0 rfl fun e1 hA1 hP1 => ?_
  rw [← sigRoLoopSpec_fallback emitDdh pos1 pos2 pos3 pos4? ss hit? vs.fgSess, bind_assoc]
  refine evalOk_seq_k
    (eval_roLoop hO hDdh tO S b (sigVMStateToFVal vs) secrets vs.roTree pos1 pos2 pos3 pos4? ss
      hit? vs.fgSess fuel hLoopFuel e1 (hA1.get 0 rfl) ((hP1 1 rfl).trans hPre.v1)
      ((hP1 10 rfl).trans hPre.v10) ((hP1 11 rfl).trans hPre.v11) ((hP1 12 rfl).trans hPre.v12)
      ((hP1 13 rfl).trans hPre.v13) ((hP1 14 rfl).trans hPre.v14) ((hP1 15 rfl).trans hPre.v15)
      ((hP1 17 rfl).trans hPre.v17)
      (fun ts dk h => ⟨(hP1 19 rfl).trans (hPre.v1920 ts dk h).1, (hP1 20 rfl).trans (hPre.v1920 ts dk h).2⟩)
      (hA1.get 21 rfl) (hA1.get 22 rfl) (by rw [hA1.get 24 rfl, List.isEmpty_map])) fun loopRes e2 c2 hL => ?_
  rw [pure_bind]
  let postBlk : FStmt := .ifTrue 22 .skip (.ifTrue 17 (seqList [.mov 23 20, .constBool 22 true]) .skip)
  have hPost : ∃ e3 c3, evalPureBlock postBlk e2 = some (e3, c3) ∧
      (∀ r, r ∈ [0, 1, 10, 11, 12, 13, 14, 15] → e3 r = e2 r) ∧
      e3 22 = .bool (match loopRes with | some _ => true | none => hit?.isSome) ∧
      (∀ dk, (match loopRes with | some dk' => some dk' | none => hit?.map Prod.snd) = some dk →
        e3 23 = drKeyToFVal dk) ∧
      c3.q = 0 ∧ c3.bulk = 0 ∧ c3.steps ≤ 4 ∧ c3.heap ≤ 2 := by
    cases loopRes with
    | some dk =>
        have hA2 : EnvAgrees e2 [(22, .bool true), (23, drKeyToFVal dk)] := .cons hL.v22 (.cons (hL.v23 dk rfl) .nil)
        rcases runBlock_sound (s := postBlk) hA2 rfl with ⟨e3, hB, hA3, hP3⟩
        exact ⟨e3, _, hB, (fun r hr => hP3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)),
          hA3.get 22 rfl, (fun _ h => by cases h; exact hA3.get 23 rfl), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
    | none =>
        rcases Option.eq_none_or_eq_some hit? with hHit | ⟨⟨hitTs, hitDk⟩, hHit⟩
        · have hA2 : EnvAgrees e2 [(17, .bool false), (22, .bool false)] := .cons (by simpa [hHit] using hL.v17) (.cons hL.v22 .nil)
          rcases runBlock_sound (s := postBlk) hA2 rfl with ⟨e3, hB, hA3, hP3⟩
          exact ⟨e3, _, hB, (fun r hr => hP3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)),
            (by rw [show hit?.isSome = false by rw [hHit]; rfl]; exact hA3.get 22 rfl),
            (fun _ h => by rw [show hit?.map Prod.snd = none by rw [hHit]; rfl] at h; cases h), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
        · have hA2 : EnvAgrees e2 [(17, .bool true), (20, drKeyToFVal hitDk), (22, .bool false)] :=
            .cons (by simpa [hHit] using hL.v17) (.cons (hL.v20 hitTs hitDk hHit) (.cons hL.v22 .nil))
          rcases runBlock_sound (s := postBlk) hA2 rfl with ⟨e3, hB, hA3, hP3⟩
          exact ⟨e3, _, hB, (fun r hr => hP3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)),
            (by rw [show hit?.isSome = true by rw [hHit]; rfl]; exact hA3.get 22 rfl),
            (fun _ h => by rw [show hit?.map Prod.snd = some hitDk by rw [hHit]; rfl] at h; cases h; exact hA3.get 23 rfl), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  rcases hPost with ⟨e3, c3, hPost, hP3, k22, k23, hc3q, hc3bk, hc3s, hc3h⟩
  have k0 : e3 0 = sigVMStateToFVal vs := (hP3 0 (by decide)).trans hL.v0
  have k1 : e3 1 = .bytes secrets := (hP3 1 (by decide)).trans hL.v1
  have k10 : e3 10 = fgPoSToFVal pos1 := (hP3 10 (by decide)).trans hL.v10
  have k11 : e3 11 = fgPoSToFVal pos2 := (hP3 11 (by decide)).trans hL.v11
  have k12 : e3 12 = fgPoSToFVal pos3 := (hP3 12 (by decide)).trans hL.v12
  have k13 : e3 13 = optToFVal fgPoSToFVal pos4? := (hP3 13 (by decide)).trans hL.v13
  have k14 : e3 14 = .bytes ss := (hP3 14 (by decide)).trans hL.v14
  have k15 : e3 15 = vs.roTree.toFVal := (hP3 15 (by decide)).trans hL.v15
  refine EvalOk.seq_pureBlock hPost ?_
  have hLbk' : c2.bulk ≤ vs.fgSess.length * (4 * ddhUnitBulk cB + 160) :=
    Nat.le_trans hL.hbk (Nat.mul_le_mul_left _ (Nat.add_le_add_left hBulkCap _))
  let missComp : OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := do
    let dk ← sampleDRKey96VM (W := W)
    let e : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
    let vs' : SigVMState S := {
      st := { vs.st with inner := { vs.st.inner with fg :=
        { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } }
      roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk))
      fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }
    pure (vs', KeyIndResponse.drKeyResp dk)
  cases hRes : (match loopRes with | some dk => some dk | none => hit?.map Prod.snd) with
  | some dk =>
      have hGoalEq : (match match loopRes with | some dk => some dk | none => hit?.map Prod.snd with
          | some dk => pure (vs, KeyIndResponse.drKeyResp dk) | none => missComp) =
          pure (vs, KeyIndResponse.drKeyResp dk) := by rw [hRes]
      refine (EvalOk.ifTrue_true (by
        cases loopRes with
        | some _ => simpa using k22
        | none => cases hHit : hit? with | none => rw [hHit] at hRes; cases hRes | some _ => simpa [hHit] using k22)
        (evalOk_block (EnvAgrees.cons k0 (.cons (k23 dk hRes) .nil)) rfl rfl fun e4 hA4 => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, hc3q, hc3bk]
          refine ⟨hA4.get 0 rfl, trivial, trivial, hSt.mono (Nat.le_refl _) (Nat.le_succ _), ?_, hL.hq,
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hL.hs (Nat.add_le_add_right hc3s 5)) 5)
              (linLe_sound [vs.fgSess.length * (4 * ddhUnitStep cS + 78), avlInsertStepConst * (vs.roTree.height + 1)]
                (5 + (lv 0 + 4 + (4 + 5))) (lv 0 + lv 1 + 170) rfl),
            Nat.le_trans hLbk' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
            Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hL.hh (Nat.add_le_add_right hc3h 7)) 7)
              (linLe_sound [vs.fgSess.length * (4 * ddhUnitHeap cH + 44), avlInsertHeapConst * (vs.roTree.height + 1)]
                (7 + (lv 0 + 2 + (2 + 7))) (lv 0 + lv 1 + 230) rfl)⟩
          intro maxB _ hInv
          have hFromHit : ∀ ts, hit? = some (ts, dk) →
              dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB := by
            intro ts hH
            cases hLk : vs.roTree.lookup secrets with
            | none => simp [hit?, decodeRoTreeHit, hLk] at hH
            | some v =>
                rcases avlLookup_allKV hInv.roVal_le hLk with ⟨ts', dk', rfl, _, hr1, hr2, hr3⟩
                have hEq : (ts', dk') = (ts, dk) := by simpa [hit?, hLk, decodeRoTreeHit_some_roTreeVal] using hH
                rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact ⟨hr1, hr2, hr3⟩
          have hDkLe : dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB := by
            cases loopRes with
            | some dk0 =>
                cases hRes
                rcases hL.mem dk rfl with ⟨ts, hH⟩ | ⟨p, hMem, hEq⟩
                · exact hFromHit ts hH
                · have hEnt := hInv.fgL_bytes p.2 (hInv.shadow.listRel.fgSess_mem_fgL p hMem)
                  rw [← hEq]; exact ⟨hEnt.2.2.2.2.2.2.1, hEnt.2.2.2.2.2.2.2.1, hEnt.2.2.2.2.2.2.2.2⟩
            | none =>
                cases hHit : hit? with
                | none => rw [hHit] at hRes; cases hRes
                | some p => rw [hHit] at hRes; cases hRes; exact hFromHit p.1 hHit
          exact ⟨hInv.mono (Nat.le_refl _) (Nat.le_succ _), hDkLe⟩)).conseq hGoalEq.symm (fun _ _ _ h => h)
  | none =>
      have hGoalEq : (match match loopRes with | some dk => some dk | none => hit?.map Prod.snd with
          | some dk => pure (vs, KeyIndResponse.drKeyResp dk) | none => missComp) = missComp := by rw [hRes]
      have hLoopNone : loopRes = none := by cases loopRes <;> [rfl; cases hRes]
      subst hLoopNone
      have hHitNone : hit? = none := by cases hH : hit? with | none => rfl | some _ => rw [hH] at hRes; cases hRes
      have hMiss : vs.roTree.lookup secrets = none := by
        cases hLk : vs.roTree.lookup secrets with
        | none => rfl
        | some v =>
            rcases avlLookup_allKV hSt.roVal_form hLk with ⟨ts, dk, rfl, _⟩
            simp [hit?, hLk, decodeRoTreeHit_some_roTreeVal] at hHitNone
      have hk22 : e3 22 = .bool false := by dsimp only at k22; rw [hHitNone] at k22; exact k22
      refine (EvalOk.ifTrue_false hk22 ?_).conseq hGoalEq.symm (fun _ _ _ h => h)
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (nat_le_ble rfl : 1 ≤ 3)
        (Nat.le_trans (Nat.le_add_left 3 vs.roTree.height) hInsFuel))
      refine evalOk_seq_k (eval_call_sampleDRKey96_sig tO S b (fuel := f) 23 e3)
        fun dk e4 c4 ⟨he4, hr1, hr2, hr3, hq4, hbk4, hs4, hh4⟩ => ?_
      subst he4
      have hA4 : EnvAgrees (Function.update e3 23 (drKeyToFVal dk))
          [(0, sigVMStateToFVal vs), (1, .bytes secrets), (10, fgPoSToFVal pos1), (11, fgPoSToFVal pos2),
           (12, fgPoSToFVal pos3), (13, optToFVal fgPoSToFVal pos4?), (14, .bytes ss), (15, vs.roTree.toFVal)] :=
        EnvAgrees.cons (by rw [Function.update_of_ne (by decide)]; exact k0)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k1)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k10)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k11)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k12)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k13)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k14)
          (.cons (by rw [Function.update_of_ne (by decide)]; exact k15) .nil)))))))
      refine evalOk_peel (n := 2) (hA4.add (r := 23) (Function.update_self 23 _ _)) rfl fun e5 hA5 => ?_
      rcases eval_call_avlInsert oracleSem (sigFProg tO S b) (sigFProg_hasAvlFns tO S b) (f + 1)
          15 15 1 8 e5 vs.roTree secrets (roTreeValToFVal (vs.fgCtr, dk))
          (hA5.get 15 rfl) (hA5.get 1 rfl) (hA5.get 8 rfl) hSt.shadow.roTree_wf hInsFuel with
        ⟨cIns, hInsEval, hInsS, hInsB, hInsQ, hInsH⟩
      refine evalOk_seq_pureStmt hInsEval ?_
      let eNew : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
      let vs' : SigVMState S := {
        st := { vs.st with inner := { vs.st.inner with fg :=
          { vs.st.inner.fg with fgL := eNew :: vs.st.inner.fg.fgL } } }
        roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk))
        fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }
      refine evalOk_block (hA5.update 15 vs'.roTree.toFVal) rfl rfl fun e7 hA7 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          Nat.zero_add, Nat.add_zero, hc3q, hc3bk, hq4, hbk4, hInsQ]
        have hIsP : IsParsedEntry secrets eNew :=
          ⟨d1, d2, d3, d4?, ss, hParse, hPre.hp1, hPre.hp2, hPre.hp3,
            by cases d4? <;> cases pos4? <;> exact hPre.hp4, rfl⟩
        have hSt' : SigVMStructInv S mOn (mOff + 1) vs' := {
          hSt.mono (Nat.le_refl _) (Nat.le_succ _) with
          shadow := sigShadowInv_insertParsed hSt.shadow hIsP hMiss
          roSize := Nat.le_trans (AvlTree.size_insert_le vs.roTree secrets _) (Nat.add_le_add_right hSt.roSize 1)
          roVal_form := AvlTree.AllKV_insert
            (hSt.roVal_form.mono fun _ _ ⟨c0, dk0, hv, hc⟩ => ⟨c0, dk0, hv, Nat.le_succ_of_le hc⟩)
            ⟨vs.fgCtr, dk, rfl, Nat.le_succ _⟩
          fgCtr_le := by have := Nat.add_le_add_right hSt.fgCtr_le 1; rw [Nat.add_right_comm] at this; exact this }
        have hInsB' : cIns.bulk ≤ 384 * (vs.roTree.height + 1) := by
          have h1 := Nat.le_trans hInsB (Nat.mul_le_mul_left _ hSecLe192); rw [Nat.mul_right_comm] at h1; exact h1
        refine ⟨hA7.get 0 rfl, trivial, trivial, hSt', ?_, hL.hq,
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hL.hs (Nat.add_le_add hc3s (Nat.add_le_add_left (Nat.add_le_add hs4 (Nat.add_le_add_left (Nat.add_le_add_right hInsS 18) 4)) 1))) 5)
            (linLe_sound [vs.fgSess.length * (4 * ddhUnitStep cS + 78), avlInsertStepConst * (vs.roTree.height + 1)]
              (5 + (lv 0 + 4 + (4 + (1 + (112 + (4 + (lv 1 + 18))))))) (lv 0 + lv 1 + 170) rfl),
          Nat.le_trans (Nat.add_le_add hLbk' (Nat.add_le_add_right hInsB' 60))
            (linLe_sound [vs.fgSess.length * (4 * ddhUnitBulk cB + 160), 384 * (vs.roTree.height + 1)]
              (lv 0 + (lv 1 + 60)) (lv 0 + lv 1 + 64) rfl),
          Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hL.hh (Nat.add_le_add hc3h (Nat.add_le_add hh4 (Nat.add_le_add_left (Nat.add_le_add_right hInsH 88) 4)))) 7)
            (linLe_sound [vs.fgSess.length * (4 * ddhUnitHeap cH + 44), avlInsertHeapConst * (vs.roTree.height + 1)]
              (7 + (lv 0 + 2 + (2 + (116 + (4 + (lv 1 + 88)))))) (lv 0 + lv 1 + 230) rfl)⟩
        intro maxB hB hInv
        have h32 : 32 ≤ maxB := Nat.le_trans (nat_le_ble rfl) hB
        have h192 : secrets.length ≤ maxB := Nat.le_trans hSecLe192 (Nat.le_trans (nat_le_ble rfl) hB)
        have hdk1 : dk.rootKey.length ≤ maxB := by rw [hr1]; exact h32
        have hdk2 : dk.chainKey.length ≤ maxB := by rw [hr2]; exact h32
        have hdk3 : dk.pqrKey.length ≤ maxB := by rw [hr3]; exact h32
        have hEntryB : fgPatchEntryBytesLe maxB eNew := by
          rcases hPre.hp1 with ⟨c1, hp1⟩; rcases hPre.hp2 with ⟨c2, hp2⟩; rcases hPre.hp3 with ⟨c3, hp3⟩
          change pos1 = _ at hp1; change pos2 = _ at hp2; change pos3 = _ at hp3
          dsimp only [eNew, fgPatchEntryBytesLe]
          refine ⟨by rw [hp1]; exact ⟨Nat.le_trans hd1L (nat_le_ble rfl), Nat.le_trans hd1L h32⟩,
            by rw [hp2]; exact ⟨Nat.le_trans hd2L (nat_le_ble rfl), Nat.le_trans hd2L h32⟩,
            by rw [hp3]; exact ⟨Nat.le_trans hd3L (nat_le_ble rfl), Nat.le_trans hd3L h32⟩,
            ?_, Nat.le_trans hssL (nat_le_ble rfl), Nat.le_trans hssL h32, hdk1, hdk2, hdk3⟩
          intro p4 hp4
          have h4 : pos4Matches d4? pos4? := hPre.hp4; rw [hp4] at h4
          cases d4? with
          | none => cases h4
          | some d4 => cases p4 with
            | pair _ _ _ _ => cases h4
            | secret z4 _ => dsimp only [pos4Matches] at h4; subst h4; exact ⟨Nat.le_trans (hd4L z4 rfl) (nat_le_ble rfl), Nat.le_trans (hd4L z4 rfl) h32⟩
        refine ⟨{ hInv.mono (Nat.le_refl _) (Nat.le_succ _) with
          shadow := hSt'.shadow, roSize := hSt'.roSize, fgCtr_le := hSt'.fgCtr_le
          roKey_le := AvlTree.AllKV_insert hInv.roKey_le h192
          roVal_le := AvlTree.AllKV_insert
            (hInv.roVal_le.mono fun _ _ ⟨c0, dk0, hv, hc, h1, h2, h3⟩ =>
              ⟨c0, dk0, hv, Nat.le_succ_of_le hc, h1, h2, h3⟩)
            ⟨vs.fgCtr, dk, rfl, Nat.le_succ _, hdk1, hdk2, hdk3⟩
          fgL_bytes := fun e hMem => by rcases List.mem_cons.mp hMem with rfl | hOld; exact hEntryB; exact hInv.fgL_bytes e hOld },
          hdk1, hdk2, hdk3⟩

/-- Top-level evaluation theorem for `sigHandleRoQueryFn` with split parsed/unparsed costs. -/
theorem eval_sigHandleRoQueryFn {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (secrets : Bytes)
    (hFuel : max (vs.fgSess.length + 3) (vs.roTree.height + 3) ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleRoQueryFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bytes secrets])
      (sigHandleRoQuerySpec emitPrim emitDdh vs secrets)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S mOn (mOff + 1) r.1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → secrets.length ≤ maxB → SigVMInv S mOn mOff maxB vs →
          SigVMInv S mOn (mOff + 1) maxB r.1 ∧ respBytesLe maxB r.2) ∧
        (parseRoSecrets secrets = none →
          c.q = 0 ∧
          c.steps ≤ 200 * (vs.roTree.height + 1) + 200 ∧
          c.bulk ≤ 4 * (vs.roTree.height + 1) * secrets.length + 96 ∧
          c.heap ≤ 140 * (vs.roTree.height + 1) + 260) ∧
        ((parseRoSecrets secrets).isSome = true →
          c.q ≤ 4 * vs.fgSess.length + 4 ∧
          c.steps ≤ 4 * 132000 * cS + vs.fgSess.length * (4 * ddhUnitStep cS + 78) +
            200 * (vs.roTree.height + 1) + 400 ∧
          c.bulk ≤ 4 * 132000 * cB + vs.fgSess.length * (4 * ddhUnitBulk cB + 160) +
            768 * (vs.roTree.height + 1) + 320 ∧
          c.heap ≤ 4 * 132000 * cH + vs.fgSess.length * (4 * ddhUnitHeap cH + 44) +
            140 * (vs.roTree.height + 1) + 660)) := by
  have hInsFuel : vs.roTree.height + 3 ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hFuel
  have hHdr : EvalOk oracleSem (sigFProg tO S b) fuel (seqList [
      .bytesLen 2 1, .constNat 3 160, .natOp 4 .eq 2 3,
      .ifTrue 4 .skip (seqList [.constNat 3 192, .natOp 4 .eq 2 3]),
      .ifTrue 4 (seqList [.constNat 5 0, .constNat 6 32, .bytesSlice 7 1 5 6,
        .constBytesLit 8 F_X25519, .bytesEq 4 7 8]) .skip])
      (mkCalleeEnv [sigVMStateToFVal vs, .bytes secrets]) (pure ())
      (fun _ e1 c1 => e1 0 = sigVMStateToFVal vs ∧ e1 1 = .bytes secrets ∧ e1 2 = .nat secrets.length ∧
        e1 4 = .bool (parseRoSecrets secrets).isSome ∧
        c1.q = 0 ∧ c1.steps ≤ 46 ∧ c1.bulk ≤ 64 ∧ c1.heap ≤ 86) := by
    dsimp only [seqList]
    refine evalOk_peel (n := 3) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, .bytes secrets]) rfl fun ea hAa => ?_
    have h4 : EvalOk oracleSem (sigFProg tO S b) fuel
        (.ifTrue 4 .skip (seqList [.constNat 3 192, .natOp 4 .eq 2 3])) ea (pure ())
        (fun _ eb cb => EnvAgrees eb [(0, sigVMStateToFVal vs), (1, .bytes secrets),
            (2, .nat secrets.length), (4, .bool ((secrets.length == 160) || (secrets.length == 192)))] ∧
          cb.q = 0 ∧ cb.steps ≤ 3 ∧ cb.bulk = 0 ∧ cb.heap ≤ 4) := by
      cases h160 : (secrets.length == 160) with
      | true =>
          have hEa4 : ea 4 = .bool true := by rw [hAa.get 4 rfl]; dsimp only [SigEvalBase.runBinOp]; rw [h160]
          refine EvalOk.ifTrue_true hEa4
            (evalOk_block hAa rfl rfl fun eb hAb =>
              ⟨.cons (hAb.get 0 rfl) (.cons (hAb.get 1 rfl) (.cons (hAb.get 2 rfl)
                (.cons (by rw [hAb.get 4 rfl]; dsimp only [SigEvalBase.runBinOp]; rw [h160]; rfl) .nil))), rfl, nat_le_ble rfl, rfl, nat_le_ble rfl⟩)
      | false =>
          have hEa4 : ea 4 = .bool false := by rw [hAa.get 4 rfl]; dsimp only [SigEvalBase.runBinOp]; rw [h160]
          refine EvalOk.ifTrue_false hEa4
            (evalOk_block hAa rfl rfl fun eb hAb =>
              ⟨.cons (hAb.get 0 rfl) (.cons (hAb.get 1 rfl) (.cons (hAb.get 2 rfl)
                (.cons (by rw [hAb.get 4 rfl]; dsimp only [SigEvalBase.runBinOp]; rfl) .nil))), rfl, nat_le_ble rfl, rfl, nat_le_ble rfl⟩)
    rw [← pure_bind (x := ()) (f := fun _ => pure ())]
    refine evalOk_seq_k h4 fun _ eb cb ⟨hAb, hbq, hbs, hbk, hbh⟩ => ?_
    cases hLen : ((secrets.length == 160) || (secrets.length == 192)) with
    | false =>
        have hN160 : (secrets.length == 160) = false := by cases h : (secrets.length == 160) <;> simp_all
        have hN192 : (secrets.length == 192) = false := by cases h : (secrets.length == 192) <;> simp_all
        have hP : (parseRoSecrets secrets).isSome = false := by
          dsimp only [parseRoSecrets]; rw [hN160, hN192]; split <;> rfl
        refine EvalOk.ifTrue_false (by rw [hAb.get 4 rfl, hLen])
          (evalOk_block hAb rfl rfl fun ed hAd => by
            simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, hbq, hbk]
            refine ⟨hAd.get 0 rfl, hAd.get 1 rfl, hAd.get 2 rfl, by rw [hP, hAd.get 4 rfl, hLen],
              trivial, ?_, nat_le_ble rfl, ?_⟩
            · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hbs _) _) ?_; exact nat_le_ble rfl
            · refine Nat.le_trans (Nat.add_le_add_left hbh _) ?_; exact nat_le_ble rfl)
    | true =>
        have h32 : 0 + 32 ≤ secrets.length := by
          cases h1 : (secrets.length == 160)
          · have h2 : secrets.length = 192 := by simpa [h1] using hLen
            rw [h2]; exact nat_le_ble rfl
          · rw [beq_iff_eq.mp h1]; exact nat_le_ble rfl
        have hP : (parseRoSecrets secrets).isSome = (secrets.take 32 == F_X25519) := by
          dsimp only [parseRoSecrets]
          cases h1 : (secrets.length == 160)
          · have h2 : secrets.length = 192 := by simpa [h1] using hLen
            rw [h2, bne]; cases (secrets.take 32 == F_X25519) <;> rfl
          · rw [beq_iff_eq.mp h1, bne]; cases (secrets.take 32 == F_X25519) <;> rfl
        refine EvalOk.ifTrue_true (by rw [hAb.get 4 rfl, hLen]) ?_
        refine evalOk_peel (n := 2) hAb rfl fun ec hAc => ?_
        have hSl : evalPureBlock (.bytesSlice 7 1 5 6) ec =
            some (Function.update ec 7 (.bytes (secrets.take 32)), { steps := 1, bulk := 32, heap := 34 }) := by
          simp only [evalPureBlock, FunVM.Syntax.evalPureAtom, hAc.get 1 rfl, hAc.get 5 rfl, hAc.get 6 rfl,
            h32, ↓reduceIte, List.drop_zero]
        refine EvalOk.seq_pureBlock hSl ?_
        refine evalOk_block (hAc.update 7 (.bytes (secrets.take 32))) rfl rfl fun ed hAd => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
            Nat.zero_add, Nat.add_zero, hbq, hbk, f_x25519_len]
          refine ⟨hAd.get 0 rfl, hAd.get 1 rfl, hAd.get 2 rfl, by rw [hP]; exact hAd.get 4 rfl,
            trivial, ?_, Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) 32) (nat_le_ble rfl), ?_⟩
          · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hbs _) _) ?_; exact nat_le_ble rfl
          · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hbh _) _) ?_; exact nat_le_ble rfl
  rw [← pure_bind () (fun _ => sigHandleRoQuerySpec emitPrim emitDdh vs secrets)]
  dsimp only [sigHandleRoQueryFn]
  refine evalOk_seq_k hHdr fun _ e1 c1 ⟨he0, he1, he2, he4, hc1q, hc1s, hc1bk, hc1h⟩ => ?_
  dsimp only [sigHandleRoQuerySpec]
  cases hParse : parseRoSecrets secrets with
  | none =>
      rw [hParse] at he4; dsimp only
      refine EvalOk.ifTrue_false he4 ((eval_roBranchA tO b vs hSt secrets hParse hInsFuel e1 he0 he1).conseq rfl
        fun r e' c' ⟨hRet, hTp, hSb, hSt', hInv', hq, hs, hbk, hh⟩ => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, hc1q, hq]
          exact ⟨hRet, hTp, hSb, hSt', (fun hB hSecB hInv => hInv' (Nat.le_trans (nat_le_ble rfl) hB) hSecB hInv),
            (fun _ => ⟨trivial,
              Nat.le_trans (Nat.add_le_add hc1s (Nat.add_le_add_left hs 1))
                (linLe_sound [200 * (vs.roTree.height + 1)] (46 + (1 + (lv 0 + 140))) (lv 0 + 200) rfl),
              Nat.le_trans (Nat.add_le_add hc1bk hbk)
                (linLe_sound [4 * (vs.roTree.height + 1) * secrets.length] (64 + (lv 0 + 24)) (lv 0 + 96) rfl),
              Nat.le_trans (Nat.add_le_add hc1h hh)
                (linLe_sound [140 * (vs.roTree.height + 1)] (86 + (lv 0 + 170)) (lv 0 + 260) rfl)⟩),
            (fun h => nomatch h)⟩)
  | some p =>
      rcases p with ⟨d1, d2, d3, d4?, ss⟩
      rw [hParse] at he4; dsimp only
      refine EvalOk.ifTrue_true he4 ?_
      let postCont (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) :
          OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
        let hit? := decodeRoTreeHit (vs.roTree.lookup secrets)
        do
          match ← sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss hit? vs.fgSess with
          | some dk => pure (vs, KeyIndResponse.drKeyResp dk)
          | none =>
              let dk ← sampleDRKey96VM (W := W)
              let e : FgPatchEntry := { pos1, pos2, pos3, pos4?, ss, dk }
              let vs' : SigVMState S := {
                st := { vs.st with inner := { vs.st.inner with fg :=
                  { vs.st.inner.fg with fgL := e :: vs.st.inner.fg.fgL } } }
                roTree := vs.roTree.insert secrets (roTreeValToFVal (vs.fgCtr, dk))
                fgSess := vs.fgSess, fgCtr := vs.fgCtr + 1 }
              pure (vs', KeyIndResponse.drKeyResp dk)
      have hSpecEq : (roBranchBPreSpec emitPrim d1 d2 d3 d4? >>= fun t => postCont t.1 t.2.1 t.2.2.1 t.2.2.2) =
          (do let pos1 ← sigMkSecretPosSpec emitPrim d1; let pos2 ← sigMkSecretPosSpec emitPrim d2
              let pos3 ← sigMkSecretPosSpec emitPrim d3
              let pos4? ← match d4? with | none => pure none | some d4 => some <$> sigMkSecretPosSpec emitPrim d4
              postCont pos1 pos2 pos3 pos4?) := by
        dsimp only [roBranchBPreSpec]; cases d4? <;> simp only [bind_assoc, pure_bind]
      rw [← hSpecEq]
      refine evalOk_seq_k (eval_roBranchBPrefix hO hC tO b vs hSt secrets d1 d2 d3 d4? ss
        hParse hInsFuel e1 he0 he1 he2) fun t e2 c2 hPre2 => ?_
      rcases t with ⟨pos1, pos2, pos3, pos4?⟩
      have hPreZero : RoBranchBPrePost vs secrets d1 d2 d3 d4? ss cS cB cH (pos1, pos2, pos3, pos4?) e2 {} :=
        ⟨hPre2.v0, hPre2.v1, hPre2.v10, hPre2.v11, hPre2.v12, hPre2.v13, hPre2.v14, hPre2.v15,
          hPre2.v17, hPre2.v1920, hPre2.hp1, hPre2.hp2, hPre2.hp3, hPre2.hp4,
          Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      refine (eval_roBranchBSuffix hO hDdh tO b vs hSt secrets d1 d2 d3 d4? ss hParse
        pos1 pos2 pos3 pos4? hFuel e2 hPreZero).conseq rfl fun r e3 c3 ⟨hRet, hTp, hSb, hSt', hInv', hq3, hs3, hbk3, hh3⟩ => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, hc1q]
          refine ⟨hRet, hTp, hSb, hSt', (fun hB _ hInv => hInv' hB hInv), (fun h => nomatch h), fun _ =>
            ⟨by rw [Nat.add_comm]; exact Nat.add_le_add hq3 hPre2.hq,
             Nat.le_trans (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add hPre2.hs hs3) 1))
               (linLe_sound [4 * 132000 * cS, vs.fgSess.length * (4 * ddhUnitStep cS + 78), vs.roTree.height + 1]
                 (46 + (1 + (lv 0 + ls avlGetStepConst 2 + 140 + (lv 1 + ls avlInsertStepConst 2 + 170))))
                 (lv 0 + lv 1 + ls 200 2 + 400) rfl),
             Nat.le_trans (Nat.add_le_add hc1bk (Nat.add_le_add hPre2.hbk hbk3))
               (linLe_sound [4 * 132000 * cB, vs.fgSess.length * (4 * ddhUnitBulk cB + 160), vs.roTree.height + 1]
                 (64 + (lv 0 + ls 384 2 + 160 + (lv 1 + ls 384 2 + 64)))
                 (lv 0 + lv 1 + ls 768 2 + 320) rfl),
             Nat.le_trans (Nat.add_le_add hc1h (Nat.add_le_add hPre2.hh hh3))
               (linLe_sound [4 * 132000 * cH, vs.fgSess.length * (4 * ddhUnitHeap cH + 44), vs.roTree.height + 1]
                 (86 + (lv 0 + ls avlGetHeapConst 2 + 340 + (lv 1 + ls avlInsertHeapConst 2 + 230)))
                 (lv 0 + lv 1 + ls 140 2 + 660) rfl)⟩⟩

end WithSigDdh

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval
