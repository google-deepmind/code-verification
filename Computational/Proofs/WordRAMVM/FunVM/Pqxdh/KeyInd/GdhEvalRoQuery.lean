/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

/-! # Pure `FunVM` Evaluation Proof for `gdhHandleRoQueryFn` (`75`)

Proves `eval_gdhHandleRoQueryFn` for the KeyInd `Gdh` RO query handler (`75`) using the shared
AVL tree `roTree` for both parsed RO misses (`parseRoSecrets secrets = some ...`) and unparsed
RO queries (`parseRoSecrets secrets = none`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery

open _root_.SignalPqxdh (Bytes DRKey F_X25519 KeyIndResponse QueryBudget Setup PrimQuery DdhQuery
  SigQuery primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgKeyIndSimState FgPatchEntry FgPoS
  extractDh1 extractDh2 extractDh3 extractDh4 extractKemSsNoOPK extractKemSsOPK parseRoSecrets)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgKeyInd1KeyActiveSimState)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal OracleHandler
  evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idPrimIsCanonical optToFVal
  sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalFStmt_of_evalPureAtom)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effMode gdhFProg
  gdhHandleRoQueryFn idExtractSlice32 idGdhEvalRo modeOffset)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded fgPoSBytesLe fgPoSToFVal gdhFProg_get_evalRo
  gdhFProg_get_extractSlice32 gdhVMStateToFVal env_patch evalOk_seq_call evalOk_seq_call_pure
  evalOk_seq_k evalPureBlock_bytesEq evalPureBlock_seq nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe
  eval_extractSlice32Fn extractDhForMode)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (fgFindMatchSpec
  posLenCap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (len32_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow (avlLookup_allKV)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (drKeyToFVal_inj
  evalOk_seq_pureStmt eval_call_avlGet_gdh eval_evalRo_exact eval_mkSecretPos_seq eval_roParsedTail
  pushParsedRoState respBytesLe_drKey32 roParsedTailSpec roParsedTailStmt structInv_push_advCands
  vmInv_push_advCands)

public section

section EvalRoQuery

variable {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
variable {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
variable {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
variable {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
variable {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
variable {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
variable {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost} {cS cB cH : Nat}

private def roParsedMissStmt : FStmt := seqList [
  .constNat 12 32, .constNat 13 64, .constNat 14 96, .constNat 15 128,
  .bytesSlice 16 1 12 12, .call 17 (cryptoBaseId + idPrimIsCanonical) [16],
  .mkTuple 16 [16, 17], .mkTag 16 0 16,
  .bytesSlice 17 1 13 12, .call 18 (cryptoBaseId + idPrimIsCanonical) [17],
  .mkTuple 17 [17, 18], .mkTag 17 0 17,
  .bytesSlice 18 1 14 12, .call 19 (cryptoBaseId + idPrimIsCanonical) [18],
  .mkTuple 18 [18, 19], .mkTag 18 0 18,
  .ifTrue 9 (seqList [.bytesSlice 19 1 15 12, .call 20 (cryptoBaseId + idPrimIsCanonical) [19],
      .mkTuple 19 [19, 20], .mkTag 19 0 19, .mkTag 19 1 19, .bytesSlice 20 1 6 12])
    (seqList [.constUnit 19, .mkTag 19 0 19, .bytesSlice 20 1 15 12]),
  roParsedTailStmt]

private theorem parseRoSecrets_cases {secrets dh1 dh2 dh3 ss : Bytes} {dh4? : Option Bytes}
    (hParse : parseRoSecrets secrets = some (dh1, dh2, dh3, dh4?, ss)) :
    (secrets.length = 160 ∧ dh1 = extractDh1 secrets ∧ dh2 = extractDh2 secrets ∧
      dh3 = extractDh3 secrets ∧ dh4? = none ∧ ss = extractKemSsNoOPK secrets) ∨
    (secrets.length = 192 ∧ dh1 = extractDh1 secrets ∧ dh2 = extractDh2 secrets ∧
      dh3 = extractDh3 secrets ∧ dh4? = some (extractDh4 secrets) ∧ ss = extractKemSsOPK secrets) := by
  unfold parseRoSecrets at hParse
  split at hParse
  · cases hParse
  · split at hParse
    · rename_i hL
      simp only [Option.some.injEq, Prod.mk.injEq] at hParse
      rcases hParse with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨beq_iff_eq.mp hL, rfl, rfl, rfl, rfl, rfl⟩
    · split at hParse
      · rename_i hL
        simp only [Option.some.injEq, Prod.mk.injEq] at hParse
        rcases hParse with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact Or.inr ⟨beq_iff_eq.mp hL, rfl, rfl, rfl, rfl, rfl⟩
      · cases hParse

private theorem eval_roParsedMiss
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs1 : GdhVMState S)
    (hSt1 : GdhVMStructInv S mOn (mOff + 1) vs1)
    (hRoSize : vs1.roTree.size ≤ mOff)
    (hFgLLen : vs1.stA.st1.sim.fgL.length ≤ mOff + vs1.fgSessL.length)
    (secrets : Bytes) {dh1 dh2 dh3 ss : Bytes} {dh4? : Option Bytes}
    (hParse : parseRoSecrets secrets = some (dh1, dh2, dh3, dh4?, ss))
    (hFuel : max (vs1.fgSessL.length + 4) (vs1.roTree.height + 4) ≤ fuel)
    {env : FEnv} (h0 : env 0 = gdhVMStateToFVal vs1) (h1 : env 1 = .bytes secrets)
    (h6 : env 6 = .nat 160) (h9 : env 9 = .bool (decide (secrets.length = 192)))
    (h11 : env 11 = vs1.roTree.toFVal) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel roParsedMissStmt env
      (do
        let c1 ← emitPrim (.isCanonical dh1)
        let c2 ← emitPrim (.isCanonical dh2)
        let c3 ← emitPrim (.isCanonical dh3)
        let pos4? ← match dh4? with
          | none => pure none
          | some dh4 => do let c4 ← emitPrim (.isCanonical dh4); pure (some (.secret dh4 c4))
        roParsedTailSpec emitDdh vs1 secrets (.secret dh1 c1) (.secret dh2 c2) (.secret dh3 c3) pos4? ss)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn (mOff + 1) res.2 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn (mOff + 1) maxB vs1 →
          GdhVMInv S mOn (mOff + 1) maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c (4 * mOn + 4)
          (mOn * (6960 * cS + 300) + 188 * (vs1.roTree.height + 1) + 526724 * cS + 340)
          (mOn * (6960 * cB + 320) + 2 * (vs1.roTree.height + 1) * secrets.length + 526724 * cB + 210)
          (mOn * (6960 * cH + 324) + 130 * (vs1.roTree.height + 1) + 526724 * cH + 620)) := by
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 4)
    (Nat.le_trans (Nat.le_add_left 4 _) (Nat.le_trans (Nat.le_max_left _ _) hFuel))
  have hCases := parseRoSecrets_cases hParse
  have hGe160 : 160 ≤ secrets.length := by
    rcases hCases with ⟨hL, _⟩ | ⟨hL, _⟩
    · exact Nat.le_of_eq hL.symm
    · rw [hL]; decide
  have hLe192 : secrets.length ≤ 192 := by
    rcases hCases with ⟨hL, _⟩ | ⟨hL, _⟩
    · rw [hL]; decide
    · exact Nat.le_of_eq hL
  have hDh1 : dh1 = (secrets.drop 32).take 32 := by rcases hCases with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hDh2 : dh2 = (secrets.drop 64).take 32 := by rcases hCases with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
  have hDh3 : dh3 = (secrets.drop 96).take 32 := by rcases hCases with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> exact h
  have hB1 : 32 + 32 ≤ secrets.length := Nat.le_trans (by decide) hGe160
  have hB2 : 64 + 32 ≤ secrets.length := Nat.le_trans (by decide) hGe160
  have hB3 : 96 + 32 ≤ secrets.length := Nat.le_trans (by decide) hGe160
  have hB4 : 128 + 32 ≤ secrets.length := Nat.le_trans (by decide) hGe160
  rw [env_patch (env_patch (env_patch (env_patch (env_patch rfl h0) h1) h6) h9) h11]
  refine EvalOk.peel_prefix (n := 4) (cPre := { steps := 4, heap := 8 }) rfl ?_
  rw [hDh1, hDh2, hDh3]
  refine eval_mkSecretPos_seq hO hC cfg S b (dst := 16) (vTmp := 17) (vOff := 12) (off := 32) hFuel1
    (by decide) ?_ ?_ ?_ hB1 fun c1 => ?_
  · rfl
  · rfl
  · rfl
  refine eval_mkSecretPos_seq hO hC cfg S b (dst := 17) (vTmp := 18) (vOff := 13) (off := 64) hFuel1
    (by decide) ?_ ?_ ?_ hB2 fun c2 => ?_
  · rfl
  · rfl
  · rfl
  refine eval_mkSecretPos_seq hO hC cfg S b (dst := 18) (vTmp := 19) (vOff := 14) (off := 96) hFuel1
    (by decide) ?_ ?_ ?_ hB3 fun c3 => ?_
  · rfl
  · rfl
  · rfl
  refine (evalOk_seq_k
      (comp1 := match dh4? with
        | none => pure none
        | some dh4 => do let c4 ← emitPrim (.isCanonical dh4); pure (some (.secret dh4 c4)))
      (post1 := fun pos4? e8 c8 =>
        e8 0 = gdhVMStateToFVal vs1 ∧ e8 1 = .bytes secrets ∧ e8 11 = vs1.roTree.toFVal ∧
        e8 16 = fgPoSToFVal (.secret ((secrets.drop 32).take 32) c1) ∧
        e8 17 = fgPoSToFVal (.secret ((secrets.drop 64).take 32) c2) ∧
        e8 18 = fgPoSToFVal (.secret ((secrets.drop 96).take 32) c3) ∧
        e8 19 = optToFVal fgPoSToFVal pos4? ∧ e8 20 = .bytes ss ∧ ss.length ≤ 32 ∧
        (∀ p, pos4? = some p → posLenCap p ≤ 32) ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → ∀ p, pos4? = some p → fgPoSBytesLe maxB p) ∧
        CostLe c8 1 (131681 * cS + 46) (131681 * cB + 64) (131681 * cH + 128))
      ?_ fun pos4? e8 c8 ⟨h80, h81, h811, h816, h817, h818, h819, h820, hssL, h4C, h4B, hc8⟩ =>
        (eval_roParsedTail hO hC cfg S b vs1 hSt1 hRoSize hFgLLen secrets hLe192
          (List.length_take_le 32 _) (List.length_take_le 32 _) (List.length_take_le 32 _)
          hssL h4C (fun {_} hB p hp => h4B hB p hp) hFuel h80 h81 h811 h816 h817 h818 h819 h820).conseq rfl
          fun res e' cT ⟨h0', hSt', hInv', hcT⟩ cPre3 hcPre3 cPre2 hcPre2 cPre1 hcPre1 =>
            ⟨h0', hSt', hInv',
             ((CostLe.of_sh 4 8).add (hcPre1.add (hcPre2.add (hcPre3.add (hc8.add hcT))))).poly_mono
               [mOn, cS, cB, cH, vs1.roTree.height + 1, secrets.length]
               (q1 := 0 + (1 + (1 + (1 + (1 + 4 * nv 0))))) (q2 := 4 * nv 0 + 4)
               (s1 := 4 + ((131681 * nv 1 + 40) + ((131681 * nv 1 + 40) + ((131681 * nv 1 + 40) +
                 ((131681 * nv 1 + 46) + (nv 0 * (6960 * nv 1 + 300) + 188 * nv 4 + 160))))))
               (s2 := nv 0 * (6960 * nv 1 + 300) + 188 * nv 4 + 526724 * nv 1 + 340)
               (b1 := 0 + ((131681 * nv 2 + 32) + ((131681 * nv 2 + 32) + ((131681 * nv 2 + 32) +
                 ((131681 * nv 2 + 64) + (nv 0 * (6960 * nv 2 + 320) + 2 * nv 4 * nv 5 + 40))))))
               (b2 := nv 0 * (6960 * nv 2 + 320) + 2 * nv 4 * nv 5 + 526724 * nv 2 + 210)
               (h1 := 8 + ((131681 * nv 3 + 89) + ((131681 * nv 3 + 89) + ((131681 * nv 3 + 89) +
                 ((131681 * nv 3 + 128) + (nv 0 * (6960 * nv 3 + 324) + 130 * nv 4 + 200))))))
               (h2 := nv 0 * (6960 * nv 3 + 324) + 130 * nv 4 + 526724 * nv 3 + 620)⟩).conseq
    (by cases dh4? <;> simp only [pure_bind, bind_assoc]) fun _ _ _ h => h
  rcases hCases with ⟨hL160, _, _, _, hDh4, hSs⟩ | ⟨hL192, _, _, _, hDh4, hSs⟩
  · subst hDh4
    refine EvalOk.ifTrue_false (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self, hL160]; rfl) ?_
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2, heap := 4 }) rfl ?_
    refine EvalOk.of_evalPureBlock (c := { steps := 1, bulk := 32, heap := 34 })
      (by dsimp only [seqList, evalPureBlock, evalPureAtom]; simp only [Function.update_apply, Nat.reduceEqDiff,
        ↓reduceIte, hB4]; rfl) ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hSs]; rfl,
      by rw [hSs]; exact List.length_take_le 32 _, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
      (CostLe.of_step1.add ((CostLe.of_sh 2 4).add (CostLe.of_step (s := 1) (b := 32) (h := 34)))).poly_mono
        [cS, cB, cH]
        (q1 := 0 + (0 + 0)) (q2 := 1) (s1 := 1 + (2 + 1)) (s2 := 131681 * nv 0 + 46)
        (b1 := 0 + (0 + 32)) (b2 := 131681 * nv 1 + 64) (h1 := 0 + (4 + 34)) (h2 := 131681 * nv 2 + 128)⟩
  · subst hDh4
    have hB5 : 160 + 32 ≤ secrets.length := by rw [hL192]
    have hDh4Len : (extractDh4 secrets).length ≤ 32 := List.length_take_le 32 _
    refine EvalOk.ifTrue_true (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self, hL192]; rfl) ?_
    dsimp only [seqList]
    refine eval_mkSecretPos_seq hO hC cfg S b (dst := 19) (vTmp := 20) (vOff := 15) (off := 128) hFuel1
      (by decide) ?_ ?_ ?_ hB4 fun c4 => ?_
    · rfl
    · rfl
    · rfl
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 3 }) rfl ?_
    refine EvalOk.of_evalPureBlock (c := { steps := 1, bulk := 32, heap := 34 })
      (by dsimp only [seqList, evalPureBlock, evalPureAtom]; simp only [Function.update_apply, Nat.reduceEqDiff,
        ↓reduceIte, hB5]; rfl) ?_
    refine fun cPre hcPre => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hSs]; rfl,
      by rw [hSs]; exact List.length_take_le 32 _,
      (fun p hp => by cases hp; exact hDh4Len),
      (fun hB p hp => by cases hp; exact len32_le_maxB hDh4Len hB),
      (CostLe.of_step1.add (hcPre.add ((CostLe.of_sh 1 3).add (CostLe.of_step (s := 1) (b := 32) (h := 34))))).poly_mono
        [cS, cB, cH]
        (q1 := 0 + (1 + (0 + 0))) (q2 := 1)
        (s1 := 1 + ((131681 * nv 0 + 40) + (1 + 1))) (s2 := 131681 * nv 0 + 46)
        (b1 := 0 + ((131681 * nv 1 + 32) + (0 + 32))) (b2 := 131681 * nv 1 + 64)
        (h1 := 0 + ((131681 * nv 2 + 89) + (3 + 34))) (h2 := 131681 * nv 2 + 128)⟩

/-! ## Public Spec & Main Theorem (`gdhHandleRoQuerySpec`, `eval_gdhHandleRoQueryFn`) -/

/-- Monadic VM specification matching `gdhHandleRoQueryFn (effMode cfg.mode)` (`75`). -/
@[expose] def gdhHandleRoQuerySpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (cfg : GdhCfg) {S : Setup} (vs : GdhVMState S) (secrets : Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  let sim := vs.stA.st1.sim
  let sim1 : FgKeyIndSimState S := { sim with advRoLog := secrets :: sim.advRoLog }
  let stA1 : FgKeyInd1KeyActiveSimState S :=
    { vs.stA with st1 := { vs.stA.st1 with sim := sim1 } }
  let vs1 : GdhVMState S :=
    { vs with stA := stA1, advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands }
  match parseRoSecrets secrets with
  | some (dh1, dh2, dh3, dh4?, ss) =>
      match vs.roCache.find? (fun p => p.1 == secrets) with
      | some (_, dk) => pure (.drKeyResp dk, vs1)
      | none => do
          let c1 ← emitPrim (.isCanonical dh1)
          let c2 ← emitPrim (.isCanonical dh2)
          let c3 ← emitPrim (.isCanonical dh3)
          let pos1 : FgPoS := .secret dh1 c1
          let pos2 : FgPoS := .secret dh2 c2
          let pos3 : FgPoS := .secret dh3 c3
          let pos4? : Option FgPoS ← match dh4? with
            | none => pure none
            | some dh4 => do
                let c4 ← emitPrim (.isCanonical dh4)
                pure (some (.secret dh4 c4))
          match ← fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs.fgSessL with
          | some dk => pure (.drKeyResp dk, vs1)
          | none => do
              let dk ← sampleDRKey96VM (W := W)
              pure (.drKeyResp dk, pushParsedRoState vs1 secrets pos1 pos2 pos3 pos4? ss dk)
  | none =>
      match vs.roCache.find? (fun p => p.1 == secrets) with
      | some (_, dk) => pure (.drKeyResp dk, vs1)
      | none => do
          let dk ← sampleDRKey96VM (W := W)
          let sim2 : FgKeyIndSimState S :=
            { sim1 with rawRoCache := (secrets, dk) :: sim1.rawRoCache }
          let stA2 : FgKeyInd1KeyActiveSimState S :=
            { stA1 with st1 := { stA1.st1 with sim := sim2 } }
          let vs2 : GdhVMState S := {
            vs1 with
            stA := stA2
            roTree := vs.roTree.insert secrets (drKeyToFVal dk)
            roCache := (secrets, dk) :: vs.roCache
          }
          pure (.drKeyResp dk, vs2)

private theorem parseRoSecrets_isSome_iff (secrets : Bytes) :
    (parseRoSecrets secrets).isSome =
      ((decide (secrets.length = 160) || decide (secrets.length = 192)) &&
        decide (secrets.take 32 = F_X25519)) := by
  unfold parseRoSecrets
  by_cases hPre : secrets.take 32 = F_X25519
  · have hBne : (secrets.take 32 != F_X25519) = false := by simp [hPre]
    simp only [hPre, decide_true, Bool.and_true]
    by_cases h160 : secrets.length = 160
    · simp [h160]
    · by_cases h192 : secrets.length = 192
      · simp [h192]
      · simp [h160, h192]
  · have hBne : (secrets.take 32 != F_X25519) = true := by simp [hPre]
    simp [hBne, hPre]

private theorem eval_roPrefix_ifs_seq {S : Setup} (vs1 : GdhVMState S) (secrets : Bytes)
    {p : Syntax.FProg} {fuel : Nat} {e3 : FEnv} {rest : FStmt} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h30 : e3 0 = gdhVMStateToFVal vs1) (h31 : e3 1 = .bytes secrets) (h36 : e3 6 = .nat 160)
    (h38 : e3 8 = .bool (decide (secrets.length = 160)))
    (h39 : e3 9 = .bool (decide (secrets.length = 192)))
    (hCont : ∀ e4, e4 0 = gdhVMStateToFVal vs1 → e4 1 = .bytes secrets → e4 6 = .nat 160 →
      e4 9 = .bool (decide (secrets.length = 192)) → e4 10 = .bool (parseRoSecrets secrets).isSome →
      EvalOk oracleSem p fuel rest e4 comp
        (fun a e' cR => ∀ cIf, CostLe cIf 0 42 64 76 → post a e' (cIf + cR))) :
    EvalOk oracleSem p fuel
      (.seq (.ifTrue 8 (.constBool 10 true) (.mov 10 9))
        (.seq (.ifTrue 10 (seqList [.constNat 11 0, .constNat 12 32, .bytesSlice 11 1 11 12,
          .constBytesLit 12 F_X25519, .bytesEq 10 11 12]) .skip) rest)) e3 comp post := by
  have hIf1 : ∃ e3' cIf1,
      evalPureBlock (.ifTrue 8 (.constBool 10 true) (.mov 10 9)) e3 = some (e3', cIf1) ∧
      e3' 0 = gdhVMStateToFVal vs1 ∧ e3' 1 = .bytes secrets ∧ e3' 6 = .nat 160 ∧
      e3' 9 = .bool (decide (secrets.length = 192)) ∧
      e3' 10 = .bool (decide (secrets.length = 160) || decide (secrets.length = 192)) ∧
      CostLe cIf1 0 2 0 2 := by
    rw [env_patch (env_patch (env_patch (env_patch (env_patch rfl h30) h31) h36) h38) h39]
    cases decide (secrets.length = 160)
    · exact ⟨_, { steps := 2 }, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
    · exact ⟨_, { steps := 2, heap := 2 }, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  rcases hIf1 with ⟨e3', cIf1, hIf1, h3'0, h3'1, h3'6, h3'9, h3'10, hcIf1⟩
  refine EvalOk.seq_pureBlock hIf1 ?_
  have hIf2 : ∃ e4 cIf2,
      evalPureBlock (.ifTrue 10 (seqList [.constNat 11 0, .constNat 12 32, .bytesSlice 11 1 11 12,
        .constBytesLit 12 F_X25519, .bytesEq 10 11 12]) .skip) e3' = some (e4, cIf2) ∧
      e4 0 = gdhVMStateToFVal vs1 ∧ e4 1 = .bytes secrets ∧ e4 6 = .nat 160 ∧
      e4 9 = .bool (decide (secrets.length = 192)) ∧
      e4 10 = .bool (parseRoSecrets secrets).isSome ∧ CostLe cIf2 0 40 64 74 := by
    rw [parseRoSecrets_isSome_iff]
    rw [env_patch (env_patch (env_patch (env_patch (env_patch rfl h3'0) h3'1) h3'6) h3'9) h3'10]
    cases hLenB : (decide (secrets.length = 160) || decide (secrets.length = 192))
    · exact ⟨_, { steps := 1 }, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
    · have hGe32 : 0 + 32 ≤ secrets.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hLenB
        rcases hLenB with hL | hL <;> (rw [hL]; decide)
      have hFLen : F_X25519.length = 32 := by decide
      have hMinLe : min (secrets.take 32).length 32 ≤ 32 := Nat.min_le_right _ _
      refine ⟨_, { steps := 38, bulk := 32 + min (secrets.take 32).length 32, heap := 74 },
        by dsimp only [seqList, evalPureBlock, evalPureAtom]
           simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, hGe32, List.drop_zero,
             HAdd.hAdd, Add.add, FCost.add, hFLen]
           change some (_, ({ steps := 38, bulk := 0 + (0 + (0 + (32 + (0 + _)))), heap := 74 } : FCost)) = _
           simp only [Nat.zero_add]; rfl,
        rfl, rfl, rfl, rfl, by simp only [Function.update_self]; rfl,
        Nat.zero_le _, (by decide : 38 ≤ 40), Nat.add_le_add_left hMinLe 32, (by decide : 74 ≤ 74)⟩
  rcases hIf2 with ⟨e4, cIf2, hIf2, h40, h41, h46, h49, h410, hcIf2⟩
  refine EvalOk.seq_pureBlock hIf2 ((hCont e4 h40 h41 h46 h49 h410).conseq rfl fun a e' cR hP => ?_)
  have hAssoc : cIf1 + (cIf2 + cR) = (cIf1 + cIf2) + cR := by
    rcases cIf1 with ⟨s1, b1, q1, h1⟩; rcases cIf2 with ⟨s2, b2, q2, h2⟩; rcases cR with ⟨s3, b3, q3, h3⟩
    dsimp only [HAdd.hAdd, Add.add, FCost.add]; congr 1 <;> exact (Nat.add_assoc _ _ _).symm
  rw [hAssoc]
  exact hP (cIf1 + cIf2) (hcIf1.add hcIf2)

private theorem eval_roPrefix_seq (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (vs : GdhVMState S) (secrets : Bytes)
    {rest : FStmt} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hCont :
      let sim1 : FgKeyIndSimState S :=
        { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog }
      let stA1 : FgKeyInd1KeyActiveSimState S :=
        { vs.stA with st1 := { vs.stA.st1 with sim := sim1 } }
      let vs1 : GdhVMState S :=
        { vs with stA := stA1, advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands }
      ∀ e4, e4 0 = gdhVMStateToFVal vs1 → e4 1 = .bytes secrets → e4 6 = .nat 160 →
        e4 9 = .bool (decide (secrets.length = 192)) →
        e4 10 = .bool (parseRoSecrets secrets).isSome →
        EvalOk oracleSem (gdhFProg cfg S b) fuel rest e4 comp
          (fun a e' cR => ∀ cPre, CostLe cPre 0 70 116 160 → post a e' (cPre + cR))) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (seqList [
        .constNat 2 (modeOffset (effMode cfg.mode)), .call 3 idExtractSlice32 [1, 2],
        .getField 4 0 13, .mkCons 4 3 4, .setField 0 0 13 4,
        .bytesLen 5 1, .constNat 6 160, .constNat 7 192, .natOp 8 .eq 5 6, .natOp 9 .eq 5 7,
        .ifTrue 8 (.constBool 10 true) (.mov 10 9),
        .ifTrue 10 (seqList [.constNat 11 0, .constNat 12 32, .bytesSlice 11 1 11 12,
          .constBytesLit 12 F_X25519, .bytesEq 10 11 12]) .skip,
        rest])
      (mkCalleeEnv [gdhVMStateToFVal vs, .bytes secrets]) comp post := by
  let sim1 : FgKeyIndSimState S :=
    { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog }
  let stA1 : FgKeyInd1KeyActiveSimState S :=
    { vs.stA with st1 := { vs.stA.st1 with sim := sim1 } }
  let vs1 : GdhVMState S :=
    { vs with stA := stA1, advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands }
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  obtain ⟨eEx, cEx, hEx, hEx0, hcEx⟩ := eval_extractSlice32Fn (oracleSem := oracleSem)
    (p := gdhFProg cfg S b) secrets (modeOffset (effMode cfg.mode)) f0
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1, heap := 2 }) rfl ?_
  refine evalOk_seq_call_pure (gdhFProg_get_extractSlice32 cfg S b) rfl hEx ?_
  rw [hEx0]
  refine EvalOk.peel_prefix (n := 8) (cPre := { steps := 8, bulk := 16, heap := 31 }) rfl ?_
  refine eval_roPrefix_ifs_seq vs1 secrets rfl rfl rfl
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval])
    (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval])
    fun e4 h40 h41 h46 h49 h410 => (hCont e4 h40 h41 h46 h49 h410).conseq rfl fun a e' cR hP cIf hcIf => ?_
  have hcPre := ((CostLe.of_sh 1 2).add (((CostLe.of_stepk 4).add hcEx).add
    ((CostLe.of_step (s := 8) (b := 16) (h := 31)).add hcIf))).poly_mono []
    (q1 := 0 + (0 + 0 + (0 + 0))) (q2 := 0)
    (s1 := 1 + (4 + 12 + (8 + 42))) (s2 := 70)
    (b1 := 0 + (0 + 32 + (16 + 64))) (b2 := 116)
    (h1 := 2 + (0 + 48 + (31 + 76))) (h2 := 160)
  have hAssoc : ({ steps := 1, heap := 2 } : FCost) + (({ steps := [1, 2].length + 2 } + cEx) +
      ({ steps := 8, bulk := 16, heap := 31 } + (cIf + cR))) =
      (({ steps := 1, heap := 2 } : FCost) + (({ steps := [1, 2].length + 2 } + cEx) +
        ({ steps := 8, bulk := 16, heap := 31 } + cIf))) + cR := by
    simp only [FCost.add_assoc]
  rw [hAssoc]; exact hP _ hcPre

/-- Evaluation theorem for `gdhHandleRoQueryFn (effMode cfg.mode)` (`75`) with **zero `maxB`
    multiplier** on the `fgSessL` scan (`fgQueryCap_ro_le ≤ 160`) and `primIsCanonical` slices. -/
theorem eval_gdhHandleRoQueryFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S)
    (hFuel : max (vs.fgSessL.length + 4) (vs.roTree.height + 4) ≤ fuel)
    (hSt : GdhVMStructInv S mOn mOff vs) (secrets : Bytes) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhHandleRoQueryFn (effMode cfg.mode)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bytes secrets])
      (gdhHandleRoQuerySpec emitPrim emitDdh cfg vs secrets)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn (mOff + 1) res.2 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs → secrets.length ≤ maxB →
          GdhVMInv S mOn (mOff + 1) maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c (4 * mOn + 4)
          (mOn * (6960 * cS + 300) + 199 * (vs.roTree.height + 1) + 526724 * cS + 440)
          (mOn * (6960 * cB + 320) + 4 * (vs.roTree.height + 1) * secrets.length + 526724 * cB + 340)
          (mOn * (6960 * cH + 324) + 140 * (vs.roTree.height + 1) + 526724 * cH + 790)) := by
  have hFuelTree4 : vs.roTree.height + 4 ≤ fuel := Nat.le_trans (Nat.le_max_right _ _) hFuel
  have hFuelTree1 : vs.roTree.height + 1 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_left (by decide) _) hFuelTree4
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (Nat.le_add_left 1 vs.roTree.height) hFuelTree1
  let sim1 : FgKeyIndSimState S :=
    { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog }
  let stA1 : FgKeyInd1KeyActiveSimState S :=
    { vs.stA with st1 := { vs.stA.st1 with sim := sim1 } }
  let vs1 : GdhVMState S :=
    { vs with stA := stA1, advCands := extractDhForMode (effMode cfg.mode) secrets :: vs.advCands }
  have hSt1 : GdhVMStructInv S mOn (mOff + 1) vs1 :=
    structInv_push_advCands hSt secrets (effMode cfg.mode)
  dsimp only [gdhHandleRoQueryFn]
  refine eval_roPrefix_seq (oracleSem := oracleSem) cfg S b hFuel1 vs secrets
    fun e4 h40 h41 h46 h49 h410 => ?_
  dsimp only [gdhHandleRoQuerySpec]
  cases hParse : parseRoSecrets secrets with
  | some tup =>
      rcases tup with ⟨dh1, dh2, dh3, dh4?, ss⟩
      refine EvalOk.ifTrue_true (by rw [h410, hParse]; rfl) ?_
      dsimp only [seqList]
      refine evalOk_seq_pureStmt (evalFStmt_of_evalPureAtom fuel
        (by rw [env_patch rfl h40]; rfl : evalPureAtom (.getField 11 0 9) e4 =
          some (Function.update e4 11 vs.roTree.toFVal, { steps := 1 }))) ?_
      obtain ⟨cGet, hGet, hcGet⟩ := eval_call_avlGet_gdh (oracleSem := oracleSem) cfg S b
        (dst := 12) (vT := 11) (vK := 1) (env := Function.update e4 11 vs.roTree.toFVal)
        (fuel := fuel) vs.roTree secrets rfl (by rw [Function.update_of_ne (by decide), h41]) hSt.roWf hFuelTree1
      refine evalOk_seq_pureStmt hGet ?_
      cases hFind : vs.roCache.find? (fun p => p.1 == secrets) with
      | some p =>
          rcases p with ⟨k0, dk⟩
          have hLk : vs.roTree.lookup secrets = some (drKeyToFVal dk) := by
            rw [hSt.roSync secrets, hFind]; rfl
          obtain ⟨dk', hEq, hdk1, hdk2, hdk3⟩ := avlLookup_allKV hSt.roAllDRKey hLk
          have hDkEq : dk = dk' := drKeyToFVal_inj hEq; subst hDkEq
          rw [hLk]
          let e6 := Function.update (Function.update e4 11 vs.roTree.toFVal) 12 (FunVM.Lib.Avl.optToFVal (some (drKeyToFVal dk)))
          have h60 : e6 0 = gdhVMStateToFVal vs1 := by dsimp only [e6]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h40]
          change EvalOk _ _ _ _ e6 _ _
          rw [env_patch rfl h60]
          refine EvalOk.of_evalPureBlock (c := { steps := 9, heap := 13 }) rfl ?_
          refine fun cPre hcPre =>
            ⟨rfl, hSt1, (fun hInv _ => ⟨vmInv_push_advCands hInv secrets (effMode cfg.mode),
              respBytesLe_drKey32 hInv.maxBGe hdk1 hdk2 hdk3⟩),
             (hcPre.add (CostLe.of_step1.add (CostLe.of_step1.add (hcGet.add (CostLe.of_sh 9 13))))).poly_mono
               [mOn, cS, cB, cH, vs.roTree.height + 1, secrets.length]
               (q1 := 0 + (0 + (0 + (0 + 0)))) (q2 := 4 * nv 0 + 4)
               (s1 := 70 + (1 + (1 + (11 * nv 4 + 9))))
               (s2 := nv 0 * (6960 * nv 1 + 300) + 199 * nv 4 + 526724 * nv 1 + 440)
               (b1 := 116 + (0 + (0 + (2 * nv 4 * nv 5 + 0))))
               (b2 := nv 0 * (6960 * nv 2 + 320) + 4 * nv 4 * nv 5 + 526724 * nv 2 + 340)
               (h1 := 160 + (0 + (0 + (10 * nv 4 + 13))))
               (h2 := nv 0 * (6960 * nv 3 + 324) + 140 * nv 4 + 526724 * nv 3 + 790)⟩
      | none =>
          have hLk : vs.roTree.lookup secrets = none := by rw [hSt.roSync secrets, hFind]; rfl
          rw [hLk]
          refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
          refine (eval_roParsedMiss hO hC cfg S b vs1 hSt1 hSt.roSize hSt.fgLLen secrets hParse hFuel
            (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h40)
            (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h41])
            (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h46])
            (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h49])
            (by simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; rfl)).conseq rfl
            fun res e' c ⟨h0', hSt', hInv', hcM⟩ cPre hcPre =>
              ⟨h0', hSt', (fun hInv _ => hInv' (vmInv_push_advCands hInv secrets (effMode cfg.mode))),
               (hcPre.add (CostLe.of_step1.add (CostLe.of_step1.add (hcGet.add
                 ((CostLe.of_sh 3 6).add (CostLe.of_step1.add hcM)))))).poly_mono
                 [mOn, cS, cB, cH, vs.roTree.height + 1, secrets.length]
                 (q1 := 0 + (0 + (0 + (0 + (0 + (0 + (4 * nv 0 + 4))))))) (q2 := 4 * nv 0 + 4)
                 (s1 := 70 + (1 + (1 + (11 * nv 4 + (3 + (1 + (nv 0 * (6960 * nv 1 + 300) + 188 * nv 4 + 526724 * nv 1 + 340)))))))
                 (s2 := nv 0 * (6960 * nv 1 + 300) + 199 * nv 4 + 526724 * nv 1 + 440)
                 (b1 := 116 + (0 + (0 + (2 * nv 4 * nv 5 + (0 + (0 + (nv 0 * (6960 * nv 2 + 320) + 2 * nv 4 * nv 5 + 526724 * nv 2 + 210)))))))
                 (b2 := nv 0 * (6960 * nv 2 + 320) + 4 * nv 4 * nv 5 + 526724 * nv 2 + 340)
                 (h1 := 160 + (0 + (0 + (10 * nv 4 + (6 + (0 + (nv 0 * (6960 * nv 3 + 324) + 130 * nv 4 + 526724 * nv 3 + 620)))))))
                 (h2 := nv 0 * (6960 * nv 3 + 324) + 140 * nv 4 + 526724 * nv 3 + 790)⟩
  | none =>
      refine EvalOk.ifTrue_false (by rw [h410, hParse]; rfl) ?_
      dsimp only [seqList]
      refine evalOk_seq_pureStmt (evalFStmt_of_evalPureAtom fuel
        (by rw [env_patch rfl h40]; rfl : evalPureAtom (.getField 11 0 9) e4 =
          some (Function.update e4 11 vs.roTree.toFVal, { steps := 1 }))) ?_
      obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel1
      have hf0 : vs.roTree.height + 3 ≤ f0 :=
        Nat.le_of_add_le_add_right (show (vs.roTree.height + 3) + 1 ≤ f0 + 1 by rw [Nat.add_assoc]; exact hFuelTree4)
      let mkVs : DRKey × AvlTree × List (Bytes × DRKey) → KeyIndResponse × GdhVMState S :=
        fun r =>
          let raw' := match vs.roCache.find? (fun p => p.1 == secrets) with
            | some _ => sim1.rawRoCache
            | none => (secrets, r.1) :: sim1.rawRoCache
          (KeyIndResponse.drKeyResp r.1, { vs1 with
            stA := { stA1 with st1 := { stA1.st1 with sim := { sim1 with rawRoCache := raw' } } },
            roTree := r.2.1, roCache := r.2.2 })
      have hCompEq : ((match vs.roCache.find? (fun p => p.1 == secrets) with
          | some (_, dk) => pure (dk, vs.roTree, vs.roCache)
          | none => do let dk ← sampleDRKey96VM (W := W)
                       pure (dk, vs.roTree.insert secrets (drKeyToFVal dk), (secrets, dk) :: vs.roCache)) >>=
          fun r => pure (mkVs r)) =
          (match vs.roCache.find? (fun p => p.1 == secrets) with
          | some (_, dk) => pure (KeyIndResponse.drKeyResp dk, vs1)
          | none => do let dk ← sampleDRKey96VM (W := W)
                       pure (KeyIndResponse.drKeyResp dk, { vs1 with
                         stA := { stA1 with st1 := { stA1.st1 with sim :=
                           { sim1 with rawRoCache := (secrets, dk) :: sim1.rawRoCache } } },
                         roTree := vs.roTree.insert secrets (drKeyToFVal dk),
                         roCache := (secrets, dk) :: vs.roCache })) := by
        cases hF : vs.roCache.find? (fun p => p.1 == secrets) with
        | some p => simp [mkVs, hF, vs1, stA1, sim1]
        | none => simp [mkVs, hF]
      refine (evalOk_seq_call (gdhFProg_get_evalRo cfg S b) rfl
        (by simp only [List.map_cons, List.map_nil, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h41])
        (eval_evalRo_exact (oracleSem := oracleSem) cfg S b vs.roTree vs.roCache secrets
          hSt.roWf hSt.roSync hSt.roAllDRKey hf0)
        fun r eRo cRo ⟨hRo0, hwf', hsz', hsy', hdk', hall', h1, h2, h3, hcRo⟩ => ?_).conseq
        hCompEq fun _ _ _ h => h
      rw [hRo0]
      let e6 := Function.update (Function.update e4 11 vs.roTree.toFVal) 12 (.tuple [drKeyToFVal r.1, r.2.1.toFVal])
      have h60 : e6 0 = gdhVMStateToFVal vs1 := by dsimp only [e6]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h40]
      change EvalOk _ _ _ _ e6 _ _
      rw [env_patch rfl h60]
      refine EvalOk.of_evalPureBlock (c := { steps := 7, bulk := 16, heap := 25 }) rfl ?_
      refine fun cPre hcPre => ⟨rfl,
        { hSt1 with
          roWf := hwf', roSync := hsy',
          roSize := Nat.le_trans hsz' (Nat.succ_le_succ hSt.roSize), roAllDRKey := hdk' },
        fun {maxB} hInv hSecB =>
          let hInv1 := vmInv_push_advCands hInv secrets (effMode cfg.mode)
          ⟨{ hInv1 with
            roWf := hwf', roSync := hsy',
            roSize := Nat.le_trans hsz' (Nat.succ_le_succ hInv.roSize),
            roAllKV := hall' hSecB hInv.roAllKV },
           respBytesLe_drKey32 hInv.maxBGe h1 h2 h3⟩,
        (hcPre.add (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcRo).add
          (CostLe.of_step (s := 7) (b := 16) (h := 25)))))).poly_mono
          [mOn, cS, cB, cH, vs.roTree.height + 1, secrets.length]
          (q1 := 0 + (0 + (0 + (0 + 0 + 0)))) (q2 := 4 * nv 0 + 4)
          (s1 := 70 + (1 + (1 + (4 + (199 * nv 4 + 125) + 7))))
          (s2 := nv 0 * (6960 * nv 1 + 300) + 199 * nv 4 + 526724 * nv 1 + 440)
          (b1 := 116 + (0 + (0 + (0 + 4 * nv 4 * nv 5 + 16))))
          (b2 := nv 0 * (6960 * nv 2 + 320) + 4 * nv 4 * nv 5 + 526724 * nv 2 + 340)
          (h1 := 160 + (0 + (0 + (0 + (140 * nv 4 + 130) + 25))))
          (h2 := nv 0 * (6960 * nv 3 + 324) + 140 * nv 4 + 526724 * nv 3 + 790)⟩

end EvalRoQuery

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery
