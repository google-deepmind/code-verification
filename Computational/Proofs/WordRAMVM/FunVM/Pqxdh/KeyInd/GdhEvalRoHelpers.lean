/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow

/-! # FunVM KeyInd `Gdh` RO & Handshake Shared Evaluation Helpers

Provides shared FunVM call wrappers (`eval_call_isCanonical32`, `eval_call_avlGet_gdh`,
`eval_call_avlInsert_gdh`, `eval_call_sampleDRKey96_gdh`, `evalOk_seq_pureStmt`,
`eval_evalRo_exact`, `eval_call_fgFindMatch_ro`, `eval_mkSecretPos_seq`) and the parsed-RO
tail lemma (`eval_roParsedTail`) reused across `GdhEvalRoQuery`, `GdhEvalInitHandshake`, and
`GdhEvalAcceptHandshake`. -/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers

open _root_.SignalPqxdh (Setup Bytes DRKey QueryBudget PrimQuery DdhQuery SigQuery primSpec
  KeyIndResponse)
open _root_.SignalPqxdh.Security.FgGapDh (FgPoS FgPatchEntry FgKeyIndSimState)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgKeyInd1KeyActiveSimState)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FEnv FStmt FCost FProg
  OracleHandler evalFStmt evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree seqList avlGetId avlInsertId
  eval_call_avlGet eval_call_avlInsert)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idPrimIsCanonical idSampleDRKey96
  drKeyToFVal optToFVal sampleDRKey96VM primQueryCap primAnsCap primQueryArgs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle
  primSigDdhFnOf primSigDdhInstalled_primFn eval_primSigDdhFn_ok)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk
  evalFStmt_of_evalPureAtom)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (fcost_add_steps
  fcost_add_bulk fcost_add_heap eval_sampleDRKey96_ok)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId evalRoFn
  keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg idFgFindMatch
  gdhFProg_hasAvlFns gdhFProg_primSigDdhInstalled)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (SigDdhCostBounded GdhVMState
  gdhVMStateToFVal GdhVMInv GdhVMStructInv fgPoSToFVal fgPatchEntryToFVal fgPoSBytesLe
  gdhFProg_get_fgFindMatch gdhFProg_get_sampleDRKey96 primSigDdhOverhead_le env_patch
  evalOk_seq_k nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe fcost_call_q
  extractDhForMode)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (posLenCap
  fgQueryCap fgQueryCap_ro_le fgFindMatchSpec eval_fgFindMatchFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (len32_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow (avlLookup_allKV)

public section

section RoHelpers
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem isCanon32_cap_le {z : Bytes} (hz : z.length ≤ 32) :
    primQueryCap (.isCanonical z) + primAnsCap (.isCanonical z) + 1 ≤ 131681 := by
  dsimp only [primQueryCap, primAnsCap]
  have h1 : 9 * z.length + 16 ≤ 304 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hz) 16) (by decide)
  exact Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add h1 (Nat.add_le_add_right h1 131072)) 1) (by decide)

theorem eval_call_isCanonical32
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vZ : FVar} {z : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hZ : env vZ = .bytes z) (hz : z.length ≤ 32) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst (cryptoBaseId + idPrimIsCanonical) [vZ]) env
      (emitPrim (.isCanonical z))
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧
        CostLe c 1 (131681 * cS + 35) (131681 * cB) (131681 * cH + 48)) := by
  have hGet : (gdhFProg cfg S b)[cryptoBaseId + idPrimIsCanonical]? =
      some (primSigDdhFnOf (.isCanonical z)) :=
    primSigDdhInstalled_primFn (gdhFProg_primSigDdhInstalled cfg S b) (.isCanonical z)
  have hCap := isCanon32_cap_le hz
  have hOver := primSigDdhOverhead_le (.isCanonical z)
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  refine EvalOk.call hGet rfl ?_
  have hArgs : [vZ].map env = primQueryArgs (.isCanonical z) := by
    simp only [List.map_cons, List.map_nil, hZ, primQueryArgs]
  rw [hArgs]
  refine (eval_primSigDdhFn_ok hO hC.prim (gdhFProg cfg S b) f0 (.isCanonical z)).conseq rfl ?_
  intro ok e' c ⟨hRet, _, hq, hs, hb, hh⟩
  refine ⟨by rw [hRet]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [fcost_call_q]; exact hq
  · rw [fcost_add_steps]
    dsimp only [List.length_cons, List.length_nil]
    have hs1 : c.steps ≤ 32 + cS * 131681 :=
      Nat.le_trans hs (Nat.add_le_add hOver.1 (Nat.mul_le_mul_left cS hCap))
    rw [Nat.mul_comm cS 131681] at hs1
    exact Nat.le_trans (Nat.add_le_add_left hs1 3)
      (by rw [← Nat.add_assoc, Nat.add_comm 35])
  · rw [fcost_add_bulk, Nat.zero_add, Nat.mul_comm 131681 cB]
    exact Nat.le_trans hb (Nat.mul_le_mul_left cB hCap)
  · rw [fcost_add_heap, Nat.zero_add]
    have hh1 : c.heap ≤ 48 + cH * 131681 :=
      Nat.le_trans hh (Nat.add_le_add hOver.2.2.2 (Nat.mul_le_mul_left cH hCap))
    rw [Nat.mul_comm cH 131681, Nat.add_comm] at hh1; exact hh1

theorem eval_call_avlGet_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vT vK : FVar} {env : FEnv} {fuel : Nat}
    (t : AvlTree) (k : Bytes) (hT : env vT = t.toFVal) (hK : env vK = .bytes k)
    (hwf : t.wf) (hFuel : t.height + 1 ≤ fuel) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel
        (.call dst (avlGetId avlBaseId) [vT, vK]) env =
      pure (some (Function.update env dst (FunVM.Lib.Avl.optToFVal (t.lookup k)), c)) ∧
      CostLe c 0 (11 * (t.height + 1)) (2 * (t.height + 1) * k.length) (10 * (t.height + 1)) := by
  obtain ⟨c, hEv, hs, hb, hq, hh⟩ := eval_call_avlGet oracleSem (gdhFProg cfg S b)
    (gdhFProg_hasAvlFns cfg S b) fuel dst vT vK env t k hT hK hwf hFuel
  exact ⟨c, hEv, Nat.le_of_eq hq, hs, hb, hh⟩

theorem eval_call_avlInsert_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vT vK vV : FVar} {env : FEnv} {fuel : Nat}
    (t : AvlTree) (k : Bytes) (v : FVal)
    (hT : env vT = t.toFVal) (hK : env vK = .bytes k) (hV : env vV = v)
    (hwf : t.wf) (hFuel : t.height + 3 ≤ fuel) :
    ∃ c, evalFStmt oracleSem (gdhFProg cfg S b) fuel
        (.call dst (avlInsertId avlBaseId) [vT, vK, vV]) env =
      pure (some (Function.update env dst (t.insert k v).toFVal, c)) ∧
      CostLe c 0 (188 * (t.height + 1)) (2 * (t.height + 1) * k.length) (130 * (t.height + 1)) := by
  obtain ⟨c, hEv, hs, hb, hq, hh⟩ := eval_call_avlInsert oracleSem (gdhFProg cfg S b)
    (gdhFProg_hasAvlFns cfg S b) fuel dst vT vK vV env t k v hT hK hV hwf hFuel
  exact ⟨c, hEv, Nat.le_of_eq hq, hs, hb, hh⟩

theorem eval_call_sampleDRKey96_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst : FVar} {env : FEnv} {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst (cryptoBaseId + idSampleDRKey96) []) env
      (sampleDRKey96VM (W := W))
      (fun dk e' c => e' = Function.update env dst (drKeyToFVal dk) ∧
        dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
        CostLe c 0 107 0 110) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  refine EvalOk.call (gdhFProg_get_sampleDRKey96 cfg S b) rfl ?_
  refine (eval_sampleDRKey96_ok (oracleSem := oracleSem) (gdhFProg cfg S b) f0).conseq rfl ?_
  intro dk e' c ⟨h0, h1, h2, h3, hc⟩; subst hc
  exact ⟨by rw [h0], h1, h2, h3, by decide, by decide, by decide, by decide⟩

theorem evalOk_seq_pureStmt {p : FProg} {fuel : Nat} {s1 s2 : FStmt}
    {env env1 : FEnv} {c1 : FCost} {α : Type} {comp : OracleComp (unifSpec + W) α}
    {post : α → FEnv → FCost → Prop}
    (h1 : evalFStmt oracleSem p fuel s1 env = pure (some (env1, c1)))
    (h2 : EvalOk oracleSem p fuel s2 env1 comp (fun a e c2 => post a e (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env comp post := by
  have h1Ok : EvalOk oracleSem p fuel s1 env (pure ()) (fun _ e c => e = env1 ∧ c = c1) := by
    refine ⟨pure ((), env1, c1), by simp, by simp, ?_⟩; rw [h1]; simp
  exact (h1Ok.seq (comp2 := fun _ => comp) (post2 := fun _ _ _ a e c2 => post a e (c1 + c2))
    fun _ _ _ ⟨he, hc⟩ => by subst he; subst hc; exact h2).conseq (by simp)
    (fun a e c ⟨_, _, _, _, ⟨_, hc1⟩, hPost, hcEq⟩ => by subst hc1; subst hcEq; exact hPost)

theorem drKeyToFVal_inj {a b : DRKey} (h : drKeyToFVal a = drKeyToFVal b) : a = b := by
  cases a; cases b
  simp only [drKeyToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.bytes.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

theorem lookup_insert_sync {t : AvlTree} (hwf : t.wf) {roCache : List (Bytes × DRKey)}
    (hSync : ∀ q, t.lookup q = (roCache.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2)
    (k : Bytes) (dk : DRKey) :
    ∀ q, (t.insert k (drKeyToFVal dk)).lookup q =
      (((k, dk) :: roCache).find? fun p => p.1 == q).map fun p => drKeyToFVal p.2 := by
  intro q
  by_cases hEq : q = k
  · subst hEq; rw [AvlTree.lookup_insert_self hwf]; simp
  · have hNe : (k == q) = false := by
      cases h : (k == q)
      · rfl
      · exact absurd (beq_iff_eq.mp h).symm hEq
    rw [AvlTree.lookup_insert_ne hwf _ hEq, hSync q]; simp [hNe]

theorem eval_evalRo_exact (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (t : AvlTree) (roCache : List (Bytes × DRKey)) (k : Bytes) (hwf : t.wf)
    (hSync : ∀ q, t.lookup q = (roCache.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2)
    (hDRKey : t.AllKV fun _ v =>
      ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧
        dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)
    {fuel : Nat} (hFuel : t.height + 3 ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel evalRoFn.body
      (mkCalleeEnv [t.toFVal, .bytes k])
      (match roCache.find? (fun p => p.1 == k) with
       | some (_, dk) => pure (dk, t, roCache)
       | none => do let dk ← sampleDRKey96VM (W := W)
                    pure (dk, t.insert k (drKeyToFVal dk), (k, dk) :: roCache))
      (fun res e' c => e' 0 = .tuple [drKeyToFVal res.1, res.2.1.toFVal] ∧
        res.2.1.wf ∧ res.2.1.size ≤ t.size + 1 ∧
        (∀ q, res.2.1.lookup q = (res.2.2.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2) ∧
        res.2.1.AllKV (fun _ v =>
          ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧
            dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) ∧
        (∀ {maxB : Nat}, k.length ≤ maxB →
          t.AllKV (fun q v => q.length ≤ maxB ∧
            ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧
              dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
          res.2.1.AllKV (fun q v => q.length ≤ maxB ∧
            ∃ dk, v = drKeyToFVal dk ∧ dk.rootKey.length = 32 ∧
              dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)) ∧
        res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32 ∧
        CostLe c 0 (199 * (t.height + 1) + 125) (4 * (t.height + 1) * k.length)
          (140 * (t.height + 1) + 130)) := by
  dsimp only [evalRoFn, seqList]
  have hFuel1 : t.height + 1 ≤ fuel := Nat.le_trans (Nat.add_le_add_left (by decide) _) hFuel
  have hFuel0 : 1 ≤ fuel := Nat.le_trans (Nat.le_add_left 1 t.height) hFuel1
  obtain ⟨cGet, hGet, hcGet⟩ := eval_call_avlGet_gdh (oracleSem := oracleSem) cfg S b
    (dst := 2) (vT := 0) (vK := 1) (env := mkCalleeEnv [t.toFVal, .bytes k]) (fuel := fuel)
    t k rfl rfl hwf hFuel1
  refine evalOk_seq_pureStmt hGet ?_
  cases hFind : roCache.find? (fun p => p.1 == k) with
  | some p =>
      rcases p with ⟨k0, dk⟩
      have hLk : t.lookup k = some (drKeyToFVal dk) := by rw [hSync k, hFind]; rfl
      obtain ⟨dk', hEq, h1, h2, h3⟩ := avlLookup_allKV hDRKey hLk
      have hDkEq : dk = dk' := drKeyToFVal_inj hEq; subst hDkEq
      rw [hLk]
      refine EvalOk.of_evalPureBlock (c := { steps := 8, heap := 10 }) rfl ?_
      exact ⟨rfl, hwf, Nat.le_succ _, hSync, hDRKey, (fun _ hA => hA), h1, h2, h3,
        (hcGet.add (CostLe.of_sh 8 10)).poly_mono [t.height + 1, k.length]
          (q1 := 0 + 0) (q2 := 0)
          (s1 := 11 * nv 0 + 8) (s2 := 199 * nv 0 + 125)
          (b1 := 2 * nv 0 * nv 1 + 0) (b2 := 4 * nv 0 * nv 1)
          (h1 := 10 * nv 0 + 10) (h2 := 140 * nv 0 + 130)⟩
  | none =>
      have hLk : t.lookup k = none := by rw [hSync k, hFind]; rfl
      rw [hLk]
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
      refine evalOk_seq_k (eval_call_sampleDRKey96_gdh (oracleSem := oracleSem) cfg S b (dst := 6) hFuel0)
        fun dk e2 cSmp ⟨he2, hdk1, hdk2, hdk3, hcSmp⟩ => ?_
      obtain ⟨cIns, hIns, hcIns⟩ := eval_call_avlInsert_gdh (oracleSem := oracleSem) cfg S b
        (dst := 7) (vT := 0) (vK := 1) (vV := 6) (env := e2) (fuel := fuel) t k (drKeyToFVal dk)
        (by rw [he2]; rfl) (by rw [he2]; rfl) (by rw [he2]; rfl) hwf hFuel
      subst he2
      refine evalOk_seq_pureStmt hIns ?_
      refine EvalOk.of_evalPureBlock (c := { steps := 3, heap := 4 }) rfl ?_
      exact ⟨rfl, AvlTree.insert_wf hwf k _, t.size_insert_le k _, lookup_insert_sync hwf hSync k dk,
        AvlTree.AllKV_insert hDRKey ⟨dk, rfl, hdk1, hdk2, hdk3⟩,
        (fun hkLen hAllKV => AvlTree.AllKV_insert hAllKV ⟨hkLen, dk, rfl, hdk1, hdk2, hdk3⟩),
        hdk1, hdk2, hdk3,
        (hcGet.add ((CostLe.of_sh 3 6).add (CostLe.of_step1.add (hcSmp.add (hcIns.add (CostLe.of_sh 3 4)))))).poly_mono
          [t.height + 1, k.length]
          (q1 := 0 + (0 + (0 + (0 + (0 + 0))))) (q2 := 0)
          (s1 := 11 * nv 0 + (3 + (1 + (107 + (188 * nv 0 + 3))))) (s2 := 199 * nv 0 + 125)
          (b1 := 2 * nv 0 * nv 1 + (0 + (0 + (0 + (2 * nv 0 * nv 1 + 0))))) (b2 := 4 * nv 0 * nv 1)
          (h1 := 10 * nv 0 + (6 + (0 + (110 + (130 * nv 0 + 4))))) (h2 := 140 * nv 0 + 130)⟩

theorem eval_call_fgFindMatch_ro
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst v1 v2 v3 v4 vSs vL : FVar} {env : FEnv} {fuel : Nat}
    {z1 z2 z3 ss : Bytes} {c1 c2 c3 : Bool} {pos4? : Option FgPoS} {L : List FgPatchEntry}
    (hFuel : L.length + 4 ≤ fuel)
    (h1 : env v1 = fgPoSToFVal (.secret z1 c1)) (h2 : env v2 = fgPoSToFVal (.secret z2 c2))
    (h3 : env v3 = fgPoSToFVal (.secret z3 c3)) (h4 : env v4 = optToFVal fgPoSToFVal pos4?)
    (hSs : env vSs = .bytes ss) (hL : env vL = .list (L.map fgPatchEntryToFVal))
    (hz1 : z1.length ≤ 32) (hz2 : z2.length ≤ 32) (hz3 : z3.length ≤ 32) (hss : ss.length ≤ 32)
    (h4Cap : ∀ p, pos4? = some p → posLenCap p ≤ 32) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst idFgFindMatch [v1, v2, v3, v4, vSs, vL]) env
      (fgFindMatchSpec emitDdh (.secret z1 c1) (.secret z2 c2) (.secret z3 c3) pos4? ss L)
      (fun res e' c => e' = Function.update env dst (optToFVal drKeyToFVal res) ∧
        (∀ dk, res = some dk → ∃ e ∈ L, e.dk = dk) ∧
        CostLe c (4 * L.length)
          (L.length * (6960 * cS + 300) + 20)
          (L.length * (6960 * cB + 320))
          (L.length * (6960 * cH + 324) + 12)) := by
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 _) hFuel)
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' hFuel1
  have hf0 : L.length + 3 ≤ f0 :=
    Nat.le_of_add_le_add_right (show (L.length + 3) + 1 ≤ f0 + 1 by rw [Nat.add_assoc]; exact hFuel)
  have hCap : 2 * fgQueryCap (.secret z1 c1) (.secret z2 c2) (.secret z3 c3) pos4? ss ≤ 320 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (fgQueryCap_ro_le hz1 hz2 hz3 hss h4Cap)) (by decide)
  refine EvalOk.call (gdhFProg_get_fgFindMatch cfg S b) rfl ?_
  have hArgs : [v1, v2, v3, v4, vSs, vL].map env =
      [fgPoSToFVal (.secret z1 c1), fgPoSToFVal (.secret z2 c2), fgPoSToFVal (.secret z3 c3),
       optToFVal fgPoSToFVal pos4?, .bytes ss, .list (L.map fgPatchEntryToFVal)] := by
    simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, hSs, hL]
  rw [hArgs]
  refine (eval_fgFindMatchFn hO hC cfg S b (.secret z1 c1) (.secret z2 c2) (.secret z3 c3)
    pos4? ss L hf0).conseq rfl ?_
  intro res e' c ⟨h0, hMem, hc⟩
  refine ⟨by rw [h0], hMem, (CostLe.add_call hc).mono (Nat.le_refl _) ?_ ?_ (Nat.le_refl _)⟩
  · dsimp only [List.length_cons, List.length_nil]
    rw [Nat.add_assoc]
  · exact Nat.mul_le_mul_left L.length (Nat.add_le_add_left hCap _)

theorem structInv_push_advCands {S : Setup} {mOn mOff : Nat} {vs : GdhVMState S}
    (hSt : GdhVMStructInv S mOn mOff vs) (secrets : Bytes) (modeEff : Nat) :
    let sim1 : FgKeyIndSimState S :=
      { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog }
    let stA1 : FgKeyInd1KeyActiveSimState S :=
      { vs.stA with st1 := { vs.stA.st1 with sim := sim1 } }
    let vs1 : GdhVMState S :=
      { vs with stA := stA1, advCands := extractDhForMode modeEff secrets :: vs.advCands }
    GdhVMStructInv S mOn (mOff + 1) vs1 := by
  refine ⟨hSt.roWf, hSt.roSync, Nat.le_trans hSt.roSize (Nat.le_succ _), hSt.roAllDRKey,
    hSt.oneKey, hSt.prinKeys, hSt.spkKeys, hSt.opkKeys, hSt.sessKeys, hSt.respKeys,
    hSt.prinLen, hSt.spkLen, hSt.opkLen, hSt.sessSumLen, hSt.usedOpkLen, hSt.usedNoLen,
    hSt.seenLen, hSt.advPowsLen, hSt.fgSessLen,
    Nat.le_trans hSt.fgLLen (Nat.add_le_add_right (Nat.le_succ _) _),
    Nat.succ_le_succ hSt.advCandsLen,
    hSt.sendOpkLe, hSt.sigBudgetLe, hSt.resolvedOk, hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys,
    hSt.fgLDkLen, hSt.fgSessDkLen, ?_⟩
  intro z hz
  cases hz with
  | head => exact List.length_take_le 32 _
  | tail _ hIn => exact hSt.advCandsBytes z hIn

theorem vmInv_push_advCands {S : Setup} {mOn mOff maxB : Nat} {vs : GdhVMState S}
    (hInv : GdhVMInv S mOn mOff maxB vs) (secrets : Bytes) (modeEff : Nat) :
    let sim1 : FgKeyIndSimState S :=
      { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog }
    let stA1 : FgKeyInd1KeyActiveSimState S :=
      { vs.stA with st1 := { vs.stA.st1 with sim := sim1 } }
    let vs1 : GdhVMState S :=
      { vs with stA := stA1, advCands := extractDhForMode modeEff secrets :: vs.advCands }
    GdhVMInv S mOn (mOff + 1) maxB vs1 := by
  refine ⟨hInv.maxBGe, hInv.roWf, hInv.roSync, Nat.le_trans hInv.roSize (Nat.le_succ _),
    hInv.roAllKV, hInv.oneKey, hInv.prinKeys, hInv.spkKeys, hInv.opkKeys, hInv.sessKeys,
    hInv.respKeys, hInv.prinLen, hInv.spkLen, hInv.opkLen, hInv.sessSumLen, hInv.usedOpkLen,
    hInv.usedNoLen, hInv.seenLen, hInv.advPowsLen, hInv.fgSessLen,
    Nat.le_trans hInv.fgLLen (Nat.add_le_add_right (Nat.le_succ _) _),
    Nat.succ_le_succ hInv.advCandsLen,
    hInv.sendOpkLe, hInv.sigBudgetLe, hInv.resolvedOk, hInv.usedOpkKeys, hInv.usedNoKeys,
    hInv.seenKeys, hInv.prinBytes, hInv.spkBytes, hInv.opkBytes, hInv.sessBytes, hInv.respBytes,
    hInv.seenBytes, hInv.advPowsBytes, hInv.fgLBytes, hInv.fgSessBytes, ?_, hInv.uvBytes⟩
  intro z hz
  cases hz with
  | head => exact List.length_take_le 32 _
  | tail _ hIn => exact hInv.advCandsBytes z hIn

theorem respBytesLe_drKey32 {maxB : Nat} (hB : 2 ^ 17 ≤ maxB) {dk : DRKey}
    (h1 : dk.rootKey.length = 32) (h2 : dk.chainKey.length = 32) (h3 : dk.pqrKey.length = 32) :
    respBytesLe maxB (.drKeyResp dk) :=
  ⟨len32_le_maxB (Nat.le_of_eq h1) hB, len32_le_maxB (Nat.le_of_eq h2) hB,
   len32_le_maxB (Nat.le_of_eq h3) hB⟩

theorem eval_mkSecretPos_seq
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vTmp vOff : FVar} {secrets : Bytes} {off fuel : Nat} {env : FEnv}
    (hFuel : 1 ≤ fuel) (hNe1 : dst ≠ vTmp)
    (h1 : env 1 = .bytes secrets) (h12 : env 12 = .nat 32) (hOff : env vOff = .nat off)
    (hBnd : off + 32 ≤ secrets.length) {rest : FStmt} {α : Type}
    {comp : Bool → OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hCont : ∀ c, EvalOk oracleSem (gdhFProg cfg S b) fuel rest
      (Function.update (Function.update env dst (fgPoSToFVal (.secret ((secrets.drop off).take 32) c)))
        vTmp (.bool c))
      (comp c)
      (fun a e' cR => ∀ cPre, CostLe cPre 1 (131681 * cS + 40) (131681 * cB + 32) (131681 * cH + 89) →
        post a e' (cPre + cR))) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.seq (.bytesSlice dst 1 vOff 12)
        (.seq (.call vTmp (cryptoBaseId + idPrimIsCanonical) [dst])
          (.seq (.mkTuple dst [dst, vTmp]) (.seq (.mkTag dst 0 dst) rest)))) env
      (emitPrim (.isCanonical ((secrets.drop off).take 32)) >>= comp) post := by
  let z := (secrets.drop off).take 32
  have hzLen : z.length ≤ 32 := List.length_take_le 32 _
  have hSlF : evalFStmt oracleSem (gdhFProg cfg S b) fuel (.bytesSlice dst 1 vOff 12) env =
      pure (some (Function.update env dst (.bytes z), { steps := 1, bulk := 32, heap := 34 })) :=
    evalFStmt_of_evalPureAtom fuel (by simp only [evalPureAtom, h1, hOff, h12, hBnd, ↓reduceIte, z])
  refine evalOk_seq_pureStmt hSlF ?_
  refine evalOk_seq_k (eval_call_isCanonical32 hO hC cfg S b (dst := vTmp) (vZ := dst) hFuel
    (Function.update_self ..) hzLen) fun c e2 cCall ⟨he2, hcCall⟩ => ?_
  subst he2
  have hEnvEq : Function.update (Function.update (Function.update (Function.update env dst (.bytes z))
      vTmp (.bool c)) dst (.tuple [.bytes z, .bool c])) dst (.tagged 0 (.tuple [.bytes z, .bool c])) =
      Function.update (Function.update env dst (fgPoSToFVal (.secret z c))) vTmp (.bool c) := by
    funext v
    by_cases hv1 : v = vTmp
    · subst hv1; simp only [Function.update_apply, hNe1.symm, ↓reduceIte]
    · by_cases hv2 : v = dst
      · subst hv2; simp only [Function.update_apply, hNe1, ↓reduceIte, fgPoSToFVal]
      · simp only [Function.update_apply, hv1, hv2, ↓reduceIte]
  refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 4, heap := 7 })
    (by simp only [ShcrEvalBase.evalPurePrefix, ShcrEvalBase.evalPureBlock, evalPureAtom,
      List.map_cons, List.map_nil, List.length_cons, List.length_nil, Function.update_apply,
      hNe1, ↓reduceIte]; rfl) ?_
  rw [hEnvEq]
  refine (hCont c).conseq rfl fun a e' cR hP => ?_
  have hcPre := ((CostLe.of_step (s := 1) (b := 32) (h := 34)).add (hcCall.add (CostLe.of_sh 4 7))).poly_mono
    [cS, cB, cH]
    (q1 := 0 + (1 + 0)) (q2 := 1)
    (s1 := 1 + ((131681 * nv 0 + 35) + 4)) (s2 := 131681 * nv 0 + 40)
    (b1 := 32 + (131681 * nv 1 + 0)) (b2 := 131681 * nv 1 + 32)
    (h1 := 34 + ((131681 * nv 2 + 48) + 7)) (h2 := 131681 * nv 2 + 89)
  have hAssoc : ({ steps := 1, bulk := 32, heap := 34 } : FCost) + (cCall + ({ steps := 4, heap := 7 } + cR)) =
      ({ steps := 1, bulk := 32, heap := 34 } + (cCall + { steps := 4, heap := 7 })) + cR := by
    rcases cCall with ⟨s1, b1, q1, h1⟩; rcases cR with ⟨s2, b2, q2, h2⟩
    dsimp only [HAdd.hAdd, Add.add, FCost.add]
    congr 1 <;> exact (congrArg (Nat.add _) (Nat.add_assoc _ _ _).symm).trans (Nat.add_assoc _ _ _).symm
  rw [hAssoc]; exact hP _ hcPre

@[expose] def roParsedTailStmt : FStmt := seqList [
  .getField 21 0 12, .call 13 idFgFindMatch [16, 17, 18, 19, 20, 21],
  .getTag 14 13, .constNat 15 1, .natOp 14 .eq 14 15,
  .ifTrue 14 (seqList [.getPay 13 13, .mkTag 13 8 13, .mkTuple 0 [0, 13]])
    (seqList [.call 13 (cryptoBaseId + idSampleDRKey96) [],
      .call 11 (avlInsertId avlBaseId) [11, 1, 13], .setField 0 0 9 11,
      .mkTuple 21 [16, 17, 18, 19, 20, 13], .getField 14 0 11, .mkCons 14 21 14,
      .setField 0 0 11 14, .mkTag 13 8 13, .mkTuple 0 [0, 13]])]

@[expose] def pushParsedRoState {S : Setup} (vs1 : GdhVMState S) (secrets : Bytes)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (dk : DRKey) : GdhVMState S :=
  let entry : FgPatchEntry := { pos1 := pos1, pos2 := pos2, pos3 := pos3, pos4? := pos4?, ss := ss, dk := dk }
  let sim2 : FgKeyIndSimState S := { vs1.stA.st1.sim with fgL := entry :: vs1.stA.st1.sim.fgL }
  let stA2 : FgKeyInd1KeyActiveSimState S := { vs1.stA with st1 := { vs1.stA.st1 with sim := sim2 } }
  ⟨stA2, vs1.roTree.insert secrets (drKeyToFVal dk), (secrets, dk) :: vs1.roCache,
   vs1.fgSessL, vs1.advCands, vs1.U, vs1.V, vs1.Up⟩

@[expose] def roParsedTailSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    {S : Setup} (vs1 : GdhVMState S) (secrets : Bytes)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  match ← fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs1.fgSessL with
  | some dk => pure (.drKeyResp dk, vs1)
  | none => do
      let dk ← sampleDRKey96VM (W := W)
      pure (.drKeyResp dk, pushParsedRoState vs1 secrets pos1 pos2 pos3 pos4? ss dk)

theorem eval_roParsedTail
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs1 : GdhVMState S)
    (hSt1 : GdhVMStructInv S mOn (mOff + 1) vs1)
    (hRoSize : vs1.roTree.size ≤ mOff)
    (hFgLLen : vs1.stA.st1.sim.fgL.length ≤ mOff + vs1.fgSessL.length)
    (secrets : Bytes) (hSecLen : secrets.length ≤ 192)
    {z1 z2 z3 ss : Bytes} {c1 c2 c3 : Bool} {pos4? : Option FgPoS}
    (hz1 : z1.length ≤ 32) (hz2 : z2.length ≤ 32) (hz3 : z3.length ≤ 32) (hss : ss.length ≤ 32)
    (h4Cap : ∀ p, pos4? = some p → posLenCap p ≤ 32)
    (h4Bytes : ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → ∀ p, pos4? = some p → fgPoSBytesLe maxB p)
    (hFuel : max (vs1.fgSessL.length + 4) (vs1.roTree.height + 4) ≤ fuel)
    {env : FEnv} (h0 : env 0 = gdhVMStateToFVal vs1) (h1 : env 1 = .bytes secrets)
    (h11 : env 11 = vs1.roTree.toFVal)
    (h16 : env 16 = fgPoSToFVal (.secret z1 c1))
    (h17 : env 17 = fgPoSToFVal (.secret z2 c2))
    (h18 : env 18 = fgPoSToFVal (.secret z3 c3))
    (h19 : env 19 = optToFVal fgPoSToFVal pos4?)
    (h20 : env 20 = .bytes ss) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel roParsedTailStmt env
      (roParsedTailSpec emitDdh vs1 secrets (.secret z1 c1) (.secret z2 c2) (.secret z3 c3) pos4? ss)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn (mOff + 1) res.2 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn (mOff + 1) maxB vs1 →
          GdhVMInv S mOn (mOff + 1) maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c (4 * mOn)
          (mOn * (6960 * cS + 300) + 188 * (vs1.roTree.height + 1) + 160)
          (mOn * (6960 * cB + 320) + 2 * (vs1.roTree.height + 1) * secrets.length + 40)
          (mOn * (6960 * cH + 324) + 130 * (vs1.roTree.height + 1) + 200)) := by
  have hFuelSess : vs1.fgSessL.length + 4 ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) hFuel
  have hFuelTree : vs1.roTree.height + 3 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_left (by decide) _) (Nat.le_trans (Nat.le_max_right _ _) hFuel)
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 _) hFuelSess)
  have hSessLe : vs1.fgSessL.length ≤ mOn := Nat.le_trans hSt1.fgSessLen hSt1.sessSumLen
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
    h0) h1) h11) h16) h17) h18) h19) h20]
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  refine evalOk_seq_k (eval_call_fgFindMatch_ro hO hC cfg S b (dst := 13) hFuelSess
    rfl rfl rfl rfl rfl rfl hz1 hz2 hz3 hss h4Cap) fun mDk e2 cFM ⟨he2, hMem, hcFM⟩ => ?_
  subst he2
  have hcFM' := hcFM.mono (Nat.mul_le_mul_left 4 hSessLe)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSessLe) 20)
    (Nat.mul_le_mul_right _ hSessLe)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSessLe) 12)
  cases mDk with
  | some dk =>
      obtain ⟨eHit, hInHit, hDkEq⟩ := hMem dk rfl
      have hDkLen := hSt1.fgSessDkLen eHit hInHit; rw [hDkEq] at hDkLen
      refine EvalOk.of_evalPureBlock (c := { steps := 9, heap := 13 }) rfl ?_
      exact ⟨rfl, hSt1,
        (fun hInv => ⟨hInv, respBytesLe_drKey32 hInv.maxBGe hDkLen.1 hDkLen.2.1 hDkLen.2.2⟩),
        (CostLe.of_step1.add (hcFM'.add (CostLe.of_sh 9 13))).poly_mono
          [mOn, cS, cB, cH, vs1.roTree.height + 1, secrets.length]
          (q1 := 0 + (4 * nv 0 + 0)) (q2 := 4 * nv 0)
          (s1 := 1 + ((nv 0 * (6960 * nv 1 + 300) + 20) + 9))
          (s2 := nv 0 * (6960 * nv 1 + 300) + 188 * nv 4 + 160)
          (b1 := 0 + (nv 0 * (6960 * nv 2 + 320) + 0))
          (b2 := nv 0 * (6960 * nv 2 + 320) + 2 * nv 4 * nv 5 + 40)
          (h1 := 0 + ((nv 0 * (6960 * nv 3 + 324) + 12) + 13))
          (h2 := nv 0 * (6960 * nv 3 + 324) + 130 * nv 4 + 200)⟩
  | none =>
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
      refine evalOk_seq_k (eval_call_sampleDRKey96_gdh (oracleSem := oracleSem) cfg S b (dst := 13) hFuel1)
        fun dk e4 cSmp ⟨he4, hdk1, hdk2, hdk3, hcSmp⟩ => ?_
      obtain ⟨cIns, hIns, hcIns⟩ := eval_call_avlInsert_gdh (oracleSem := oracleSem) cfg S b
        (dst := 11) (vT := 11) (vK := 1) (vV := 13) (env := e4) (fuel := fuel)
        vs1.roTree secrets (drKeyToFVal dk) (by rw [he4]; rfl) (by rw [he4]; rfl) (by rw [he4]; rfl)
        hSt1.roWf hFuelTree
      subst he4
      refine evalOk_seq_pureStmt hIns ?_
      refine EvalOk.of_evalPureBlock (c := { steps := 15, bulk := 32, heap := 54 }) rfl ?_
      have hSync' := lookup_insert_sync hSt1.roWf hSt1.roSync secrets dk
      have hFgLen' : (pushParsedRoState vs1 secrets (.secret z1 c1) (.secret z2 c2) (.secret z3 c3) pos4? ss dk).stA.st1.sim.fgL.length ≤
          (mOff + 1) + vs1.fgSessL.length := by
        dsimp only [pushParsedRoState]; rw [List.length_cons, Nat.add_right_comm]; exact Nat.succ_le_succ hFgLLen
      have hRoSz' : (vs1.roTree.insert secrets (drKeyToFVal dk)).size ≤ mOff + 1 :=
        Nat.le_trans (vs1.roTree.size_insert_le _ _) (Nat.succ_le_succ hRoSize)
      refine ⟨rfl,
        { hSt1 with
          roWf := AvlTree.insert_wf hSt1.roWf _ _, roSync := hSync', roSize := hRoSz',
          roAllDRKey := AvlTree.AllKV_insert hSt1.roAllDRKey ⟨dk, rfl, hdk1, hdk2, hdk3⟩,
          fgLLen := hFgLen',
          fgLDkLen := fun e he => by
            dsimp only [pushParsedRoState] at he
            cases he with
            | head => exact ⟨hdk1, hdk2, hdk3⟩
            | tail _ hIn => exact hSt1.fgLDkLen e hIn },
        fun {maxB} hInv =>
          let hSecB : secrets.length ≤ maxB :=
            Nat.le_trans hSecLen (Nat.le_trans (by decide : 192 ≤ 2 ^ 17) hInv.maxBGe)
          ⟨{ hInv with
            roWf := AvlTree.insert_wf hInv.roWf _ _, roSync := hSync', roSize := hRoSz',
            roAllKV := AvlTree.AllKV_insert hInv.roAllKV ⟨hSecB, dk, rfl, hdk1, hdk2, hdk3⟩,
            fgLLen := hFgLen',
            fgLBytes := fun e he => by
              dsimp only [pushParsedRoState] at he
              cases he with
              | head => exact ⟨len32_le_maxB hz1 hInv.maxBGe, len32_le_maxB hz2 hInv.maxBGe,
                  len32_le_maxB hz3 hInv.maxBGe, h4Bytes hInv.maxBGe,
                  len32_le_maxB hss hInv.maxBGe, hdk1, hdk2, hdk3⟩
              | tail _ hIn => exact hInv.fgLBytes e hIn },
           respBytesLe_drKey32 hInv.maxBGe hdk1 hdk2 hdk3⟩,
        (CostLe.of_step1.add (hcFM'.add ((CostLe.of_sh 3 6).add (CostLe.of_step1.add
          (hcSmp.add (hcIns.add (CostLe.of_step (s := 15) (b := 32) (h := 54)))))))).poly_mono
          [mOn, cS, cB, cH, vs1.roTree.height + 1, secrets.length]
          (q1 := 0 + (4 * nv 0 + (0 + (0 + (0 + (0 + 0)))))) (q2 := 4 * nv 0)
          (s1 := 1 + ((nv 0 * (6960 * nv 1 + 300) + 20) + (3 + (1 + (107 + (188 * nv 4 + 15))))))
          (s2 := nv 0 * (6960 * nv 1 + 300) + 188 * nv 4 + 160)
          (b1 := 0 + (nv 0 * (6960 * nv 2 + 320) + (0 + (0 + (0 + (2 * nv 4 * nv 5 + 32))))))
          (b2 := nv 0 * (6960 * nv 2 + 320) + 2 * nv 4 * nv 5 + 40)
          (h1 := 0 + ((nv 0 * (6960 * nv 3 + 324) + 12) + (6 + (0 + (110 + (130 * nv 4 + 54))))))
          (h2 := nv 0 * (6960 * nv 3 + 324) + 130 * nv 4 + 200)⟩

end RoHelpers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
