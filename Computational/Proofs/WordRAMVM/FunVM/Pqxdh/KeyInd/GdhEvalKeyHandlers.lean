/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import

/-!
# Evaluation Proofs for `gdhInitFn` (`78`), `gdhHandleInitPrinFn` (`65`), and `gdhHandleCorruptIKFn` (`66`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds and
`GdhVMStructInv` / `GdhVMInv` / `respBytesLe` preservation for:
* `78` `gdhInitFn`
* `65` `gdhHandleInitPrinFn`
* `66` `gdhHandleCorruptIKFn`
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers

public section

open _root_.SignalPqxdh (Bytes DdhQuery KeyIndResponse PrimQuery PrincipalEntry QueryBudget Setup
  SigQuery encodeEC encodeKEM primSpec)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgKeyInd1KeyActiveSimState)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal FVar OracleHandler
  evalPureAtom mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (encodeTagKeyCost eval_encodeECFn
  eval_encodeKEMFn idEncodeEC idEncodeKEM idPrimX25519Base optToFVal primAnsToFVal primQueryArgs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix prinEntryToFVal sampleBoolVM shortAns_x25519Base_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findPrinByIdFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_bulk
  fcost_add_heap fcost_add_q fcost_add_steps primCap_x25519Base_le primUnitBulk primUnitHeap
  primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effIdx gdhFProg
  gdhHandleCorruptIKFn gdhHandleInitPrinFn gdhInitFn idGdhFindPrinById idGdhMapCorruptPrin
  mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded env_eq_update env_patch evalOk_seq_call_pure evalOk_seq_k
  evalOk_seq_randBytes gdhFProg_get_encodeEC gdhFProg_get_encodeKEM gdhFProg_get_findPrinById
  gdhFProg_get_mapCorruptPrin gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_gdhMapCorruptPrinFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe len14_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_prim)

section KeyHandlers

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

/-! ## 0. Shared Pure Helpers -/

theorem eval_mkGdhNone {t1 t2 : FVar} {env : FEnv} {v0 : FVal}
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht12 : t1 ≠ t2) (h0 : env 0 = v0) :
    ∃ e' c, evalPureBlock (mkGdhNone 0 0 t1 t2) env = some (e', c) ∧
      e' 0 = .tuple [v0, keyIndRespToFVal .noneResp] ∧ CostLe c 0 6 0 12 := by
  have _ := ht12
  simp only [mkGdhNone, keyIndRespToFVal, seqList, evalPureBlock, evalPureAtom,
    Function.update_apply, ↓reduceIte, ht1.symm, ht2.symm, h0, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil, Option.some.injEq, Prod.mk.injEq, and_assoc,
    exists_and_left, exists_eq_left', CostLe, fcost_add_steps, fcost_add_bulk, fcost_add_q,
    fcost_add_heap, true_and, Nat.add_zero]
  exact ⟨Nat.le_refl 0, by decide, Nat.le_refl 0, by decide⟩

theorem eval_call_encodeEC_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPk : FVar} {pk : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hPk : env vPk = .bytes pk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst (cryptoBaseId + idEncodeEC) [vPk]) env
      (pure (encodeEC pk))
      (fun bs e' c => bs = encodeEC pk ∧ e' = Function.update env dst (.bytes bs) ∧
        CostLe c 0 12 (pk.length + 1) (pk.length + 16)) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel).symm⟩
  rcases eval_encodeECFn oracleSem (gdhFProg cfg S b) f0 pk with ⟨e0, h0, hEv⟩
  refine ShcrPureHelpers.EvalOk.call_pure (gdhFProg_get_encodeEC cfg S b) rfl
    (by rw [List.map_cons, List.map_nil, hPk]; exact hEv) ⟨rfl, by rw [h0], ?_⟩
  simp only [CostLe, encodeTagKeyCost, fcost_add_q, fcost_add_steps, fcost_add_bulk, fcost_add_heap,
    List.length_cons, List.length_nil, Nat.zero_add]
  exact ⟨Nat.le_refl 0, by decide, Nat.le_refl _, Nat.add_le_add_left (by decide) _⟩

theorem eval_call_encodeKEM_gdh (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst vPk : FVar} {pk : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (hPk : env vPk = .bytes pk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (.call dst (cryptoBaseId + idEncodeKEM) [vPk]) env
      (pure (encodeKEM pk))
      (fun bs e' c => bs = encodeKEM pk ∧ e' = Function.update env dst (.bytes bs) ∧
        CostLe c 0 12 (pk.length + 1) (pk.length + 16)) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuel).symm⟩
  rcases eval_encodeKEMFn oracleSem (gdhFProg cfg S b) f0 pk with ⟨e0, h0, hEv⟩
  refine ShcrPureHelpers.EvalOk.call_pure (gdhFProg_get_encodeKEM cfg S b) rfl
    (by rw [List.map_cons, List.map_nil, hPk]; exact hEv) ⟨rfl, by rw [h0], ?_⟩
  simp only [CostLe, encodeTagKeyCost, fcost_add_q, fcost_add_steps, fcost_add_bulk, fcost_add_heap,
    List.length_cons, List.length_nil, Nat.zero_add]
  exact ⟨Nat.le_refl 0, by decide, Nat.le_refl _, Nat.add_le_add_left (by decide) _⟩

theorem nodup_cons_of_find_none {α β : Type} [BEq β] [LawfulBEq β]
    {xs : List (β × α)} {k : β} {v : α}
    (hNone : xs.find? (fun e => e.1 == k) = none) (hNodup : (xs.map Prod.fst).Nodup) :
    (((k, v) :: xs).map Prod.fst).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hMem => ?_, hNodup⟩
  rcases List.mem_map.mp hMem with ⟨p, hp, hEq⟩
  exact List.find?_eq_none.mp hNone p hp (beq_iff_eq.mpr hEq)

theorem len32_le_maxB {n maxB : Nat} (h32 : n ≤ 32) (hM : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h32 (Nat.le_trans (by decide : 32 ≤ 2 ^ 17) hM)

theorem le_add_of_ac {x y k1 k2 : Nat} (hEq : x = y + k1) (hk : k1 ≤ k2) : x ≤ y + k2 := by
  rw [hEq]; exact Nat.add_le_add_left hk y

/-! ## 1. `78` `gdhInitFn` -/

/-- Monadic specification matching `gdhInitFn` (`78`). -/
@[expose] def gdhInitSpec (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (U_in V_in : Bytes) :
    OracleComp (unifSpec + W) (GdhVMState S) := do
  let secb ← sampleBoolVM
  pure {
    stA := FgKeyInd1KeyActiveSimState.empty S b secb
    roTree := .empty
    roCache := []
    fgSessL := []
    advCands := []
    U := if cfg.swapUV then V_in else U_in
    V := if cfg.swapUV then U_in else V_in
    Up := U_in
  }

theorem eval_gdhInitFn (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (U_in V_in : Bytes) (fuel : Nat) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhInitFn cfg.swapUV (activeSigBudget S b)).body
      (mkCalleeEnv [.tuple [.bytes U_in, .bytes V_in]])
      (gdhInitSpec cfg S b U_in V_in)
      (fun vs0 e' c => e' 0 = gdhVMStateToFVal vs0 ∧ GdhVMStructInv S 0 0 vs0 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → U_in.length ≤ maxB → V_in.length ≤ maxB →
          GdhVMInv S 0 0 maxB vs0) ∧
        CostLe c 0 64 0 128) := by
  have hSpecEq : gdhInitSpec (W := W) cfg S b U_in V_in =
      (sampleBytes 1 >>= fun bs => pure {
        stA := FgKeyInd1KeyActiveSimState.empty S b (decide ((bs.getD 0 0).toNat % 2 = 1))
        roTree := .empty, roCache := [], fgSessL := [], advCands := []
        U := if cfg.swapUV then V_in else U_in
        V := if cfg.swapUV then U_in else V_in
        Up := U_in }) := by
    simp only [gdhInitSpec, sampleBoolVM, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rw [hSpecEq]
  have hPre : ∃ e1 c1, evalPurePrefix 5 (gdhInitFn cfg.swapUV (activeSigBudget S b)).body
      (mkCalleeEnv [.tuple [.bytes U_in, .bytes V_in]]) {} =
      some (seqList [.randBytes 7 1, .constNat 8 0, .bytesAt 7 7 8, .constNat 9 2,
        .natOp 7 .mod 7 9, .constNat 9 1, .natOp 7 .eq 7 9, .mkNil 9, .constUnit 10,
        .mkTag 10 0 10, .constNat 11 (activeSigBudget S b), .mkTuple 12 [8, 8, 8, 8, 8, 11, 10],
        .mkTuple 0 [7, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9, 9, 9, 12, 6]], e1, c1) ∧
      e1 6 = .tuple [.bytes (if cfg.swapUV then V_in else U_in),
        .bytes (if cfg.swapUV then U_in else V_in), .bytes U_in] ∧ CostLe c1 0 12 0 16 := by
    cases cfg.swapUV <;> exact ⟨_, _, rfl, rfl, by decide, by decide, by decide, by decide⟩
  rcases hPre with ⟨e1, c1, hPre, he16, hc1⟩
  refine EvalOk.peel_prefix hPre (evalOk_seq_randBytes fun bs hLen => ?_)
  cases bs with
  | nil => exact absurd hLen (by decide)
  | cons b0 tl =>
    cases tl with
    | cons _ _ => simp only [List.length_cons] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)
    | nil =>
      have hSigLe : activeSigBudget S b ≤ S.N_recv :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      have h6' : Function.update e1 7 (.bytes [b0]) 6 =
          .tuple [.bytes (if cfg.swapUV then V_in else U_in),
            .bytes (if cfg.swapUV then U_in else V_in), .bytes U_in] := by
        rw [Function.update_of_ne (by decide), he16]
      have hTail : ∃ e3 c3, evalPureBlock
          (seqList [.constNat 8 0, .bytesAt 7 7 8, .constNat 9 2, .natOp 7 .mod 7 9,
            .constNat 9 1, .natOp 7 .eq 7 9, .mkNil 9, .constUnit 10, .mkTag 10 0 10,
            .constNat 11 (activeSigBudget S b), .mkTuple 12 [8, 8, 8, 8, 8, 11, 10],
            .mkTuple 0 [7, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9, 9, 9, 12, 6]])
          (Function.update e1 7 (.bytes [b0])) = some (e3, c3) ∧
          e3 0 = gdhVMStateToFVal {
            stA := FgKeyInd1KeyActiveSimState.empty S b (decide (([b0].getD 0 0).toNat % 2 = 1))
            roTree := .empty, roCache := [], fgSessL := [], advCands := []
            U := if cfg.swapUV then V_in else U_in
            V := if cfg.swapUV then U_in else V_in
            Up := U_in } ∧ CostLe c3 0 48 0 96 := by
        rw [env_eq_update h6']; exact ⟨_, _, rfl, rfl, by decide, by decide, by decide, by decide⟩
      rcases hTail with ⟨e3, c3, hTail, h30, hc3⟩
      refine EvalOk.of_evalPureBlock hTail
        ⟨h30,
         ⟨AvlTree.empty_wf, fun _ => rfl, Nat.le_refl 0, trivial,
          (fun _ h => nomatch h), ⟨List.nodup_nil, fun _ h => nomatch h⟩,
          ⟨List.nodup_nil, fun _ h => nomatch h⟩, ⟨List.nodup_nil, fun _ h => nomatch h⟩,
          ⟨List.nodup_nil, fun _ h => nomatch h⟩, ⟨List.nodup_nil, fun _ h => nomatch h⟩,
          Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
          Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
          Nat.le_refl 0, Nat.le_refl 0, hSigLe, (fun _ h => nomatch h),
          (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
          (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
         fun hM hU hV =>
           ⟨hM, AvlTree.empty_wf, fun _ => rfl, Nat.le_refl 0, trivial,
            (fun _ h => nomatch h), ⟨List.nodup_nil, fun _ h => nomatch h⟩,
            ⟨List.nodup_nil, fun _ h => nomatch h⟩, ⟨List.nodup_nil, fun _ h => nomatch h⟩,
            ⟨List.nodup_nil, fun _ h => nomatch h⟩, ⟨List.nodup_nil, fun _ h => nomatch h⟩,
            Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
            Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
            Nat.le_refl 0, Nat.le_refl 0, hSigLe, (fun _ h => nomatch h),
            (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
            (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
            (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
            (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
            (fun _ h => nomatch h),
            ⟨by cases cfg.swapUV <;> assumption, by cases cfg.swapUV <;> assumption, hU⟩⟩,
         (hc1.add ((CostLe.of_sh 2 3).add hc3)).mono
           (Nat.le_refl 0) (by decide) (Nat.le_refl 0) (by decide)⟩

/-! ## 2. `65` `gdhHandleInitPrinFn` -/

/-- Monadic specification matching `gdhHandleInitPrinFn` (`65`). -/
@[expose] def gdhHandleInitPrinSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cfg : GdhCfg) (b : QueryBudget) {S : Setup} (vs : GdhVMState S) (u : Fin S.N_id) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  match vs.stA.st1.sim.base.principals.find? (fun e => e.1 == u.val) with
  | some _ => pure (.noneResp, vs)
  | none =>
    let isTarget := cfg.prinFlag && (vs.stA.st1.sim.base.principals.length == effIdx cfg.prinIdx b)
    let sk0 ← sampleBytes 32
    let pk0 ← emitPrim (.x25519Base sk0)
    let sec0 := if isTarget then [] else sk0
    let ikPk := if isTarget then vs.Up else pk0
    let entry : PrincipalEntry := ⟨sec0, ikPk, sec0, ikPk, false⟩
    let base' := { vs.stA.st1.sim.base with principals := (u.val, entry) :: vs.stA.st1.sim.base.principals }
    let stA' := { vs.stA with
      st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with base := base' } }
      resolvedPrin? := if isTarget then some u.val else vs.stA.resolvedPrin? }
    pure (.initPrinResp ikPk ikPk, { vs with stA := stA' })

private def initPrinElseBody (prinFlag : Bool) (prinIdxEff : Nat) : FStmt :=
  seqList [.getField 7 0 14, .getField 8 7 0, .constBool 9 prinFlag,
    .ifTrue 9 (seqList [.constNat 10 prinIdxEff, .natOp 9 .eq 8 10]) .skip,
    .randBytes 10 32, .call 11 (cryptoBaseId + idPrimX25519Base) [10],
    .ifTrue 9 (seqList [.constBytesLit 10 [], .getField 12 0 15, .getField 11 12 2]) .skip,
    .constBool 12 false, .mkTuple 13 [1, 10, 11, 12], .mkCons 2 13 2, .setField 0 0 1 2,
    .natOp 8 .add 8 5, .setField 7 7 0 8,
    .ifTrue 9 (seqList [.mkTag 14 1 1, .setField 7 7 6 14]) .skip,
    .setField 0 0 14 7, .mkTuple 13 [11, 11], .mkTag 13 1 13, .mkTuple 0 [0, 13]]

private def initPrinTailBody : FStmt :=
  seqList [.ifTrue 9 (seqList [.constBytesLit 10 [], .getField 12 0 15, .getField 11 12 2]) .skip,
    .constBool 12 false, .mkTuple 13 [1, 10, 11, 12], .mkCons 2 13 2, .setField 0 0 1 2,
    .natOp 8 .add 8 5, .setField 7 7 0 8,
    .ifTrue 9 (seqList [.mkTag 14 1 1, .setField 7 7 6 14]) .skip,
    .setField 0 0 14 7, .mkTuple 13 [11, 11], .mkTag 13 1 13, .mkTuple 0 [0, 13]]

theorem eval_gdhHandleInitPrinFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 1 ≤ fuel) (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhHandleInitPrinFn cfg.prinFlag (effIdx cfg.prinIdx b)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .nat u.val])
      (gdhHandleInitPrinSpec emitPrim cfg b vs u)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c 1 (primUnitStep (cS + 2) maxB + 10 * mOn + 160) (primUnitBulk cB maxB + 48)
            (primUnitHeap (cH + 3) maxB + 12 * mOn + 224))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
  have hf0 : vs.stA.st1.sim.base.principals.length ≤ f0 :=
    Nat.le_trans hSt.prinLen (Nat.le_of_succ_le_succ hFuel)
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_findPrinByIdFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
    vs.stA.st1.sim.base.principals u.val hf0 with ⟨ef, cf, hEvF, hef0, hcfS, hcfB, hcfQ, hcfH⟩
  have hcfC : CostLe cf 0 (10 * mOn + 10) 0 (12 * mOn + 12) :=
    ⟨Nat.le_of_eq hcfQ, Nat.le_trans hcfS (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10),
     Nat.le_of_eq hcfB, Nat.le_trans hcfH (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findPrinById cfg S b) rfl hEvF ?_
  rw [hef0]
  unfold gdhHandleInitPrinSpec
  cases hFindEq : vs.stA.st1.sim.base.principals.find? (fun e => e.1 == u.val) with
  | some entry =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    rcases eval_mkGdhNone (t1 := 7) (t2 := 8) (by decide) (by decide) (by decide) rfl with ⟨e4, c4, hNone, h40, hc4⟩
    exact EvalOk.of_evalPureBlock hNone
      ⟨h40, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
       by simp only [fcost_add_q, hcfC.q_eq_zero, hc4.q_eq_zero]; exact Nat.zero_le 1,
       fun _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
         (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfC).add ((CostLe.of_sh 3 6).add
           (CostLe.of_step1.add hc4)))).poly_mono
           [mOn, primUnitStep (cS + 2) _, primUnitBulk cB _, primUnitHeap (cH + 3) _]
           (q1 := 0 + (0 + 0 + (0 + (0 + 0)))) (q2 := 1)
           (s1 := 1 + (4 + (10 * nv 0 + 10) + (3 + (1 + 6)))) (s2 := nv 1 + 10 * nv 0 + 160)
           (b1 := 0 + (0 + 0 + (0 + (0 + 0)))) (b2 := nv 2 + 48)
           (h1 := 0 + (0 + (12 * nv 0 + 12) + (6 + (0 + 12)))) (h2 := nv 3 + 12 * nv 0 + 224)⟩⟩
  | none =>
    let isT := cfg.prinFlag && (vs.stA.st1.sim.base.principals.length == effIdx cfg.prinIdx b)
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    have hPre4 : ∀ {e3 : FEnv} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop},
        e3 0 = gdhVMStateToFVal vs → e3 1 = .nat u.val →
        e3 2 = .list (vs.stA.st1.sim.base.principals.map fun p => prinEntryToFVal p.1 p.2) →
        e3 5 = .nat 1 →
        (∀ e4 c4,
          e4 0 = gdhVMStateToFVal vs → e4 1 = .nat u.val →
          e4 2 = .list (vs.stA.st1.sim.base.principals.map fun p => prinEntryToFVal p.1 p.2) →
          e4 5 = .nat 1 →
          e4 7 = .tuple [.nat vs.stA.st1.sim.base.principals.length,
            .nat vs.stA.st1.sim.base.spkBundles.length, .nat vs.stA.st1.sim.base.opkEntries.length,
            .nat vs.stA.st1.sim.base.sessions.length, .nat vs.stA.sendOpkCnt,
            .nat vs.stA.st1.sigBudget, optToFVal FVal.nat vs.stA.resolvedPrin?] →
          e4 8 = .nat vs.stA.st1.sim.base.principals.length →
          e4 9 = .bool isT → CostLe c4 0 8 0 12 →
          EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
            (seqList [.randBytes 10 32, .call 11 (cryptoBaseId + idPrimX25519Base) [10],
              initPrinTailBody]) e4 comp (fun a e' c => post a e' (c4 + c))) →
        EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
          (initPrinElseBody cfg.prinFlag (effIdx cfg.prinIdx b)) e3 comp post := by
      intro e3 α comp post h0 h1 h2 h5 hk
      rw [env_patch (env_patch (env_patch (env_patch rfl h0) h1) h2) h5]
      cases hFl : cfg.prinFlag with
      | false =>
        refine EvalOk.peel_prefix (n := 4) rfl (hk _ _ rfl rfl rfl rfl rfl rfl
          (by simp only [isT, hFl, Bool.false_and]; rfl)
          ⟨by decide, by decide, by decide, by decide⟩)
      | true =>
        by_cases hL : vs.stA.st1.sim.base.principals.length = effIdx cfg.prinIdx b
        · refine EvalOk.peel_prefix (n := 4) rfl (hk _ _ rfl rfl rfl rfl rfl rfl
            (by simp only [isT, hFl, Function.update_self, FBinOp.eval, decide_eq_true hL, beq_iff_eq.mpr hL, Bool.true_and])
            ⟨by decide, by decide, by decide, by decide⟩)
        · refine EvalOk.peel_prefix (n := 4) rfl (hk _ _ rfl rfl rfl rfl rfl rfl
            (by simp only [isT, hFl, Function.update_self, FBinOp.eval, decide_eq_false hL, beq_false_of_ne hL, Bool.true_and])
            ⟨by decide, by decide, by decide, by decide⟩)
    refine hPre4 rfl rfl rfl rfl fun e4 c4 he40 he41 he42 he45 he47 he48 he49 hc4 => ?_
    refine evalOk_seq_randBytes fun sk0 hSkLen => ?_
    refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 11) (args := [10]) (.x25519Base sk0)
      (Nat.succ_le_succ (Nat.zero_le f0)) rfl rfl) fun pk0 e6 c6 ⟨he6, hSupPk, hq6, hB6⟩ => ?_
    subst he6
    have hTail : ∀ {e6 : FEnv}, e6 0 = gdhVMStateToFVal vs → e6 1 = .nat u.val →
        e6 2 = .list (vs.stA.st1.sim.base.principals.map fun p => prinEntryToFVal p.1 p.2) →
        e6 5 = .nat 1 →
        e6 7 = .tuple [.nat vs.stA.st1.sim.base.principals.length,
          .nat vs.stA.st1.sim.base.spkBundles.length, .nat vs.stA.st1.sim.base.opkEntries.length,
          .nat vs.stA.st1.sim.base.sessions.length, .nat vs.stA.sendOpkCnt,
          .nat vs.stA.st1.sigBudget, optToFVal FVal.nat vs.stA.resolvedPrin?] →
        e6 8 = .nat vs.stA.st1.sim.base.principals.length →
        e6 9 = .bool isT → e6 10 = .bytes sk0 → e6 11 = .bytes pk0 →
        ∃ e7 c7, evalPureBlock initPrinTailBody e6 = some (e7, c7) ∧
          e7 0 = .tuple [gdhVMStateToFVal { vs with stA := { vs.stA with
              st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
                base := { vs.stA.st1.sim.base with principals :=
                  (u.val, ⟨if isT then [] else sk0, if isT then vs.Up else pk0,
                    if isT then [] else sk0, if isT then vs.Up else pk0, false⟩) ::
                  vs.stA.st1.sim.base.principals } } }
              resolvedPrin? := if isT then some u.val else vs.stA.resolvedPrin? } },
            keyIndRespToFVal (.initPrinResp (if isT then vs.Up else pk0) (if isT then vs.Up else pk0))] ∧
          CostLe c7 0 70 48 140 := by
      intro e6 g0 g1 g2 g5 g7 g8 g9 g10 g11
      rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
        (env_patch (env_patch rfl g0) g1) g2) g5) g7) g8) g9) g10) g11]
      cases hIsT : isT
      · exact ⟨_, { steps := 20, bulk := 39, heap := 69 }, rfl, rfl, by decide, by decide, by decide, by decide⟩
      · exact ⟨_, { steps := 25, bulk := 46, heap := 83 }, rfl, rfl, by decide, by decide, by decide, by decide⟩
    rcases hTail (e6 := Function.update (Function.update e4 10 (.bytes sk0)) 11 (.bytes pk0))
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he40])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he41])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he42])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he45])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he47])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he48])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), he49])
      (by rw [Function.update_of_ne (by decide), Function.update_self])
      (by rw [Function.update_self]) with ⟨e7, c7, hTail, h70, hc7⟩
    refine EvalOk.of_evalPureBlock hTail ?_
    let entry : PrincipalEntry := ⟨if isT then [] else sk0, if isT then vs.Up else pk0,
      if isT then [] else sk0, if isT then vs.Up else pk0, false⟩
    let vs' : GdhVMState S := { vs with stA := { vs.stA with
      st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
        base := { vs.stA.st1.sim.base with principals := (u.val, entry) :: vs.stA.st1.sim.base.principals } } }
      resolvedPrin? := if isT then some u.val else vs.stA.resolvedPrin? } }
    have hSt' : GdhVMStructInv S (mOn + 1) mOff vs' := {
      hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
      oneKey := fun p hp => match List.mem_cons.mp hp with | .inl h => h ▸ ⟨rfl, rfl⟩ | .inr h => hSt.oneKey p h
      prinKeys := ⟨nodup_cons_of_find_none hFindEq hSt.prinKeys.1,
        fun p hp => match List.mem_cons.mp hp with | .inl h => h ▸ u.isLt | .inr h => hSt.prinKeys.2 p h⟩
      prinLen := Nat.succ_le_succ hSt.prinLen
      resolvedOk := fun w hw => by
        cases hIsT : isT <;> simp only [vs', hIsT, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
        · exact hSt.resolvedOk w hw
        · exact hw ▸ u.isLt }
    refine ⟨h70, hSt', by simp only [fcost_add_q, hcfC.q_eq_zero, hc4.q_eq_zero, hc7.q_eq_zero, Nat.zero_add, Nat.add_zero]; exact hq6,
      fun {maxB} hSh hInv => ?_⟩
    have hSkB : sk0.length ≤ maxB := len32_le_maxB (Nat.le_of_eq hSkLen) hInv.maxBGe
    have hPkB : pk0.length ≤ maxB := len14_le_maxB (shortAns_x25519Base_len (hSh (.x25519Base sk0) pk0 hSupPk)) hInv.maxBGe
    have hSecB : (if isT then [] else sk0).length ≤ maxB := by cases isT <;> [exact hSkB; exact Nat.zero_le maxB]
    have hIkB : (if isT then vs.Up else pk0).length ≤ maxB := by cases isT <;> [exact hPkB; exact hInv.uvBytes.2.2]
    refine ⟨{ hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
        oneKey := hSt'.oneKey, prinKeys := hSt'.prinKeys, prinLen := hSt'.prinLen, resolvedOk := hSt'.resolvedOk
        prinBytes := fun p hp => match List.mem_cons.mp hp with | .inl h => h ▸ ⟨hSecB, hIkB⟩ | .inr h => hInv.prinBytes p h },
      ⟨hIkB, hIkB⟩,
      (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfC).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add (hc4.add ((CostLe.of_sh 33 34).add ((hB6 hInv.maxBGe (primCap_x25519Base_le hSkB)).add hc7))))))).poly_mono
        [mOn, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (1 + 0))))))) (q2 := 1)
        (s1 := 1 + (4 + (10 * nv 0 + 10) + (3 + (1 + (8 + (33 + ((nv 1 + 3) + 70)))))))
        (s2 := nv 1 + 10 * nv 0 + 160)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (nv 2 + 48))))))) (b2 := nv 2 + 48)
        (h1 := 0 + (0 + (12 * nv 0 + 12) + (6 + (0 + (12 + (34 + (nv 3 + 140)))))))
        (h2 := nv 3 + 12 * nv 0 + 224)⟩

/-! ## 3. `66` `gdhHandleCorruptIKFn` (Pure) -/

/-- Monadic specification matching `gdhHandleCorruptIKFn` (`66`). -/
@[expose] def gdhHandleCorruptIKSpec {S : Setup} (vs : GdhVMState S) (u : Fin S.N_id) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  match vs.stA.st1.sim.base.principals.find? (fun e => e.1 == u.val) with
  | none => pure (.noneResp, vs)
  | some (_, entry) =>
    let ps' := vs.stA.st1.sim.base.principals.map fun e =>
      if e.1 == u.val then (e.1, { e.2 with corrupted := true }) else e
    let base' := { vs.stA.st1.sim.base with principals := ps' }
    let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with base := base' } } }
    pure (.corrResp entry.secIKA0 entry.secIKA0, { vs with stA := stA' })

private theorem map_fst_corrupt (ps : List (Nat × PrincipalEntry)) (u : Nat) :
    (ps.map fun e => if e.1 == u then (e.1, { e.2 with corrupted := true }) else e).map Prod.fst =
      ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons]; split <;> simp only [ih]

theorem eval_gdhHandleCorruptIKFn (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 2 ≤ fuel) (vs : GdhVMState S)
    (hSt : GdhVMStructInv S mOn mOff vs) (u : Fin S.N_id) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleCorruptIKFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, .nat u.val])
      (gdhHandleCorruptIKSpec vs u)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn mOff res.2 ∧ c.q = 0 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S mOn mOff maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c 0 (34 * mOn + 80) (4 * mOn + 16) (40 * mOn + 96)) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  have hf0 : vs.stA.st1.sim.base.principals.length + 1 ≤ f0 :=
    Nat.le_trans (Nat.succ_le_succ hSt.prinLen) (Nat.le_of_succ_le_succ hFuel)
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_findPrinByIdFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
    vs.stA.st1.sim.base.principals u.val (Nat.le_trans (Nat.le_succ _) hf0) with ⟨ef, cf, hEvF, hef0, hcfS, hcfB, hcfQ, hcfH⟩
  have hcfC : CostLe cf 0 (10 * mOn + 10) 0 (12 * mOn + 12) :=
    ⟨Nat.le_of_eq hcfQ, Nat.le_trans hcfS (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10),
     Nat.le_of_eq hcfB, Nat.le_trans hcfH (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findPrinById cfg S b) rfl hEvF ?_
  rw [hef0]; unfold gdhHandleCorruptIKSpec
  cases hFindEq : vs.stA.st1.sim.base.principals.find? (fun e => e.1 == u.val) with
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    rcases eval_mkGdhNone (t1 := 7) (t2 := 8) (by decide) (by decide) (by decide) rfl with ⟨e4, c4, hNone, h40, hc4⟩
    exact EvalOk.of_evalPureBlock hNone
      ⟨h40, hSt, by simp only [fcost_add_q, hcfC.q_eq_zero, hc4.q_eq_zero], fun hInv => ⟨hInv, trivial⟩,
       (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfC).add ((CostLe.of_sh 3 6).add
         (CostLe.of_step1.add hc4)))).poly_mono [mOn]
         (q1 := 0 + (0 + 0 + (0 + (0 + 0)))) (q2 := 0)
         (s1 := 1 + (4 + (10 * nv 0 + 10) + (3 + (1 + 6)))) (s2 := 34 * nv 0 + 80)
         (b1 := 0 + (0 + 0 + (0 + (0 + 0)))) (b2 := 4 * nv 0 + 16)
         (h1 := 0 + (0 + (12 * nv 0 + 12) + (6 + (0 + 12)))) (h2 := 40 * nv 0 + 96)⟩
  | some entry =>
    have hMem : entry ∈ vs.stA.st1.sim.base.principals := List.mem_of_find?_eq_some hFindEq
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
    let ps' := vs.stA.st1.sim.base.principals.map fun e =>
      if e.1 == u.val then (e.1, { e.2 with corrupted := true }) else e
    rcases eval_gdhMapCorruptPrinFn (oracleSem := oracleSem) cfg S b
      vs.stA.st1.sim.base.principals u.val hf0 with ⟨em, cm, hEvM, hem0, hcmS, hcmB, hcmQ, hcmH⟩
    have hcmC : CostLe cm 0 (24 * mOn + 20) (4 * mOn) (28 * mOn + 16) :=
      ⟨Nat.le_of_eq hcmQ, Nat.le_trans hcmS (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hSt.prinLen) 20),
       Nat.le_trans hcmB (Nat.mul_le_mul_left 4 hSt.prinLen),
       Nat.le_trans hcmH (Nat.add_le_add_right (Nat.mul_le_mul_left 28 hSt.prinLen) 16)⟩
    refine evalOk_seq_call_pure (gdhFProg_get_mapCorruptPrin cfg S b) rfl hEvM ?_
    rw [hem0]
    let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
      sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with principals := ps' } } } } }
    have hOneKey' : ∀ p ∈ ps', p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk := by
      intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      by_cases hEq : (q.1 == u.val) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hSt.oneKey q hq
    have hPrinKeys' : (ps'.map Prod.fst).Nodup ∧ ∀ p ∈ ps', p.1 < S.N_id := by
      refine ⟨by rw [map_fst_corrupt]; exact hSt.prinKeys.1, fun p hp => ?_⟩
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      by_cases hEq : (q.1 == u.val) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hSt.prinKeys.2 q hq
    have hLen' : ps'.length ≤ mOn := by rw [List.length_map]; exact hSt.prinLen
    refine EvalOk.of_evalPureBlock (s := seqList [.setField 0 0 1 8, .mkTuple 9 [7, 7], .mkTag 9 3 9, .mkTuple 0 [0, 9]])
      (c := { steps := 8, bulk := 16, heap := 29 }) rfl ?_
    refine ⟨by dsimp only [gdhVMStateToFVal, keyIndRespToFVal]; rw [List.length_map]; rfl,
      { hSt with oneKey := hOneKey', prinKeys := hPrinKeys', prinLen := hLen' },
      by simp only [fcost_add_q, hcfC.q_eq_zero, hcmC.q_eq_zero], ?_, ?_⟩
    · intro maxB hInv
      have hPrinBytes' : ∀ p ∈ ps', p.2.secIKA0.length ≤ maxB ∧ p.2.ikAPk.length ≤ maxB := by
        intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        by_cases hEq : (q.1 == u.val) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hInv.prinBytes q hq
      exact ⟨{ hInv with oneKey := hOneKey', prinKeys := hPrinKeys', prinLen := hLen', prinBytes := hPrinBytes' },
        ⟨(hInv.prinBytes entry hMem).1, (hInv.prinBytes entry hMem).1⟩⟩
    · exact (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfC).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add ((CostLe.of_stepk 2).add (((CostLe.of_stepk 4).add hcmC).add
          (CostLe.of_step (s := 8) (b := 16) (h := 29)))))))).poly_mono [mOn]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + 0)))))) (q2 := 0)
        (s1 := 1 + (4 + (10 * nv 0 + 10) + (3 + (1 + (2 + (4 + (24 * nv 0 + 20) + 8)))))) (s2 := 34 * nv 0 + 80)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 4 * nv 0 + 16)))))) (b2 := 4 * nv 0 + 16)
        (h1 := 0 + (0 + (12 * nv 0 + 12) + (6 + (0 + (0 + (0 + (28 * nv 0 + 16) + 29)))))) (h2 := 40 * nv 0 + 96)

end KeyHandlers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers
