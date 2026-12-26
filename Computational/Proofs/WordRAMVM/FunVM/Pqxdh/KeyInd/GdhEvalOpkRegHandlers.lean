/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers -- proof-setup: allow-public-import

/-!
# Evaluation Proofs for `gdhHandleGenOPKFn` (`68`), `gdhHandleRegisterKeyFn` (`76`), and `gdhHandleRevealSpkSkFn` (`77`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds and `GdhVMStructInv` / `GdhVMInv` /
`respBytesLe` preservation for OPK generation, KOSK key registration, and SPK secret-key reveal.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers

public section

open _root_.SignalPqxdh (Bytes DdhQuery KeyIndResponse OpkEntry PrimQuery QueryBudget Setup
  SigQuery SpkBundleEntry primSpec)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FStmt FVal FVar OracleHandler
  mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (idPrimPow8 idPrimX25519Base optToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  opkEntryToFVal shortAns_pow8_len shortAns_x25519Base_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findOpkByKeyFn
  eval_findSpkByKeyFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q
  primCap_pow8_le primCap_x25519Base_le primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effIdx gdhFProg
  gdhHandleGenOPKFn gdhHandleRegisterKeyFn gdhHandleRevealSpkSkFn idGdhFindOpkByKey
  idGdhFindSpkByKey)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMInv GdhVMState
  GdhVMStructInv SigDdhCostBounded env_patch evalOk_seq_call_pure evalOk_seq_k evalOk_seq_randBytes
  gdhFProg_get_findOpkByKey gdhFProg_get_findSpkByKey gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe len14_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_prim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_mkGdhNone
  len32_le_maxB nodup_cons_of_find_none)

section OpkRegHandlers

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

private theorem map_spk_reveal_fst (xs : List ((Nat × Nat) × SpkBundleEntry)) (k : Nat × Nat) :
    (xs.map fun e => if e.1 == k then (e.1, { e.2 with revealed := true }) else e).map Prod.fst =
      xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons]
    by_cases h : (hd.1 == k) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, ih]

private theorem map_spkEntryToFVal_reveal (xs : List ((Nat × Nat) × SpkBundleEntry))
    (k : Nat × Nat) :
    (xs.map fun e => if e.1 == k then (e.1, { e.2 with revealed := true }) else e).map
      (fun p => spkEntryToFVal p.1 p.2) = xs.map (fun p => spkEntryToFVal p.1 p.2) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, ih]
    by_cases h : (hd.1 == k) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true, spkEntryToFVal]

/-! ## 1. `68` `gdhHandleGenOPKFn` -/

/-- Monadic specification matching `gdhHandleGenOPKFn` (`68`). -/
@[expose] def gdhHandleGenOPKSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cfg : GdhCfg) (b : QueryBudget) {S : Setup} (vs : GdhVMState S)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  match vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
  | some _ => pure (.noneResp, vs)
  | none =>
    let isTarget := cfg.opkMode && (vs.stA.st1.sim.base.opkEntries.length == effIdx cfg.opkIdx b)
    let opkSkRaw ← sampleBytes 32
    let opkPkRaw ← emitPrim (.x25519Base opkSkRaw)
    let opkSk := if isTarget then [] else opkSkRaw
    let opkPk := if isTarget then vs.V else opkPkRaw
    let oEntry : OpkEntry := ⟨opkSk, opkPk, false⟩
    let base' := { vs.stA.st1.sim.base with
      opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.stA.st1.sim.base.opkEntries }
    let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with base := base' } } }
    pure (.pkResp opkPk, { vs with stA := stA' })

private def genOpkElseBody (opkMode : Bool) (opkIdxEff : Nat) : FStmt :=
  seqList [.getField 9 0 14, .getField 10 9 2, .constBool 11 opkMode,
    .ifTrue 11 (seqList [.constNat 12 opkIdxEff, .natOp 11 .eq 10 12]) .skip,
    .randBytes 12 32, .call 13 (cryptoBaseId + idPrimX25519Base) [12],
    .ifTrue 11 (seqList [.constBytesLit 12 [], .getField 14 0 15, .getField 13 14 1]) .skip,
    .constBool 14 false, .mkTuple 6 [1, 2, 3, 12, 13, 14], .mkCons 4 6 4, .setField 0 0 3 4,
    .natOp 10 .add 10 7, .setField 9 9 2 10, .setField 0 0 14 9,
    .mkTag 6 2 13, .mkTuple 0 [0, 6]]

private def genOpkTailBody : FStmt :=
  seqList [.ifTrue 11 (seqList [.constBytesLit 12 [], .getField 14 0 15, .getField 13 14 1]) .skip,
    .constBool 14 false, .mkTuple 6 [1, 2, 3, 12, 13, 14], .mkCons 4 6 4, .setField 0 0 3 4,
    .natOp 10 .add 10 7, .setField 9 9 2 10, .setField 0 0 14 9,
    .mkTag 6 2 13, .mkTuple 0 [0, 6]]

theorem eval_gdhHandleGenOPKFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 1 ≤ fuel) (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhHandleGenOPKFn cfg.opkMode (effIdx cfg.opkIdx b)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .nat u.val, .nat j.val, .nat o.val])
      (gdhHandleGenOPKSpec emitPrim cfg b vs u j o)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c 1 (primUnitStep (cS + 2) maxB + 18 * mOn + 150) (primUnitBulk cB maxB + 48)
            (primUnitHeap (cH + 3) maxB + 20 * mOn + 200))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
  have hf0 : vs.stA.st1.sim.base.opkEntries.length ≤ f0 :=
    Nat.le_trans hSt.opkLen (Nat.le_of_succ_le_succ hFuel)
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_findOpkByKeyFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
    vs.stA.st1.sim.base.opkEntries u.val j.val o.val hf0 with ⟨ef, cf, hEvF, hef0, hcfS, hcfB, hcfQ, hcfH⟩
  have hcfC : CostLe cf 0 (18 * mOn + 10) 0 (20 * mOn + 12) :=
    ⟨Nat.le_of_eq hcfQ, Nat.le_trans hcfS (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hSt.opkLen) 10),
     Nat.le_of_eq hcfB, Nat.le_trans hcfH (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hSt.opkLen) 12)⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findOpkByKey cfg S b) rfl hEvF ?_
  rw [hef0]; unfold gdhHandleGenOPKSpec
  cases hFindEq : vs.stA.st1.sim.base.opkEntries.find? (fun e => e.1 == (u.val, j.val, o.val)) with
  | some _ =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    rcases eval_mkGdhNone (t1 := 9) (t2 := 10) (by decide) (by decide) (by decide) rfl with ⟨e4, c4, hNone, h40, hc4⟩
    exact EvalOk.of_evalPureBlock hNone
      ⟨h40, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
       by simp only [fcost_add_q, hcfC.q_eq_zero, hc4.q_eq_zero]; exact Nat.zero_le 1,
       fun {maxB} _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
         (CostLe.of_step1.add (((CostLe.of_stepk 6).add hcfC).add ((CostLe.of_sh 3 6).add
           (CostLe.of_step1.add hc4)))).poly_mono
           [mOn, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
           (q1 := 0 + (0 + 0 + (0 + (0 + 0)))) (q2 := 1)
           (s1 := 1 + (6 + (18 * nv 0 + 10) + (3 + (1 + 6)))) (s2 := nv 1 + 18 * nv 0 + 150)
           (b1 := 0 + (0 + 0 + (0 + (0 + 0)))) (b2 := nv 2 + 48)
           (h1 := 0 + (0 + (20 * nv 0 + 12) + (6 + (0 + 12)))) (h2 := nv 3 + 20 * nv 0 + 200)⟩⟩
  | none =>
    let isT := cfg.opkMode && (vs.stA.st1.sim.base.opkEntries.length == effIdx cfg.opkIdx b)
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    have hPre4 : ∀ {e3 : FEnv} {α : Type} {comp : OracleComp (unifSpec + W) α}
        {post : α → FEnv → FCost → Prop},
        e3 0 = gdhVMStateToFVal vs → e3 1 = .nat u.val → e3 2 = .nat j.val → e3 3 = .nat o.val →
        e3 4 = .list (vs.stA.st1.sim.base.opkEntries.map fun p => opkEntryToFVal p.1 p.2) →
        e3 7 = .nat 1 →
        (∀ e4 c4,
          e4 0 = gdhVMStateToFVal vs → e4 1 = .nat u.val → e4 2 = .nat j.val → e4 3 = .nat o.val →
          e4 4 = .list (vs.stA.st1.sim.base.opkEntries.map fun p => opkEntryToFVal p.1 p.2) →
          e4 7 = .nat 1 →
          e4 9 = .tuple [.nat vs.stA.st1.sim.base.principals.length,
            .nat vs.stA.st1.sim.base.spkBundles.length, .nat vs.stA.st1.sim.base.opkEntries.length,
            .nat vs.stA.st1.sim.base.sessions.length, .nat vs.stA.sendOpkCnt,
            .nat vs.stA.st1.sigBudget, optToFVal FVal.nat vs.stA.resolvedPrin?] →
          e4 10 = .nat vs.stA.st1.sim.base.opkEntries.length →
          e4 11 = .bool isT → CostLe c4 0 8 0 12 →
          EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
            (seqList [.randBytes 12 32, .call 13 (cryptoBaseId + idPrimX25519Base) [12],
              genOpkTailBody]) e4 comp (fun a e' c => post a e' (c4 + c))) →
        EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
          (genOpkElseBody cfg.opkMode (effIdx cfg.opkIdx b)) e3 comp post := by
      intro e3 α comp post g0 g1 g2 g3 g4 g7 hk
      rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl g0) g1) g2) g3) g4) g7]
      cases hM : cfg.opkMode with
      | false =>
        refine EvalOk.peel_prefix (n := 4) rfl ?_
        exact hk _ _ rfl rfl rfl rfl rfl rfl rfl rfl
          (by simp only [isT, hM, Bool.false_and]; rfl) ⟨by decide, by decide, by decide, by decide⟩
      | true =>
        by_cases hL : vs.stA.st1.sim.base.opkEntries.length = effIdx cfg.opkIdx b
        · refine EvalOk.peel_prefix (n := 4) rfl ?_
          exact hk _ _ rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp only [isT, hM, Function.update_self, FBinOp.eval, decide_eq_true hL,
              beq_iff_eq.mpr hL, Bool.true_and]) ⟨by decide, by decide, by decide, by decide⟩
        · refine EvalOk.peel_prefix (n := 4) rfl ?_
          exact hk _ _ rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp only [isT, hM, Function.update_self, FBinOp.eval, decide_eq_false hL,
              beq_false_of_ne hL, Bool.true_and]) ⟨by decide, by decide, by decide, by decide⟩
    refine hPre4 rfl rfl rfl rfl rfl rfl fun e4 c4 he40 he41 he42 he43 he44 he47 he49 he410 he411 hc4 => ?_
    refine evalOk_seq_randBytes fun skR hSkLen => ?_
    refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 13) (args := [12]) (.x25519Base skR)
      (Nat.succ_le_succ (Nat.zero_le f0)) rfl rfl) fun pkR e6 c6 ⟨he6, hSupPk, hq6, hB6⟩ => ?_
    let oEntry : OpkEntry := ⟨if isT then [] else skR, if isT then vs.V else pkR, false⟩
    let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
      sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with
        opkEntries := ((u.val, j.val, o.val), oEntry) :: vs.stA.st1.sim.base.opkEntries } } } } }
    have hTail : ∃ e7 c7, evalPureBlock genOpkTailBody e6 = some (e7, c7) ∧
        e7 0 = .tuple [gdhVMStateToFVal vs', keyIndRespToFVal (.pkResp (if isT then vs.V else pkR))] ∧
        CostLe c7 0 21 39 69 := by
      rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
        (env_patch (env_patch (env_patch rfl
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he40] : e6 0 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he41] : e6 1 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he42] : e6 2 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he43] : e6 3 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he44] : e6 4 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he47] : e6 7 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he49] : e6 9 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he410] : e6 10 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_of_ne (by decide), he411] : e6 11 = _))
          (by rw [he6, Function.update_of_ne (by decide), Function.update_self] : e6 12 = .bytes skR))
          (by rw [he6, Function.update_self]; rfl : e6 13 = .bytes pkR)]
      dsimp only [vs', oEntry]
      cases isT
      · exact ⟨_, { steps := 18, bulk := 39, heap := 67 }, rfl, rfl, by decide, by decide, by decide, by decide⟩
      · exact ⟨_, { steps := 21, bulk := 39, heap := 69 }, rfl, rfl, by decide, by decide, by decide, by decide⟩
    rcases hTail with ⟨e7, c7, hTail, h70, hc7⟩
    refine EvalOk.of_evalPureBlock hTail ?_
    have hSt' : GdhVMStructInv S (mOn + 1) mOff vs' := {
      hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
      opkKeys := ⟨nodup_cons_of_find_none hFindEq hSt.opkKeys.1,
        fun p hp => match List.mem_cons.mp hp with
          | .inl h => h ▸ ⟨u.isLt, j.isLt, o.isLt⟩ | .inr h => hSt.opkKeys.2 p h⟩
      opkLen := Nat.succ_le_succ hSt.opkLen }
    refine ⟨h70, hSt',
      by simp only [fcost_add_q, hcfC.q_eq_zero, hc4.q_eq_zero, hc7.q_eq_zero, Nat.zero_add, Nat.add_zero]; exact hq6,
      fun {maxB} hSh hInv => ?_⟩
    have hSkB := len32_le_maxB (Nat.le_of_eq hSkLen) hInv.maxBGe
    have hPkB := len14_le_maxB (shortAns_x25519Base_len (hSh (.x25519Base skR) pkR hSupPk)) hInv.maxBGe
    have hOSkB : (if isT then [] else skR).length ≤ maxB := by cases isT; exact hSkB; exact Nat.zero_le maxB
    have hOPkB : (if isT then vs.V else pkR).length ≤ maxB := by cases isT; exact hPkB; exact hInv.uvBytes.2.1
    exact ⟨{ hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
        opkKeys := hSt'.opkKeys, opkLen := hSt'.opkLen
        opkBytes := fun p hp => match List.mem_cons.mp hp with
          | .inl h => h ▸ ⟨hOSkB, hOPkB⟩ | .inr h => hInv.opkBytes p h }, hOPkB,
      (CostLe.of_step1.add (((CostLe.of_stepk 6).add hcfC).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add (hc4.add ((CostLe.of_sh 33 34).add
          ((hB6 hInv.maxBGe (primCap_x25519Base_le hSkB)).add hc7))))))).poly_mono
        [mOn, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (1 + 0))))))) (q2 := 1)
        (s1 := 1 + (6 + (18 * nv 0 + 10) + (3 + (1 + (8 + (33 + ((nv 1 + 3) + 21)))))))
        (s2 := nv 1 + 18 * nv 0 + 150)
        (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + (nv 2 + 39))))))) (b2 := nv 2 + 48)
        (h1 := 0 + (0 + (20 * nv 0 + 12) + (6 + (0 + (12 + (34 + (nv 3 + 69)))))))
        (h2 := nv 3 + 20 * nv 0 + 200)⟩

/-! ## 2. `76` `gdhHandleRegisterKeyFn` -/

/-- Monadic specification matching `gdhHandleRegisterKeyFn` (`76`). -/
@[expose] def gdhHandleRegisterKeySpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    {S : Setup} (vs : GdhVMState S) (sk : Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  if sk.length != 32 then pure (.noneResp, vs)
  else
    let pk ← emitPrim (.x25519Base sk)
    let wPk ← emitPrim (.pow8 pk)
    let base' := { vs.stA.st1.sim.base with advKeys := (sk, pk) :: vs.stA.st1.sim.base.advKeys }
    let sim' := { vs.stA.st1.sim with base := base', advKeyPows := (sk, wPk) :: vs.stA.st1.sim.advKeyPows }
    let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := sim' } }
    pure (.pkResp pk, { vs with stA := stA' })

theorem eval_gdhHandleRegisterKeyFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : 1 ≤ fuel) (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs) (sk : Bytes) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleRegisterKeyFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, .bytes sk])
      (gdhHandleRegisterKeySpec emitPrim vs sk)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c 2 (2 * primUnitStep (cS + 2) maxB + 32) (2 * primUnitBulk cB maxB + 16)
            (2 * primUnitHeap (cH + 3) maxB + 48))) := by
  refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl ?_
  unfold gdhHandleRegisterKeySpec
  by_cases hLen : sk.length = 32
  · simp only [show (sk.length != 32) = false from by rw [hLen]; rfl, Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_true (by simp only [Function.update_self, FBinOp.eval, hLen, decide_true]) ?_
    refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 5) (args := [1]) (.x25519Base sk) hFuel rfl rfl)
      fun pk e2 c2 ⟨he2, hSupPk, hq2, hB2⟩ => ?_
    subst he2
    refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 6) (args := [5]) (.pow8 pk) hFuel rfl rfl)
      fun wPk e3 c3 ⟨he3, hSupW, hq3, hB3⟩ => ?_
    subst he3
    refine EvalOk.of_evalPureBlock (c := { steps := 10, bulk := 16, heap := 32 }) rfl ?_
    let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
      sim := { vs.stA.st1.sim with
        base := { vs.stA.st1.sim.base with advKeys := (sk, pk) :: vs.stA.st1.sim.base.advKeys }
        advKeyPows := (sk, wPk) :: vs.stA.st1.sim.advKeyPows } } } }
    have hSt' : GdhVMStructInv S (mOn + 1) mOff vs' :=
      { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with advPowsLen := Nat.succ_le_succ hSt.advPowsLen }
    refine ⟨rfl, hSt', by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.add_le_add hq2 hq3,
      fun {maxB} hSh hInv => ?_⟩
    have hSkB := len32_le_maxB (Nat.le_of_eq hLen) hInv.maxBGe
    have hPkB := len14_le_maxB (shortAns_x25519Base_len (hSh (.x25519Base sk) pk hSupPk)) hInv.maxBGe
    have hWpkB := len14_le_maxB (shortAns_pow8_len (hSh (.pow8 pk) wPk hSupW)) hInv.maxBGe
    exact ⟨{ hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
        advPowsLen := hSt'.advPowsLen
        advPowsBytes := fun p hp => match List.mem_cons.mp hp with
          | .inl h => h ▸ ⟨hSkB, hWpkB⟩ | .inr h => hInv.advPowsBytes p h }, hPkB,
      ((CostLe.of_sh 3 6).add (CostLe.of_step1.add ((hB2 hInv.maxBGe (primCap_x25519Base_le hSkB)).add
        ((hB3 hInv.maxBGe (primCap_pow8_le hPkB)).add (CostLe.of_step (s := 10) (b := 16) (h := 32)))))).poly_mono
        [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
        (q1 := 0 + (0 + (1 + (1 + 0)))) (q2 := 2)
        (s1 := 3 + (1 + ((nv 0 + 3) + ((nv 0 + 3) + 10)))) (s2 := 2 * nv 0 + 32)
        (b1 := 0 + (0 + (nv 1 + (nv 1 + 16)))) (b2 := 2 * nv 1 + 16)
        (h1 := 6 + (0 + (nv 2 + (nv 2 + 32)))) (h2 := 2 * nv 2 + 48)⟩
  · simp only [bne_iff_ne.mpr hLen, ↓reduceIte]
    refine EvalOk.ifTrue_false (by simp only [Function.update_self, FBinOp.eval, decide_eq_false hLen]) ?_
    rcases eval_mkGdhNone (t1 := 5) (t2 := 6) (by decide) (by decide) (by decide) rfl with ⟨e2, c2, hNone, h20, hc2⟩
    exact EvalOk.of_evalPureBlock hNone
      ⟨h20, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
       by simp only [fcost_add_q, hc2.q_eq_zero]; exact Nat.zero_le 2,
       fun {maxB} _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
         ((CostLe.of_sh 3 6).add (CostLe.of_step1.add hc2)).poly_mono
           [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
           (q1 := 0 + (0 + 0)) (q2 := 2) (s1 := 3 + (1 + 6)) (s2 := 2 * nv 0 + 32)
           (b1 := 0 + (0 + 0)) (b2 := 2 * nv 1 + 16) (h1 := 6 + (0 + 12)) (h2 := 2 * nv 2 + 48)⟩⟩

/-! ## 3. `77` `gdhHandleRevealSpkSkFn` (Pure) -/

/-- Monadic specification matching `gdhHandleRevealSpkSkFn` (`77`). -/
@[expose] def gdhHandleRevealSpkSkSpec {S : Setup} (vs : GdhVMState S)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  match vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | none => pure (.noneResp, vs)
  | some (_, bEntry) =>
    let spks' := vs.stA.st1.sim.base.spkBundles.map fun e =>
      if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e
    let stA' := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with
      base := { vs.stA.st1.sim.base with spkBundles := spks' } } } }
    pure (.spkSkResp bEntry.spkSk, { vs with stA := stA' })

theorem eval_gdhHandleRevealSpkSkFn (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 1 ≤ fuel) (vs : GdhVMState S)
    (hSt : GdhVMStructInv S mOn mOff vs) (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleRevealSpkSkFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, .nat u.val, .nat j.val])
      (gdhHandleRevealSpkSkSpec vs u j)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn mOff res.2 ∧ c.q = 0 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S mOn mOff maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c 0 (14 * mOn + 36) 0 (16 * mOn + 40)) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
  have hf0 : vs.stA.st1.sim.base.spkBundles.length ≤ f0 :=
    Nat.le_trans hSt.spkLen (Nat.le_of_succ_le_succ hFuel)
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_findSpkByKeyFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
    vs.stA.st1.sim.base.spkBundles u.val j.val hf0 with ⟨ef, cf, hEvF, hef0, hcfS, hcfB, hcfQ, hcfH⟩
  have hcfC : CostLe cf 0 (14 * mOn + 10) 0 (16 * mOn + 12) :=
    ⟨Nat.le_of_eq hcfQ, Nat.le_trans hcfS (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spkLen) 10),
     Nat.le_of_eq hcfB, Nat.le_trans hcfH (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spkLen) 12)⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findSpkByKey cfg S b) rfl hEvF ?_
  rw [hef0]; unfold gdhHandleRevealSpkSkSpec
  cases hFindEq : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    rcases eval_mkGdhNone (t1 := 7) (t2 := 8) (by decide) (by decide) (by decide) rfl with ⟨e4, c4, hNone, h40, hc4⟩
    exact EvalOk.of_evalPureBlock hNone
      ⟨h40, hSt, by simp only [fcost_add_q, hcfC.q_eq_zero, hc4.q_eq_zero], fun hInv => ⟨hInv, trivial⟩,
       (CostLe.of_step1.add (((CostLe.of_stepk 5).add hcfC).add ((CostLe.of_sh 3 6).add
         (CostLe.of_step1.add hc4)))).poly_mono [mOn]
         (q1 := 0 + (0 + 0 + (0 + (0 + 0)))) (q2 := 0)
         (s1 := 1 + (5 + (14 * nv 0 + 10) + (3 + (1 + 6)))) (s2 := 14 * nv 0 + 36)
         (b1 := 0 + (0 + 0 + (0 + (0 + 0)))) (b2 := 0)
         (h1 := 0 + (0 + (16 * nv 0 + 12) + (6 + (0 + 12)))) (h2 := 16 * nv 0 + 40)⟩
  | some entry =>
    have hMem := List.mem_of_find?_eq_some hFindEq
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    refine EvalOk.of_evalPureBlock (c := { steps := 6, heap := 7 }) rfl ?_
    let spks' := vs.stA.st1.sim.base.spkBundles.map fun e =>
      if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e
    let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := { vs.stA.st1 with
      sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with spkBundles := spks' } } } } }
    have hSpkK : (spks'.map Prod.fst).Nodup ∧ ∀ p ∈ spks', p.1.1 < S.N_id ∧ p.1.2 < S.N_recv := by
      refine ⟨by rw [map_spk_reveal_fst]; exact hSt.spkKeys.1, fun p hp => ?_⟩
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      by_cases hEq : (q.1 == (u.val, j.val)) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hSt.spkKeys.2 q hq
    have hLen' : spks'.length ≤ mOn := by rw [List.length_map]; exact hSt.spkLen
    refine ⟨by dsimp only [gdhVMStateToFVal, keyIndRespToFVal, vs', spks']; rw [List.length_map, map_spkEntryToFVal_reveal]; rfl,
      { hSt with spkKeys := hSpkK, spkLen := hLen' },
      by simp only [fcost_add_q, hcfC.q_eq_zero], ?_,
      (CostLe.of_step1.add (((CostLe.of_stepk 5).add hcfC).add ((CostLe.of_sh 3 6).add
        (CostLe.of_step1.add (CostLe.of_sh 6 7))))).poly_mono [mOn]
        (q1 := 0 + (0 + 0 + (0 + (0 + 0)))) (q2 := 0)
        (s1 := 1 + (5 + (14 * nv 0 + 10) + (3 + (1 + 6)))) (s2 := 14 * nv 0 + 36)
        (b1 := 0 + (0 + 0 + (0 + (0 + 0)))) (b2 := 0)
        (h1 := 0 + (0 + (16 * nv 0 + 12) + (6 + (0 + 7)))) (h2 := 16 * nv 0 + 40)⟩
    intro maxB hInv
    have hSpkB : ∀ p ∈ spks', p.2.spkSk.length ≤ maxB ∧ p.2.spkPk.length ≤ maxB ∧
        p.2.pqspkSk.length ≤ maxB ∧ p.2.pqspkPk.length ≤ maxB := by
      intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      by_cases hEq : (q.1 == (u.val, j.val)) = true <;> simp only [hEq, ↓reduceIte, Bool.false_eq_true] <;> exact hInv.spkBytes q hq
    exact ⟨{ hInv with spkKeys := hSpkK, spkLen := hLen', spkBytes := hSpkB }, (hInv.spkBytes entry hMem).1⟩

end OpkRegHandlers

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers
