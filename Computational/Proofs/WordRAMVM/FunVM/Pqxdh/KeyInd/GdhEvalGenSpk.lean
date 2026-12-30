/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers -- proof-setup: allow-public-import

/-!
# Evaluation Proof for `gdhHandleGenSPKFn` (`67`)

Proves `EvalOk` with exact `Nat` step/bulk/query/heap bounds and `GdhVMStructInv` / `GdhVMInv` /
`respBytesLe` preservation for `67` `gdhHandleGenSPKFn`, including active signing-oracle budget
tracking and target-SPK substitution.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk

public section

open _root_.SignalPqxdh (Bytes DdhQuery KeyIndResponse PreKeyBundleInput PrimQuery PrincipalEntry
  QueryBudget Setup SigQuery SpkBundleEntry encodeEC encodeKEM primSpec)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (optNatMatches)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FCost FEnv FProg FStmt FVal FVar
  OracleHandler mkCalleeEnv sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal idEncodeEC idEncodeKEM
  idPrimSigSign idPrimX25519Base idSampleKemKeyGen optToFVal primQueryArgs)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId keyIndRespToFVal
  preKeyBundleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  prinEntryToFVal shortAns_sigSign_len shortAns_x25519Base_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_findPrinByIdFn
  eval_findSpkByKeyFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort encodeEC_length
  encodeKEM_length fcost_add_q primCap_sigSign_le primCap_x25519Base_le primUnitBulk primUnitHeap
  primUnitStep sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effIdx gdhFProg
  gdhHandleGenSPKFn idGdhFindPrinById idGdhFindSpkByKey idGdhSigSign mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (EmitShortSig GdhVMInv
  GdhVMState GdhVMStructInv SigDdhCostBounded env_patch evalOk_conseq_support evalOk_seq_call
  evalOk_seq_call_pure evalOk_seq_k evalOk_seq_randBytes gdhFProg_get_findPrinById
  gdhFProg_get_findSpkByKey gdhFProg_get_sampleKemKeyGen gdhVMStateToFVal nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalLifted (eval_sampleKemKeyGen_gdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe len14_le_maxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (eval_call_prim
  eval_call_sigSign)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_call_encodeEC_gdh
  eval_call_encodeKEM_gdh eval_mkGdhNone len32_le_maxB nodup_cons_of_find_none)

section GenSpk

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W} {qCostPrim qCostSig qCostDdh} {cS cB cH : Nat}

/-- Monadic specification matching `gdhHandleGenSPKFn` (`67`). -/
@[expose] def gdhHandleGenSPKSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (cfg : GdhCfg) (b : QueryBudget) {S : Setup} (vs : GdhVMState S)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) := do
  match vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | some _ => pure (.noneResp, vs)
  | none =>
    match vs.stA.st1.sim.base.principals.find? (fun e => e.1 == u.val) with
    | none => pure (.noneResp, vs)
    | some (_, uEntry) =>
      let isTargetPrin := optNatMatches vs.stA.resolvedPrin? u.val
      if isTargetPrin && (vs.stA.st1.sigBudget == 0) then
        pure (.noneResp, vs)
      else
        let isTargetSpk := vs.stA.st1.sim.base.spkBundles.length == effIdx cfg.spkIdx b
        let spkSkRaw ← sampleBytes 32
        let spkPkRaw ← emitPrim (.x25519Base spkSkRaw)
        let spkSk := if isTargetSpk then [] else spkSkRaw
        let spkPk := if isTargetSpk then vs.V else spkPkRaw
        let spkSig ←
          if isTargetPrin then emitSig (.sign (encodeEC spkPk))
          else do let r ← sampleBytes 64; emitPrim (.sigSign uEntry.secIKA0 (encodeEC spkPk) r)
        let (pqspkPk, pqspkSk) ← sampleKemKeyGenSpec emitPrim
        let pqspkSig ←
          if isTargetPrin then emitSig (.sign (encodeKEM pqspkPk))
          else do let r ← sampleBytes 64; emitPrim (.sigSign uEntry.secIKA0 (encodeKEM pqspkPk) r)
        let bEntry : SpkBundleEntry := ⟨spkSk, spkPk, spkSig, pqspkSk, pqspkPk, pqspkSig, false⟩
        let base' := { vs.stA.st1.sim.base with
          spkBundles := ((u.val, j.val), bEntry) :: vs.stA.st1.sim.base.spkBundles }
        let stA' := { vs.stA with st1 := {
          sim := { vs.stA.st1.sim with base := base' }
          sigBudget := if isTargetPrin then vs.stA.st1.sigBudget - 1 else vs.stA.st1.sigBudget } }
        let bundleOut : PreKeyBundleInput :=
          ⟨uEntry.ikAPk, UInt32.ofNat j.val, spkPk, spkSig, none, UInt32.ofNat j.val, pqspkPk, pqspkSig⟩
        pure (.bundleResp bundleOut, { vs with stA := stA' })

private theorem evalOk_seq_pure_eq {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv}
    {α β : Type} {a : α} {post1 : α → FEnv → FCost → Prop}
    {comp2 : OracleComp (unifSpec + W) β} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env (pure a) post1)
    (h2 : ∀ a' e1 c1, a' = a → post1 a' e1 c1 →
      EvalOk oracleSem p fuel s2 e1 comp2 (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env comp2 post :=
  (evalOk_seq_k (comp2 := fun _ => comp2)
    (evalOk_conseq_support (post' := fun a' e1 c1 => a' = a ∧ post1 a' e1 c1) h1
      fun a' e1 c1 hSup hp => ⟨by simpa using hSup, hp⟩)
    fun a' e1 c1 ⟨ha, hp⟩ => h2 a' e1 c1 ha hp).conseq (pure_bind _ _) fun _ _ _ h => h

private theorem ite_bind2_eq {α β γ : Type} (c : Bool) (m1 : OracleComp (unifSpec + W) β)
    (m2 : OracleComp (unifSpec + W) α) (m3 : α → OracleComp (unifSpec + W) β)
    (k : β → OracleComp (unifSpec + W) γ) :
    (if c then m1 else m2 >>= m3) >>= k =
      if c then m1 >>= k else m2 >>= fun r => m3 r >>= k := by
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true, bind_assoc]

private theorem eval_gdhSignMsg
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {dst : FVar} {isTargetPrin : Bool} {sk msg : Bytes} {env : FEnv} {fuel : Nat}
    (hFuel : 1 ≤ fuel) (h13 : env 13 = .bool isTargetPrin)
    (h15 : env 15 = .bytes sk) (h21 : env 21 = .bytes msg) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel
      (.ifTrue 13 (.call dst idGdhSigSign [21])
        (seqList [.randBytes 23 64, .call dst (cryptoBaseId + idPrimSigSign) [15, 21, 23]]))
      env
      (if isTargetPrin then emitSig (.sign msg)
       else do let r ← sampleBytes 64; emitPrim (.sigSign sk msg r))
      (fun sig e' c =>
        (∀ x, x ≠ dst → x ≠ 23 → e' x = env x) ∧ e' dst = .bytes sig ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → 2 ^ 17 ≤ maxB →
          sk.length ≤ maxB → msg.length ≤ maxB + 1 →
          sig.length ≤ 2 ^ 14 ∧
          CostLe c 1 (primUnitStep (cS + 2) maxB + 80) (primUnitBulk cB maxB)
            (primUnitHeap (cH + 3) maxB + 80))) := by
  cases isTargetPrin with
  | true =>
    simp only [↓reduceIte]
    refine EvalOk.ifTrue_true h13 ((eval_call_sigSign hO hC cfg S b hFuel h21).conseq rfl
      fun sig e' c ⟨he', hSup, hq, hB⟩ =>
        ⟨fun x hxd _ => by rw [he', Function.update_of_ne hxd], by rw [he', Function.update_self],
         by rw [fcost_add_q, Nat.zero_add]; exact hq,
         fun {maxB} _ hShS hM _ hMsg =>
           ⟨hShS (.sign msg) sig hSup,
            (CostLe.of_step1.add (hB hM hMsg)).poly_mono
              [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
              (q1 := 0 + 1) (q2 := 1) (s1 := 1 + (nv 0 + 4)) (s2 := nv 0 + 80)
              (b1 := 0 + nv 1) (b2 := nv 1) (h1 := 0 + nv 2) (h2 := nv 2 + 80)⟩⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_false h13 (evalOk_seq_randBytes fun r hRLen => ?_)
    refine (eval_call_prim hO hC cfg S b (dst := dst) (args := [15, 21, 23]) (.sigSign sk msg r)
      hFuel rfl (by simp only [List.map_cons, List.map_nil, Function.update_apply, Nat.reduceEqDiff,
        ↓reduceIte, h15, h21, primQueryArgs])).conseq rfl fun sig e2 c2 ⟨he2, hSup, hq2, hB2⟩ =>
      ⟨fun x hxd hx23 => by rw [he2, Function.update_of_ne hxd, Function.update_of_ne hx23],
       by rw [he2, Function.update_self]; rfl,
       by simp only [fcost_add_q, Nat.zero_add]; exact hq2,
       fun {maxB} hSh _ hM hSk hMsg =>
         ⟨shortAns_sigSign_len (hSh (.sigSign sk msg r) sig hSup),
          (CostLe.of_step1.add ((CostLe.of_sh 65 66).add
            (hB2 hM (primCap_sigSign_le hM hSk hMsg
              (Nat.le_trans (Nat.le_of_eq hRLen) (Nat.le_trans (by decide : 64 ≤ 2 ^ 17) hM)))))).poly_mono
            [primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (0 + 1)) (q2 := 1) (s1 := 1 + (65 + (nv 0 + 5))) (s2 := nv 0 + 80)
            (b1 := 0 + (0 + nv 1)) (b2 := nv 1) (h1 := 0 + (66 + nv 2)) (h2 := nv 2 + 80)⟩⟩

private def genSpkFinalBody : FStmt :=
  seqList [.mkTuple 21 [1, 2, 18, 20, 12, 11], .mkCons 3 21 3, .setField 0 0 2 3,
    .natOp 17 .add 17 6, .setField 10 10 1 17,
    .ifTrue 13 (seqList [.natOp 14 .sub 14 6, .setField 10 10 5 14]) .skip,
    .setField 0 0 14 10, .constNat 21 (2 ^ 32), .natOp 19 .mod 2 21, .constUnit 21, .mkTag 21 0 21,
    .mkTuple 18 [11, 23], .mkTuple 18 [19, 18], .mkTuple 18 [21, 18], .mkTuple 18 [22, 18],
    .mkTuple 18 [20, 18], .mkTuple 18 [19, 18], .mkTuple 18 [16, 18],
    .mkTag 18 4 18, .mkTuple 0 [0, 18]]

private theorem eval_genSpkFinal {S : Setup} (vs : GdhVMState S) (u : Fin S.N_id) (j : Fin S.N_recv)
    (uEntry : PrincipalEntry) (isTP : Bool) (spkSk spkPk spkSig pqspkPk pqspkSk pqspkSig : Bytes)
    {e : FEnv}
    (h0 : e 0 = gdhVMStateToFVal vs) (h1 : e 1 = .nat u.val) (h2 : e 2 = .nat j.val)
    (h3 : e 3 = .list (vs.stA.st1.sim.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2))
    (h6 : e 6 = .nat 1)
    (h10 : e 10 = .tuple [.nat vs.stA.st1.sim.base.principals.length,
      .nat vs.stA.st1.sim.base.spkBundles.length, .nat vs.stA.st1.sim.base.opkEntries.length,
      .nat vs.stA.st1.sim.base.sessions.length, .nat vs.stA.sendOpkCnt,
      .nat vs.stA.st1.sigBudget, optToFVal FVal.nat vs.stA.resolvedPrin?])
    (h11 : e 11 = .bytes pqspkPk) (h12 : e 12 = .bytes pqspkSk)
    (h13 : e 13 = .bool isTP) (h14 : e 14 = .nat vs.stA.st1.sigBudget)
    (h16 : e 16 = .bytes uEntry.ikAPk) (h17 : e 17 = .nat vs.stA.st1.sim.base.spkBundles.length)
    (h18 : e 18 = .bytes spkSk) (h20 : e 20 = .bytes spkPk)
    (h22 : e 22 = .bytes spkSig) (h23 : e 23 = .bytes pqspkSig) :
    let bEntry : SpkBundleEntry := ⟨spkSk, spkPk, spkSig, pqspkSk, pqspkPk, pqspkSig, false⟩
    let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := {
      sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with
        spkBundles := ((u.val, j.val), bEntry) :: vs.stA.st1.sim.base.spkBundles } }
      sigBudget := if isTP then vs.stA.st1.sigBudget - 1 else vs.stA.st1.sigBudget } } }
    let bundleOut : PreKeyBundleInput :=
      ⟨uEntry.ikAPk, UInt32.ofNat j.val, spkPk, spkSig, none, UInt32.ofNat j.val, pqspkPk, pqspkSig⟩
    ∃ e' c', evalPureBlock genSpkFinalBody e = some (e', c') ∧
      e' 0 = .tuple [gdhVMStateToFVal vs', keyIndRespToFVal (.bundleResp bundleOut)] ∧
      CostLe c' 0 50 48 120 := by
  rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
    (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
    rfl h0) h1) h2) h3) h6) h10) h11) h12) h13) h14) h16) h17) h18) h20) h22) h23]
  have hU32 : (UInt32.ofNat j.val).toNat = j.val % 2 ^ 32 := UInt32.toNat_ofNat'
  cases isTP
  · refine ⟨_, { steps := 42, bulk := 39, heap := 101 }, rfl, ?_, by decide, by decide, by decide, by decide⟩
    dsimp only [gdhVMStateToFVal, keyIndRespToFVal, preKeyBundleToFVal, optToFVal, spkEntryToFVal]
    rw [hU32]; rfl
  · refine ⟨_, { steps := 44, bulk := 46, heap := 112 }, rfl, ?_, by decide, by decide, by decide, by decide⟩
    dsimp only [gdhVMStateToFVal, keyIndRespToFVal, preKeyBundleToFVal, optToFVal, spkEntryToFVal]
    rw [hU32]; rfl

theorem eval_gdhHandleGenSPKFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOn + 2 ≤ fuel) (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel (gdhHandleGenSPKFn (effIdx cfg.spkIdx b)).body
      (mkCalleeEnv [gdhVMStateToFVal vs, .nat u.val, .nat j.val])
      (gdhHandleGenSPKSpec emitPrim emitSig cfg b vs u j)
      (fun res e' c =>
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c.q ≤ 4 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → GdhVMInv S mOn mOff maxB vs →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧
          CostLe c 4 (4 * primUnitStep (cS + 2) maxB + 24 * mOn + 512)
            (4 * primUnitBulk cB maxB + 2 * maxB + 80)
            (4 * primUnitHeap (cH + 3) maxB + 28 * mOn + 2 * maxB + 544))) := by
  obtain ⟨f0, rfl⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 _) hFuel))
  have hfSpk : vs.stA.st1.sim.base.spkBundles.length ≤ f0 :=
    Nat.le_trans hSt.spkLen (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hFuel))
  have hfPrin : vs.stA.st1.sim.base.principals.length ≤ f0 :=
    Nat.le_trans hSt.prinLen (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hFuel))
  have hf1 : 1 ≤ f0 := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_of_succ_le_succ hFuel)
  refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
  rcases eval_findSpkByKeyFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
    vs.stA.st1.sim.base.spkBundles u.val j.val hfSpk with ⟨efS, cfS, hEvS, hefS0, hS_S, hS_B, hS_Q, hS_H⟩
  have hcfSC : CostLe cfS 0 (14 * mOn + 10) 0 (16 * mOn + 12) :=
    ⟨Nat.le_of_eq hS_Q, Nat.le_trans hS_S (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spkLen) 10),
     Nat.le_of_eq hS_B, Nat.le_trans hS_H (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spkLen) 12)⟩
  refine evalOk_seq_call_pure (gdhFProg_get_findSpkByKey cfg S b) rfl hEvS ?_
  rw [hefS0]; unfold gdhHandleGenSPKSpec
  cases hSpkEq : vs.stA.st1.sim.base.spkBundles.find? (fun e => e.1 == (u.val, j.val)) with
  | some _ =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
    rcases eval_mkGdhNone (t1 := 8) (t2 := 9) (by decide) (by decide) (by decide) rfl with ⟨e4, c4, hNone, h40, hc4⟩
    exact EvalOk.of_evalPureBlock hNone
      ⟨h40, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
       by simp only [fcost_add_q, hcfSC.q_eq_zero, hc4.q_eq_zero]; exact Nat.zero_le 4,
       fun {maxB} _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
         (CostLe.of_step1.add (((CostLe.of_stepk 5).add hcfSC).add ((CostLe.of_sh 3 6).add
           (CostLe.of_step1.add hc4)))).poly_mono
           [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
           (q1 := 0 + (0 + 0 + (0 + (0 + 0)))) (q2 := 4)
           (s1 := 1 + (5 + (14 * nv 0 + 10) + (3 + (1 + 6)))) (s2 := 4 * nv 2 + 24 * nv 0 + 512)
           (b1 := 0 + (0 + 0 + (0 + (0 + 0)))) (b2 := 4 * nv 3 + 2 * nv 1 + 80)
           (h1 := 0 + (0 + (16 * nv 0 + 12) + (6 + (0 + 12))))
           (h2 := 4 * nv 4 + 28 * nv 0 + 2 * nv 1 + 544)⟩⟩
  | none =>
    refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
    refine EvalOk.peel_prefix (n := 1) (cPre := { steps := 1 }) rfl ?_
    rcases eval_findPrinByIdFn (oracleSem := oracleSem) (p := gdhFProg cfg S b)
      vs.stA.st1.sim.base.principals u.val hfPrin with ⟨efP, cfP, hEvP, hefP0, hP_S, hP_B, hP_Q, hP_H⟩
    have hcfPC : CostLe cfP 0 (10 * mOn + 10) 0 (12 * mOn + 12) :=
      ⟨Nat.le_of_eq hP_Q, Nat.le_trans hP_S (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prinLen) 10),
       Nat.le_of_eq hP_B, Nat.le_trans hP_H (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prinLen) 12)⟩
    refine evalOk_seq_call_pure (gdhFProg_get_findPrinById cfg S b) rfl hEvP ?_
    rw [hefP0]
    cases hPrinEq : vs.stA.st1.sim.base.principals.find? (fun e => e.1 == u.val) with
    | none =>
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_true rfl ?_)
      rcases eval_mkGdhNone (t1 := 10) (t2 := 11) (by decide) (by decide) (by decide) rfl with ⟨e7, c7, hNone, h70, hc7⟩
      exact EvalOk.of_evalPureBlock hNone
        ⟨h70, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
         by simp only [fcost_add_q, hcfSC.q_eq_zero, hcfPC.q_eq_zero, hc7.q_eq_zero]; exact Nat.zero_le 4,
         fun {maxB} _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
           (CostLe.of_step1.add (((CostLe.of_stepk 5).add hcfSC).add ((CostLe.of_sh 3 6).add
             (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfPC).add
               ((CostLe.of_sh 3 6).add (CostLe.of_step1.add hc7)))))))).poly_mono
             [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
             (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + 0)))))))) (q2 := 4)
             (s1 := 1 + (5 + (14 * nv 0 + 10) + (3 + (1 + (1 + (4 + (10 * nv 0 + 10) + (3 + (1 + 6))))))))
             (s2 := 4 * nv 2 + 24 * nv 0 + 512)
             (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + 0))))))))
             (b2 := 4 * nv 3 + 2 * nv 1 + 80)
             (h1 := 0 + (0 + (16 * nv 0 + 12) + (6 + (0 + (0 + (0 + (12 * nv 0 + 12) + (6 + (0 + 12))))))))
             (h2 := 4 * nv 4 + 28 * nv 0 + 2 * nv 1 + 544)⟩⟩
    | some pEntry =>
      have hUMem : (u.val, pEntry.2) ∈ vs.stA.st1.sim.base.principals := by
        have heq : pEntry.1 = u.val :=
          beq_iff_eq.mp (List.find?_some (p := fun (e : Nat × PrincipalEntry) => e.1 == u.val) hPrinEq)
        rw [← heq]; exact List.mem_of_find?_eq_some hPrinEq
      refine EvalOk.peel_prefix (n := 3) (cPre := { steps := 3, heap := 6 }) rfl (EvalOk.ifTrue_false rfl ?_)
      let isTP := optNatMatches vs.stA.resolvedPrin? u.val
      have hBud : ∀ {e6 : FEnv} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop},
          e6 0 = gdhVMStateToFVal vs → e6 1 = .nat u.val → e6 2 = .nat j.val →
          e6 3 = .list (vs.stA.st1.sim.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2) →
          e6 5 = .tagged 1 (prinEntryToFVal pEntry.1 pEntry.2) → e6 6 = .nat 1 → e6 8 = .nat 0 →
          (∀ e7 c7,
            e7 0 = gdhVMStateToFVal vs → e7 1 = .nat u.val → e7 2 = .nat j.val →
            e7 3 = .list (vs.stA.st1.sim.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2) →
            e7 5 = .tagged 1 (prinEntryToFVal pEntry.1 pEntry.2) → e7 6 = .nat 1 →
            e7 9 = .bool (isTP && (vs.stA.st1.sigBudget == 0)) →
            e7 10 = .tuple [.nat vs.stA.st1.sim.base.principals.length,
              .nat vs.stA.st1.sim.base.spkBundles.length, .nat vs.stA.st1.sim.base.opkEntries.length,
              .nat vs.stA.st1.sim.base.sessions.length, .nat vs.stA.sendOpkCnt,
              .nat vs.stA.st1.sigBudget, optToFVal FVal.nat vs.stA.resolvedPrin?] →
            e7 13 = .bool isTP → e7 14 = .nat vs.stA.st1.sigBudget → CostLe c7 0 12 0 16 →
            EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
              (.ifTrue 9 (mkGdhNone 0 0 15 16) (seqList [.getPay 5 5, .getField 15 5 1, .getField 16 5 2,
                .getField 17 10 1, .constNat 18 (effIdx cfg.spkIdx b), .natOp 19 .eq 17 18,
                .randBytes 18 32, .call 20 (cryptoBaseId + idPrimX25519Base) [18],
                .ifTrue 19 (seqList [.constBytesLit 18 [], .getField 21 0 15, .getField 20 21 1]) .skip,
                .call 21 (cryptoBaseId + idEncodeEC) [20],
                .ifTrue 13 (.call 22 idGdhSigSign [21])
                  (seqList [.randBytes 23 64, .call 22 (cryptoBaseId + idPrimSigSign) [15, 21, 23]]),
                .call 21 (cryptoBaseId + idSampleKemKeyGen) [], .getField 11 21 0, .getField 12 21 1,
                .call 21 (cryptoBaseId + idEncodeKEM) [11],
                .ifTrue 13 (.call 23 idGdhSigSign [21])
                  (seqList [.randBytes 23 64, .call 23 (cryptoBaseId + idPrimSigSign) [15, 21, 23]]),
                genSpkFinalBody])) e7 comp (fun a e' c => post a e' (c7 + c))) →
          EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1)
            (seqList [.getField 10 0 14, .getField 11 10 6, .getTag 12 11, .natOp 13 .eq 12 6,
              .ifTrue 13 (seqList [.getPay 12 11, .natOp 13 .eq 12 1]) .skip,
              .getField 14 10 5, .ifTrue 13 (.natOp 9 .eq 14 8) (.constBool 9 false),
              .ifTrue 9 (mkGdhNone 0 0 15 16) (seqList [.getPay 5 5, .getField 15 5 1, .getField 16 5 2,
                .getField 17 10 1, .constNat 18 (effIdx cfg.spkIdx b), .natOp 19 .eq 17 18,
                .randBytes 18 32, .call 20 (cryptoBaseId + idPrimX25519Base) [18],
                .ifTrue 19 (seqList [.constBytesLit 18 [], .getField 21 0 15, .getField 20 21 1]) .skip,
                .call 21 (cryptoBaseId + idEncodeEC) [20],
                .ifTrue 13 (.call 22 idGdhSigSign [21])
                  (seqList [.randBytes 23 64, .call 22 (cryptoBaseId + idPrimSigSign) [15, 21, 23]]),
                .call 21 (cryptoBaseId + idSampleKemKeyGen) [], .getField 11 21 0, .getField 12 21 1,
                .call 21 (cryptoBaseId + idEncodeKEM) [11],
                .ifTrue 13 (.call 23 idGdhSigSign [21])
                  (seqList [.randBytes 23 64, .call 23 (cryptoBaseId + idPrimSigSign) [15, 21, 23]]),
                genSpkFinalBody])]) e6 comp post := by
        intro e6 α comp post g0 g1 g2 g3 g5 g6 g8 hk
        rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
          rfl g0) g1) g2) g3) g5) g6) g8]
        cases hRes : vs.stA.resolvedPrin? with
        | none =>
          refine EvalOk.peel_prefix (n := 7) (by dsimp only [gdhVMStateToFVal]; rw [hRes]; rfl) ?_
          exact hk _ _ (by dsimp only [gdhVMStateToFVal]; rw [hRes]; rfl) rfl rfl rfl rfl rfl
            (by simp only [isTP, optNatMatches, hRes, Bool.false_and]; rfl)
            (by rw [hRes]; rfl)
            (by simp only [isTP, optNatMatches, hRes]; rfl) rfl
            ⟨by decide, by decide, by decide, by decide⟩
        | some tp =>
          have hCAssoc : ∀ c : FCost,
              ({ steps := 7, heap := 6 } : FCost) + ({ steps := 3, heap := 2 } + c) =
              { steps := 10, heap := 8 } + c := by
            intro ⟨s, bk, q, hp⟩; change FCost.mk _ _ _ _ = FCost.mk _ _ _ _
            congr 1 <;> exact (Nat.add_assoc _ _ _).symm
          refine EvalOk.peel_prefix (n := 5) (cPre := { steps := 7, heap := 6 })
            (by dsimp only [gdhVMStateToFVal]; rw [hRes]; rfl) ?_
          by_cases hTp : tp = u.val
          · subst hTp
            rw [show FBinOp.eq.eval u.val u.val = .bool true from by simp only [FBinOp.eval, decide_true]]
            refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 3, heap := 2 }) rfl ?_
            refine (hk _ { steps := 10, heap := 8 } (by dsimp only [gdhVMStateToFVal]; rw [hRes]; rfl)
              rfl rfl rfl rfl rfl
              (by dsimp only [isTP, optNatMatches]; rw [hRes]
                  by_cases hB0 : vs.stA.st1.sigBudget = 0
                  · simp only [Function.update_self, FBinOp.eval, hB0, decide_true, beq_self_eq_true, Bool.and_self]
                  · simp only [Function.update_self, FBinOp.eval, decide_eq_false hB0, beq_false_of_ne hB0,
                      beq_self_eq_true, Bool.true_and])
              (by rw [hRes]; rfl)
              (by simp only [isTP, optNatMatches, hRes, beq_self_eq_true]; rfl) rfl
              ⟨by decide, by decide, by decide, by decide⟩).conseq rfl
              fun _ _ c h => by rw [hCAssoc]; exact h
          · rw [show FBinOp.eq.eval tp u.val = .bool false from by simp only [FBinOp.eval, decide_eq_false hTp]]
            refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 3, heap := 2 }) rfl ?_
            refine (hk _ { steps := 10, heap := 8 } (by dsimp only [gdhVMStateToFVal]; rw [hRes]; rfl)
              rfl rfl rfl rfl rfl
              (by simp only [isTP, optNatMatches, hRes, beq_false_of_ne (Ne.symm hTp), Bool.false_and]; rfl)
              (by rw [hRes]; rfl)
              (by simp only [isTP, optNatMatches, hRes, beq_false_of_ne (Ne.symm hTp)]; rfl) rfl
              ⟨by decide, by decide, by decide, by decide⟩).conseq rfl
              fun _ _ c h => by rw [hCAssoc]; exact h
      refine hBud rfl rfl rfl rfl rfl rfl rfl fun e7 c7 he70 he71 he72 he73 he75 he76 he79 he710 he713 he714 hc7 => ?_
      cases hGuard : (isTP && (vs.stA.st1.sigBudget == 0)) with
      | true =>
        rw [hGuard] at he79
        have hG' : (optNatMatches vs.stA.resolvedPrin? u.val && (vs.stA.st1.sigBudget == 0)) = true := hGuard
        simp only [hG', ↓reduceIte]
        rcases eval_mkGdhNone (t1 := 15) (t2 := 16) (by decide) (by decide) (by decide) he70 with
          ⟨e8, c8, hNone, h80, hc8⟩
        exact EvalOk.ifTrue_true he79 (EvalOk.of_evalPureBlock hNone
          ⟨h80, hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff),
           by simp only [fcost_add_q, hcfSC.q_eq_zero, hcfPC.q_eq_zero, hc7.q_eq_zero, hc8.q_eq_zero]; exact Nat.zero_le 4,
           fun {maxB} _ _ hInv => ⟨hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff), trivial,
             (CostLe.of_step1.add (((CostLe.of_stepk 5).add hcfSC).add ((CostLe.of_sh 3 6).add
               (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfPC).add
                 ((CostLe.of_sh 3 6).add (CostLe.of_step1.add (hc7.add (CostLe.of_step1.add hc8)))))))))).poly_mono
               [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
               (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + 0)))))))))) (q2 := 4)
               (s1 := 1 + (5 + (14 * nv 0 + 10) + (3 + (1 + (1 + (4 + (10 * nv 0 + 10) + (3 + (1 + (12 + (1 + 6))))))))))
               (s2 := 4 * nv 2 + 24 * nv 0 + 512)
               (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + 0))))))))))
               (b2 := 4 * nv 3 + 2 * nv 1 + 80)
               (h1 := 0 + (0 + (16 * nv 0 + 12) + (6 + (0 + (0 + (0 + (12 * nv 0 + 12) + (6 + (0 + (16 + (0 + 12))))))))))
               (h2 := 4 * nv 4 + 28 * nv 0 + 2 * nv 1 + 544)⟩⟩)
      | false =>
        rw [hGuard] at he79
        have hG' : (optNatMatches vs.stA.resolvedPrin? u.val && (vs.stA.st1.sigBudget == 0)) = false := hGuard
        simp only [hG', Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_false he79 ?_
        let isTS := vs.stA.st1.sim.base.spkBundles.length == effIdx cfg.spkIdx b
        rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
          (env_patch rfl he70) he71) he72) he73) he75) he76) he710) he713) he714]
        refine EvalOk.peel_prefix (n := 6) (cPre := { steps := 6, heap := 4 }) rfl ?_
        refine evalOk_seq_randBytes fun spkSkRaw hSkRLen => ?_
        refine evalOk_seq_k (eval_call_prim hO hC cfg S b (dst := 20) (args := [18])
          (.x25519Base spkSkRaw) (Nat.succ_le_succ (Nat.zero_le f0)) rfl rfl)
          fun spkPkRaw e10 cPk ⟨he10, hSupPk, hqPk, hBPk⟩ => ?_
        let spkSk := if isTS then [] else spkSkRaw
        let spkPk := if isTS then vs.V else spkPkRaw
        have hSw : ∃ e11 cSw, evalPureBlock
            (.ifTrue 19 (seqList [.constBytesLit 18 [], .getField 21 0 15, .getField 20 21 1]) .skip)
            e10 = some (e11, cSw) ∧
            e11 0 = gdhVMStateToFVal vs ∧ e11 1 = .nat u.val ∧ e11 2 = .nat j.val ∧
            e11 3 = .list (vs.stA.st1.sim.base.spkBundles.map fun p => spkEntryToFVal p.1 p.2) ∧
            e11 6 = .nat 1 ∧
            e11 10 = .tuple [.nat vs.stA.st1.sim.base.principals.length,
              .nat vs.stA.st1.sim.base.spkBundles.length, .nat vs.stA.st1.sim.base.opkEntries.length,
              .nat vs.stA.st1.sim.base.sessions.length, .nat vs.stA.sendOpkCnt,
              .nat vs.stA.st1.sigBudget, optToFVal FVal.nat vs.stA.resolvedPrin?] ∧
            e11 13 = .bool isTP ∧ e11 14 = .nat vs.stA.st1.sigBudget ∧
            e11 15 = .bytes pEntry.2.secIKA0 ∧ e11 16 = .bytes pEntry.2.ikAPk ∧
            e11 17 = .nat vs.stA.st1.sim.base.spkBundles.length ∧
            e11 18 = .bytes spkSk ∧ e11 20 = .bytes spkPk ∧ CostLe cSw 0 4 0 2 := by
          have he10_19 : e10 19 = .bool isTS := by
            rw [he10]; dsimp only [isTS]
            by_cases hL : vs.stA.st1.sim.base.spkBundles.length = effIdx cfg.spkIdx b
            · simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval,
                decide_eq_true hL, beq_iff_eq.mpr hL]
            · simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, FBinOp.eval,
                decide_eq_false hL, beq_false_of_ne hL]
          rw [env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch
            (env_patch (env_patch (env_patch (env_patch (env_patch (env_patch rfl
              (by rw [he10]; rfl : e10 0 = gdhVMStateToFVal vs))
              (by rw [he10]; rfl : e10 1 = .nat u.val))
              (by rw [he10]; rfl : e10 2 = .nat j.val))
              (by rw [he10] : e10 3 = _))
              (by rw [he10]; rfl : e10 6 = .nat 1))
              (by rw [he10] : e10 10 = _))
              (by rw [he10]; rfl : e10 13 = .bool isTP))
              (by rw [he10] : e10 14 = _))
              (by rw [he10]; rfl : e10 15 = .bytes pEntry.2.secIKA0))
              (by rw [he10]; rfl : e10 16 = .bytes pEntry.2.ikAPk))
              (by rw [he10] : e10 17 = _))
              (by rw [he10]; rfl : e10 18 = .bytes spkSkRaw))
              he10_19)
              (by rw [he10]; rfl : e10 20 = .bytes spkPkRaw)]
          dsimp only [spkSk, spkPk]
          cases isTS
          · exact ⟨_, { steps := 1 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
          · exact ⟨_, { steps := 4, heap := 2 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
        rcases hSw with ⟨e11, cSw, hSw, g0, g1, g2, g3, g6, g10, g13, g14, g15, g16, g17, g18, g20, hcSw⟩
        refine EvalOk.seq_pureBlock hSw ?_
        refine evalOk_seq_pure_eq (eval_call_encodeEC_gdh cfg S b (dst := 21) (vPk := 20)
          (Nat.succ_le_succ (Nat.zero_le f0)) g20) fun msg1 e12 cEnc1 hMsg1 ⟨_, he12, hcEnc1⟩ => ?_
        subst hMsg1
        refine (evalOk_seq_k (eval_gdhSignMsg hO hC cfg S b (dst := 22) (isTargetPrin := isTP)
          (sk := pEntry.2.secIKA0) (env := e12) (msg := encodeEC spkPk)
          (Nat.succ_le_succ (Nat.zero_le f0))
          (by rw [he12, Function.update_of_ne (by decide), g13])
          (by rw [he12, Function.update_of_ne (by decide), g15])
          (by rw [he12, Function.update_self])) fun spkSig e13 cSig1 ⟨hKeep1, h1322, hqSig1, hBSig1⟩ => ?_).conseq
          (ite_bind2_eq isTP _ _ _ _) fun _ _ _ h => h
        subst he12
        have hK1 : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 21 → e13 x = e11 x := fun x h1 h2 h3 => by
          rw [hKeep1 x h1 h2, Function.update_of_ne h3]
        refine evalOk_seq_call (gdhFProg_get_sampleKemKeyGen cfg S b) rfl rfl
          (eval_sampleKemKeyGen_gdh hO hC cfg S b hf1)
          fun kp eK0 cK0 ⟨hK0, hqK0, hBK0⟩ => ?_
        rw [hK0]
        refine EvalOk.peel_prefix (n := 2) (cPre := { steps := 2 }) rfl ?_
        refine evalOk_seq_pure_eq (eval_call_encodeKEM_gdh cfg S b (dst := 21) (vPk := 11) (pk := kp.1)
          (Nat.succ_le_succ (Nat.zero_le f0))
          (by rw [Function.update_of_ne (by decide), Function.update_self]))
          fun msg2 e16 cEnc2 hMsg2 ⟨_, he16, hcEnc2⟩ => ?_
        subst hMsg2
        refine (evalOk_seq_k (eval_gdhSignMsg hO hC cfg S b (dst := 23) (isTargetPrin := isTP)
          (sk := pEntry.2.secIKA0) (env := e16) (msg := encodeKEM kp.1)
          (Nat.succ_le_succ (Nat.zero_le f0))
          (by rw [he16, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            hK1 13 (by decide) (by decide) (by decide), g13])
          (by rw [he16, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            hK1 15 (by decide) (by decide) (by decide), g15])
          (by rw [he16, Function.update_self])) fun pqspkSig e17 cSig2 ⟨hKeep2, h1723, hqSig2, hBSig2⟩ => ?_).conseq
          (ite_bind2_eq isTP _ _ _ _) fun _ _ _ h => h
        subst he16
        have hK2 : ∀ x, x ≠ 23 → x ≠ 21 → x ≠ 12 → x ≠ 11 → e17 x = e13 x := fun x h1 h2 h3 h4 => by
          rw [hKeep2 x h1 h1, Function.update_of_ne h2, Function.update_of_ne h3,
            Function.update_of_ne h4, Function.update_of_ne h2]
        rcases eval_genSpkFinal vs u j pEntry.2 isTP spkSk spkPk spkSig kp.1 kp.2 pqspkSig
          ((hK2 0 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 0 (by decide) (by decide) (by decide)).trans g0))
          ((hK2 1 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 1 (by decide) (by decide) (by decide)).trans g1))
          ((hK2 2 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 2 (by decide) (by decide) (by decide)).trans g2))
          ((hK2 3 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 3 (by decide) (by decide) (by decide)).trans g3))
          ((hK2 6 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 6 (by decide) (by decide) (by decide)).trans g6))
          ((hK2 10 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 10 (by decide) (by decide) (by decide)).trans g10))
          (by rw [hKeep2 11 (by decide) (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_self])
          (by rw [hKeep2 12 (by decide) (by decide), Function.update_of_ne (by decide),
            Function.update_self])
          ((hK2 13 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 13 (by decide) (by decide) (by decide)).trans g13))
          ((hK2 14 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 14 (by decide) (by decide) (by decide)).trans g14))
          ((hK2 16 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 16 (by decide) (by decide) (by decide)).trans g16))
          ((hK2 17 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 17 (by decide) (by decide) (by decide)).trans g17))
          ((hK2 18 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 18 (by decide) (by decide) (by decide)).trans g18))
          ((hK2 20 (by decide) (by decide) (by decide) (by decide)).trans ((hK1 20 (by decide) (by decide) (by decide)).trans g20))
          ((hK2 22 (by decide) (by decide) (by decide) (by decide)).trans h1322)
          h1723 with ⟨e18, cFin, hFin, h180, hcFin⟩
        refine EvalOk.of_evalPureBlock hFin ?_
        let bEntry : SpkBundleEntry := ⟨spkSk, spkPk, spkSig, kp.2, kp.1, pqspkSig, false⟩
        let vs' : GdhVMState S := { vs with stA := { vs.stA with st1 := {
          sim := { vs.stA.st1.sim with base := { vs.stA.st1.sim.base with
            spkBundles := ((u.val, j.val), bEntry) :: vs.stA.st1.sim.base.spkBundles } }
          sigBudget := if isTP then vs.stA.st1.sigBudget - 1 else vs.stA.st1.sigBudget } } }
        have hSigBud : (if isTP then vs.stA.st1.sigBudget - 1 else vs.stA.st1.sigBudget) ≤ S.N_recv := by
          cases isTP; exact hSt.sigBudgetLe; exact Nat.le_trans (Nat.sub_le _ _) hSt.sigBudgetLe
        have hSt' : GdhVMStructInv S (mOn + 1) mOff vs' := {
          hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
          spkKeys := ⟨nodup_cons_of_find_none hSpkEq hSt.spkKeys.1,
            fun p hp => match List.mem_cons.mp hp with
              | .inl h => h ▸ ⟨u.isLt, j.isLt⟩ | .inr h => hSt.spkKeys.2 p h⟩
          spkLen := Nat.succ_le_succ hSt.spkLen
          sigBudgetLe := hSigBud }
        refine ⟨h180, hSt',
          by simp only [fcost_add_q, hcfSC.q_eq_zero, hcfPC.q_eq_zero, hc7.q_eq_zero, hcSw.q_eq_zero,
               hcEnc1.q_eq_zero, hcEnc2.q_eq_zero, hcFin.q_eq_zero, Nat.zero_add, Nat.add_zero]
             exact Nat.add_le_add hqPk (Nat.add_le_add hqSig1 (Nat.add_le_add hqK0 hqSig2)),
          fun {maxB} hSh hShS hInv => ?_⟩
        have hSkRB := len32_le_maxB (Nat.le_of_eq hSkRLen) hInv.maxBGe
        have hPkRB := len14_le_maxB (shortAns_x25519Base_len (hSh (.x25519Base spkSkRaw) spkPkRaw hSupPk)) hInv.maxBGe
        have hSkB : spkSk.length ≤ maxB := by
          dsimp only [spkSk]; cases isTS; exact hSkRB; exact Nat.zero_le maxB
        have hPkB : spkPk.length ≤ maxB := by
          dsimp only [spkPk]; cases isTS; exact hPkRB; exact hInv.uvBytes.2.1
        have hMsg1B : (encodeEC spkPk).length ≤ maxB + 1 := by
          rw [encodeEC_length]; exact Nat.add_le_add_right hPkB 1
        rcases hBSig1 hSh hShS hInv.maxBGe (hInv.prinBytes _ hUMem).1 hMsg1B with ⟨hSig114, hcSig1⟩
        rcases hBK0 hSh hInv.maxBGe with ⟨hK114, hK214, hK0S, hK0B, hK0H⟩
        have hK1B := len14_le_maxB hK114 hInv.maxBGe
        have hK2B := len14_le_maxB hK214 hInv.maxBGe
        have hMsg2B : (encodeKEM kp.1).length ≤ maxB + 1 := by
          rw [encodeKEM_length]; exact Nat.add_le_add_right hK1B 1
        rcases hBSig2 hSh hShS hInv.maxBGe (hInv.prinBytes _ hUMem).1 hMsg2B with ⟨hSig214, hcSig2⟩
        have hInv' : GdhVMInv S (mOn + 1) mOff maxB vs' := {
          hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
          spkKeys := hSt'.spkKeys
          spkLen := hSt'.spkLen
          sigBudgetLe := hSigBud
          spkBytes := fun p hp => match List.mem_cons.mp hp with
            | .inl h => h ▸ ⟨hSkB, hPkB, hK2B, hK1B⟩ | .inr h => hInv.spkBytes p h }
        have hcPk := hBPk hInv.maxBGe (primCap_x25519Base_le hSkRB)
        have hcEnc1' := hcEnc1.mono (Nat.le_refl 0) (Nat.le_refl 12)
          (Nat.add_le_add_right hPkB 1) (Nat.add_le_add_right hPkB 16)
        have hcK0 : CostLe cK0 1 (primUnitStep (cS + 2) maxB + 64) (primUnitBulk cB maxB)
            (primUnitHeap (cH + 3) maxB + 64) := ⟨hqK0, hK0S, hK0B, hK0H⟩
        have hcEnc2' := hcEnc2.mono (Nat.le_refl 0) (Nat.le_refl 12)
          (Nat.add_le_add_right hK1B 1) (Nat.add_le_add_right hK1B 16)
        refine ⟨hInv',
          ⟨(hInv.prinBytes _ hUMem).2, hPkB, len14_le_maxB hSig114 hInv.maxBGe,
           (fun _ h => nomatch h), hK1B, len14_le_maxB hSig214 hInv.maxBGe⟩,
          (CostLe.of_step1.add (((CostLe.of_stepk 5).add hcfSC).add ((CostLe.of_sh 3 6).add
            (CostLe.of_step1.add (CostLe.of_step1.add (((CostLe.of_stepk 4).add hcfPC).add
              ((CostLe.of_sh 3 6).add (CostLe.of_step1.add (hc7.add (CostLe.of_step1.add
                ((CostLe.of_sh 6 4).add ((CostLe.of_sh 33 34).add (hcPk.add (hcSw.add
                  (hcEnc1'.add (hcSig1.add (((CostLe.of_stepk 2).add hcK0).add
                    ((CostLe.of_stepk 2).add (hcEnc2'.add (hcSig2.add hcFin)))))))))))))))))))).poly_mono
            [mOn, maxB, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
            (q1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + (1 + (0 + (0 + (1 + (0 + 1 + (0 + (0 + (1 + 0))))))))))))))))))))
            (q2 := 4)
            (s1 := 1 + (5 + (14 * nv 0 + 10) + (3 + (1 + (1 + (4 + (10 * nv 0 + 10) + (3 + (1 + (12 + (1 + (6 + (33 + ((nv 2 + 3) + (4 + (12 + ((nv 2 + 80) + (2 + (nv 2 + 64) + (2 + (12 + ((nv 2 + 80) + 50))))))))))))))))))))
            (s2 := 4 * nv 2 + 24 * nv 0 + 512)
            (b1 := 0 + (0 + 0 + (0 + (0 + (0 + (0 + 0 + (0 + (0 + (0 + (0 + (0 + (0 + (nv 3 + (0 + ((nv 1 + 1) + (nv 3 + (0 + nv 3 + (0 + ((nv 1 + 1) + (nv 3 + 48))))))))))))))))))))
            (b2 := 4 * nv 3 + 2 * nv 1 + 80)
            (h1 := 0 + (0 + (16 * nv 0 + 12) + (6 + (0 + (0 + (0 + (12 * nv 0 + 12) + (6 + (0 + (16 + (0 + (4 + (34 + (nv 4 + (2 + ((nv 1 + 16) + ((nv 4 + 80) + (0 + (nv 4 + 64) + (0 + ((nv 1 + 16) + ((nv 4 + 80) + 120))))))))))))))))))))
            (h2 := 4 * nv 4 + 28 * nv 0 + 2 * nv 1 + 544)⟩

end GenSpk

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk
