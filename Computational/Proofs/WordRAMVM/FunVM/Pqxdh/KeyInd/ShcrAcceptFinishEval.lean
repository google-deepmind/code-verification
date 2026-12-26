/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` `acceptFinishFn` (fn 60) Evaluation & Coupling

Provides:
1. `eval_acceptFinishFn` (fn 60), establishing `c.q ≤ 10 * mOn + 6`,
   `FCost` bounds, `ShcrVMStructInv`/`ShcrVMInv` preservation, and `RespUsedInv` preservation.
2. `evalDistEq_acceptFinishSpec`: `simulateQ (primBaseImpl P)` coupling against `acceptKeysPrim`,
   `evalHkdfOrRoPrim true`, `recordKeyIndRespPrim`, and `recordAcceptKemGenericPrim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptFinishEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry HandshakeHdr
  AcceptKeysInput SessionId KeyIndRespEntry KeyIndState KeyIndResponse PrimQuery primSpec Primitives
  PrimBaseSpec primBaseImpl buildSecrets dhOptNonZero sampleDRKey96 checkAndMarkKyberBaseKeySeen)
open _root_.SignalPqxdh.Security (embedUnif primQ acceptKeysPrim evalHkdfOrRoPrim
  findHonestPrincipalPrim recordKeyIndRespPrim keyIndPartnerPrim findMPrim)
open _root_.SignalPqxdh.Security.RoKem (KeyIndShCrState isNoneKeyIndResp recordAcceptKemGenericPrim)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FProg FEnv FCost OracleHandler mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled
  primQueryOp optToFVal idPrimIsCanonical idPrimX25519 seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId idRevList
  idFindHonestPrin idSessionPartner idFindPartner idMapConsumeOpk idEvalRo revListFn
  findHonestPrinFn sessionPartnerFn findPartnerFn mapConsumeOpkFn evalRoFn mkRespNone
  acceptFinishFn handshakeHdrToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix PrimCostBounded ShcrVMState ShcrVMInv prinEntryToFVal spkEntryToFVal
  opkEntryToFVal shcrVMStateToFVal hdrBytesLe shortAns_x25519_len
  evalDistEq_simulateQ_sampleDRKey96VM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (fcost_add_steps
  fcost_add_bulk fcost_add_q fcost_add_heap EmitShort primUnitStep primUnitBulk primUnitHeap
  simulateQ_primQueryOp_isCanonical simulateQ_primQueryOp_x25519 simulateQ_primQueryOp_kemDecaps
  simulateQ_primQ_isCanonical simulateQ_primQ_x25519 simulateQ_primQ_kemDecaps
  simulateQ_primBaseImpl_embedUnif simulateQ_findHonestPrinSpec simulateQ_findHonestPrincipalPrim)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv
  PartnerFields findPartnerSpec simulateQ_findPartnerSpec_init evalDistEq_evalRoSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval (stripProv stripProvHst
  eval_call_isCanonical eval_call_x25519)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (opkOptToFVal
  RespUsedInv mkAcceptBase mkAcceptRespEntry acceptFinishSpec accFinPostRoStmt accFinPostRoComp
  accFinPostDh4Stmt accFinPostDh4Comp AccFinPost eval_mkRespNone_at eval_accFinPostDh4
  add_prim_step)

section EvalAcceptFinish
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem decide_eq_beq {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b : α) :
    decide (a = b) = (a == b) := by
  cases h : (a == b)
  · exact decide_eq_false (by intro heq; rw [heq, beq_self_eq_true] at h; cases h)
  · exact decide_eq_true (eq_of_beq h)

private theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem le_add_left_of_le {a b c : Nat} (h : a ≤ c) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_left c b)

private theorem le_add_const_right {a b X c1 c2 d : Nat}
    (ha : a ≤ d) (hb : b ≤ X + c1) (hc : c1 + d ≤ c2) :
    a + b ≤ X + c2 := by
  refine Nat.le_trans (Nat.add_le_add ha hb) ?_
  rw [Nat.add_comm d, Nat.add_assoc]
  exact Nat.add_le_add_left hc X

private theorem le_prim_const_add3 {a b Q1 Q2 U R c1 d c2 : Nat}
    (ha : a ≤ U + d) (hb : b ≤ Q1 * U + R + c1) (hQ : Q2 = Q1 + 1) (hc : c1 + d ≤ c2) :
    a + b ≤ Q2 * U + R + c2 := by
  refine Nat.le_trans (Nat.add_le_add ha hb) ?_
  rw [hQ, Nat.add_comm Q1 1, Nat.add_mul 1 Q1 U, Nat.one_mul,
      Nat.add_assoc U d, Nat.add_comm d, Nat.add_assoc (Q1 * U + R) c1 d,
      ← Nat.add_assoc U (Q1 * U + R) (c1 + d), ← Nat.add_assoc U (Q1 * U) R]
  exact Nat.add_le_add_left hc _

private theorem le_prim_const_add4 {a b Q1 Q2 U R1 R2 c1 d c2 : Nat}
    (ha : a ≤ U + d) (hb : b ≤ Q1 * U + R1 + R2 + c1) (hQ : Q2 = Q1 + 1) (hc : c1 + d ≤ c2) :
    a + b ≤ Q2 * U + R1 + R2 + c2 := by
  refine Nat.le_trans (Nat.add_le_add ha hb) ?_
  rw [hQ, Nat.add_comm Q1 1, Nat.add_mul 1 Q1 U, Nat.one_mul,
      Nat.add_assoc U d, Nat.add_comm d, Nat.add_assoc (Q1 * U + R1 + R2) c1 d,
      ← Nat.add_assoc U (Q1 * U + R1 + R2) (c1 + d),
      ← Nat.add_assoc U (Q1 * U + R1) R2, ← Nat.add_assoc U (Q1 * U) R1]
  exact Nat.add_le_add_left hc _

private theorem le_prim_const_add5 {a b Q1 Q2 U R1 R2 R3 c1 d c2 : Nat}
    (ha : a ≤ U + d) (hb : b ≤ Q1 * U + R1 + R2 + R3 + c1) (hQ : Q2 = Q1 + 1) (hc : c1 + d ≤ c2) :
    a + b ≤ Q2 * U + R1 + R2 + R3 + c2 := by
  refine Nat.le_trans (Nat.add_le_add ha hb) ?_
  rw [hQ, Nat.add_comm Q1 1, Nat.add_mul 1 Q1 U, Nat.one_mul,
      Nat.add_assoc U d, Nat.add_comm d, Nat.add_assoc (Q1 * U + R1 + R2 + R3) c1 d,
      ← Nat.add_assoc U (Q1 * U + R1 + R2 + R3) (c1 + d),
      ← Nat.add_assoc U (Q1 * U + R1 + R2) R3,
      ← Nat.add_assoc U (Q1 * U + R1) R2, ← Nat.add_assoc U (Q1 * U) R1]
  exact Nat.add_le_add_left hc _

private def preEnv (r : Option (FunVM.Syntax.FStmt × FEnv × FCost)) : FEnv :=
  match r with | some (_, e, _) => e | none => fun _ => .unit

private def preCost (r : Option (FunVM.Syntax.FStmt × FEnv × FCost)) : FCost :=
  match r with | some (_, _, c) => c | none => {}

private def blkEnv (r : Option (FEnv × FCost)) : FEnv :=
  match r with | some (e, _) => e | none => fun _ => .unit

private def blkCost (r : Option (FEnv × FCost)) : FCost :=
  match r with | some (_, c) => c | none => {}

private theorem upd_chain {e e' : FEnv} {i : Nat} {v : FVal}
    (h : e i = v) (he : e = e') : e = Function.update e' i v := by
  subst he; funext j; by_cases hij : j = i
  · subst hij; simp [Function.update, h]
  · simp [Function.update, hij]

private theorem exists_pre {n : Nat} {s sRest : FunVM.Syntax.FStmt} {e : FEnv} {c0 : FCost}
    {P : FEnv → FCost → Prop}
    (h : let r := evalPurePrefix n s e c0
         let e' := preEnv r
         let c' := preCost r
         r = some (sRest, e', c') ∧ P e' c') :
    ∃ e' c', evalPurePrefix n s e c0 = some (sRest, e', c') ∧ P e' c' :=
  ⟨_, _, h.1, h.2⟩

private theorem exists_blk {s : FunVM.Syntax.FStmt} {e : FEnv} {P : FEnv → FCost → Prop}
    (h : let r := evalPureBlock s e
         let e' := blkEnv r
         let c' := blkCost r
         r = some (e', c') ∧ P e' c') :
    ∃ e' c', evalPureBlock s e = some (e', c') ∧ P e' c' :=
  ⟨_, _, h.1, h.2⟩

private structure AccFinCtx (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH : Nat) (S : Setup) where
  mOn : Nat
  mOff : Nat
  vs : ShcrVMState S
  kEntry : PrincipalEntry
  bEntry : SpkBundleEntry
  oEntry? : Option OpkEntry
  hdr : HandshakeHdr

private inductive AccFinP {S : Setup}
    (ctx : AccFinCtx emitPrim cS cB cH S) (qC sC bX hC : Nat)
    (res : KeyIndResponse × KeyIndShCrState S) (e' : FEnv) (c : FCost) : Prop where
  | mk (t' : AvlTree)
      (h0 : e' 0 = .tuple [shcrVMStateToFVal { ctx.vs with hst := res.2, roTree := t' }, keyIndRespToFVal res.1])
      (hSt : ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff { ctx.vs with hst := res.2, roTree := t' })
      (hRU : RespUsedInv ctx.vs → RespUsedInv { ctx.vs with hst := res.2, roTree := t' })
      (hq : c.q ≤ 10 * ctx.mOn + qC)
      (hc : ∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
        hdrBytesLe maxB ctx.hdr →
        ctx.kEntry.secIKA0.length ≤ maxB → ctx.kEntry.ikAPk.length ≤ maxB →
        ctx.bEntry.spkSk.length ≤ maxB → ctx.bEntry.spkPk.length ≤ maxB →
        ctx.bEntry.pqspkSk.length ≤ maxB → ctx.bEntry.pqspkPk.length ≤ maxB →
        (∀ oe, ctx.oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
        ShcrVMInv S (ctx.mOn + 1) ctx.mOff maxB { ctx.vs with hst := res.2, roTree := t' } ∧
        c.steps ≤ (10 * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1) + 185 * ctx.mOn + sC ∧
        c.bulk ≤ (10 * ctx.mOn + qC) * primUnitBulk cB maxB + (4 * (ctx.vs.roTree.height + 1) + 9 * ctx.mOn + 20) * maxB + bX ∧
        c.heap ≤ (10 * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1) + 190 * ctx.mOn + 25 * maxB + hC)

private theorem AccFinP.toPublic {S : Setup} {ctx : AccFinCtx emitPrim cS cB cH S}
    {qC sC bX hC : Nat} {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c : FCost}
    (h : AccFinP ctx qC sC bX hC res e' c) :
    ∃ t' : AvlTree,
      let vs' : ShcrVMState S := { ctx.vs with hst := res.2, roTree := t' }
      e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
      ShcrVMStructInv S (ctx.mOn + 1) ctx.mOff vs' ∧
      (RespUsedInv ctx.vs → RespUsedInv vs') ∧
      c.q ≤ 10 * ctx.mOn + qC ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
        hdrBytesLe maxB ctx.hdr →
        ctx.kEntry.secIKA0.length ≤ maxB → ctx.kEntry.ikAPk.length ≤ maxB →
        ctx.bEntry.spkSk.length ≤ maxB → ctx.bEntry.spkPk.length ≤ maxB →
        ctx.bEntry.pqspkSk.length ≤ maxB → ctx.bEntry.pqspkPk.length ≤ maxB →
        (∀ oe, ctx.oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
        ShcrVMInv S (ctx.mOn + 1) ctx.mOff maxB vs' ∧
        c.steps ≤ (10 * ctx.mOn + qC) * primUnitStep cS maxB + 200 * (ctx.vs.roTree.height + 1) + 185 * ctx.mOn + sC ∧
        c.bulk ≤ (10 * ctx.mOn + qC) * primUnitBulk cB maxB + (4 * (ctx.vs.roTree.height + 1) + 9 * ctx.mOn + 20) * maxB + bX ∧
        c.heap ≤ (10 * ctx.mOn + qC) * primUnitHeap cH maxB + 140 * (ctx.vs.roTree.height + 1) + 190 * ctx.mOn + 25 * maxB + hC) :=
  match h with
  | .mk t' h0 hSt hRU hq hc => ⟨t', h0, hSt, hRU, hq, hc⟩

private theorem AccFinP.ofAccFinPost {S : Setup} {ctx : AccFinCtx emitPrim cS cB cH S}
    {qC sC bX hC : Nat} {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c : FCost}
    (h : AccFinPost emitPrim cS cB cH ctx.mOn ctx.mOff 1 10 qC 185 sC 9 20 bX 190 25 hC
      ctx.vs ctx.kEntry ctx.bEntry ctx.oEntry? ctx.hdr res e' c) :
    AccFinP ctx qC sC bX hC res e' c := by
  rcases h with ⟨t', h0, hSt, hRU, hq, hc⟩
  refine ⟨t', h0, hSt, hRU, hq, fun hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hInv', hs, hb, hh⟩ := hc hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  rw [Nat.one_mul] at hs hb hh
  exact ⟨hInv', hs, hb, hh⟩

private theorem AccFinP.add_const_le {S : Setup} {ctx : AccFinCtx emitPrim cS cB cH S}
    {qC sC1 sC2 bX1 bX2 hC1 hC2 dS dB dH : Nat}
    {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c0 c : FCost}
    (hq0 : c0.q = 0) (hs0 : c0.steps ≤ dS) (hb0 : c0.bulk ≤ dB) (hh0 : c0.heap ≤ dH)
    (hsC : sC1 + dS ≤ sC2) (hbX : bX1 + dB ≤ bX2) (hhC : hC1 + dH ≤ hC2)
    (h : AccFinP ctx qC sC1 bX1 hC1 res e' c) :
    AccFinP ctx qC sC2 bX2 hC2 res e' (c0 + c) := by
  rcases h with ⟨t', h0, hSt, hRU, hq, hc⟩
  refine ⟨t', h0, hSt, hRU, by rw [fcost_add_q, hq0, Nat.zero_add]; exact hq,
    fun hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hInv', hs, hb, hh⟩ := hc hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  exact ⟨hInv',
    by rw [fcost_add_steps]; exact le_add_const_right hs0 hs hsC,
    by rw [fcost_add_bulk]; exact le_add_const_right hb0 hb hbX,
    by rw [fcost_add_heap]; exact le_add_const_right hh0 hh hhC⟩

private theorem AccFinP.add_prim_const {S : Setup} {ctx : AccFinCtx emitPrim cS cB cH S}
    {qC1 qC2 sC1 sC2 bX1 bX2 hC1 hC2 dS dB dH : Nat}
    {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c1 c2 : FCost}
    (hq1 : c1.q ≤ 1)
    (hc1 : ∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
      hdrBytesLe maxB ctx.hdr → ctx.kEntry.secIKA0.length ≤ maxB → ctx.bEntry.spkSk.length ≤ maxB →
      (∀ oe, ctx.oEntry? = some oe → oe.opkSk.length ≤ maxB) →
      c1.steps ≤ primUnitStep cS maxB + dS ∧ c1.bulk ≤ primUnitBulk cB maxB + dB ∧
      c1.heap ≤ primUnitHeap cH maxB + dH)
    (h2 : AccFinP ctx qC1 sC1 bX1 hC1 res e' c2)
    (hqEq : qC2 = qC1 + 1) (hsC : sC1 + dS ≤ sC2) (hbX : bX1 + dB ≤ bX2) (hhC : hC1 + dH ≤ hC2) :
    AccFinP ctx qC2 sC2 bX2 hC2 res e' (c1 + c2) := by
  rcases h2 with ⟨t', h0, hSt, hRU, hq2, hc2⟩
  have hQ : 10 * ctx.mOn + qC2 = (10 * ctx.mOn + qC1) + 1 := by rw [hqEq, ← Nat.add_assoc]
  refine ⟨t', h0, hSt, hRU,
    by rw [fcost_add_q, Nat.add_comm c1.q c2.q, hQ]; exact Nat.add_le_add hq2 hq1,
    fun hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hs1, hb1', hh1⟩ := hc1 hSh hInv hHdr hk1 hb1 (fun oe h => (ho oe h).1)
  obtain ⟨hInv', hs2, hb2', hh2⟩ := hc2 hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  exact ⟨hInv',
    by rw [fcost_add_steps]; exact le_prim_const_add4 hs1 hs2 hQ hsC,
    by rw [fcost_add_bulk]; exact le_prim_const_add3 hb1' hb2' hQ hbX,
    by rw [fcost_add_heap]; exact le_prim_const_add5 hh1 hh2 hQ hhC⟩

private theorem peel_prefix_af {S : Setup} {p : FProg} {fuel n : Nat}
    {s sRest : FunVM.Syntax.FStmt} {env e1 : FEnv} {c1 : FCost}
    {comp : OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S)}
    {ctx : AccFinCtx emitPrim cS cB cH S} {qC sC bX hC dS dB dH : Nat}
    (hEq : evalPurePrefix n s env {} = some (sRest, e1, c1))
    (hs : c1.steps ≤ dS) (hb : c1.bulk ≤ dB) (hq : c1.q = 0) (hh : c1.heap ≤ dH)
    (hsC : dS ≤ sC) (hbX : dB ≤ bX) (hhC : dH ≤ hC)
    (hRest : EvalOk oracleSem p fuel sRest e1 comp (AccFinP ctx qC (sC - dS) (bX - dB) (hC - dH))) :
    EvalOk oracleSem p fuel s env comp (AccFinP ctx qC sC bX hC) :=
  EvalOk.peel_prefix hEq (hRest.conseq rfl fun _ _ _ h =>
    h.add_const_le hq hs hb hh
      (Nat.le_of_eq (Nat.sub_add_cancel hsC)) (Nat.le_of_eq (Nat.sub_add_cancel hbX))
      (Nat.le_of_eq (Nat.sub_add_cancel hhC)))

private theorem ifTrue_true_af {S : Setup} {p : FProg} {fuel : Nat}
    {v : Nat} {sT sF : FunVM.Syntax.FStmt} {env : FEnv}
    {comp : OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S)}
    {ctx : AccFinCtx emitPrim cS cB cH S} {qC sC bX hC : Nat}
    (hv : env v = .bool true) (hsC : 1 ≤ sC)
    (hT : EvalOk oracleSem p fuel sT env comp (AccFinP ctx qC (sC - 1) bX hC)) :
    EvalOk oracleSem p fuel (.ifTrue v sT sF) env comp (AccFinP ctx qC sC bX hC) :=
  EvalOk.ifTrue_true hv (hT.conseq rfl fun _ _ _ h =>
    h.add_const_le rfl (Nat.le_refl 1) (Nat.le_refl 0) (Nat.le_refl 0)
      (Nat.le_of_eq (Nat.sub_add_cancel hsC)) (Nat.le_refl bX) (Nat.le_refl hC))

private theorem ifTrue_false_af {S : Setup} {p : FProg} {fuel : Nat}
    {v : Nat} {sT sF : FunVM.Syntax.FStmt} {env : FEnv}
    {comp : OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S)}
    {ctx : AccFinCtx emitPrim cS cB cH S} {qC sC bX hC : Nat}
    (hv : env v = .bool false) (hsC : 1 ≤ sC)
    (hF : EvalOk oracleSem p fuel sF env comp (AccFinP ctx qC (sC - 1) bX hC)) :
    EvalOk oracleSem p fuel (.ifTrue v sT sF) env comp (AccFinP ctx qC sC bX hC) :=
  EvalOk.ifTrue_false hv (hF.conseq rfl fun _ _ _ h =>
    h.add_const_le rfl (Nat.le_refl 1) (Nat.le_refl 0) (Nat.le_refl 0)
      (Nat.le_of_eq (Nat.sub_add_cancel hsC)) (Nat.le_refl bX) (Nat.le_refl hC))

private theorem eval_mkRespNone_af {S : Setup} {p : FProg} {fuel : Nat}
    (ctx : AccFinCtx emitPrim cS cB cH S) (hSt : ShcrVMStructInv S ctx.mOn ctx.mOff ctx.vs)
    {qC sC bX hC : Nat} (hsC : 10 ≤ sC) (hhC : 15 ≤ hC)
    (env : FEnv) (h0 : env 0 = shcrVMStateToFVal ctx.vs) :
    EvalOk oracleSem p fuel (mkRespNone 0 0 25 26) env (pure (.noneResp, ctx.vs.hst))
      (AccFinP ctx qC sC bX hC) := by
  refine (eval_mkRespNone_at (emitPrim := emitPrim) (cS := cS) (cB := cB) (cH := cH)
    ctx.vs hSt ctx.kEntry ctx.bEntry ctx.oEntry? ctx.hdr env h0).conseq rfl
    (fun _ _ _ h => ?_)
  rcases h with ⟨t', h0', hSt', hRU', hq', hc'⟩
  rw [Nat.zero_mul, Nat.zero_add] at hq'
  refine ⟨t', h0', hSt', hRU', Nat.le_trans hq' (Nat.zero_le _),
    fun hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hInv', hs', hb', hh'⟩ := hc' hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  simp only [Nat.zero_mul, Nat.zero_add] at hs' hb' hh'
  exact ⟨hInv', le_add_left_of_le (Nat.le_trans hs' hsC),
    le_add_left_of_le (Nat.le_trans hb' (Nat.zero_le _)),
    le_add_left_of_le (Nat.le_trans hh' hhC)⟩

private structure AccFinBaseRegs {S : Setup} (vs : ShcrVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (e : FEnv) : Prop where
  h0 : e 0 = shcrVMStateToFVal vs
  h1 : e 1 = .bool isOpk
  h3 : e 3 = .nat k.val
  h4 : e 4 = .nat j.val
  h5 : e 5 = .nat thirdVal
  h6 : e 6 = prinEntryToFVal k.val kEntry
  h7 : e 7 = spkEntryToFVal (k.val, j.val) bEntry
  h8 : e 8 = opkOptToFVal k.val j.val thirdVal oEntry?
  h10 : e 10 = .bytes hdr.ikAPk
  h11 : e 11 = .bytes hdr.ekAPk
  h12 : e 12 = .nat hdr.spkId.toNat
  h13 : e 13 = .nat hdr.pqspkId.toNat
  h14 : e 14 = .bytes hdr.kemCt

private theorem AccFinBaseRegs.upd {S : Setup} {vs : ShcrVMState S} {isOpk : Bool}
    {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat}
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry} {oEntry? : Option OpkEntry}
    {hdr : HandshakeHdr} {e : FEnv} {r : Nat} {v : FVal}
    (h : AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr e) (hr : 15 ≤ r) :
    AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr (Function.update e r v) :=
  let ne {i : Nat} (hi : i < 15) : i ≠ r := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hr)
  ⟨by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h0,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h1,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h3,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h4,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h5,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h6,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h7,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h8,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h10,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h11,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h12,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h13,
   by rw [Function.update_of_ne (ne (le_of_ble rfl))]; exact h.h14⟩

private theorem evalPurePrefix_bytesEqNot {dst : Nat} {sRest : FunVM.Syntax.FStmt} {env : FEnv} {dh : Bytes}
    (hDst : env dst = .bytes dh) (h16 : env 16 = .bytes (List.replicate 32 0)) :
    ∃ e' c', evalPurePrefix 2 (seqList [.bytesEq 15 dst 16, .boolNot 15 15, sRest]) env {} =
      some (sRest, e', c') ∧
      e' = Function.update env 15 (.bool (!(dh == List.replicate 32 0))) ∧
      c'.steps ≤ 6 ∧ c'.bulk ≤ 34 ∧ c'.q = 0 ∧ c'.heap ≤ 8 := by
  refine ⟨Function.update (Function.update env 15 (.bool (decide (dh = List.replicate 32 0)))) 15
      (.bool !(decide (dh = List.replicate 32 0))),
    {} + { steps := 1, bulk := min dh.length (List.replicate 32 0).length, heap := 2 } + { steps := 1, heap := 2 },
    ?_, ?_, le_of_ble rfl, ?_, rfl, le_of_ble rfl⟩
  · simp only [evalPurePrefix, evalPureBlock, seqList, FunVM.Syntax.evalPureAtom, hDst, h16, Function.update_self]; rfl
  · funext j; by_cases hj : j = 15
    · subst hj; simp only [Function.update_self, decide_eq_beq]
    · simp only [Function.update_of_ne hj]
  · rw [fcost_add_bulk, fcost_add_bulk, List.length_replicate, Nat.zero_add, Nat.add_zero]
    exact Nat.le_trans (Nat.min_le_right _ _) (le_of_ble rfl)

private theorem accFin_step_x25519 (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {S : Setup} {fuel qC sC bX hcC : Nat} (ctx : AccFinCtx emitPrim cS cB cH S)
    (hFuel : 1 ≤ fuel) (hSt : ShcrVMStructInv S ctx.mOn ctx.mOff ctx.vs)
    (dst v1 v2 : Nat) (hd0 : 0 ≠ dst) (hd16 : 16 ≠ dst)
    (sRest : FunVM.Syntax.FStmt) (env : FEnv) (sk pk : Bytes)
    (h0 : env 0 = shcrVMStateToFVal ctx.vs)
    (h16 : env 16 = .bytes (List.replicate 32 0))
    (hv1 : env v1 = .bytes sk) (hv2 : env v2 = .bytes pk)
    (hLen : ∀ {maxB : Nat}, ShcrVMInv S ctx.mOn ctx.mOff maxB ctx.vs →
      hdrBytesLe maxB ctx.hdr → ctx.kEntry.secIKA0.length ≤ maxB → ctx.bEntry.spkSk.length ≤ maxB →
      sk.length ≤ maxB ∧ pk.length ≤ maxB)
    (hsC : 17 ≤ sC) (hbX : 34 ≤ bX) (hhC : 23 ≤ hcC)
    (comp2 : Bytes → OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S))
    (hRest : ∀ dh : Bytes, (EmitShort emitPrim → dh.length ≤ 2 ^ 14) →
      (dh == List.replicate 32 0) = false →
      EvalOk oracleSem p fuel sRest
        (Function.update (Function.update env dst (.bytes dh)) 15 (.bool true))
        (comp2 dh) (AccFinP ctx qC (sC - 7) (bX - 34) (hcC - 8))) :
    EvalOk oracleSem p fuel
      (seqList [.call dst (cryptoBaseId + idPrimX25519) [v1, v2],
        .bytesEq 15 dst 16, .boolNot 15 15,
        .ifTrue 15 sRest (mkRespNone 0 0 25 26)]) env
      (do let dh ← emitPrim (.x25519 sk pk)
          if dh == List.replicate 32 0 then pure (.noneResp, ctx.vs.hst) else comp2 dh)
      (AccFinP ctx (qC + 1) sC bX hcC) := by
  have hCall := eval_call_x25519 hO hC hInst (fuel := fuel) hFuel dst v1 v2 env sk pk hv1 hv2
  refine (EvalOk.seq (post2 := fun _ _ _ => AccFinP ctx qC sC bX hcC) hCall ?_).conseq rfl ?_
  · intro dh e1 c1 h1
    rcases h1 with ⟨rfl, hSup, _, _⟩
    have hZ := evalPurePrefix_bytesEqNot (dst := dst) (sRest := .ifTrue 15 sRest (mkRespNone 0 0 25 26))
      (env := Function.update env dst (.bytes dh)) (dh := dh)
      (Function.update_self dst (.bytes dh) env)
      (by rw [Function.update_of_ne hd16]; exact h16)
    rcases hZ with ⟨e2, c2, hEq, he2, hs2, hb2, hq2, hh2⟩
    subst he2
    have hs6 : 6 ≤ sC := Nat.le_trans (le_of_ble rfl) hsC
    have hh8 : 8 ≤ hcC := Nat.le_trans (le_of_ble rfl) hhC
    refine peel_prefix_af hEq hs2 hb2 hq2 hh2 hs6 hbX hh8 ?_
    cases hZero : (dh == List.replicate 32 0) with
    | true =>
      have h15 : Function.update (Function.update env dst (.bytes dh)) 15 (.bool !true) 15 = .bool false := by
        rw [Function.update_self]; rfl
      have h0' : Function.update (Function.update env dst (.bytes dh)) 15 (.bool !true) 0 =
          shcrVMStateToFVal ctx.vs := by
        rw [Function.update_of_ne (by decide), Function.update_of_ne hd0]; exact h0
      have hs1 : 1 ≤ sC - 6 := Nat.le_sub_of_add_le (Nat.le_trans (le_of_ble rfl) hsC)
      have hs10 : 10 ≤ sC - 6 - 1 := by
        rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le hsC
      have hh15 : 15 ≤ hcC - 8 := Nat.le_sub_of_add_le hhC
      exact ifTrue_false_af h15 hs1 (eval_mkRespNone_af ctx hSt hs10 hh15 _ h0')
    | false =>
      have h15 : Function.update (Function.update env dst (.bytes dh)) 15 (.bool !false) 15 = .bool true := by
        rw [Function.update_self]; rfl
      have hs1 : 1 ≤ sC - 6 := Nat.le_sub_of_add_le (Nat.le_trans (le_of_ble rfl) hsC)
      refine ifTrue_true_af h15 hs1 ?_
      rw [Nat.sub_sub]
      exact hRest dh (fun hSh => shortAns_x25519_len (hSh _ _ hSup)) hZero
  · intro res e' c h
    rcases h with ⟨_, _, ca, cb, ⟨_, _, hqa, hca⟩, hb, rfl⟩
    refine AccFinP.add_prim_const (dS := 0) (dB := 0) (dH := 0) hqa
      (fun _ hInv hHdr hk1 hb1 _ => by
        obtain ⟨hsk, hpk⟩ := hLen hInv hHdr hk1 hb1
        exact hca hInv.maxBGe hsk hpk)
      hb rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem eval_acceptFinishFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hRev : p[idRevList]? = some revListFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn) (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hMC : p[idMapConsumeOpk]? = some mapConsumeOpkFn) (hER : p[idEvalRo]? = some evalRoFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 8 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, ∃ oe, thirdVal = o.val ∧ sid = .recvOPK k j o ∧
                  oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.hst.base.usedRecvOPK) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧
                  oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.hst.base.usedRecvNoOPK))
    (hRespFresh : ∀ r ∈ vs.hst.base.respSessions, r.sid ≠ sid) :
    EvalOk oracleSem p fuel acceptFinishFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bool isOpk,
        .tuple [.nat k.val, .nat j.val, .nat thirdVal, prinEntryToFVal k.val kEntry,
          spkEntryToFVal (k.val, j.val) bEntry, opkOptToFVal k.val j.val thirdVal oEntry?,
          handshakeHdrToFVal hdr]])
      (acceptFinishSpec emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr)
      (fun res e' c => ∃ t' : AvlTree,
        let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
        e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
        ShcrVMStructInv S (mOn + 1) mOff vs' ∧
        (RespUsedInv vs → RespUsedInv vs') ∧
        c.q ≤ 10 * mOn + 6 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
          hdrBytesLe maxB hdr →
          kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
          bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB →
          bEntry.pqspkSk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
          ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
          c.steps ≤ (10 * mOn + 6) * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 185 * mOn + 760 ∧
          c.bulk ≤ (10 * mOn + 6) * primUnitBulk cB maxB + (4 * (vs.roTree.height + 1) + 9 * mOn + 20) * maxB + 500 ∧
          c.heap ≤ (10 * mOn + 6) * primUnitHeap cH maxB + 140 * (vs.roTree.height + 1) + 190 * mOn + 25 * maxB + 1020)) := by
  let ctx : AccFinCtx emitPrim cS cB cH S := ⟨mOn, mOff, vs, kEntry, bEntry, oEntry?, hdr⟩
  refine EvalOk.conseq (post := AccFinP ctx 6 760 500 1020) ?_ rfl (fun _ _ _ h => h.toPublic)
  let vOpk := opkOptToFVal k.val j.val thirdVal oEntry?
  have hUnp : ∃ e1 c1, evalPurePrefix 16 acceptFinishFn.body
      (mkCalleeEnv [shcrVMStateToFVal vs, .bool isOpk,
        .tuple [.nat k.val, .nat j.val, .nat thirdVal, prinEntryToFVal k.val kEntry,
          spkEntryToFVal (k.val, j.val) bEntry, vOpk, handshakeHdrToFVal hdr]]) {} =
      some (.seq (.call 15 (cryptoBaseId + idPrimIsCanonical) [11]) (seqList [
        .ifTrue 15 (seqList [
          .constNat 16 32, .constZeroBytes 16 16,
          .getField 17 7 2, .call 18 (cryptoBaseId + idPrimX25519) [17, 10], .bytesEq 15 18 16, .boolNot 15 15,
          .ifTrue 15 (seqList [
            .getField 19 6 1, .call 19 (cryptoBaseId + idPrimX25519) [19, 11], .bytesEq 15 19 16, .boolNot 15 15,
            .ifTrue 15 (seqList [
              .call 20 (cryptoBaseId + idPrimX25519) [17, 11], .bytesEq 15 20 16, .boolNot 15 15,
              .ifTrue 15 (seqList [
                .ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
                  .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
                  (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]),
                .ifTrue 15 accFinPostDh4Stmt (mkRespNone 0 0 25 26)])
                (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]), e1, c1) ∧
      AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr e1 ∧
      c1.steps ≤ 34 ∧ c1.bulk = 0 ∧ c1.q = 0 ∧ c1.heap ≤ 34 := by
    refine exists_pre ?_; intro r e' c'
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      le_of_ble rfl, rfl, rfl, le_of_ble rfl⟩
  rcases hUnp with ⟨e1, c1, h1Eq, h1B, hs1, hb1, hq1, hh1⟩
  refine peel_prefix_af h1Eq hs1 (Nat.le_of_eq hb1) hq1 hh1 (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) ?_
  dsimp only [acceptFinishSpec]
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (le_add_left_of_le (le_of_ble rfl)) hFuel
  have hCan := eval_call_isCanonical hO hC hInst (fuel := fuel) hFuel1 15 11 e1 hdr.ekAPk h1B.h11
  refine (EvalOk.seq (post2 := fun _ _ _ => AccFinP ctx 5 726 500 986) hCan ?_).conseq rfl ?_
  · intro canon e2 c2 h2
    rcases h2 with ⟨rfl, _, _, _⟩
    have h2B := h1B.upd (r := 15) (v := .bool canon) (le_of_ble rfl)
    cases canon with
    | false =>
      exact ifTrue_false_af (Function.update_self 15 _ e1) (le_of_ble rfl)
        (eval_mkRespNone_af ctx hSt (le_of_ble rfl) (le_of_ble rfl) _ h2B.h0)
    | true =>
      refine ifTrue_true_af (Function.update_self 15 _ e1) (le_of_ble rfl) ?_
      let e2' := Function.update e1 15 (.bool true)
      have hP2 : ∃ e3 c3, evalPurePrefix 3 (seqList [
          .constNat 16 32, .constZeroBytes 16 16, .getField 17 7 2,
          .call 18 (cryptoBaseId + idPrimX25519) [17, 10], .bytesEq 15 18 16, .boolNot 15 15,
          .ifTrue 15 (seqList [
            .getField 19 6 1, .call 19 (cryptoBaseId + idPrimX25519) [19, 11], .bytesEq 15 19 16, .boolNot 15 15,
            .ifTrue 15 (seqList [
              .call 20 (cryptoBaseId + idPrimX25519) [17, 11], .bytesEq 15 20 16, .boolNot 15 15,
              .ifTrue 15 (seqList [
                .ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
                  .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
                  (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]),
                .ifTrue 15 accFinPostDh4Stmt (mkRespNone 0 0 25 26)])
                (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) e2' {} =
          some (seqList [.call 18 (cryptoBaseId + idPrimX25519) [17, 10], .bytesEq 15 18 16, .boolNot 15 15,
            .ifTrue 15 (seqList [
              .getField 19 6 1, .call 19 (cryptoBaseId + idPrimX25519) [19, 11], .bytesEq 15 19 16, .boolNot 15 15,
              .ifTrue 15 (seqList [
                .call 20 (cryptoBaseId + idPrimX25519) [17, 11], .bytesEq 15 20 16, .boolNot 15 15,
                .ifTrue 15 (seqList [
                  .ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
                    .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
                    (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]),
                  .ifTrue 15 accFinPostDh4Stmt (mkRespNone 0 0 25 26)])
                  (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)], e3, c3) ∧
          e3 = Function.update (Function.update (Function.update e2' 16 (.nat 32))
            16 (.bytes (List.replicate 32 0))) 17 (.bytes bEntry.spkSk) ∧
          c3.steps ≤ 38 ∧ c3.bulk ≤ 34 ∧ c3.q = 0 ∧ c3.heap ≤ 40 := by
        refine ⟨_, _, by
          simp only [e2', evalPurePrefix, evalPureBlock, seqList, FunVM.Syntax.evalPureAtom,
            Function.update_self, Function.update_of_ne (by decide : (7 : Nat) ≠ 16), h2B.h7,
            spkEntryToFVal, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]; rfl,
          rfl, le_of_ble rfl, le_of_ble rfl, rfl, le_of_ble rfl⟩
      rcases hP2 with ⟨e3, c3, h3Eq, rfl, hs3, hb3, hq3, hh3⟩
      refine peel_prefix_af h3Eq hs3 hb3 hq3 hh3 (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) ?_
      have h3B := ((h2B.upd (r := 16) (v := .nat 32) (le_of_ble rfl)).upd
        (r := 16) (v := .bytes (List.replicate 32 0)) (le_of_ble rfl)).upd
        (r := 17) (v := .bytes bEntry.spkSk) (le_of_ble rfl)
      have h316 : Function.update (Function.update (Function.update e2' 16 (.nat 32))
          16 (.bytes (List.replicate 32 0))) 17 (.bytes bEntry.spkSk) 16 = .bytes (List.replicate 32 0) := by
        rw [Function.update_of_ne (by decide), Function.update_self]
      have h317 : Function.update (Function.update (Function.update e2' 16 (.nat 32))
          16 (.bytes (List.replicate 32 0))) 17 (.bytes bEntry.spkSk) 17 = .bytes bEntry.spkSk :=
        Function.update_self 17 _ _
      refine accFin_step_x25519 hO hC hInst ctx hFuel1 hSt 18 17 10 (by decide) (by decide) _ _ _ _
        h3B.h0 h316 h317 h3B.h10 (fun _ hHdr _ hb1 => ⟨hb1, hHdr.1⟩)
        (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) _ ?_
      intro dh1 hDh1 _
      let e5 := Function.update (Function.update (Function.update (Function.update (Function.update e2' 16 (.nat 32))
          16 (.bytes (List.replicate 32 0))) 17 (.bytes bEntry.spkSk)) 18 (.bytes dh1)) 15 (.bool true)
      have h5B : AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr e5 :=
        (h3B.upd (r := 18) (v := .bytes dh1) (le_of_ble rfl)).upd (r := 15) (v := .bool true) (le_of_ble rfl)
      have h516 : e5 16 = .bytes (List.replicate 32 0) := by
        dsimp only [e5]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h316
      have h517 : e5 17 = .bytes bEntry.spkSk := by
        dsimp only [e5]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h317
      have h518 : e5 18 = .bytes dh1 := by
        dsimp only [e5]; rw [Function.update_of_ne (by decide), Function.update_self]
      have hP6 : ∃ e6 c6, evalPurePrefix 1 (seqList [
          .getField 19 6 1, .call 19 (cryptoBaseId + idPrimX25519) [19, 11], .bytesEq 15 19 16, .boolNot 15 15,
          .ifTrue 15 (seqList [
            .call 20 (cryptoBaseId + idPrimX25519) [17, 11], .bytesEq 15 20 16, .boolNot 15 15,
            .ifTrue 15 (seqList [
              .ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
                .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
                (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]),
              .ifTrue 15 accFinPostDh4Stmt (mkRespNone 0 0 25 26)])
              (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) e5 {} =
          some (seqList [.call 19 (cryptoBaseId + idPrimX25519) [19, 11], .bytesEq 15 19 16, .boolNot 15 15,
            .ifTrue 15 (seqList [
              .call 20 (cryptoBaseId + idPrimX25519) [17, 11], .bytesEq 15 20 16, .boolNot 15 15,
              .ifTrue 15 (seqList [
                .ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
                  .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
                  (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]),
                .ifTrue 15 accFinPostDh4Stmt (mkRespNone 0 0 25 26)])
                (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)], e6, c6) ∧
          e6 = Function.update e5 19 (.bytes kEntry.secIKA0) ∧
          c6.steps ≤ 2 ∧ c6.bulk = 0 ∧ c6.q = 0 ∧ c6.heap ≤ 2 := by
        refine ⟨_, _, by
          simp only [evalPurePrefix, evalPureBlock, seqList, FunVM.Syntax.evalPureAtom, h5B.h6,
            prinEntryToFVal, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]; rfl,
          rfl, le_of_ble rfl, rfl, rfl, le_of_ble rfl⟩
      rcases hP6 with ⟨e6, c6, h6Eq, rfl, hs6, hb6, hq6, hh6⟩
      refine peel_prefix_af h6Eq hs6 (Nat.le_of_eq hb6) hq6 hh6 (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) ?_
      have h6B := h5B.upd (r := 19) (v := .bytes kEntry.secIKA0) (le_of_ble rfl)
      have h616 : Function.update e5 19 (.bytes kEntry.secIKA0) 16 = .bytes (List.replicate 32 0) := by
        rw [Function.update_of_ne (by decide)]; exact h516
      have h617 : Function.update e5 19 (.bytes kEntry.secIKA0) 17 = .bytes bEntry.spkSk := by
        rw [Function.update_of_ne (by decide)]; exact h517
      have h618 : Function.update e5 19 (.bytes kEntry.secIKA0) 18 = .bytes dh1 := by
        rw [Function.update_of_ne (by decide)]; exact h518
      have h619 : Function.update e5 19 (.bytes kEntry.secIKA0) 19 = .bytes kEntry.secIKA0 :=
        Function.update_self 19 _ _
      refine accFin_step_x25519 hO hC hInst ctx hFuel1 hSt 19 19 11 (by decide) (by decide) _ _ _ _
        h6B.h0 h616 h619 h6B.h11 (fun _ hHdr hk1 _ => ⟨hk1, hHdr.2.1⟩)
        (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) _ ?_
      intro dh2 hDh2 _
      let e8 := Function.update (Function.update (Function.update e5 19 (.bytes kEntry.secIKA0))
          19 (.bytes dh2)) 15 (.bool true)
      have h8B : AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr e8 :=
        (h6B.upd (r := 19) (v := .bytes dh2) (le_of_ble rfl)).upd (r := 15) (v := .bool true) (le_of_ble rfl)
      have h816 : e8 16 = .bytes (List.replicate 32 0) := by
        dsimp only [e8]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h616
      have h817 : e8 17 = .bytes bEntry.spkSk := by
        dsimp only [e8]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h617
      have h818 : e8 18 = .bytes dh1 := by
        dsimp only [e8]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h618
      have h819 : e8 19 = .bytes dh2 := by
        dsimp only [e8]; rw [Function.update_of_ne (by decide), Function.update_self]
      refine accFin_step_x25519 hO hC hInst ctx hFuel1 hSt 20 17 11 (by decide) (by decide) _ _ _ _
        h8B.h0 h816 h817 h8B.h11 (fun _ hHdr _ hb1 => ⟨hb1, hHdr.2.1⟩)
        (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) _ ?_
      intro dh3 hDh3 _
      let e10 := Function.update (Function.update e8 20 (.bytes dh3)) 15 (.bool true)
      have h10B : AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr e10 :=
        (h8B.upd (r := 20) (v := .bytes dh3) (le_of_ble rfl)).upd (r := 15) (v := .bool true) (le_of_ble rfl)
      have h1016 : e10 16 = .bytes (List.replicate 32 0) := by
        dsimp only [e10]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h816
      have h1018 : e10 18 = .bytes dh1 := by
        dsimp only [e10]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h818
      have h1019 : e10 19 = .bytes dh2 := by
        dsimp only [e10]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h819
      have h1020 : e10 20 = .bytes dh3 := by
        dsimp only [e10]; rw [Function.update_of_ne (by decide), Function.update_self]
      have hDh4Step : EvalOk oracleSem p fuel
          (.ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
            .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
            (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22])) e10
          (if isOpk then do
              let dh4 ← emitPrim (.x25519 ((oEntry?.map (·.opkSk)).getD []) hdr.ekAPk)
              pure (dh4 != List.replicate 32 0, some dh4)
            else pure (true, none))
          (fun p4 e11 c11 =>
            AccFinBaseRegs vs isOpk k j thirdVal kEntry bEntry oEntry? hdr e11 ∧
            e11 15 = .bool p4.1 ∧ e11 18 = .bytes dh1 ∧ e11 19 = .bytes dh2 ∧ e11 20 = .bytes dh3 ∧
            e11 21 = optToFVal FVal.bytes p4.2 ∧
            (EmitShort emitPrim → ∀ d4, p4.2 = some d4 → d4.length ≤ 2 ^ 14) ∧ c11.q ≤ 1 ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
              (∀ oe, oEntry? = some oe → oe.opkSk.length ≤ maxB) →
              c11.steps ≤ primUnitStep cS maxB + 14 ∧ c11.bulk ≤ primUnitBulk cB maxB + 34 ∧
              c11.heap ≤ primUnitHeap cH maxB + 16)) := by
        cases isOpk with
        | false =>
          have hB : ∃ e11 c11, evalPureBlock (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]) e10 = some (e11, c11) ∧
              e11 = Function.update (Function.update (Function.update e10 15 (.bool true)) 22 .unit) 21 (.tagged 0 .unit) ∧
              c11.steps ≤ 6 ∧ c11.bulk = 0 ∧ c11.q = 0 ∧ c11.heap ≤ 8 := by
            refine ⟨_, _, by
              simp only [evalPureBlock, seqList, FunVM.Syntax.evalPureAtom, Function.update_self]; rfl,
              rfl, le_of_ble rfl, rfl, rfl, le_of_ble rfl⟩
          rcases hB with ⟨e11, c11, hEq, rfl, hs, hb, hq, hh⟩
          refine EvalOk.ifTrue_false h10B.h1 (EvalOk.of_evalPureBlock hEq ?_)
          have h11B := ((h10B.upd (r := 15) (v := .bool true) (le_of_ble rfl)).upd
            (r := 22) (v := .unit) (le_of_ble rfl)).upd (r := 21) (v := .tagged 0 .unit) (le_of_ble rfl)
          exact ⟨h11B,
            by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self],
            by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h1018,
            by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h1019,
            by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h1020,
            by rw [Function.update_self]; rfl,
            (fun _ _ h => by cases h),
            by rw [fcost_add_q, hq]; exact le_of_ble rfl,
            fun _ _ _ _ =>
              ⟨by rw [fcost_add_steps]; exact le_add_left_of_le (Nat.le_trans (Nat.add_le_add_left hs 1) (le_of_ble rfl)),
               by rw [fcost_add_bulk, hb]; exact Nat.zero_le _,
               by rw [fcost_add_heap, Nat.zero_add]; exact le_add_left_of_le (Nat.le_trans hh (le_of_ble rfl))⟩⟩
        | true =>
          rcases hSidInfo.1 rfl with ⟨o, oe, rfl, _, rfl, _⟩
          simp only [Option.map_some, Option.getD_some, ite_true]
          refine EvalOk.ifTrue_true h10B.h1 ?_
          have hP : ∃ ea ca, evalPurePrefix 1 (seqList [.getField 21 8 3,
              .call 22 (cryptoBaseId + idPrimX25519) [21, 11], .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22]) e10 {} =
              some (.seq (.call 22 (cryptoBaseId + idPrimX25519) [21, 11])
                (seqList [.bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22]), ea, ca) ∧
              ea = Function.update e10 21 (.bytes oe.opkSk) ∧
              ca.steps ≤ 2 ∧ ca.bulk = 0 ∧ ca.q = 0 ∧ ca.heap ≤ 2 := by
            refine ⟨_, _, by
              simp only [evalPurePrefix, evalPureBlock, seqList, FunVM.Syntax.evalPureAtom,
                h10B.h8, opkOptToFVal, opkEntryToFVal, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]; rfl,
              rfl, le_of_ble rfl, rfl, rfl, le_of_ble rfl⟩
          rcases hP with ⟨ea, ca, haEq, rfl, hsa, hba, hqa, hha⟩
          refine EvalOk.peel_prefix haEq ?_
          have haB := h10B.upd (r := 21) (v := .bytes oe.opkSk) (le_of_ble rfl)
          have ha16 : Function.update e10 21 (.bytes oe.opkSk) 16 = .bytes (List.replicate 32 0) := by
            rw [Function.update_of_ne (by decide)]; exact h1016
          have ha18 : Function.update e10 21 (.bytes oe.opkSk) 18 = .bytes dh1 := by
            rw [Function.update_of_ne (by decide)]; exact h1018
          have ha19 : Function.update e10 21 (.bytes oe.opkSk) 19 = .bytes dh2 := by
            rw [Function.update_of_ne (by decide)]; exact h1019
          have ha20 : Function.update e10 21 (.bytes oe.opkSk) 20 = .bytes dh3 := by
            rw [Function.update_of_ne (by decide)]; exact h1020
          have ha21 : Function.update e10 21 (.bytes oe.opkSk) 21 = .bytes oe.opkSk :=
            Function.update_self 21 _ _
          have hD4 := eval_call_x25519 hO hC hInst (fuel := fuel) hFuel1 22 21 11
            (Function.update e10 21 (.bytes oe.opkSk)) oe.opkSk hdr.ekAPk ha21 haB.h11
          refine (EvalOk.seq
            (post2 := fun _ _ _ p4 e11 c11 =>
              (AccFinBaseRegs vs true k j o.val kEntry bEntry (some oe) hdr e11 ∧
              e11 15 = .bool p4.1 ∧ e11 18 = .bytes dh1 ∧ e11 19 = .bytes dh2 ∧
              e11 20 = .bytes dh3 ∧ e11 21 = optToFVal FVal.bytes p4.2 ∧
              c11.steps ≤ 8 ∧ c11.bulk ≤ 34 ∧ c11.q = 0 ∧ c11.heap ≤ 12) ∧
              (EmitShort emitPrim → ∀ d4, p4.2 = some d4 → d4.length ≤ 2 ^ 14))
            hD4 ?_).conseq rfl ?_
          · intro dh4 eb cb hb
            rcases hb with ⟨rfl, hSup4, _, _⟩
            let eb' := Function.update (Function.update e10 21 (.bytes oe.opkSk)) 22 (.bytes dh4)
            have hebB := haB.upd (r := 22) (v := .bytes dh4) (le_of_ble rfl)
            have hB2 : ∃ e11 c11, evalPureBlock (seqList [.bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22]) eb' = some (e11, c11) ∧
                e11 = Function.update (Function.update (Function.update eb' 15 (.bool (decide (dh4 = List.replicate 32 0))))
                  15 (.bool !(decide (dh4 = List.replicate 32 0)))) 21 (.tagged 1 (.bytes dh4)) ∧
                c11.steps ≤ 8 ∧ c11.bulk ≤ 34 ∧ c11.q = 0 ∧ c11.heap ≤ 12 := by
              refine ⟨_, _, by
                simp only [eb', evalPureBlock, seqList, FunVM.Syntax.evalPureAtom,
                  Function.update_self, Function.update_of_ne (by decide : (16 : Nat) ≠ 22),
                  Function.update_of_ne (by decide : (22 : Nat) ≠ 15), ha16]; rfl,
                rfl, le_of_ble rfl, ?_, rfl, le_of_ble rfl⟩
              rw [fcost_add_bulk, fcost_add_bulk, List.length_replicate, Nat.add_zero, Nat.add_zero]
              exact Nat.le_trans (Nat.min_le_right _ _) (le_of_ble rfl)
            rcases hB2 with ⟨e11, c11, hEq, rfl, hsc, hbc, hqc, hhc⟩
            refine EvalOk.of_evalPureBlock hEq ⟨⟨((hebB.upd (r := 15) (le_of_ble rfl)).upd (r := 15) (le_of_ble rfl)).upd (r := 21) (le_of_ble rfl),
              by rw [Function.update_of_ne (by decide), Function.update_self, FVal.bool.injEq, decide_eq_beq]; rfl,
              by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                     Function.update_of_ne (by decide)]; dsimp only [eb']; rw [Function.update_of_ne (by decide)]; exact ha18,
              by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                     Function.update_of_ne (by decide)]; dsimp only [eb']; rw [Function.update_of_ne (by decide)]; exact ha19,
              by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                     Function.update_of_ne (by decide)]; dsimp only [eb']; rw [Function.update_of_ne (by decide)]; exact ha20,
              by rw [Function.update_self]; rfl,
              hsc, hbc, hqc, hhc⟩,
              fun hSh d4 hd4 => by rcases Option.some.inj hd4 with rfl; exact shortAns_x25519_len (hSh _ _ hSup4)⟩
          · intro p4 e11 c11 h
            rcases h with ⟨_, _, cb, cc, ⟨_, _, hqb, hcb⟩, ⟨⟨h11B, r15, r18, r19, r20, r21, hsc, hbc, hqc, hhc⟩, hd4⟩, rfl⟩
            refine ⟨h11B, r15, r18, r19, r20, r21, hd4,
              by rw [fcost_add_q, fcost_add_q, fcost_add_q, hqa, hqc, Nat.zero_add, Nat.zero_add, Nat.add_zero]; exact hqb,
              fun _ hInv hHdr ho => ?_⟩
            obtain ⟨hsb, hbb, hhb⟩ := hcb hInv.maxBGe (ho oe rfl) hHdr.2.1
            exact ⟨by rw [fcost_add_steps, fcost_add_steps, fcost_add_steps]
                      refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hsa (Nat.add_le_add hsb hsc)) 1) ?_
                      rw [Nat.add_comm 1, Nat.add_comm 2, Nat.add_assoc (primUnitStep cS _), Nat.add_assoc (primUnitStep cS _)]
                      exact Nat.add_le_add_left (le_of_ble rfl) _,
              by rw [fcost_add_bulk, fcost_add_bulk, fcost_add_bulk, hba, Nat.zero_add, Nat.zero_add]
                 exact Nat.add_le_add hbb hbc,
              by rw [fcost_add_heap, fcost_add_heap, fcost_add_heap, Nat.zero_add]
                 refine Nat.le_trans (Nat.add_le_add hha (Nat.add_le_add hhb hhc)) ?_
                 rw [Nat.add_comm 2, Nat.add_assoc (primUnitHeap cH _)]
                 exact Nat.add_le_add_left (le_of_ble rfl) _⟩
      refine (EvalOk.seq (post2 := fun _ _ _ => AccFinP ctx 1 601 300 880) hDh4Step ?_).conseq rfl ?_
      · intro p4 e11 c11 h11
        rcases h11 with ⟨h11B, r15, r18, r19, r20, r21, hd4, _, _⟩
        rcases p4 with ⟨ok4, dh4?⟩
        cases ok4 with
        | false =>
          exact ifTrue_false_af r15 (le_of_ble rfl)
            (eval_mkRespNone_af ctx hSt (le_of_ble rfl) (le_of_ble rfl) e11 h11B.h0)
        | true =>
          have hFuelDh4 : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 7 ≤ fuel :=
            Nat.le_trans (Nat.add_le_add_left (le_of_ble rfl) _) hFuel
          exact ifTrue_true_af r15 (le_of_ble rfl)
            ((eval_accFinPostDh4 hO hC hAvl hInst hRev hFP hSP hFPa hMC hER hFuelDh4
              vs hSt isOpk k j thirdVal sid kEntry bEntry oEntry? hdr hSidInfo hRespFresh dh1 dh2 dh3 dh4?
              hDh1 hDh2 hDh3 hd4 e11
              h11B.h0 h11B.h1 h11B.h3 h11B.h4 h11B.h5 h11B.h6 h11B.h7 h11B.h8
              h11B.h10 h11B.h11 h11B.h12 h11B.h13 h11B.h14 r18 r19 r20 r21).conseq rfl
              fun _ _ _ h => AccFinP.ofAccFinPost h)
      · intro res e' c h
        rcases h with ⟨_, _, c11a, c11b, ⟨_, _, _, _, _, _, _, hq11a, hc11a⟩, h11b, rfl⟩
        exact AccFinP.add_prim_const (dS := 14) (dB := 34) (dH := 16) hq11a
          (fun hSh hInv hHdr _ _ ho => hc11a hSh hInv hHdr ho)
          h11b rfl (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
  · intro res e' c h
    rcases h with ⟨_, _, c2a, c2b, ⟨_, _, hq2a, hc2a⟩, h2b, rfl⟩
    exact AccFinP.add_prim_const (dS := 0) (dB := 0) (dH := 0) hq2a
      (fun _ hInv hHdr _ _ _ => hc2a hInv.maxBGe hHdr.2.1)
      h2b rfl (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)

end EvalAcceptFinish

/-! ## 3. `simulateQ (primBaseImpl P)` Coupling for `acceptFinishSpec` -/

/-- Post-header-check target computation matching `pqxdhKeyIndImplPrim true` + `recordAcceptKemGenericPrim`. -/
@[expose] def acceptFinishTargetPrim {S : Setup} (isOpk : Bool) (k : Fin S.N_id)
    (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (hst : KeyIndShCrState S) :
    OracleComp PrimBaseSpec (KeyIndResponse × KeyIndShCrState S) := do
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
  let accInp : AcceptKeysInput := {
    ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk,
    spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
    opkBSk? := if isOpk then oEntry?.map (·.opkSk) else none,
    pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
    trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ ← acceptKeysPrim accInp | pure (.noneResp, hst)
  let some ss ← primQ (.kemDecaps bEntry.pqspkSk hdr.kemCt) | pure (.noneResp, hst)
  let dh1 ← primQ (.x25519 bEntry.spkSk hdr.ikAPk)
  let dh2 ← primQ (.x25519 kEntry.secIKA0 hdr.ekAPk)
  let dh3 ← primQ (.x25519 bEntry.spkSk hdr.ekAPk)
  let dh4? ← match (if isOpk then oEntry?.map (·.opkSk) else none) with
    | some oSk => some <$> primQ (.x25519 oSk hdr.ekAPk)
    | none => pure none
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKey, roCache') ← evalHkdfOrRoPrim true hst.base.roCache secrets
  let st1 : KeyIndState S := { hst.base with
    opkEntries := if isOpk then hst.base.opkEntries.map fun (idx, e) =>
        if idx == (k.val, j.val, thirdVal) then (idx, { e with consumed := true }) else (idx, e)
      else hst.base.opkEntries,
    usedRecvOPK := if isOpk then (k.val, j.val, thirdVal) :: hst.base.usedRecvOPK else hst.base.usedRecvOPK,
    usedRecvNoOPK := if isOpk then hst.base.usedRecvNoOPK else (k.val, j.val, thirdVal) :: hst.base.usedRecvNoOPK,
    seenKyberBaseKeys := usedTriples', roCache := roCache' }
  let senderHonest := (← findHonestPrincipalPrim S hst.base.principals hdr.ikAPk).isSome
  let ((), st2) ← (recordKeyIndRespPrim S (mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest drKey drKey)).run st1
  let resp ← match ← findHonestPrincipalPrim S hst.base.principals hdr.ikAPk with
    | some _ => pure .acceptFreshResp
    | none => pure (.drKeyResp drKey)
  (recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr resp).run { hst with base := st2 }

private theorem simulateQ_primQ_hkdfDerive96 (P : Primitives) (bs : Bytes) :
    simulateQ (α := primSpec.Range (.hkdfDerive96 bs)) (primBaseImpl P) (primQ (.hkdfDerive96 bs)) =
      pure (P.hkdfDerive96 bs) := by
  simp [primQ, primBaseImpl, SignalPqxdh.primImpl, simulateQ_query]

private theorem simulateQ_keyIndPartnerPrim_det {S : Setup} (P : Primitives)
    (s : SignalPqxdh.KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    ∃ b : Bool, simulateQ (primBaseImpl P) (keyIndPartnerPrim s r) = pure b := by
  rw [← ShcrPartnerRoHelpers.simulateQ_sessionPartnerSpec_ir]
  dsimp only [ShcrPartnerRoHelpers.sessionPartnerSpec]
  by_cases h1 : (!((PartnerFields.ofInit s).ekA == (PartnerFields.ofResp r).ekA)) = true; · simp [h1]
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases h2 : (!((PartnerFields.ofInit s).pqspkB == (PartnerFields.ofResp r).pqspkB)) = true; · simp [h2]
  simp only [h2, Bool.false_eq_true, ite_false]
  by_cases h3 : (!((PartnerFields.ofInit s).kemCt == (PartnerFields.ofResp r).kemCt)) = true; · simp [h3]
  simp only [h3, Bool.false_eq_true, ite_false]
  by_cases h4 : (!((PartnerFields.ofInit s).opkB?.isSome == (PartnerFields.ofResp r).opkB?.isSome)) = true; · simp [h4]
  simp only [h4, Bool.false_eq_true, ite_false, simulateQ_bind, ShcrKoskHelpers.simulateQ_pow8EqSpec, pure_bind]
  by_cases h5 : (!(P.pow8 (PartnerFields.ofInit s).ikA == P.pow8 (PartnerFields.ofResp r).ikA)) = true; · simp [h5]
  simp only [h5, Bool.false_eq_true, ite_false, simulateQ_bind, ShcrKoskHelpers.simulateQ_pow8EqSpec, pure_bind]
  by_cases h6 : (!(P.pow8 (PartnerFields.ofInit s).ikB == P.pow8 (PartnerFields.ofResp r).ikB)) = true; · simp [h6]
  simp only [h6, Bool.false_eq_true, ite_false, simulateQ_bind, ShcrKoskHelpers.simulateQ_pow8EqSpec, pure_bind]
  by_cases h7 : (!(P.pow8 (PartnerFields.ofInit s).spkB == P.pow8 (PartnerFields.ofResp r).spkB)) = true; · simp [h7]
  simp only [h7, Bool.false_eq_true, ite_false]
  cases (PartnerFields.ofInit s).opkB? <;> cases (PartnerFields.ofResp r).opkB? <;>
    simp only [ShcrKoskHelpers.simulateQ_pow8EqSpec, simulateQ_pure] <;> exact ⟨_, rfl⟩

private theorem simulateQ_findMPrim_det {α : Type} (P : Primitives)
    {p : α → OracleComp PrimBaseSpec Bool}
    (hp : ∀ x, ∃ b : Bool, simulateQ (primBaseImpl P) (p x) = pure b) :
    ∀ xs : List α, ∃ r?, simulateQ (primBaseImpl P) (findMPrim p xs) = pure r?
  | [] => ⟨none, rfl⟩
  | x :: xs => by
    simp only [findMPrim, simulateQ_bind]
    rcases hp x with ⟨b, hb⟩
    rw [hb, pure_bind]
    cases b with
    | true => exact ⟨some x, rfl⟩
    | false => exact simulateQ_findMPrim_det P hp xs

private theorem findMPrim_stripProv {S : Setup} (P : Primitives)
    (sessions : List (SignalPqxdh.KeyIndInitiatorEntry S)) (r : KeyIndRespEntry S) (N : Nat) :
    simulateQ (primBaseImpl P) (findMPrim (fun s => keyIndPartnerPrim s r) ((sessions.map stripProv).take N)) =
    Option.map stripProv <$> simulateQ (primBaseImpl P) (findMPrim (fun s => keyIndPartnerPrim s r) (sessions.take N)) := by
  rw [← List.map_take]
  induction (sessions.take N) with
  | nil => simp [findMPrim]
  | cons s rest ih =>
    simp only [List.map_cons, findMPrim, simulateQ_bind, ShcrInitEval.keyIndPartnerPrim_stripProv, map_bind]
    rcases simulateQ_keyIndPartnerPrim_det P s r with ⟨b, hb⟩
    rw [hb, pure_bind, pure_bind]
    cases b with
    | true => simp
    | false => simpa only [Bool.false_eq_true, ite_false] using ih

private theorem recordKeyIndRespPrim_run {S : Setup} (r : KeyIndRespEntry S) (st : KeyIndState S) :
    (recordKeyIndRespPrim S r).run st =
      (findMPrim (fun s => keyIndPartnerPrim s r) (st.sessions.take S.N_dh) >>= fun found =>
       (match found with | some s => pure s.drKeyRand | none => embedUnif sampleDRKey96) >>= fun drKeyRand =>
       pure ((), { st with respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions })) := by
  dsimp only [recordKeyIndRespPrim, StateT.run, StateT.bind, StateT.pure, StateT.set, StateT.lift,
    get, set, getThe, MonadState.get, MonadState.set, MonadStateOf.get, MonadStateOf.set,
    StateT.get, liftM, monadLift, MonadLift.monadLift, Bind.bind, Pure.pure]
  simp only [PFunctor.FreeM.bind, PFunctor.FreeM.bind_assoc]
  congr 1; funext found
  cases found <;> simp [StateT.pure, StateT.bind, StateT.set, StateT.lift,
    PFunctor.FreeM.bind]

private theorem evalDistEq_acceptFinish_postRo {S : Setup} (P : Primitives)
    (vs : ShcrVMState S) (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (ss : Bytes) (dk : DRKey) (roCache' : List (Bytes × DRKey))
    (hPLen : hst.base.principals.length ≤ S.N_dh)
    (hSLen : hst.base.sessions.length ≤ S.N_dh)
    (hSpkFind : hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = some ((k.val, j.val), bEntry))
    (hKD : P.kemDecaps bEntry.pqspkSk hdr.kemCt = some ss) :
    let st1 : KeyIndState S := { hst.base with
      opkEntries := if isOpk then hst.base.opkEntries.map fun (idx, e) =>
          if idx == (k.val, j.val, thirdVal) then (idx, { e with consumed := true }) else (idx, e)
        else hst.base.opkEntries,
      usedRecvOPK := if isOpk then (k.val, j.val, thirdVal) :: hst.base.usedRecvOPK else hst.base.usedRecvOPK,
      usedRecvNoOPK := if isOpk then hst.base.usedRecvNoOPK else (k.val, j.val, thirdVal) :: hst.base.usedRecvNoOPK,
      seenKyberBaseKeys := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: hst.base.seenKyberBaseKeys,
      roCache := roCache' }
    EvalDistEq
      (simulateQ (primBaseImpl P) (accFinPostRoComp primQueryOp vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dk roCache'))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P) (do
        let senderHonest := (← findHonestPrincipalPrim S hst.base.principals hdr.ikAPk).isSome
        let ((), st2) ← (recordKeyIndRespPrim S (mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk)).run st1
        let resp ← match ← findHonestPrincipalPrim S hst.base.principals hdr.ikAPk with
          | some _ => pure .acceptFreshResp
          | none => pure (.drKeyResp dk)
        (recordAcceptKemGenericPrim KeyIndState.spkBundles isNoneKeyIndResp k j hdr resp).run { hst with base := st2 })) := by
  intro st1
  rcases vs with ⟨vhst, roTree, chosenPk, paused?, chalSs, chalCt⟩
  dsimp only at hEq; subst hEq
  have hPeer : simulateQ (primBaseImpl P) (findHonestPrincipalPrim S hst.base.principals hdr.ikAPk) =
      pure (hst.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk) := by
    rw [← simulateQ_findHonestPrincipalPrim P S hst.base.principals hdr.ikAPk hPLen, simulateQ_findHonestPrinSpec]
  dsimp only [accFinPostRoComp]
  simp only [stripProvHst, simulateQ_bind, simulateQ_pure, simulateQ_findHonestPrinSpec, hPeer,
    recordKeyIndRespPrim_run, pure_bind, map_bind, bind_assoc]
  let peer? := hst.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk
  let rBase := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr peer?.isSome dk dk
  have hFindP : simulateQ (primBaseImpl P)
      (findPartnerSpec primQueryOp PartnerFields.ofInit (hst.base.sessions.map stripProv) (.ofResp rBase)) =
      Option.map stripProv <$> simulateQ (primBaseImpl P)
        (findMPrim (fun s => keyIndPartnerPrim s rBase) (hst.base.sessions.take S.N_dh)) := by
    rw [simulateQ_findPartnerSpec_init P (hst.base.sessions.map stripProv) rBase (by simpa using hSLen),
      findMPrim_stripProv]
  rcases simulateQ_findMPrim_det P (fun s => simulateQ_keyIndPartnerPrim_det P s rBase)
      (hst.base.sessions.take S.N_dh) with ⟨f?, hf?⟩
  rw [show findPartnerSpec primQueryOp PartnerFields.ofInit (List.map stripProv hst.base.sessions) (.ofResp (mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr peer?.isSome dk dk)) =
      findPartnerSpec primQueryOp PartnerFields.ofInit (hst.base.sessions.map stripProv) (.ofResp rBase) from rfl]
  rw [hFindP, hf?, map_pure, pure_bind, pure_bind]
  have hRespEq : (match peer? with | some _ => KeyIndResponse.acceptFreshResp | none => .drKeyResp dk) =
      if peer?.isSome then .acceptFreshResp else .drKeyResp dk := by cases peer? <;> rfl
  have hNotNone : isNoneKeyIndResp (if peer?.isSome then KeyIndResponse.acceptFreshResp else .drKeyResp dk) = false := by
    cases peer? <;> rfl
  have hOpkFun : (fun e : (Nat × Nat × Nat) × OpkEntry =>
      if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e) =
      (fun (idx, e) => if idx == (k.val, j.val, thirdVal) then (idx, { e with consumed := true }) else (idx, e)) := by
    funext ⟨idx, e⟩; rfl
  cases f? with
  | some s =>
    cases hP : (hst.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk) <;>
      (simp only [Option.map_some, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false,
        simulateQ_bind, simulateQ_pure, recordAcceptKemGenericPrim, StateT.run, 
        
        isNoneKeyIndResp, hSpkFind, simulateQ_primQ_kemDecaps, hKD,
        pure_bind, map_pure, Prod.map, id, stripProvHst, mkAcceptBase, stripProv, st1, hOpkFun]; rfl)
  | none =>
    cases hP : (hst.base.principals.find? fun e => P.pow8 hdr.ikAPk == P.pow8 e.2.ikAPk) <;>
      (simp only [st1, Option.map_none, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false,
        simulateQ_bind, simulateQ_pure, simulateQ_primBaseImpl_embedUnif, recordAcceptKemGenericPrim,
        StateT.run, 
        isNoneKeyIndResp, hSpkFind,
        simulateQ_primQ_kemDecaps, hKD, pure_bind, map_pure];
       refine EvalDistEq.bind (evalDistEq_simulateQ_sampleDRKey96VM P) (fun dkR => ?_);
       simp only [Prod.map, id, stripProvHst, mkAcceptBase, 
         hOpkFun]; rfl)

private theorem simulateQ_acceptKeysPrim (P : Primitives) (inp : AcceptKeysInput) :
    simulateQ (primBaseImpl P) (acceptKeysPrim inp) =
      pure (if inp.trustedPeer && inp.replayOk && (inp.hdr.ikAPk.length == 32) &&
          (inp.hdr.ekAPk.length == 32) && P.isCanonical inp.hdr.ekAPk &&
          (P.x25519 inp.spkBSk inp.hdr.ikAPk != List.replicate 32 0) &&
          (P.x25519 inp.ikBSk inp.hdr.ekAPk != List.replicate 32 0) &&
          (P.x25519 inp.spkBSk inp.hdr.ekAPk != List.replicate 32 0) then
        match inp.hdr.opkId?, inp.opkBSk? with
        | none, none =>
          match P.kemDecaps inp.pqspkBSk inp.hdr.kemCt with
          | some ss => some (P.hkdfDerive96 (buildSecrets (P.x25519 inp.spkBSk inp.hdr.ikAPk)
              (P.x25519 inp.ikBSk inp.hdr.ekAPk) (P.x25519 inp.spkBSk inp.hdr.ekAPk) none ss))
          | none => none
        | some _, some oSk =>
          let dh4 := P.x25519 oSk inp.hdr.ekAPk
          if dh4 != List.replicate 32 0 then
            match P.kemDecaps inp.pqspkBSk inp.hdr.kemCt with
            | some ss => some (P.hkdfDerive96 (buildSecrets (P.x25519 inp.spkBSk inp.hdr.ikAPk)
                (P.x25519 inp.ikBSk inp.hdr.ekAPk) (P.x25519 inp.spkBSk inp.hdr.ekAPk) (some dh4) ss))
            | none => none
          else none
        | _, _ => none
      else none) := by
  dsimp only [acceptKeysPrim]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_primQ_isCanonical, simulateQ_primQ_x25519,
    simulateQ_primQ_kemDecaps, pure_bind]
  rw [simulateQ_primQ_hkdfDerive96, pure_bind]
  congr 1
  simp only [bne]
  cases inp.trustedPeer <;> cases inp.replayOk <;> cases (inp.hdr.ikAPk.length == 32) <;>
    cases (inp.hdr.ekAPk.length == 32) <;> cases P.isCanonical inp.hdr.ekAPk <;>
    simp [guard, Option.bind]
  cases h1 : (P.x25519 inp.spkBSk inp.hdr.ikAPk == List.replicate 32 0) <;>
    cases h2 : (P.x25519 inp.ikBSk inp.hdr.ekAPk == List.replicate 32 0) <;>
    cases h3 : (P.x25519 inp.spkBSk inp.hdr.ekAPk == List.replicate 32 0) <;>
    simp [beq_iff_eq] at h1 h2 h3 ⊢
  all_goals simp [h1, h2, h3]
  cases inp.hdr.opkId? <;> cases inp.opkBSk? <;>
    simp [dhOptNonZero, bne]
  · cases P.kemDecaps inp.pqspkBSk inp.hdr.kemCt <;> simp []
  · rename_i oSk
    cases h4 : (P.x25519 oSk inp.hdr.ekAPk == List.replicate 32 0) <;>
      cases P.kemDecaps inp.pqspkBSk inp.hdr.kemCt <;>
      simp [beq_iff_eq] at h4 <;> simp [h4]

theorem evalDistEq_acceptFinishSpec {S : Setup} (P : Primitives) {mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (hst : KeyIndShCrState S) (hEq : vs.hst = stripProvHst hst)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (hSpkFind : hst.base.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = some ((k.val, j.val), bEntry))
    (hReplay : (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ hst.base.seenKyberBaseKeys)
    (hHdrLen : hdr.ikAPk.length = 32 ∧ hdr.ekAPk.length = 32)
    (hOpkMatch : (isOpk = true → oEntry?.isSome = true ∧ hdr.opkId?.isSome = true) ∧
                 (isOpk = false → oEntry? = none ∧ hdr.opkId? = none)) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (acceptFinishSpec primQueryOp vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr))
      (Prod.map id stripProvHst <$> simulateQ (primBaseImpl P)
        (acceptFinishTargetPrim isOpk k j thirdVal sid kEntry bEntry oEntry? hdr hst)) := by
  have hPLen : hst.base.principals.length ≤ S.N_dh := by rw [← show vs.hst.base.principals = hst.base.principals by rw [hEq]; rfl]; exact hSt.prin_len_le_N_dh
  have hSLen : hst.base.sessions.length ≤ S.N_dh := by
    have := hSt.sess_len_le_N_dh; rw [hEq] at this; simpa [stripProvHst] using this
  have hSeenEq : hst.base.seenKyberBaseKeys.contains (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) = false := by
    rw [List.contains_eq_mem, decide_eq_false_iff_not]; exact hReplay
  rcases vs with ⟨vhst, roTree, chosenPk, paused?, chalSs, chalCt⟩
  dsimp only at hEq; subst hEq
  dsimp only [acceptFinishSpec, acceptFinishTargetPrim, checkAndMarkKyberBaseKeySeen]
  rw [simulateQ_bind, simulateQ_primQueryOp_isCanonical, pure_bind]
  rw [simulateQ_bind, simulateQ_acceptKeysPrim, pure_bind]
  simp only [hSeenEq, hHdrLen.1, hHdrLen.2, beq_self_eq_true, Bool.true_and]
  cases hC : P.isCanonical hdr.ekAPk with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and, bne]
    rw [simulateQ_bind, simulateQ_primQueryOp_x25519, pure_bind]
    cases hD1 : (P.x25519 bEntry.spkSk hdr.ikAPk == List.replicate 32 0) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
      rw [simulateQ_bind, simulateQ_primQueryOp_x25519, pure_bind]
      cases hD2 : (P.x25519 kEntry.secIKA0 hdr.ekAPk == List.replicate 32 0) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
        rw [simulateQ_bind, simulateQ_primQueryOp_x25519, pure_bind]
        cases hD3 : (P.x25519 bEntry.spkSk hdr.ekAPk == List.replicate 32 0) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
          cases hIsOpk : isOpk with
          | false =>
            rcases hOpkMatch.2 hIsOpk with ⟨rfl, hHI⟩
            simp only [hHI, Bool.false_eq_true, ite_false]
            rw [simulateQ_bind, simulateQ_pure, pure_bind]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            rw [simulateQ_bind, simulateQ_primQueryOp_kemDecaps, pure_bind]
            cases hKD : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
            | none => simp
            | some ss =>
              dsimp only
              rw [simulateQ_bind, simulateQ_bind, simulateQ_primQ_kemDecaps, hKD, pure_bind]
              rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
              rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
              rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
              rw [simulateQ_bind, simulateQ_pure, pure_bind]
              rw [simulateQ_bind, map_bind]
              refine EvalDistEq.bind (evalDistEq_evalRoSpec P hst.base.roCache _) (fun ro => by
                rcases ro with ⟨dk, roCache'⟩
                exact evalDistEq_acceptFinish_postRo P ⟨stripProvHst hst, roTree, chosenPk, paused?, chalSs, chalCt⟩ hst rfl
                  false k j thirdVal sid kEntry bEntry none hdr ss dk roCache' hPLen hSLen hSpkFind hKD)
          | true =>
            rcases hOpkMatch.1 hIsOpk with ⟨hO, hH⟩
            cases hOE : oEntry? with
            | none => simp [hOE] at hO
            | some oe =>
              cases hHI : hdr.opkId? with
              | none => simp [hHI] at hH
              | some oid =>
                simp only [ite_true, Option.map_some, Option.getD_some]
                rw [simulateQ_bind, simulateQ_bind, simulateQ_primQueryOp_x25519, pure_bind, simulateQ_pure, pure_bind]
                by_cases hD4 : (P.x25519 oe.opkSk hdr.ekAPk == List.replicate 32 0) = true
                · simp [beq_iff_eq.mp hD4]
                · simp only [hD4, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
                  rw [simulateQ_bind, simulateQ_primQueryOp_kemDecaps, pure_bind]
                  cases hKD : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                  | none => simp
                  | some ss =>
                    dsimp only
                    rw [simulateQ_bind, simulateQ_bind, simulateQ_primQ_kemDecaps, hKD, pure_bind]
                    rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
                    rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
                    rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
                    rw [simulateQ_bind, simulateQ_map, simulateQ_primQ_x25519, map_pure, pure_bind]
                    rw [simulateQ_bind, map_bind]
                    refine EvalDistEq.bind (evalDistEq_evalRoSpec P hst.base.roCache _) (fun ro => by
                      rcases ro with ⟨dk, roCache'⟩
                      exact evalDistEq_acceptFinish_postRo P ⟨stripProvHst hst, roTree, chosenPk, paused?, chalSs, chalCt⟩ hst rfl
                        true k j thirdVal sid kEntry bEntry (some oe) hdr ss dk roCache' hPLen hSLen hSpkFind hKD)

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptFinishEval
