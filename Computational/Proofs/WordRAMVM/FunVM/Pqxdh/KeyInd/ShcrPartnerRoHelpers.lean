/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# SH-CR `FunVM` Partner, RO AVL, Collision Extraction Helpers, and `ShcrVMStructInv`

Provides:
1. `ShcrVMStructInv` (the `maxB`-free structural subset of `ShcrVMInv`) together with
   `ShcrVMInv.toStruct`, `ShcrVMStructInv.exists_inv`, and unconditional capacity bounds
   (`prin_len_le_N_dh`, `spk_len_le_N_dh`, `opk_len_le_N_dh`, `sess_len_le_N_dh`,
   `resp_len_le_N_sess_tot`, `roHeight_le`, `mono`).
2. `PartnerFields` + `HasPartnerFields`, `sessionPartnerSpec` + `eval_sessionPartnerFn` (fn 46),
   and `findPartnerSpec` + `eval_findPartnerFn` (fn 47).
3. `evalRoSpec` + `eval_evalRoFn` (fn 52) backed by `FunVM.Lib.Avl.{eval_call_avlGet,eval_call_avlInsert}`
   with `O(t.height)` cost and full AVL/sync invariant preservation.
4. `extractCollidingSpec` + `eval_extractCollidingFn` (fn 53) looping at most `min qMax cands.length` times.
5. `simulateQ (primBaseImpl P)` / `EvalDistEq` coupling lemmas for all four helpers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
  SessionId KeyIndInitiatorEntry KeyIndRespEntry PrimQuery primSpec Primitives PrimBaseSpec
  primBaseImpl)
open _root_.SignalPqxdh.Security (findMPrim keyIndPartnerPrim evalHkdfOrRoPrim embedUnif)
open _root_.SignalPqxdh.Security.RoKem (RecvKemRecord isWinningKemShCrCtPrim extractCollidingKemCtPrim)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FFunc FProg FEnv FCost
  OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns avlGetId avlInsertId
  avlGetStepConst avlGetHeapConst avlInsertStepConst avlInsertHeapConst avlBulkConst
  eval_call_avlGet eval_call_avlInsert)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled
  cryptoInstalled_primFn primQueryArgs primOverhead primAnsToFVal primQueryOp optToFVal drKeyToFVal
  pow8EqSpec sampleDRKey96VM sampleDRKey96Cost idPow8Eq idSampleDRKey96 idPrimKemDecaps)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (
  avlBaseId cryptoBaseId idSessionPartner idFindPartner idEvalRo idExtractColliding
  sessionPartnerFn findPartnerFn evalRoFn extractCollidingFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (
  EvalOk evalPureBlock evalPurePrefix PrimCostBounded ShcrVMState ShcrVMInv
  initSessToFVal respSessToFVal bundleBytesLe evalDistEq_simulateQ_sampleDRKey96VM
  fuel_succ_of_add_le nat_lin_add nat_lin_mono nat_const_add_lin nat_lin_add_const)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (
  fcost_add_steps fcost_add_bulk fcost_add_q fcost_add_heap EmitShort
  primUnitStep primUnitBulk primUnitHeap primCap_kemDecaps_le
  crypto_get_sampleDRKey96 eval_primFn_ok eval_sampleDRKey96_ok eval_call_pow8Eq
  simulateQ_primQueryOp_kemDecaps simulateQ_primQ_pow8 simulateQ_primQ_kemDecaps
  simulateQ_primBaseImpl_embedUnif simulateQ_pow8EqSpec simulateQ_findMPrim)

/-! ## 1. `ShcrVMStructInv` (`maxB`-free structural invariant) -/

/-- `maxB`-free structural subset of `ShcrVMInv`, preserved unconditionally (without `EmitShort`)
so equivalence and query-budget theorems require no `ShortAnsAt` assumption. -/
structure ShcrVMStructInv (S : Setup) (mOn mOff : Nat) (vs : ShcrVMState S) : Prop where
  roWf : vs.roTree.wf
  roSync : ∀ k, vs.roTree.lookup k =
    (vs.hst.base.roCache.find? (fun p => p.1 == k)).map (fun p => drKeyToFVal p.2)
  roSize : vs.roTree.size ≤ mOff + mOn
  roAllDRKey : vs.roTree.AllKV (fun _ v =>
    ∃ dk, v = drKeyToFVal dk ∧
      dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)
  oneKey : ∀ p ∈ vs.hst.base.principals,
    p.2.secIKAsign = p.2.secIKA0 ∧ p.2.ikSignPk = p.2.ikAPk
  prinKeys : (vs.hst.base.principals.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.hst.base.principals, p.1 < S.N_id
  spkKeys : (vs.hst.base.spkBundles.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.hst.base.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  opkKeys : (vs.hst.base.opkEntries.map Prod.fst).Nodup ∧
    ∀ p ∈ vs.hst.base.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk
  sessKeys : (vs.hst.base.sessions.map fun x => x.sid).Nodup ∧
    ∀ s ∈ vs.hst.base.sessions, match s.sid with
      | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False
  respKeys : (vs.hst.base.respSessions.map fun x => x.sid).Nodup ∧
    ∀ r ∈ vs.hst.base.respSessions, match r.sid with
      | .recvOPK _ _ _ | .recvNoOPK _ _ _ => True | _ => False
  prinLen : vs.hst.base.principals.length ≤ mOn
  spkLen : vs.hst.base.spkBundles.length ≤ mOn
  opkLen : vs.hst.base.opkEntries.length ≤ mOn
  sessLen : vs.hst.base.sessions.length ≤ mOn
  respLen : vs.hst.base.respSessions.length ≤ mOn
  usedOpkLen : vs.hst.base.usedRecvOPK.length ≤ mOn
  usedNoLen : vs.hst.base.usedRecvNoOPK.length ≤ mOn
  seenLen : vs.hst.base.seenKyberBaseKeys.length ≤ mOn
  advLen : vs.hst.base.advKeys.length ≤ mOn
  recvLen : vs.hst.recvKemRecs.length ≤ mOn
  sendLe : vs.hst.sendCount ≤ mOn
  usedOpkKeys : ∀ t ∈ vs.hst.base.usedRecvOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk
  usedNoKeys : ∀ t ∈ vs.hst.base.usedRecvNoOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk
  seenKeys : ∀ t ∈ vs.hst.base.seenKyberBaseKeys, t.1 < S.N_id
  pausedStruct : ∀ p, vs.paused? = some p →
    p.2.2.1 < S.N_id ∧ p.2.2.2.secIKAsign = p.2.2.2.secIKA0 ∧ p.2.2.2.ikSignPk = p.2.2.2.ikAPk

theorem ShcrVMInv.toStruct {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (h : ShcrVMInv S mOn mOff maxB vs) : ShcrVMStructInv S mOn mOff vs :=
  ⟨h.roWf, h.roSync, h.roSize, h.roAllKV.mono fun _ _ hkv => hkv.2, h.oneKey,
   h.prinKeys, h.spkKeys, h.opkKeys, h.sessKeys, h.respKeys,
   h.prinLen, h.spkLen, h.opkLen, h.sessLen, h.respLen, h.usedOpkLen, h.usedNoLen,
   h.seenLen, h.advLen, h.recvLen, h.sendLe, h.usedOpkKeys, h.usedNoKeys, h.seenKeys,
   fun p hp => let ⟨_, hId, _, _, h1, h2⟩ := h.pausedOk p hp; ⟨hId, h1, h2⟩⟩

theorem ShcrVMStructInv.mono {S : Setup} {mOn mOn' mOff mOff' : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') :
    ShcrVMStructInv S mOn' mOff' vs :=
  ⟨h.roWf, h.roSync, Nat.le_trans h.roSize (Nat.add_le_add hOff hOn), h.roAllDRKey, h.oneKey,
   h.prinKeys, h.spkKeys, h.opkKeys, h.sessKeys, h.respKeys,
   Nat.le_trans h.prinLen hOn, Nat.le_trans h.spkLen hOn, Nat.le_trans h.opkLen hOn,
   Nat.le_trans h.sessLen hOn, Nat.le_trans h.respLen hOn, Nat.le_trans h.usedOpkLen hOn,
   Nat.le_trans h.usedNoLen hOn, Nat.le_trans h.seenLen hOn, Nat.le_trans h.advLen hOn,
   Nat.le_trans h.recvLen hOn, Nat.le_trans h.sendLe hOn,
   h.usedOpkKeys, h.usedNoKeys, h.seenKeys, h.pausedStruct⟩

private def maxList : List Nat → Nat | [] => 0 | x :: xs => max x (maxList xs)
private theorem le_maxList {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ maxList xs
  | _ :: _, .head _ => Nat.le_max_left _ _ | _ :: _, .tail _ hm => Nat.le_trans (le_maxList hm) (Nat.le_max_right _ _)
private def listMax {α : Type} (f : α → Nat) : List α → Nat | [] => 0 | x :: xs => max (f x) (listMax f xs)
private theorem le_listMax {α : Type} {f : α → Nat} {x : α} : ∀ {xs : List α}, x ∈ xs → f x ≤ listMax f xs
  | _ :: _, .head _ => Nat.le_max_left _ _ | _ :: _, .tail _ hm => Nat.le_trans (le_listMax hm) (Nat.le_max_right _ _)
private def avlMaxKeyLen : AvlTree → Nat
  | .empty => 0 | .node k _ _ l r => max k.length (max (avlMaxKeyLen l) (avlMaxKeyLen r))
private theorem avlAllKV_keyLen_le : ∀ (t : AvlTree) {B : Nat}, avlMaxKeyLen t ≤ B → t.AllKV (fun k _ => k.length ≤ B)
  | .empty, _, _ => trivial
  | .node _ _ _ l r, _, hB => ⟨Nat.le_trans (Nat.le_max_left _ _) hB,
      avlAllKV_keyLen_le l (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hB),
      avlAllKV_keyLen_le r (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB)⟩
private theorem avlAllKV_and {P Q : List UInt8 → FVal → Prop} :
    ∀ {t : AvlTree}, t.AllKV P → t.AllKV Q → t.AllKV (fun k v => P k v ∧ Q k v)
  | .empty, _, _ => trivial
  | .node _ _ _ _ _, ⟨hp, hpl, hpr⟩, ⟨hq, hql, hqr⟩ => ⟨⟨hp, hq⟩, avlAllKV_and hpl hql, avlAllKV_and hpr hqr⟩
private def drKeyMaxLen (k : DRKey) : Nat := maxList [k.rootKey.length, k.chainKey.length, k.pqrKey.length]
private def optBytesLen (ob : Option Bytes) : Nat := match ob with | none => 0 | some bs => bs.length
private def initSessMaxLen {S : Setup} (s : KeyIndInitiatorEntry S) : Nat :=
  maxList [s.peerIkPk.length, s.peerSpkPk.length, optBytesLen s.peerOpkPk?, s.peerPqspkPk.length,
    s.hdr.ikAPk.length, s.hdr.ekAPk.length, s.hdr.kemCt.length, drKeyMaxLen s.drKeyReal, drKeyMaxLen s.drKeyRand]
private def respSessMaxLen {S : Setup} (r : KeyIndRespEntry S) : Nat :=
  maxList [r.respIkPk.length, r.spkPk.length, optBytesLen r.opkPk?, r.pqspkPk.length,
    r.hdr.ikAPk.length, r.hdr.ekAPk.length, r.hdr.kemCt.length, drKeyMaxLen r.drKeyReal, drKeyMaxLen r.drKeyRand]
private def bundleMaxLen (b : PreKeyBundleInput) : Nat :=
  maxList [b.ikB.length, b.spkB.length, b.spkSig.length,
    match b.opkB? with | none => 0 | some q => q.2.length, b.pqspkB.length, b.pqspkSig.length]
private def pausedMaxLen {S : Setup} (p? : Option (SessionId S × PreKeyBundleInput × Nat × PrincipalEntry)) : Nat :=
  match p? with | none => 0 | some p => maxList [bundleMaxLen p.2.1, p.2.2.2.secIKA0.length, p.2.2.2.ikAPk.length]

theorem ShcrVMStructInv.exists_inv {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : ∃ maxB, ShcrVMInv S mOn mOff maxB vs := by
  let B := maxList [2 ^ 17, avlMaxKeyLen vs.roTree,
    listMax (fun p => maxList [p.2.secIKA0.length, p.2.ikAPk.length]) vs.hst.base.principals,
    listMax (fun p => maxList [p.2.spkSk.length, p.2.spkPk.length, p.2.pqspkSk.length, p.2.pqspkPk.length]) vs.hst.base.spkBundles,
    listMax (fun p => maxList [p.2.opkSk.length, p.2.opkPk.length]) vs.hst.base.opkEntries,
    listMax initSessMaxLen vs.hst.base.sessions, listMax respSessMaxLen vs.hst.base.respSessions,
    listMax (fun t => t.2.2.2.length) vs.hst.base.seenKyberBaseKeys, listMax (fun p => p.1.length) vs.hst.base.advKeys,
    listMax (fun r => r.kemCt.length) vs.hst.recvKemRecs,
    maxList [vs.hst.targetPk.length, vs.hst.targetSk.length, vs.chosenPk.length, vs.chalSs.length, vs.chalCt.length],
    pausedMaxLen vs.paused?]
  have hL : ∀ x xs, x ∈ xs → x ≤ maxList xs := fun _ _ hx => le_maxList hx
  have hB0 : 2 ^ 17 ≤ B := le_maxList (by simp)
  have hB1 : avlMaxKeyLen vs.roTree ≤ B := le_maxList (by simp)
  have hB2 : listMax (fun p => maxList [p.2.secIKA0.length, p.2.ikAPk.length]) vs.hst.base.principals ≤ B := le_maxList (by simp)
  have hB3 : listMax (fun p => maxList [p.2.spkSk.length, p.2.spkPk.length, p.2.pqspkSk.length, p.2.pqspkPk.length]) vs.hst.base.spkBundles ≤ B := le_maxList (by simp)
  have hB4 : listMax (fun p => maxList [p.2.opkSk.length, p.2.opkPk.length]) vs.hst.base.opkEntries ≤ B := le_maxList (by simp)
  have hB5 : listMax initSessMaxLen vs.hst.base.sessions ≤ B := le_maxList (by simp)
  have hB6 : listMax respSessMaxLen vs.hst.base.respSessions ≤ B := le_maxList (by simp)
  have hB7 : listMax (fun t => t.2.2.2.length) vs.hst.base.seenKyberBaseKeys ≤ B := le_maxList (by simp)
  have hB8 : listMax (fun p => p.1.length) vs.hst.base.advKeys ≤ B := le_maxList (by simp)
  have hB9 : listMax (fun r => r.kemCt.length) vs.hst.recvKemRecs ≤ B := le_maxList (by simp)
  have hB10 : maxList [vs.hst.targetPk.length, vs.hst.targetSk.length, vs.chosenPk.length, vs.chalSs.length, vs.chalCt.length] ≤ B := le_maxList (by simp)
  have hB11 : pausedMaxLen vs.paused? ≤ B := le_maxList (by simp)
  refine ⟨B, ⟨hB0, h.roWf, h.roSync, h.roSize, avlAllKV_and (avlAllKV_keyLen_le vs.roTree hB1) h.roAllDRKey,
    h.oneKey, h.prinKeys, h.spkKeys, h.opkKeys, h.sessKeys, h.respKeys,
    h.prinLen, h.spkLen, h.opkLen, h.sessLen, h.respLen, h.usedOpkLen, h.usedNoLen,
    h.seenLen, h.advLen, h.recvLen, h.sendLe, ?_, ?_, ?_, ?_, ?_, h.usedOpkKeys, h.usedNoKeys,
    h.seenKeys, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    have hP := Nat.le_trans (le_listMax hp) hB2
    exact ⟨Nat.le_trans (hL _ _ (by simp)) hP, Nat.le_trans (hL _ _ (by simp)) hP⟩
  · intro p hp
    have hP := Nat.le_trans (le_listMax hp) hB3
    exact ⟨Nat.le_trans (hL _ _ (by simp)) hP, Nat.le_trans (hL _ _ (by simp)) hP,
           Nat.le_trans (hL _ _ (by simp)) hP, Nat.le_trans (hL _ _ (by simp)) hP⟩
  · intro p hp
    have hP := Nat.le_trans (le_listMax hp) hB4
    exact ⟨Nat.le_trans (hL _ _ (by simp)) hP, Nat.le_trans (hL _ _ (by simp)) hP⟩
  · intro s hs
    have hS : initSessMaxLen s ≤ B := Nat.le_trans (le_listMax hs) hB5
    have hDrR : drKeyMaxLen s.drKeyReal ≤ B := Nat.le_trans (hL _ _ (by simp [])) hS
    have hDrD : drKeyMaxLen s.drKeyRand ≤ B := Nat.le_trans (hL _ _ (by simp [])) hS
    have hOpt : ∀ pk, s.peerOpkPk? = some pk → pk.length ≤ B := fun pk hpk =>
      Nat.le_trans (by have hM : optBytesLen s.peerOpkPk? ≤ initSessMaxLen s := hL _ _ (by simp []); simpa [optBytesLen, hpk] using hM) hS
    exact ⟨Nat.le_trans (hL _ _ (by simp [])) hS, Nat.le_trans (hL _ _ (by simp [])) hS, hOpt,
      Nat.le_trans (hL _ _ (by simp [])) hS, Nat.le_trans (hL _ _ (by simp [])) hS,
      Nat.le_trans (hL _ _ (by simp [])) hS, Nat.le_trans (hL _ _ (by simp [])) hS,
      Nat.le_trans (hL _ _ (by simp [])) hDrR, Nat.le_trans (hL _ _ (by simp [])) hDrR,
      Nat.le_trans (hL _ _ (by simp [])) hDrR, Nat.le_trans (hL _ _ (by simp [])) hDrD,
      Nat.le_trans (hL _ _ (by simp [])) hDrD, Nat.le_trans (hL _ _ (by simp [])) hDrD⟩
  · intro r hr
    have hR : respSessMaxLen r ≤ B := Nat.le_trans (le_listMax hr) hB6
    have hDrR : drKeyMaxLen r.drKeyReal ≤ B := Nat.le_trans (hL _ _ (by simp [])) hR
    have hDrD : drKeyMaxLen r.drKeyRand ≤ B := Nat.le_trans (hL _ _ (by simp [])) hR
    have hOpt : ∀ pk, r.opkPk? = some pk → pk.length ≤ B := fun pk hpk =>
      Nat.le_trans (by have hM : optBytesLen r.opkPk? ≤ respSessMaxLen r := hL _ _ (by simp []); simpa [optBytesLen, hpk] using hM) hR
    exact ⟨Nat.le_trans (hL _ _ (by simp [])) hR, Nat.le_trans (hL _ _ (by simp [])) hR, hOpt,
      Nat.le_trans (hL _ _ (by simp [])) hR, Nat.le_trans (hL _ _ (by simp [])) hR,
      Nat.le_trans (hL _ _ (by simp [])) hR, Nat.le_trans (hL _ _ (by simp [])) hR,
      Nat.le_trans (hL _ _ (by simp [])) hDrR, Nat.le_trans (hL _ _ (by simp [])) hDrR,
      Nat.le_trans (hL _ _ (by simp [])) hDrR, Nat.le_trans (hL _ _ (by simp [])) hDrD,
      Nat.le_trans (hL _ _ (by simp [])) hDrD, Nat.le_trans (hL _ _ (by simp [])) hDrD⟩
  · intro t ht; exact Nat.le_trans (le_listMax (f := fun t => t.2.2.2.length) ht) hB7
  · intro p hp; exact Nat.le_trans (le_listMax (f := fun p => p.1.length) hp) hB8
  · intro r hr; exact Nat.le_trans (le_listMax (f := fun r => r.kemCt.length) hr) hB9
  · exact ⟨Nat.le_trans (hL _ _ (by simp)) hB10, Nat.le_trans (hL _ _ (by simp)) hB10,
      Nat.le_trans (hL _ _ (by simp)) hB10, Nat.le_trans (hL _ _ (by simp)) hB10,
      Nat.le_trans (hL _ _ (by simp)) hB10⟩
  · intro p hp
    have hP : maxList [bundleMaxLen p.2.1, p.2.2.2.secIKA0.length, p.2.2.2.ikAPk.length] ≤ B := by
      simpa [pausedMaxLen, hp] using hB11
    have hBun : bundleMaxLen p.2.1 ≤ B := Nat.le_trans (hL _ _ (by simp)) hP
    obtain ⟨hId, h1, h2⟩ := h.pausedStruct p hp
    refine ⟨⟨Nat.le_trans (hL _ _ (by simp [])) hBun,
      Nat.le_trans (hL _ _ (by simp [])) hBun,
      Nat.le_trans (hL _ _ (by simp [])) hBun,
      fun q hq => Nat.le_trans (by
        have hM : (match p.2.1.opkB? with | none => 0 | some q => q.2.length) ≤ bundleMaxLen p.2.1 :=
          hL _ _ (by simp [])
        simpa [hq] using hM) hBun,
      Nat.le_trans (hL _ _ (by simp [])) hBun,
      Nat.le_trans (hL _ _ (by simp [])) hBun⟩,
      hId, Nat.le_trans (hL _ _ (by simp)) hP, Nat.le_trans (hL _ _ (by simp)) hP, h1, h2⟩

theorem ShcrVMStructInv.prin_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : vs.hst.base.principals.length ≤ S.N_dh :=
  let ⟨_, hI⟩ := h.exists_inv; hI.prin_len_le_N_dh
theorem ShcrVMStructInv.spk_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : vs.hst.base.spkBundles.length ≤ S.N_dh :=
  let ⟨_, hI⟩ := h.exists_inv; hI.spk_len_le_N_dh
theorem ShcrVMStructInv.opk_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : vs.hst.base.opkEntries.length ≤ S.N_dh :=
  let ⟨_, hI⟩ := h.exists_inv; hI.opk_len_le_N_dh
theorem ShcrVMStructInv.sess_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : vs.hst.base.sessions.length ≤ S.N_dh :=
  let ⟨_, hI⟩ := h.exists_inv; hI.sess_len_le_N_dh
theorem ShcrVMStructInv.resp_len_le_N_sess_tot {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : vs.hst.base.respSessions.length ≤ S.N_sess_tot :=
  let ⟨_, hI⟩ := h.exists_inv; hI.resp_len_le_N_sess_tot
theorem ShcrVMStructInv.roHeight_le {S : Setup} {mOn mOff : Nat} {vs : ShcrVMState S}
    (h : ShcrVMStructInv S mOn mOff vs) : vs.roTree.height ≤ 2 * Nat.log2 (mOff + mOn + 1) + 1 :=
  let ⟨_, hI⟩ := h.exists_inv; hI.roHeight_le

/-! ## 2. `PartnerFields`, `sessionPartnerFn` (46), and `findPartnerFn` (47) -/

/-- Shared 7-field projection of both initiator and responder session records used by
`sessionPartnerFn` (fields `1..7` of `initSessToFVal` and `respSessToFVal`). -/
structure PartnerFields where
  ikB : Bytes
  spkB : Bytes
  opkB? : Option Bytes
  pqspkB : Bytes
  ikA : Bytes
  ekA : Bytes
  kemCt : Bytes

@[expose] def PartnerFields.ofInit {S : Setup} (s : KeyIndInitiatorEntry S) : PartnerFields :=
  ⟨s.peerIkPk, s.peerSpkPk, s.peerOpkPk?, s.peerPqspkPk, s.hdr.ikAPk, s.hdr.ekAPk, s.hdr.kemCt⟩

@[expose] def PartnerFields.ofResp {S : Setup} (r : KeyIndRespEntry S) : PartnerFields :=
  ⟨r.respIkPk, r.spkPk, r.opkPk?, r.pqspkPk, r.hdr.ikAPk, r.hdr.ekAPk, r.hdr.kemCt⟩

@[expose] def PartnerFields.bytesLe (B : Nat) (f : PartnerFields) : Prop :=
  f.ikB.length ≤ B ∧ f.spkB.length ≤ B ∧
  (∀ pk, f.opkB? = some pk → pk.length ≤ B) ∧
  f.pqspkB.length ≤ B ∧ f.ikA.length ≤ B ∧ f.ekA.length ≤ B ∧ f.kemCt.length ≤ B

@[expose] def HasPartnerFields (v : FVal) (f : PartnerFields) : Prop :=
  ∃ fs : List FVal, v = .tuple fs ∧
    fs[1]? = some (.bytes f.ikB) ∧ fs[2]? = some (.bytes f.spkB) ∧
    fs[3]? = some (optToFVal FVal.bytes f.opkB?) ∧ fs[4]? = some (.bytes f.pqspkB) ∧
    fs[5]? = some (.bytes f.ikA) ∧ fs[6]? = some (.bytes f.ekA) ∧
    fs[7]? = some (.bytes f.kemCt)

theorem hasPartnerFields_init {S : Setup} (s : KeyIndInitiatorEntry S) :
    HasPartnerFields (initSessToFVal s) (PartnerFields.ofInit s) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hasPartnerFields_resp {S : Setup} (r : KeyIndRespEntry S) :
    HasPartnerFields (respSessToFVal r) (PartnerFields.ofResp r) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PartnerFields.ofInit_bytesLe {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (hInv : ShcrVMInv S mOn mOff maxB vs) {s : KeyIndInitiatorEntry S}
    (hs : s ∈ vs.hst.base.sessions) : (PartnerFields.ofInit s).bytesLe maxB := by
  have hb := hInv.sessBytes s hs
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩

theorem PartnerFields.ofResp_bytesLe {S : Setup} {mOn mOff maxB : Nat} {vs : ShcrVMState S}
    (hInv : ShcrVMInv S mOn mOff maxB vs) {r : KeyIndRespEntry S}
    (hr : r ∈ vs.hst.base.respSessions) : (PartnerFields.ofResp r).bytesLe maxB := by
  have hb := hInv.respBytes r hr
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩

section EvalOps
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-- Lift a deterministic `evalFStmt` evaluation into `EvalOk`. -/
theorem EvalOk.of_pure_evalFStmt {p : FProg} {fuel : Nat} {s : FStmt} {env e' : FEnv} {c' : FCost}
    {α : Type} {a : α} {post : α → FEnv → FCost → Prop}
    (hEval : evalFStmt oracleSem p fuel s env = pure (some (e', c')))
    (hp : post a e' c') : EvalOk oracleSem p fuel s env (pure a) post :=
  ⟨pure (a, e', c'), by simp, by simp [hp], by rw [hEval]; simp⟩

@[expose] def sessionPartnerSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (a b : PartnerFields) : OracleComp (unifSpec + W) Bool := do
  if !(a.ekA == b.ekA) then pure false
  else if !(a.pqspkB == b.pqspkB) then pure false
  else if !(a.kemCt == b.kemCt) then pure false
  else if !(a.opkB?.isSome == b.opkB?.isSome) then pure false
  else
    let eIkA ← pow8EqSpec emitPrim a.ikA b.ikA
    if !eIkA then pure false
    else
      let eIkB ← pow8EqSpec emitPrim a.ikB b.ikB
      if !eIkB then pure false
      else
        let eSpk ← pow8EqSpec emitPrim a.spkB b.spkB
        if !eSpk then pure false
        else match a.opkB?, b.opkB? with
          | some oa, some ob => pow8EqSpec emitPrim oa ob
          | _, _ => pure true

private def spOpkStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.constNat 9 1, .natOp 4 .eq 7 9,
    .ifTrue 4 (FunVM.Lib.Crypto.seqList [.getPay 2 5, .getPay 3 6, .call 0 (cryptoBaseId + idPow8Eq) [2, 3]])
      (.constBool 0 true)]

private def spSpkStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getField 2 0 2, .getField 3 1 2, .call 4 (cryptoBaseId + idPow8Eq) [2, 3],
    .ifTrue 4 spOpkStmt (.constBool 0 false)]

private def spIkBStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getField 2 0 1, .getField 3 1 1, .call 4 (cryptoBaseId + idPow8Eq) [2, 3],
    .ifTrue 4 spSpkStmt (.constBool 0 false)]

private def spPow8TailStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getField 2 0 5, .getField 3 1 5, .call 4 (cryptoBaseId + idPow8Eq) [2, 3],
    .ifTrue 4 spIkBStmt (.constBool 0 false)]

private def spTagStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getField 5 0 3, .getField 6 1 3, .getTag 7 5, .getTag 8 6,
    .natOp 4 .eq 7 8, .ifTrue 4 spPow8TailStmt (.constBool 0 false)]

private def spCtStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getField 2 0 7, .getField 3 1 7, .bytesEq 4 2 3,
    .ifTrue 4 spTagStmt (.constBool 0 false)]

private def spPqStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getField 2 0 4, .getField 3 1 4, .bytesEq 4 2 3,
    .ifTrue 4 spCtStmt (.constBool 0 false)]

private theorem nat_add_c_le {x y a k1 k2 k' : Nat} (hx : x ≤ k1) (hy : y ≤ a + k2)
    (hk : Nat.ble (k1 + k2) k' = true) : x + y ≤ a + k' :=
  Nat.le_trans (Nat.add_le_add hx hy)
    (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) a)

private theorem nat_const_add_le {k1 a b k2 k' : Nat} (ha : a ≤ b + k2) (hk : Nat.ble (k1 + k2) k' = true) :
    k1 + a ≤ b + k' :=
  Nat.le_trans (Nat.add_le_add_left ha k1)
    (by rw [Nat.add_left_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) b)

private theorem nat_c_add_le {x y a k1 k2 k' : Nat} (hx : x ≤ a + k1) (hy : y ≤ k2)
    (hk : Nat.ble (k1 + k2) k' = true) : x + y ≤ a + k' :=
  Nat.le_trans (Nat.add_le_add hx hy)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) a)

private theorem nat_mul_pair_add {x y p1 p2 U k1 k2 k' : Nat}
    (hx : x ≤ p1 * U + k1) (hy : y ≤ p2 * U + k2) (hk : Nat.ble (k1 + k2) k' = true) :
    x + y ≤ (p1 + p2) * U + k' := by
  have h := Nat.add_le_add hx hy
  rw [Nat.add_assoc (p1 * U), Nat.add_left_comm k1 (p2 * U), ← Nat.add_assoc (p1 * U), ← Nat.add_mul] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) _)

private theorem nat_mul_pair_add_m {x y p1 q1 p2 q2 U M : Nat}
    (hx : x ≤ p1 * U + q1 * M) (hy : y ≤ p2 * U + q2 * M) :
    x + y ≤ (p1 + p2) * U + (q1 + q2) * M := by
  have h := Nat.add_le_add hx hy
  have hEq : (p1 * U + q1 * M) + (p2 * U + q2 * M) = (p1 + p2) * U + (q1 + q2) * M := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc (p1 * U), Nat.add_left_comm (q1 * M) (p2 * U),
      ← Nat.add_assoc (p1 * U)]
  exact hEq ▸ h

private theorem sp_false_cost {c : FCost} {p q K Us Ub Uh M : Nat}
    (hq : c.q = 0) (hs : c.steps ≤ 1) (hb : c.bulk = 0) (hh : c.heap ≤ 2)
    (hK : Nat.ble 2 K = true) :
    ({ steps := 1 } + c).q ≤ p ∧
    (({ steps := 1 } + c).steps ≤ p * Us + K ∧
     ({ steps := 1 } + c).bulk ≤ p * Ub + q * M ∧
     ({ steps := 1 } + c).heap ≤ p * Uh + K) := by
  simp only [fcost_add_q, fcost_add_steps, fcost_add_bulk, fcost_add_heap, hq, hb, Nat.zero_add]
  exact ⟨Nat.zero_le _,
    Nat.le_trans (Nat.add_le_add_left hs 1) (Nat.le_trans (Nat.le_of_ble_eq_true hK) (Nat.le_add_left _ _)),
    Nat.zero_le _,
    Nat.le_trans hh (Nat.le_trans (Nat.le_of_ble_eq_true hK) (Nat.le_add_left _ _))⟩

private theorem sp_seq_cost {cPre cA cB : FCost} {p q K2 K' Us Ub Uh M : Nat}
    (hsP : cPre.steps ≤ 3) (hbP : cPre.bulk = 0) (hhP : cPre.heap ≤ 4)
    (hsA : cA.steps ≤ 2 * Us + 4) (hbA : cA.bulk ≤ 2 * Ub + M) (hhA : cA.heap ≤ 2 * Uh)
    (hsB : cB.steps ≤ p * Us + K2) (hbB : cB.bulk ≤ p * Ub + q * M) (hhB : cB.heap ≤ p * Uh + K2)
    (hS : Nat.ble (3 + (4 + K2)) K' = true) (hH : Nat.ble (4 + K2) K' = true) :
    (cPre + (cA + cB)).steps ≤ (2 + p) * Us + K' ∧
    (cPre + (cA + cB)).bulk ≤ (2 + p) * Ub + (1 + q) * M ∧
    (cPre + (cA + cB)).heap ≤ (2 + p) * Uh + K' := by
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbP, Nat.zero_add]
  exact ⟨nat_add_c_le hsP (nat_mul_pair_add (k' := 4 + K2) hsA hsB (Nat.ble_self_eq_true _)) hS,
    nat_mul_pair_add_m (q1 := 1) (by simpa only [Nat.one_mul] using hbA) hbB,
    nat_add_c_le hhP (by rw [Nat.add_mul, Nat.add_assoc]; exact Nat.add_le_add hhA hhB) hH⟩

private theorem sp_prefix_false {s b h x K Us Ub Uh M : Nat}
    (hs : s ≤ K) (hb : b ≤ x) (hx : x ≤ 7 * M) (hh : h ≤ K)
    (hK : Nat.ble K 75 = true) :
    s ≤ 8 * Us + 75 ∧ b ≤ 8 * Ub + 7 * M ∧ h ≤ 8 * Uh + 75 :=
  ⟨Nat.le_trans hs (Nat.le_trans (Nat.le_of_ble_eq_true hK) (Nat.le_add_left _ _)),
   Nat.le_trans hb (Nat.le_trans hx (Nat.le_add_left _ _)),
   Nat.le_trans hh (Nat.le_trans (Nat.le_of_ble_eq_true hK) (Nat.le_add_left _ _))⟩

private theorem eval_spPow8Tail (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 2 ≤ fuel) {va vb : FVal} {a b : PartnerFields}
    (hA : HasPartnerFields va a) (hB : HasPartnerFields vb b)
    (hTagEq : a.opkB?.isSome = b.opkB?.isSome) (env : FEnv)
    (h0 : env 0 = va) (h1 : env 1 = vb)
    (h5 : env 5 = optToFVal FVal.bytes a.opkB?)
    (h6 : env 6 = optToFVal FVal.bytes b.opkB?)
    (h7 : env 7 = .nat (if a.opkB?.isSome then 1 else 0)) :
    EvalOk oracleSem p fuel spPow8TailStmt env
      (do
        let eIkA ← pow8EqSpec emitPrim a.ikA b.ikA
        if !eIkA then pure false
        else
          let eIkB ← pow8EqSpec emitPrim a.ikB b.ikB
          if !eIkB then pure false
          else
            let eSpk ← pow8EqSpec emitPrim a.spkB b.spkB
            if !eSpk then pure false
            else match a.opkB?, b.opkB? with
              | some oa, some ob => pow8EqSpec emitPrim oa ob
              | _, _ => pure true)
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 8 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          a.bytesLe maxB → b.bytesLe maxB →
          c.steps ≤ 8 * primUnitStep cS maxB + 45 ∧
          c.bulk ≤ 8 * primUnitBulk cB maxB + 4 * maxB ∧
          c.heap ≤ 8 * primUnitHeap cH maxB + 45)) := by
  rcases hA with ⟨fsA, rfl, hA1, hA2, _, _, hA5, _, _⟩
  rcases hB with ⟨fsB, rfl, hB1, hB2, _, _, hB5, _, _⟩
  have hFalse : ∀ (e : FEnv), EvalOk oracleSem p fuel (.constBool 0 false) e (pure false)
      (fun eq e' c => e' 0 = .bool eq ∧ c.q = 0 ∧ c.steps ≤ 1 ∧ c.bulk = 0 ∧ c.heap ≤ 2) := by
    intro e
    have hF : ∃ e' c', evalPureBlock (.constBool 0 false) e = some (e', c') ∧
        e' 0 = .bool false ∧ c'.steps ≤ 1 ∧ c'.bulk = 0 ∧ c'.q = 0 ∧ c'.heap ≤ 2 := by
      simp [evalPureBlock, FunVM.Syntax.evalPureAtom]
    rcases hF with ⟨e', c', hEq, h0', hs, hb, hq, hh⟩
    exact EvalOk.of_evalPureBlock hEq ⟨h0', hq, hs, hb, hh⟩
  have hPre1 : ∃ e1 c1, evalPurePrefix 2 spPow8TailStmt env {} =
      some (.seq (.call 4 (cryptoBaseId + idPow8Eq) [2, 3]) (.ifTrue 4 spIkBStmt (.constBool 0 false)), e1, c1) ∧
      e1 0 = .tuple fsA ∧ e1 1 = .tuple fsB ∧ e1 2 = .bytes a.ikA ∧ e1 3 = .bytes b.ikA ∧
      e1 5 = optToFVal FVal.bytes a.opkB? ∧ e1 6 = optToFVal FVal.bytes b.opkB? ∧
      e1 7 = .nat (if a.opkB?.isSome then 1 else 0) ∧
      c1.steps ≤ 3 ∧ c1.bulk = 0 ∧ c1.q = 0 ∧ c1.heap ≤ 4 := by
    simp [spPow8TailStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
      FunVM.Syntax.evalPureAtom, h0, h1, h5, h6, h7, hA5, hB5]; decide
  rcases hPre1 with ⟨e1, c1, h1Eq, h10, h11, h12, h13, h15, h16, h17, hs1, hb1, hq1, hh1⟩
  refine EvalOk.peel_prefix h1Eq ?_
  have hC1 := eval_call_pow8Eq hO hC hInst hFuel 4 2 3 e1 a.ikA b.ikA h12 h13
  refine (EvalOk.seq (comp2 := fun eIkA =>
      if !eIkA then pure false else do
        let eIkB ← pow8EqSpec emitPrim a.ikB b.ikB
        if !eIkB then pure false else do
          let eSpk ← pow8EqSpec emitPrim a.spkB b.spkB
          if !eSpk then pure false else match a.opkB?, b.opkB? with
            | some oa, some ob => pow8EqSpec emitPrim oa ob | _, _ => pure true)
    (post2 := fun _ _ _ eq e' c => e' 0 = .bool eq ∧ c.q ≤ 6 ∧
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → a.bytesLe maxB → b.bytesLe maxB →
        c.steps ≤ 6 * primUnitStep cS maxB + 35 ∧ c.bulk ≤ 6 * primUnitBulk cB maxB + 3 * maxB ∧
        c.heap ≤ 6 * primUnitHeap cH maxB + 35))
    hC1 (fun eIkA e2 c2 ⟨he2, _, _⟩ => ?_)).conseq rfl ?_
  · subst he2
    cases eIkA with
    | false =>
      exact EvalOk.ifTrue_false (by simp) ((hFalse _).conseq rfl fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
        ⟨h0', (sp_false_cost (p := 6) (q := 3) (K := 35) (Us := 0) (Ub := 0) (Uh := 0) (M := 0) hq hs hb hh (rfl)).1,
         fun _ _ _ _ => (sp_false_cost hq hs hb hh (rfl)).2⟩)
    | true =>
      refine EvalOk.ifTrue_true (by simp) ?_
      have hPre2 : ∃ e2' c2', evalPurePrefix 2 spIkBStmt (Function.update e1 4 (.bool true)) {} =
          some (.seq (.call 4 (cryptoBaseId + idPow8Eq) [2, 3]) (.ifTrue 4 spSpkStmt (.constBool 0 false)), e2', c2') ∧
          e2' 0 = .tuple fsA ∧ e2' 1 = .tuple fsB ∧ e2' 2 = .bytes a.ikB ∧ e2' 3 = .bytes b.ikB ∧
          e2' 5 = optToFVal FVal.bytes a.opkB? ∧ e2' 6 = optToFVal FVal.bytes b.opkB? ∧
          e2' 7 = .nat (if a.opkB?.isSome then 1 else 0) ∧
          c2'.steps ≤ 3 ∧ c2'.bulk = 0 ∧ c2'.q = 0 ∧ c2'.heap ≤ 4 := by
        simp [spIkBStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom,
          h10, h11, h15, h16, h17, hA1, hB1]; decide
      rcases hPre2 with ⟨e2', c2', h2Eq, h20, h21, h22, h23, h25, h26, h27, hs2, hb2, hq2, hh2⟩
      refine EvalOk.peel_prefix h2Eq ?_
      have hC2 := eval_call_pow8Eq hO hC hInst hFuel 4 2 3 e2' a.ikB b.ikB h22 h23
      refine (EvalOk.seq (comp2 := fun eIkB =>
          if !eIkB then pure false else do
            let eSpk ← pow8EqSpec emitPrim a.spkB b.spkB
            if !eSpk then pure false else match a.opkB?, b.opkB? with
              | some oa, some ob => pow8EqSpec emitPrim oa ob | _, _ => pure true)
        (post2 := fun _ _ _ eq e' c => e' 0 = .bool eq ∧ c.q ≤ 4 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → a.bytesLe maxB → b.bytesLe maxB →
            c.steps ≤ 4 * primUnitStep cS maxB + 24 ∧ c.bulk ≤ 4 * primUnitBulk cB maxB + 2 * maxB ∧
            c.heap ≤ 4 * primUnitHeap cH maxB + 24))
        hC2 (fun eIkB e3 c3 ⟨he3, _, _⟩ => ?_)).conseq rfl ?_
      · subst he3
        cases eIkB with
        | false =>
          exact EvalOk.ifTrue_false (by simp) ((hFalse _).conseq rfl fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
            ⟨h0', (sp_false_cost (p := 4) (q := 2) (K := 24) (Us := 0) (Ub := 0) (Uh := 0) (M := 0) hq hs hb hh (rfl)).1,
             fun _ _ _ _ => (sp_false_cost hq hs hb hh (rfl)).2⟩)
        | true =>
          refine EvalOk.ifTrue_true (by simp) ?_
          have hPre3 : ∃ e3' c3', evalPurePrefix 2 spSpkStmt (Function.update e2' 4 (.bool true)) {} =
              some (.seq (.call 4 (cryptoBaseId + idPow8Eq) [2, 3]) (.ifTrue 4 spOpkStmt (.constBool 0 false)), e3', c3') ∧
              e3' 2 = .bytes a.spkB ∧ e3' 3 = .bytes b.spkB ∧
              e3' 5 = optToFVal FVal.bytes a.opkB? ∧ e3' 6 = optToFVal FVal.bytes b.opkB? ∧
              e3' 7 = .nat (if a.opkB?.isSome then 1 else 0) ∧
              c3'.steps ≤ 3 ∧ c3'.bulk = 0 ∧ c3'.q = 0 ∧ c3'.heap ≤ 4 := by
            simp [spSpkStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom,
              h20, h21, h25, h26, h27, hA2, hB2]; decide
          rcases hPre3 with ⟨e3', c3', h3Eq, h32, h33, h35, h36, h37, hs3, hb3, hq3, hh3⟩
          refine EvalOk.peel_prefix h3Eq ?_
          have hC3 := eval_call_pow8Eq hO hC hInst hFuel 4 2 3 e3' a.spkB b.spkB h32 h33
          refine (EvalOk.seq (comp2 := fun eSpk =>
              if !eSpk then pure false else match a.opkB?, b.opkB? with
                | some oa, some ob => pow8EqSpec emitPrim oa ob | _, _ => pure true)
            (post2 := fun _ _ _ eq e' c => e' 0 = .bool eq ∧ c.q ≤ 2 ∧
              (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → a.bytesLe maxB → b.bytesLe maxB →
                c.steps ≤ 2 * primUnitStep cS maxB + 14 ∧ c.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
                c.heap ≤ 2 * primUnitHeap cH maxB + 14))
            hC3 (fun eSpk e4 c4 ⟨he4, _, _⟩ => ?_)).conseq rfl ?_
          · subst he4
            cases eSpk with
            | false =>
              exact EvalOk.ifTrue_false (by simp) ((hFalse _).conseq rfl fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
                ⟨h0', (sp_false_cost (p := 2) (q := 1) (K := 14) (Us := 0) (Ub := 0) (Uh := 0) (M := 0) hq hs hb hh (rfl)).1,
                 fun _ _ _ _ => by simpa only [Nat.one_mul] using (sp_false_cost (q := 1) hq hs hb hh (rfl)).2⟩)
            | true =>
              refine EvalOk.ifTrue_true (by simp) ?_
              cases haO : a.opkB? with
              | none =>
                have hNone : ∃ eN cN, evalPureBlock spOpkStmt (Function.update e3' 4 (.bool true)) = some (eN, cN) ∧
                    eN 0 = .bool true ∧ cN.steps ≤ 5 ∧ cN.bulk = 0 ∧ cN.q = 0 ∧ cN.heap ≤ 8 := by
                  simp [spOpkStmt, evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom,
                    FunVM.Syntax.FBinOp.eval, h37, haO]; decide
                rcases hNone with ⟨eN, cN, hNEq, hN0, hsN, hbN, hqN, hhN⟩
                exact EvalOk.of_evalPureBlock (a := true) hNEq ⟨hN0,
                  by simp only [fcost_add_q, hqN]; exact Nat.zero_le _,
                  fun _ _ _ _ => by
                    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbN, Nat.zero_add]
                    exact ⟨Nat.le_trans (Nat.add_le_add_left hsN 1) (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_add_left _ _)),
                      Nat.zero_le _,
                      Nat.le_trans hhN (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_add_left _ _))⟩⟩
              | some oa =>
                cases hbO : b.opkB? with
                | none => simp [haO, hbO] at hTagEq
                | some ob =>
                  have hPre4 : ∃ e4' c4', evalPurePrefix 2 spOpkStmt (Function.update e3' 4 (.bool true)) {} =
                      some (.ifTrue 4 (FunVM.Lib.Crypto.seqList [.getPay 2 5, .getPay 3 6,
                        .call 0 (cryptoBaseId + idPow8Eq) [2, 3]]) (.constBool 0 true), e4', c4') ∧
                      e4' 4 = .bool true ∧ e4' 5 = .tagged 1 (.bytes oa) ∧ e4' 6 = .tagged 1 (.bytes ob) ∧
                      c4'.steps ≤ 3 ∧ c4'.bulk = 0 ∧ c4'.q = 0 ∧ c4'.heap ≤ 6 := by
                    simp [spOpkStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom,
                      FunVM.Syntax.FBinOp.eval, h35, h36, h37, haO, hbO, optToFVal]; decide
                  rcases hPre4 with ⟨e4', c4', h4Eq, h44, h45, h46, hs4, hb4, hq4, hh4⟩
                  refine EvalOk.peel_prefix h4Eq (EvalOk.ifTrue_true h44 ?_)
                  have hPre5 : ∃ e5 c5, evalPurePrefix 2 (FunVM.Lib.Crypto.seqList [
                      .getPay 2 5, .getPay 3 6, .call 0 (cryptoBaseId + idPow8Eq) [2, 3]]) e4' {} =
                      some (.call 0 (cryptoBaseId + idPow8Eq) [2, 3], e5, c5) ∧
                      e5 2 = .bytes oa ∧ e5 3 = .bytes ob ∧
                      c5.steps ≤ 3 ∧ c5.bulk = 0 ∧ c5.q = 0 ∧ c5.heap ≤ 4 := by
                    simp [evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
                      FunVM.Syntax.evalPureAtom, h45, h46]; decide
                  rcases hPre5 with ⟨e5, c5, h5Eq, h52, h53, hs5, hb5, hq5, hh5⟩
                  refine EvalOk.peel_prefix h5Eq ((eval_call_pow8Eq hO hC hInst hFuel 0 2 3 e5 oa ob h52 h53).conseq rfl ?_)
                  intro eq e' c ⟨he', hq', hc'⟩
                  refine ⟨by rw [he']; simp, by simp only [fcost_add_q, hq4, hq5, Nat.zero_add]; exact hq', fun hSh hB haB hbB => ?_⟩
                  obtain ⟨hs, hb, hh⟩ := hc' hSh hB (haB.2.2.1 oa haO) (hbB.2.2.1 ob hbO)
                  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb4, hb5, Nat.zero_add]
                  exact ⟨nat_const_add_le (nat_add_c_le (k' := 11) hs4 (nat_const_add_le (k' := 8) (nat_add_c_le (k' := 7) hs5 hs (rfl)) (rfl)) (rfl)) (rfl),
                    hb,
                    nat_add_c_le hh4 (nat_add_c_le (k' := 4) hh5 (show c.heap ≤ 2 * primUnitHeap cH _ + 0 from hh) (rfl)) (rfl)⟩
          · intro eq e' c ⟨_, _, c3a, c3b, ⟨_, hq3a, hc3a⟩, ⟨h0', hq3b, hc3b⟩, hceq⟩
            subst hceq
            refine ⟨h0', by simp only [fcost_add_q, hq3, Nat.zero_add]; exact Nat.add_le_add hq3a hq3b, fun hSh hB haB hbB => ?_⟩
            obtain ⟨hsA, hbA, hhA⟩ := hc3a hSh hB haB.2.1 hbB.2.1
            obtain ⟨hsB, hbB', hhB⟩ := hc3b hSh hB haB hbB
            have hSub := sp_seq_cost (p := 2) (q := 1) (K' := 23) hs3 hb3 hh3 hsA hbA hhA hsB
              (by simpa only [Nat.one_mul] using hbB') hhB (rfl) (rfl)
            simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
            exact ⟨nat_const_add_le hSub.1 (rfl), hSub.2.1,
              Nat.le_trans hSub.2.2 (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)⟩
      · intro eq e' c ⟨_, _, c2a, c2b, ⟨_, hq2a, hc2a⟩, ⟨h0', hq2b, hc2b⟩, hceq⟩
        subst hceq
        refine ⟨h0', by simp only [fcost_add_q, hq2, Nat.zero_add]; exact Nat.add_le_add hq2a hq2b, fun hSh hB haB hbB => ?_⟩
        obtain ⟨hsA, hbA, hhA⟩ := hc2a hSh hB haB.1 hbB.1
        obtain ⟨hsB, hbB', hhB⟩ := hc2b hSh hB haB hbB
        have hSub := sp_seq_cost (p := 4) (q := 2) (K' := 34) hs2 hb2 hh2 hsA hbA hhA hsB hbB' hhB (rfl) (rfl)
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add]
        exact ⟨nat_const_add_le hSub.1 (rfl), hSub.2.1,
          Nat.le_trans hSub.2.2 (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)⟩
  · intro eq e' c ⟨_, _, c1a, c1b, ⟨_, hq1a, hc1a⟩, ⟨h0', hq1b, hc1b⟩, hceq⟩
    subst hceq
    refine ⟨h0', by simp only [fcost_add_q, hq1, Nat.zero_add]; exact Nat.add_le_add hq1a hq1b, fun hSh hB haB hbB => ?_⟩
    obtain ⟨hsA, hbA, hhA⟩ := hc1a hSh hB haB.2.2.2.2.1 hbB.2.2.2.2.1
    obtain ⟨hsB, hbB', hhB⟩ := hc1b hSh hB haB hbB
    exact sp_seq_cost (p := 6) (q := 3) (K' := 45) hs1 hb1 hh1 hsA hbA hhA hsB hbB' hhB (rfl) (rfl)

theorem eval_sessionPartnerFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {fuel : Nat} (hFuel : 2 ≤ fuel) {va vb : FVal} {a b : PartnerFields}
    (hA : HasPartnerFields va a) (hB : HasPartnerFields vb b) :
    EvalOk oracleSem p fuel sessionPartnerFn.body (mkCalleeEnv [va, vb])
      (sessionPartnerSpec emitPrim a b)
      (fun eq e' c =>
        e' 0 = .bool eq ∧ c.q ≤ 8 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          a.bytesLe maxB → b.bytesLe maxB →
          c.steps ≤ 8 * primUnitStep cS maxB + 75 ∧
          c.bulk ≤ 8 * primUnitBulk cB maxB + 7 * maxB ∧
          c.heap ≤ 8 * primUnitHeap cH maxB + 75)) := by
  rcases hA with ⟨fsA, rfl, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
  rcases hB with ⟨fsB, rfl, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩
  have hFalse : ∀ (e : FEnv), EvalOk oracleSem p fuel (.constBool 0 false) e (pure false)
      (fun eq e' c => e' 0 = .bool eq ∧ c.q = 0 ∧ c.steps ≤ 1 ∧ c.bulk = 0 ∧ c.heap ≤ 2) := by
    intro e
    have hF : ∃ e' c', evalPureBlock (.constBool 0 false) e = some (e', c') ∧
        e' 0 = .bool false ∧ c'.steps ≤ 1 ∧ c'.bulk = 0 ∧ c'.q = 0 ∧ c'.heap ≤ 2 := by
      simp [evalPureBlock, FunVM.Syntax.evalPureAtom]
    rcases hF with ⟨e', c', hEq, h0', hs, hb, hq, hh⟩
    exact EvalOk.of_evalPureBlock hEq ⟨h0', hq, hs, hb, hh⟩
  have hP1 : ∃ e1 c1, evalPurePrefix 3 sessionPartnerFn.body (mkCalleeEnv [.tuple fsA, .tuple fsB]) {} =
      some (.ifTrue 4 spPqStmt (.constBool 0 false), e1, c1) ∧
      e1 0 = .tuple fsA ∧ e1 1 = .tuple fsB ∧ e1 4 = .bool (a.ekA == b.ekA) ∧
      c1.steps ≤ 4 ∧ c1.bulk ≤ a.ekA.length ∧ c1.q = 0 ∧ c1.heap ≤ 6 := by
    simp [sessionPartnerFn, spPqStmt, spCtStmt, spTagStmt, spPow8TailStmt, spIkBStmt, spSpkStmt,
      spOpkStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom,
      mkCalleeEnv, hA6, hB6, fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
    have := Nat.min_le_left a.ekA.length b.ekA.length
    by_cases h : a.ekA = b.ekA <;> simp [h, beq_false_of_ne]
  rcases hP1 with ⟨e1, c1, h1Eq, h10, h11, h14, hs1, hb1, hq1, hh1⟩
  refine EvalOk.peel_prefix h1Eq ?_
  dsimp only [sessionPartnerSpec]
  cases hEk : (a.ekA == b.ekA) with
  | false =>
    rw [hEk] at h14
    exact EvalOk.ifTrue_false h14 ((hFalse _).conseq (by simp) fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
      ⟨h0', by simp only [fcost_add_q, hq1, hq]; exact Nat.zero_le _, fun _ _ haB _ => by
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb, Nat.zero_add, Nat.add_zero]
        exact sp_prefix_false (K := 8) (x := a.ekA.length)
          (Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left hs 1)) (Nat.le_of_ble_eq_true (rfl))) hb1
          (Nat.le_trans haB.2.2.2.2.2.1 (Nat.le_mul_of_pos_left _ (by decide)))
          (Nat.add_le_add hh1 hh) (rfl)⟩)
  | true =>
    rw [hEk] at h14
    refine EvalOk.ifTrue_true h14 ?_
    have hP2 : ∃ e2 c2, evalPurePrefix 3 spPqStmt e1 {} =
        some (.ifTrue 4 spCtStmt (.constBool 0 false), e2, c2) ∧
        e2 0 = .tuple fsA ∧ e2 1 = .tuple fsB ∧ e2 4 = .bool (a.pqspkB == b.pqspkB) ∧
        c2.steps ≤ 4 ∧ c2.bulk ≤ a.pqspkB.length ∧ c2.q = 0 ∧ c2.heap ≤ 6 := by
      simp [spPqStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
        FunVM.Syntax.evalPureAtom, h10, h11, hA4, hB4, fcost_add_steps, fcost_add_bulk,
        fcost_add_q, fcost_add_heap]
      have := Nat.min_le_left a.pqspkB.length b.pqspkB.length
      by_cases h : a.pqspkB = b.pqspkB <;> simp [h, beq_false_of_ne]
    rcases hP2 with ⟨e2, c2, h2Eq, h20, h21, h24, hs2, hb2, hq2, hh2⟩
    refine EvalOk.peel_prefix h2Eq ?_
    cases hPq : (a.pqspkB == b.pqspkB) with
    | false =>
      rw [hPq] at h24
      exact EvalOk.ifTrue_false h24 ((hFalse _).conseq (by simp) fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
        ⟨h0', by simp only [fcost_add_q, hq1, hq2, hq]; exact Nat.zero_le _, fun {maxB} _ _ haB _ => by
          simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb, Nat.zero_add, Nat.add_zero]
          have hB12 : c1.bulk + c2.bulk ≤ 2 * maxB := by
            rw [Nat.two_mul]; exact Nat.add_le_add (Nat.le_trans hb1 haB.2.2.2.2.2.1) (Nat.le_trans hb2 haB.2.2.2.1)
          exact sp_prefix_false (K := 14) (x := 2 * maxB)
            (Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hs2 (Nat.add_le_add_left hs 1)) 1))
              (Nat.le_of_ble_eq_true (rfl)))
            hB12 (Nat.mul_le_mul_right maxB (Nat.le_of_ble_eq_true (rfl)))
            (Nat.add_le_add hh1 (Nat.add_le_add hh2 hh)) (rfl)⟩)
    | true =>
      rw [hPq] at h24
      refine EvalOk.ifTrue_true h24 ?_
      have hP3 : ∃ e3 c3, evalPurePrefix 3 spCtStmt e2 {} =
          some (.ifTrue 4 spTagStmt (.constBool 0 false), e3, c3) ∧
          e3 0 = .tuple fsA ∧ e3 1 = .tuple fsB ∧ e3 4 = .bool (a.kemCt == b.kemCt) ∧
          c3.steps ≤ 4 ∧ c3.bulk ≤ a.kemCt.length ∧ c3.q = 0 ∧ c3.heap ≤ 6 := by
        simp [spCtStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
          FunVM.Syntax.evalPureAtom, h20, h21, hA7, hB7, fcost_add_steps, fcost_add_bulk,
          fcost_add_q, fcost_add_heap]
        have := Nat.min_le_left a.kemCt.length b.kemCt.length
        by_cases h : a.kemCt = b.kemCt <;> simp [h, beq_false_of_ne]
      rcases hP3 with ⟨e3, c3, h3Eq, h30, h31, h34, hs3, hb3, hq3, hh3⟩
      refine EvalOk.peel_prefix h3Eq ?_
      cases hCt : (a.kemCt == b.kemCt) with
      | false =>
        rw [hCt] at h34
        exact EvalOk.ifTrue_false h34 ((hFalse _).conseq (by simp) fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
          ⟨h0', by simp only [fcost_add_q, hq1, hq2, hq3, hq]; exact Nat.zero_le _, fun {maxB} _ _ haB _ => by
            simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb, Nat.zero_add, Nat.add_zero]
            have hB123 : c1.bulk + (c2.bulk + c3.bulk) ≤ 3 * maxB := by
              rw [show 3 * maxB = maxB + (maxB + maxB) by rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc]]
              exact Nat.add_le_add (Nat.le_trans hb1 haB.2.2.2.2.2.1)
                (Nat.add_le_add (Nat.le_trans hb2 haB.2.2.2.1) (Nat.le_trans hb3 haB.2.2.2.2.2.2))
            exact sp_prefix_false (K := 20) (x := 3 * maxB)
              (Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hs2
                (Nat.add_le_add_left (Nat.add_le_add hs3 (Nat.add_le_add_left hs 1)) 1)) 1))
                (Nat.le_of_ble_eq_true (rfl)))
              hB123 (Nat.mul_le_mul_right maxB (Nat.le_of_ble_eq_true (rfl)))
              (Nat.add_le_add hh1 (Nat.add_le_add hh2 (Nat.add_le_add hh3 hh))) (rfl)⟩)
      | true =>
        rw [hCt] at h34
        refine EvalOk.ifTrue_true h34 ?_
        have hP4 : ∃ e4 c4, evalPurePrefix 5 spTagStmt e3 {} =
            some (.ifTrue 4 spPow8TailStmt (.constBool 0 false), e4, c4) ∧
            e4 0 = .tuple fsA ∧ e4 1 = .tuple fsB ∧
            e4 4 = .bool (a.opkB?.isSome == b.opkB?.isSome) ∧
            e4 5 = optToFVal FVal.bytes a.opkB? ∧ e4 6 = optToFVal FVal.bytes b.opkB? ∧
            e4 7 = .nat (if a.opkB?.isSome then 1 else 0) ∧
            c4.steps ≤ 6 ∧ c4.bulk = 0 ∧ c4.q = 0 ∧ c4.heap ≤ 10 := by
          cases haO : a.opkB? <;> cases hbO : b.opkB? <;>
            (simp [spTagStmt, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
              FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, optToFVal,
              h30, h31, hA3, hB3, haO, hbO]; decide)
        rcases hP4 with ⟨e4, c4, h4Eq, h40, h41, h44, h45, h46, h47, hs4, hb4, hq4, hh4⟩
        refine EvalOk.peel_prefix h4Eq ?_
        cases hTag : (a.opkB?.isSome == b.opkB?.isSome) with
        | false =>
          rw [hTag] at h44
          exact EvalOk.ifTrue_false h44 ((hFalse _).conseq (by simp) fun eq e' c ⟨h0', hq, hs, hb, hh⟩ =>
            ⟨h0', by simp only [fcost_add_q, hq1, hq2, hq3, hq4, hq]; exact Nat.zero_le _, fun {maxB} _ _ haB _ => by
              simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb4, hb, Nat.zero_add, Nat.add_zero]
              have hB123 : c1.bulk + (c2.bulk + c3.bulk) ≤ 3 * maxB := by
                rw [show 3 * maxB = maxB + (maxB + maxB) by rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc]]
                exact Nat.add_le_add (Nat.le_trans hb1 haB.2.2.2.2.2.1)
                  (Nat.add_le_add (Nat.le_trans hb2 haB.2.2.2.1) (Nat.le_trans hb3 haB.2.2.2.2.2.2))
              exact sp_prefix_false (K := 30) (x := 3 * maxB)
                (Nat.le_trans (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hs2
                  (Nat.add_le_add_left (Nat.add_le_add hs3 (Nat.add_le_add_left
                    (Nat.add_le_add hs4 (Nat.add_le_add_left hs 1)) 1)) 1)) 1))
                  (Nat.le_of_ble_eq_true (rfl)))
                hB123 (Nat.mul_le_mul_right maxB (Nat.le_of_ble_eq_true (rfl)))
                (Nat.add_le_add hh1 (Nat.add_le_add hh2 (Nat.add_le_add hh3 (Nat.add_le_add hh4 hh)))) (rfl)⟩)
        | true =>
          rw [hTag] at h44
          have hTagEq : a.opkB?.isSome = b.opkB?.isSome := by simpa [beq_iff_eq] using hTag
          refine EvalOk.ifTrue_true h44 ((eval_spPow8Tail hO hC hInst hFuel
            ⟨fsA, rfl, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
            ⟨fsB, rfl, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩
            hTagEq e4 h40 h41 h45 h46 h47).conseq
            (by simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rfl) ?_)
          intro eq e' c ⟨h0', hq', hc'⟩
          refine ⟨h0', by simp only [fcost_add_q, hq1, hq2, hq3, hq4, Nat.zero_add]; exact hq',
            fun {maxB} hSh hB haB hbB => ?_⟩
          obtain ⟨hs, hb, hh⟩ := hc' hSh hB haB hbB
          simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb4, Nat.zero_add]
          have hB123 : c1.bulk + (c2.bulk + (c3.bulk + c.bulk)) ≤ 8 * primUnitBulk cB maxB + 7 * maxB := by
            have h3 : c1.bulk + (c2.bulk + c3.bulk) ≤ 3 * maxB := by
              rw [show 3 * maxB = maxB + (maxB + maxB) by rw [Nat.succ_mul, Nat.two_mul, Nat.add_assoc]]
              exact Nat.add_le_add (Nat.le_trans hb1 haB.2.2.2.2.2.1)
                (Nat.add_le_add (Nat.le_trans hb2 haB.2.2.2.1) (Nat.le_trans hb3 haB.2.2.2.2.2.2))
            rw [← Nat.add_assoc c2.bulk, ← Nat.add_assoc c1.bulk]
            have hSum := Nat.add_le_add h3 hb
            rw [Nat.add_left_comm (3 * maxB), ← Nat.add_mul] at hSum
            exact hSum
          exact ⟨nat_add_c_le hs1 (nat_const_add_le (k' := 67) (nat_add_c_le (k' := 66) hs2
              (nat_const_add_le (k' := 62) (nat_add_c_le (k' := 61) hs3
                (nat_const_add_le (k' := 57) (nat_add_c_le (k' := 56) hs4
                  (nat_const_add_le (k' := 46) hs (rfl)) (rfl)) (rfl)) (rfl)) (rfl)) (rfl)) (rfl)) (rfl),
            hB123,
            nat_add_c_le hh1 (nat_add_c_le (k' := 67) hh2 (nat_add_c_le (k' := 61) hh3
              (nat_add_c_le (k' := 55) hh4 hh (rfl)) (rfl)) (rfl)) (rfl)⟩

@[expose] def findPartnerSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    {α : Type} (pfOf : α → PartnerFields) (xs : List α) (target : PartnerFields) :
    OracleComp (unifSpec + W) (Option α) :=
  match xs with
  | [] => pure none
  | x :: rest => do
    let eq ← sessionPartnerSpec emitPrim (pfOf x) target
    if eq then pure (some x) else findPartnerSpec emitPrim pfOf rest target

private def findPartnerBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 4 2, .tail 2 2, .call 5 idSessionPartner [4, 1],
    .ifTrue 5 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
      (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])]

private theorem eval_findPartner_loop (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    {α : Type} (enc : α → FVal) (pfOf : α → PartnerFields)
    (hEnc : ∀ x, HasPartnerFields (enc x) (pfOf x))
    {vT : FVal} {target : PartnerFields} (hT : HasPartnerFields vT target) :
    ∀ (xs : List α) (fuel : Nat) (env : FEnv),
      xs.length + 3 ≤ fuel →
      env 0 = .tagged 0 .unit → env 1 = vT →
      env 2 = .list (xs.map enc) → env 3 = .bool (!xs.isEmpty) →
      EvalOk oracleSem p fuel (.whileTrue 3 findPartnerBody) env
        (findPartnerSpec emitPrim pfOf xs target)
        (fun res e' c =>
          e' 0 = optToFVal enc res ∧ (∀ x, res = some x → x ∈ xs) ∧ c.q ≤ 8 * xs.length ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            target.bytesLe maxB → (∀ x ∈ xs, (pfOf x).bytesLe maxB) →
            c.steps ≤ xs.length * (8 * primUnitStep cS maxB + 95) + 1 ∧
            c.bulk ≤ xs.length * (8 * primUnitBulk cB maxB + 7 * maxB) ∧
            c.heap ≤ xs.length * (8 * primUnitHeap cH maxB + 95)))
  | [], _, _, _, h0, _, _, h3 => by
    simp only [List.isEmpty_nil] at h3
    exact EvalOk.whileTrue_false h3
      ⟨by simpa [optToFVal] using h0, (fun _ h => by cases h), Nat.zero_le _, (fun _ _ _ _ => by simp)⟩
  | x :: rest, fuel, env, hFuel, h0, h1, h2, h3 => by
    rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
    have hfRest : rest.length + 3 ≤ f' := by
      simpa only [List.length_cons, Nat.add_right_comm] using hf'
    simp only [List.isEmpty_cons, Bool.not_false] at h3
    have hPre : ∃ env1 cPre, evalPurePrefix 2 findPartnerBody env {} =
        some (.seq (.call 5 idSessionPartner [4, 1])
          (.ifTrue 5 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
            (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])), env1, cPre) ∧
        env1 0 = .tagged 0 .unit ∧ env1 1 = vT ∧ env1 2 = .list (rest.map enc) ∧
        env1 4 = enc x ∧ cPre.steps ≤ 3 ∧ cPre.bulk = 0 ∧ cPre.q = 0 ∧ cPre.heap ≤ 4 := by
      simp [findPartnerBody, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
        FunVM.Syntax.evalPureAtom, h0, h1, h2]; decide
    rcases hPre with ⟨env1, cPre, hPreEq, h10, h11, h12, h14, hsP, hbP, hqP, hhP⟩
    have hBody : EvalOk oracleSem p f' findPartnerBody env
        (sessionPartnerSpec emitPrim (pfOf x) target)
        (fun eq e1 c1 =>
          (if eq then e1 0 = .tagged 1 (enc x) ∧ e1 3 = .bool false
           else e1 0 = .tagged 0 .unit ∧ e1 1 = vT ∧
             e1 2 = .list (rest.map enc) ∧ e1 3 = .bool (!rest.isEmpty)) ∧ c1.q ≤ 8 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            target.bytesLe maxB → (pfOf x).bytesLe maxB →
            c1.steps ≤ 8 * primUnitStep cS maxB + 90 ∧
            c1.bulk ≤ 8 * primUnitBulk cB maxB + 7 * maxB ∧
            c1.heap ≤ 8 * primUnitHeap cH maxB + 90)) := by
      refine EvalOk.peel_prefix hPreEq ?_
      rcases fuel_succ_of_add_le hfRest with ⟨f'', rfl, hf''⟩
      have hCall : EvalOk oracleSem p (f'' + 1) (.call 5 idSessionPartner [4, 1]) env1
          (sessionPartnerSpec emitPrim (pfOf x) target)
          (fun eq e1 c1 => e1 = Function.update env1 5 (.bool eq) ∧ c1.q ≤ 8 ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
              target.bytesLe maxB → (pfOf x).bytesLe maxB →
              c1.steps ≤ 8 * primUnitStep cS maxB + 80 ∧
              c1.bulk ≤ 8 * primUnitBulk cB maxB + 7 * maxB ∧
              c1.heap ≤ 8 * primUnitHeap cH maxB + 76)) := by
        refine EvalOk.call hSP rfl ?_
        rw [show List.map env1 [4, 1] = [enc x, vT] by simp [h11, h14]]
        refine (eval_sessionPartnerFn hO hC hInst (fuel := f'')
          (Nat.le_trans (Nat.le_add_left 2 rest.length) hf'') (hEnc x) hT).conseq rfl
          fun eq e0 c0 ⟨h0', hq0, hc0⟩ =>
          ⟨by rw [h0'], by simp only [fcost_add_q, Nat.zero_add]; exact hq0, fun hSh hB htB hxB => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc0 hSh hB hxB htB
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
        exact ⟨nat_const_add_le hs (rfl), hb,
          Nat.le_trans hh (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)⟩
      refine (EvalOk.seq (comp2 := fun eq => pure eq)
        (post2 := fun _ _ _ eq e2 c2 =>
          (if eq then e2 0 = .tagged 1 (enc x) ∧ e2 3 = .bool false
           else e2 0 = .tagged 0 .unit ∧ e2 1 = vT ∧
             e2 2 = .list (rest.map enc) ∧ e2 3 = .bool (!rest.isEmpty)) ∧
          c2.steps ≤ 5 ∧ c2.bulk = 0 ∧ c2.q = 0 ∧ c2.heap ≤ 8)
        hCall (fun eq e1 c1 ⟨he1, _, _⟩ => ?_)).conseq (by simp [bind_pure]) ?_
      · subst he1
        cases eq with
        | true =>
          have hTr : ∃ e2 c2, evalPureBlock (.ifTrue 5 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
              (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])) (Function.update env1 5 (.bool true)) = some (e2, c2) ∧
              e2 0 = .tagged 1 (enc x) ∧ e2 3 = .bool false ∧
              c2.steps ≤ 5 ∧ c2.bulk = 0 ∧ c2.q = 0 ∧ c2.heap ≤ 8 := by
            simp [evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom, h14]; decide
          rcases hTr with ⟨e2, c2, hEq, h20, h23, hs2, hb2, hq2, hh2⟩
          exact EvalOk.of_evalPureBlock (a := true) hEq ⟨⟨h20, h23⟩, hs2, hb2, hq2, hh2⟩
        | false =>
          have hFa : ∃ e2 c2, evalPureBlock (.ifTrue 5 (FunVM.Lib.Crypto.seqList [.mkTag 0 1 4, .constBool 3 false])
              (FunVM.Lib.Crypto.seqList [.isNil 3 2, .boolNot 3 3])) (Function.update env1 5 (.bool false)) = some (e2, c2) ∧
              e2 0 = .tagged 0 .unit ∧ e2 1 = vT ∧ e2 2 = .list (rest.map enc) ∧ e2 3 = .bool (!rest.isEmpty) ∧
              c2.steps ≤ 5 ∧ c2.bulk = 0 ∧ c2.q = 0 ∧ c2.heap ≤ 8 := by
            cases rest <;> (simp [evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom, h10, h11, h12]; decide)
          rcases hFa with ⟨e2, c2, hEq, h20, h21, h22, h23, hs2, hb2, hq2, hh2⟩
          exact EvalOk.of_evalPureBlock (a := false) hEq ⟨⟨h20, h21, h22, h23⟩, hs2, hb2, hq2, hh2⟩
      · intro eq e2 c2 ⟨_, _, c1a, c2', ⟨_, hq1, hc1⟩, ⟨hBr, hs2, hb2, hq2, hh2⟩, hceq⟩
        subst hceq
        refine ⟨hBr, by simp only [fcost_add_q, hqP, hq2, Nat.zero_add, Nat.add_zero]; exact hq1,
          fun hSh hB htB hxB => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc1 hSh hB htB hxB
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbP, hb2, Nat.zero_add, Nat.add_zero]
        exact ⟨nat_add_c_le hsP (nat_c_add_le (k' := 85) hs hs2 (rfl)) (rfl), hb,
          nat_add_c_le hhP (nat_c_add_le (k' := 84) hh hh2 (rfl)) (rfl)⟩
    refine (EvalOk.whileTrue_step
      (comp2 := fun eq => if eq then pure (some x) else findPartnerSpec emitPrim pfOf rest target)
      (post2 := fun _ _ _ res e2 c2 =>
        e2 0 = optToFVal enc res ∧ (∀ y, res = some y → y ∈ x :: rest) ∧ c2.q ≤ 8 * rest.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          target.bytesLe maxB → (∀ y ∈ rest, (pfOf y).bytesLe maxB) →
          c2.steps ≤ rest.length * (8 * primUnitStep cS maxB + 95) + 1 ∧
          c2.bulk ≤ rest.length * (8 * primUnitBulk cB maxB + 7 * maxB) ∧
          c2.heap ≤ rest.length * (8 * primUnitHeap cH maxB + 95)))
      h3 hBody (fun eq e1 c1 ⟨hSt, _, _⟩ => ?_)).conseq rfl ?_
    · cases eq with
      | true =>
        simp only [ite_true] at hSt ⊢
        exact EvalOk.whileTrue_false hSt.2 ⟨by simpa [optToFVal] using hSt.1,
          (fun _ h => by cases h; exact List.mem_cons_self), Nat.zero_le _, (fun _ _ _ _ => by simp)⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hSt ⊢
        exact (eval_findPartner_loop hO hC hInst hSP enc pfOf hEnc hT rest f' e1
          hfRest hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2).conseq rfl
          fun res e2 c2 ⟨hRet, hMem, hq2, hc2⟩ => ⟨hRet, fun y hy => List.mem_cons_of_mem _ (hMem y hy), hq2, hc2⟩
    · intro res e2 c ⟨_, _, c1, c2, ⟨_, hq1, hc1⟩, ⟨hRet, hMem, hq2, hc2⟩, hceq⟩
      subst hceq
      refine ⟨hRet, hMem, ?_, fun hSh hB htB hall => ?_⟩
      · simp only [fcost_add_q, List.length_cons, Nat.zero_add, Nat.mul_succ, Nat.add_comm _ 8]
        exact Nat.add_le_add hq1 hq2
      · obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB htB (hall x List.mem_cons_self)
        obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB htB (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, Nat.zero_add]
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * _), Nat.add_assoc (8 * _ + 95)]
          exact Nat.add_le_add (nat_const_add_le hs1 (rfl)) hs2
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * _)]
          exact Nat.add_le_add hb1 hb2
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * _)]
          exact Nat.add_le_add (Nat.le_trans hh1 (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)) hh2

theorem eval_findPartnerFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn)
    {α : Type} (enc : α → FVal) (pfOf : α → PartnerFields)
    (hEnc : ∀ x, HasPartnerFields (enc x) (pfOf x))
    (xs : List α) {vT : FVal} {target : PartnerFields} (hT : HasPartnerFields vT target)
    {fuel : Nat} (hFuel : xs.length + 3 ≤ fuel) :
    EvalOk oracleSem p fuel findPartnerFn.body (mkCalleeEnv [.list (xs.map enc), vT])
      (findPartnerSpec emitPrim pfOf xs target)
      (fun res e' c =>
        e' 0 = optToFVal enc res ∧ (∀ x, res = some x → x ∈ xs) ∧ c.q ≤ 8 * xs.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          target.bytesLe maxB → (∀ x ∈ xs, (pfOf x).bytesLe maxB) →
          c.steps ≤ xs.length * (8 * primUnitStep cS maxB + 95) + 12 ∧
          c.bulk ≤ xs.length * (8 * primUnitBulk cB maxB + 7 * maxB) ∧
          c.heap ≤ xs.length * (8 * primUnitHeap cH maxB + 95) + 12)) := by
  have hPre : ∃ env1 cPre, evalPurePrefix 5 findPartnerFn.body (mkCalleeEnv [.list (xs.map enc), vT]) {} =
      some (.whileTrue 3 findPartnerBody, env1, cPre) ∧
      env1 0 = .tagged 0 .unit ∧ env1 1 = vT ∧ env1 2 = .list (xs.map enc) ∧
      env1 3 = .bool (!xs.isEmpty) ∧ cPre.steps ≤ 6 ∧ cPre.bulk = 0 ∧ cPre.q = 0 ∧ cPre.heap ≤ 10 := by
    cases xs <;> (simp [findPartnerFn, findPartnerBody, evalPurePrefix, evalPureBlock,
      FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom, mkCalleeEnv]; decide)
  rcases hPre with ⟨env1, cPre, hPreEq, h0, h1, h2, h3, hsP, hbP, hqP, hhP⟩
  refine EvalOk.peel_prefix hPreEq ((eval_findPartner_loop hO hC hInst hSP enc pfOf hEnc hT
    xs fuel env1 hFuel h0 h1 h2 h3).conseq rfl fun res e' c ⟨hRet, hMem, hq, hc⟩ =>
    ⟨hRet, hMem, by simp only [fcost_add_q, hqP, Nat.zero_add]; exact hq, fun hSh hB htB hall => ?_⟩)
  obtain ⟨hs, hb, hh⟩ := hc hSh hB htB hall
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbP, Nat.zero_add]
  exact ⟨nat_add_c_le hsP hs (rfl), hb,
    Nat.le_trans (Nat.add_le_add hhP hh) (by rw [Nat.add_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)⟩

/-! ## 3. `evalRoSpec` and `eval_evalRoFn` (fn 52) -/

/-- Random-oracle query specification backed by `sampleDRKey96VM` on cache miss. -/
@[expose] def evalRoSpec (roCache : List (Bytes × DRKey)) (k : Bytes) :
    OracleComp (unifSpec + W) (DRKey × List (Bytes × DRKey)) :=
  match roCache.find? (fun p => p.1 == k) with
  | some (_, dk) => pure (dk, roCache)
  | none => do
    let dk ← sampleDRKey96VM (W := W)
    pure (dk, (k, dk) :: roCache)

theorem eval_evalRoFn {p : FProg} (hAvl : HasAvlFns p avlBaseId)
    (hInst : CryptoInstalled cryptoBaseId p)
    (t : AvlTree) (roCache : List (Bytes × DRKey)) (k : Bytes)
    (hwf : t.wf)
    (hSync : ∀ q, t.lookup q = (roCache.find? (fun p => p.1 == q)).map (fun p => drKeyToFVal p.2))
    (hDRKey : t.AllKV (fun _ v =>
      ∃ dk, v = drKeyToFVal dk ∧
        dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32))
    {fuel : Nat} (hFuel : t.height + 3 ≤ fuel) :
    EvalOk oracleSem p fuel evalRoFn.body (mkCalleeEnv [t.toFVal, .bytes k])
      (evalRoSpec (W := W) roCache k)
      (fun res e' c =>
        ∃ t' : AvlTree,
          e' 0 = .tuple [drKeyToFVal res.1, t'.toFVal] ∧
          t'.wf ∧ t'.size ≤ t.size + 1 ∧
          (∀ q, t'.lookup q = (res.2.find? (fun p => p.1 == q)).map (fun p => drKeyToFVal p.2)) ∧
          t'.AllKV (fun _ v =>
            ∃ dk, v = drKeyToFVal dk ∧
              dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) ∧
          (∀ {maxB : Nat}, k.length ≤ maxB →
            t.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
              dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
            t'.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
              dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)) ∧
          res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32 ∧
          c.q = 0 ∧
          c.steps ≤ 200 * (t.height + 1) + 130 ∧
          c.bulk ≤ 4 * (t.height + 1) * k.length ∧
          c.heap ≤ 140 * (t.height + 1) + 135) := by
  let env0 := mkCalleeEnv [t.toFVal, .bytes k]
  obtain ⟨cG, hGet, hsG, hbG, hqG, hhG⟩ :=
    eval_call_avlGet (oracleSem := oracleSem) (p := p) hAvl fuel 2 0 1 env0 t k
      (by simp [env0, mkCalleeEnv]) (by simp [env0, mkCalleeEnv]) hwf
      (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hFuel)
  have h1 : EvalOk oracleSem p fuel (.call 2 (avlGetId avlBaseId) [0, 1]) env0 (pure ())
      (fun _ e1 c1 => e1 = Function.update env0 2 (FunVM.Lib.Avl.optToFVal (t.lookup k)) ∧
        c1 = cG) :=
    EvalOk.of_pure_evalFStmt hGet ⟨rfl, rfl⟩
  refine (EvalOk.seq (comp2 := fun _ => evalRoSpec (W := W) roCache k)
    (post2 := fun _ _ _ res e' c =>
      ∃ t' : AvlTree, e' 0 = .tuple [drKeyToFVal res.1, t'.toFVal] ∧
        t'.wf ∧ t'.size ≤ t.size + 1 ∧
        (∀ q, t'.lookup q = (res.2.find? (fun p => p.1 == q)).map (fun p => drKeyToFVal p.2)) ∧
        t'.AllKV (fun _ v => ∃ dk, v = drKeyToFVal dk ∧
          dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) ∧
        (∀ {maxB : Nat}, k.length ≤ maxB →
          t.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) →
          t'.AllKV (fun q v => q.length ≤ maxB ∧ ∃ dk, v = drKeyToFVal dk ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32)) ∧
        res.1.rootKey.length = 32 ∧ res.1.chainKey.length = 32 ∧ res.1.pqrKey.length = 32 ∧
        c.q = 0 ∧ c.steps ≤ 189 * (t.height + 1) + 125 ∧
        c.bulk ≤ 2 * (t.height + 1) * k.length ∧ c.heap ≤ 130 * (t.height + 1) + 130)
    h1 (fun _ e1 c1 ⟨he1, _⟩ => ?_)).conseq (by simp [pure_bind]) ?_
  · subst he1
    dsimp only [evalRoSpec]
    cases hFind : roCache.find? (fun p => p.1 == k) with
    | some pair =>
      rcases pair with ⟨k0, dk⟩
      have hLk : t.lookup k = some (drKeyToFVal dk) := by rw [hSync k, hFind]; rfl
      have hDkLen : dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 := by
        have hMem : ∀ (tr : AvlTree) {q v}, tr.lookup q = some v →
            tr.AllKV (fun _ val => ∃ d, val = drKeyToFVal d ∧
              d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32) →
            ∃ d, v = drKeyToFVal d ∧
              d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32 := by
          intro tr; induction tr with
          | empty => intro _ _ h; simp [AvlTree.lookup] at h
          | node k' v' _ l r ihl ihr =>
            intro q v hL ⟨hHere, hAl, hAr⟩
            simp only [AvlTree.lookup] at hL
            split_ifs at hL
            · cases hL; exact hHere
            · exact ihl hL hAl
            · exact ihr hL hAr
        obtain ⟨d, hEq, h1', h2', h3'⟩ := hMem t hLk hDRKey
        have hInj : d = dk := by
          cases d; cases dk
          simp only [drKeyToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.bytes.injEq,
            and_true] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩; rfl
        subst hInj; exact ⟨h1', h2', h3'⟩
      have hHit : ∃ e2 c2, evalPureBlock (FunVM.Lib.Crypto.seqList [
          .getTag 3 2, .constNat 4 1, .natOp 5 .eq 3 4,
          .ifTrue 5 (FunVM.Lib.Crypto.seqList [.getPay 6 2, .mkTuple 0 [6, 0]])
            (FunVM.Lib.Crypto.seqList [.call 6 (cryptoBaseId + idSampleDRKey96) [],
              .call 7 (avlInsertId avlBaseId) [0, 1, 6], .mkTuple 0 [6, 7]])])
          (Function.update env0 2 (FunVM.Lib.Avl.optToFVal (t.lookup k))) = some (e2, c2) ∧
          e2 0 = .tuple [drKeyToFVal dk, t.toFVal] ∧
          c2.steps ≤ 8 ∧ c2.bulk = 0 ∧ c2.q = 0 ∧ c2.heap ≤ 12 := by
        simp [env0, hLk, FunVM.Lib.Avl.optToFVal, evalPureBlock, FunVM.Lib.Crypto.seqList,
          FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, mkCalleeEnv]; decide
      rcases hHit with ⟨e2, c2, hEq, h20, hs2, hb2, hq2, hh2⟩
      exact EvalOk.of_evalPureBlock (a := (dk, roCache)) hEq
        ⟨t, h20, hwf, Nat.le_succ _, hSync, hDRKey, fun _ hAll => hAll,
         hDkLen.1, hDkLen.2.1, hDkLen.2.2, hq2,
         Nat.le_trans hs2 (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_add_left _ _)),
         hb2 ▸ Nat.zero_le _,
         Nat.le_trans hh2 (Nat.le_trans (Nat.le_of_ble_eq_true (rfl)) (Nat.le_add_left _ _))⟩
    | none =>
      have hLk : t.lookup k = none := by rw [hSync k, hFind]; rfl
      have hPreM : ∃ e2 c2, evalPurePrefix 3 (FunVM.Lib.Crypto.seqList [
          .getTag 3 2, .constNat 4 1, .natOp 5 .eq 3 4,
          .ifTrue 5 (FunVM.Lib.Crypto.seqList [.getPay 6 2, .mkTuple 0 [6, 0]])
            (FunVM.Lib.Crypto.seqList [.call 6 (cryptoBaseId + idSampleDRKey96) [],
              .call 7 (avlInsertId avlBaseId) [0, 1, 6], .mkTuple 0 [6, 7]])])
          (Function.update env0 2 (FunVM.Lib.Avl.optToFVal (t.lookup k))) {} =
          some (.ifTrue 5 (FunVM.Lib.Crypto.seqList [.getPay 6 2, .mkTuple 0 [6, 0]])
            (FunVM.Lib.Crypto.seqList [.call 6 (cryptoBaseId + idSampleDRKey96) [],
              .call 7 (avlInsertId avlBaseId) [0, 1, 6], .mkTuple 0 [6, 7]]), e2, c2) ∧
          e2 0 = t.toFVal ∧ e2 1 = .bytes k ∧ e2 5 = .bool false ∧
          c2.steps ≤ 4 ∧ c2.bulk = 0 ∧ c2.q = 0 ∧ c2.heap ≤ 8 := by
        simp [env0, hLk, FunVM.Lib.Avl.optToFVal, evalPurePrefix, evalPureBlock,
          FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval,
          mkCalleeEnv]; decide
      rcases hPreM with ⟨e2, c2, h2Eq, h20, h21, h25, hs2, hb2, hq2, hh2⟩
      refine EvalOk.peel_prefix h2Eq (EvalOk.ifTrue_false h25 ?_)
      rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, _⟩
      have hSamp : EvalOk oracleSem p (f' + 1) (.call 6 (cryptoBaseId + idSampleDRKey96) []) e2
          (sampleDRKey96VM (W := W))
          (fun dk e3 c3 => e3 = Function.update e2 6 (drKeyToFVal dk) ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
            c3 = { steps := 2 } + sampleDRKey96Cost) := by
        refine EvalOk.call (crypto_get_sampleDRKey96 hInst) rfl ?_
        exact (eval_sampleDRKey96_ok p f').conseq rfl fun dk e0 c0 ⟨h0', h1', h2', h3', hc0⟩ =>
          ⟨by rw [h0'], h1', h2', h3', by rw [hc0]; rfl⟩
      refine (EvalOk.seq (comp2 := fun dk => pure (dk, (k, dk) :: roCache))
        (post2 := fun dk _ _ res e' c =>
          res = (dk, (k, dk) :: roCache) ∧
          e' 0 = .tuple [drKeyToFVal dk, (t.insert k (drKeyToFVal dk)).toFVal] ∧
          c.q = 0 ∧ c.steps ≤ avlInsertStepConst * (t.height + 1) + 6 ∧
          c.bulk ≤ avlBulkConst * (t.height + 1) * k.length ∧
          c.heap ≤ avlInsertHeapConst * (t.height + 1) + 7)
        hSamp (fun dk e3 c3 ⟨he3, _, _, _, _⟩ => ?_)).conseq rfl ?_
      · subst he3
        obtain ⟨cI, hIns, hsI, hbI, hqI, hhI⟩ :=
          eval_call_avlInsert (oracleSem := oracleSem) (p := p) hAvl (f' + 1) 7 0 1 6
            (Function.update e2 6 (drKeyToFVal dk)) t k (drKeyToFVal dk)
            (by simp [h20]) (by simp [h21]) (by simp) hwf hFuel
        have hMk : ∃ e4 c4, evalPureBlock (.mkTuple 0 [6, 7])
            (Function.update (Function.update e2 6 (drKeyToFVal dk)) 7
              (t.insert k (drKeyToFVal dk)).toFVal) = some (e4, c4) ∧
            e4 0 = .tuple [drKeyToFVal dk, (t.insert k (drKeyToFVal dk)).toFVal] ∧
            c4.steps ≤ 4 ∧ c4.bulk = 0 ∧ c4.q = 0 ∧ c4.heap ≤ 6 := by
          simp [evalPureBlock, FunVM.Syntax.evalPureAtom]
        rcases hMk with ⟨e4, c4, hMkEq, h40, hs4, hb4, hq4, hh4⟩
        refine (EvalOk.seq (comp2 := fun _ => pure (dk, (k, dk) :: roCache))
          (post2 := fun _ _ _ res e' c => res = (dk, (k, dk) :: roCache) ∧
            e' 0 = .tuple [drKeyToFVal dk, (t.insert k (drKeyToFVal dk)).toFVal] ∧
            c.steps ≤ 4 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 6)
          (EvalOk.of_pure_evalFStmt hIns (a := ()) (post := fun _ e c =>
            e = Function.update (Function.update e2 6 (drKeyToFVal dk)) 7 (t.insert k (drKeyToFVal dk)).toFVal ∧ c = cI) ⟨rfl, rfl⟩)
          (fun _ e3' c3' ⟨he3', _⟩ => by subst he3'; exact EvalOk.of_evalPureBlock hMkEq ⟨rfl, h40, hs4, hb4, hq4, hh4⟩)).conseq (by simp []) ?_
        intro res e' c ⟨_, _, cIa, c4', ⟨_, hcI⟩, ⟨hRes, h0', hs4', hb4', hq4', hh4'⟩, hceq⟩
        subst hcI; subst hceq
        refine ⟨hRes, h0', by simp only [fcost_add_q, hqI, hq4'], ?_, ?_, ?_⟩
        · simp only [fcost_add_steps]
          exact Nat.add_le_add hsI (Nat.le_trans hs4' (Nat.le_of_ble_eq_true (rfl)))
        · simp only [fcost_add_bulk, hb4', Nat.add_zero]; exact hbI
        · simp only [fcost_add_heap]
          exact Nat.add_le_add hhI (Nat.le_trans hh4' (Nat.le_of_ble_eq_true (rfl)))
      · intro res e' c ⟨dk, _, c3a, c3b, ⟨_, hdk1, hdk2, hdk3, hc3a⟩, ⟨hRes, h0', hqI, hsI, hbI, hhI⟩, hceq⟩
        subst hRes; subst hc3a; subst hceq
        refine ⟨t.insert k (drKeyToFVal dk), h0', t.insert_wf hwf k _, t.size_insert_le k _,
          ?_, AvlTree.AllKV_insert hDRKey ⟨dk, rfl, hdk1, hdk2, hdk3⟩,
          fun hkB hAll => AvlTree.AllKV_insert hAll ⟨hkB, dk, rfl, hdk1, hdk2, hdk3⟩,
          hdk1, hdk2, hdk3, ?_, ?_, ?_, ?_⟩
        · intro q
          by_cases hqk : q = k
          · subst hqk; simp [AvlTree.lookup_insert_self hwf]
          · have hne : (k == q) = false := beq_false_of_ne (Ne.symm hqk)
            simp [AvlTree.lookup_insert_ne hwf _ hqk, hne, hSync q]
        · simp only [fcost_add_q, sampleDRKey96Cost, hq2, hqI]
        · simp only [fcost_add_steps]
          exact nat_add_c_le hs2 (nat_const_add_le (k' := 121)
            (nat_const_add_le (k' := 120)
              (nat_lin_mono (a' := 189) (b' := 6) hsI (Nat.le_refl _) (rfl) (rfl)) (rfl)) (rfl)) (rfl)
        · simp only [fcost_add_bulk, sampleDRKey96Cost, hb2, Nat.zero_add]
          exact Nat.le_trans hbI (Nat.mul_le_mul_right k.length
            (Nat.mul_le_mul_right (t.height + 1) (Nat.le_of_ble_eq_true (rfl))))
        · simp only [fcost_add_heap, Nat.zero_add]
          exact nat_add_c_le hh2 (nat_const_add_le (k' := 122)
            (nat_lin_mono (a' := 130) (b' := 7) hhI (Nat.le_refl _) (rfl) (rfl)) (rfl)) (rfl)
  · intro res e' c ⟨_, _, c1, c2, ⟨_, hc1⟩, ⟨t', h0', hwf', hsz', hsy', hdr', hall', h1', h2', h3', hq2, hs2, hb2, hh2⟩, hceq⟩
    subst hc1; subst hceq
    refine ⟨t', h0', hwf', hsz', hsy', hdr', hall', h1', h2', h3',
      by simp only [fcost_add_q, hqG, hq2], ?_, ?_, ?_⟩
    · simp only [fcost_add_steps]
      exact nat_lin_add (b1 := 0) (by simpa only [Nat.add_zero] using hsG) hs2 (rfl) (rfl)
    · simp only [fcost_add_bulk]
      have hbG' : c1.bulk ≤ 2 * (t.height + 1) * k.length :=
        Nat.le_trans hbG (Nat.mul_le_mul_right k.length
          (Nat.mul_le_mul_right (t.height + 1) (Nat.le_of_ble_eq_true (rfl))))
      have h4 : 4 * (t.height + 1) * k.length = 2 * (t.height + 1) * k.length + 2 * (t.height + 1) * k.length := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      exact h4 ▸ Nat.add_le_add hbG' hb2
    · simp only [fcost_add_heap]
      exact nat_lin_add (b1 := 0) (by simpa only [Nat.add_zero] using hhG) hh2 (rfl) (rfl)

/-! ## 4. `extractCollidingSpec` and `eval_extractCollidingFn` (fn 53) -/

@[expose] def extractCollidingSpec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (rem : Nat) (pk sk chosenPk ss ct : Bytes) (cands : List Bytes) :
    OracleComp (unifSpec + W) Bytes :=
  match rem, cands with
  | 0, _ => pure ct
  | _, [] => pure ct
  | rem' + 1, candCt :: rest => do
    let dec ← emitPrim (.kemDecaps sk candCt)
    if decide (dec = some ss) && decide (candCt ≠ ct ∨ chosenPk ≠ pk) then
      pure candCt
    else
      extractCollidingSpec emitPrim rem' pk sk chosenPk ss ct rest

private def extractCondStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.isNil 10 6, .boolNot 10 10, .ifTrue 10 (.natOp 10 .lt 8 7) (.constBool 10 false)]

private def extractPostCallStmt : FStmt :=
  FunVM.Lib.Crypto.seqList [.getTag 13 12, .natOp 13 .eq 13 9,
    .ifTrue 13 (FunVM.Lib.Crypto.seqList [.getPay 12 12, .bytesEq 13 12 3,
      .ifTrue 13 (FunVM.Lib.Crypto.seqList [
        .ifTrue 14 (.constBool 13 true) (FunVM.Lib.Crypto.seqList [.bytesEq 13 11 4, .boolNot 13 13]),
        .ifTrue 13 (FunVM.Lib.Crypto.seqList [.mov 0 11, .constBool 10 false]) extractCondStmt])
        extractCondStmt]) extractCondStmt]

private def extractCollidingBody : FStmt :=
  FunVM.Lib.Crypto.seqList [
    .head 11 6, .tail 6 6, .natOp 7 .sub 7 9,
    .call 12 (cryptoBaseId + idPrimKemDecaps) [1, 11], extractPostCallStmt]

private theorem eval_extractColliding_loop (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (pk sk chosenPk ss ct : Bytes) :
    ∀ (rem : Nat) (cands : List Bytes) (fuel : Nat) (env : FEnv),
      min rem cands.length + 2 ≤ fuel →
      env 0 = .bytes ct → env 1 = .bytes sk → env 3 = .bytes ss → env 4 = .bytes ct →
      env 6 = .list (cands.map FVal.bytes) → env 7 = .nat rem →
      env 8 = .nat 0 → env 9 = .nat 1 →
      env 10 = .bool (!cands.isEmpty && decide (0 < rem)) →
      env 14 = .bool (!(chosenPk == pk)) →
      EvalOk oracleSem p fuel (.whileTrue 10 extractCollidingBody) env
        (extractCollidingSpec emitPrim rem pk sk chosenPk ss ct cands)
        (fun out e' c =>
          e' 0 = .bytes out ∧ (out = ct ∨ out ∈ cands) ∧ c.q ≤ min rem cands.length ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            sk.length ≤ maxB → ss.length ≤ maxB → ct.length ≤ maxB →
            (∀ x ∈ cands, x.length ≤ maxB) →
            c.steps ≤ min rem cands.length * (primUnitStep cS maxB + 25) + 1 ∧
            c.bulk ≤ min rem cands.length * (primUnitBulk cB maxB + 2 * maxB) ∧
            c.heap ≤ min rem cands.length * (primUnitHeap cH maxB + 25)))
  | 0, cands, _, _, _, h0, _, _, _, _, _, _, _, h10, _ => by
    simp only [Nat.lt_irrefl, decide_false, Bool.and_false] at h10
    exact EvalOk.whileTrue_false h10 ⟨h0, Or.inl rfl, Nat.zero_le _, fun _ _ _ _ _ _ => by simp⟩
  | rem' + 1, [], _, _, _, h0, _, _, _, _, _, _, _, h10, _ => by
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and] at h10
    exact EvalOk.whileTrue_false h10 ⟨h0, Or.inl rfl, Nat.zero_le _, fun _ _ _ _ _ _ => by simp⟩
  | rem' + 1, candCt :: rest, fuel, env, hFuel, h0, h1, h3, h4, h6, h7, h8, h9, h10, h14 => by
    have hMin : min (rem' + 1) (candCt :: rest).length = min rem' rest.length + 1 := by
      rw [List.length_cons]
      cases Nat.le_total rem' rest.length with
      | inl h => simp [Nat.min_eq_left h, Nat.min_eq_left (Nat.succ_le_succ h)]
      | inr h => simp [Nat.min_eq_right h, Nat.min_eq_right (Nat.succ_le_succ h)]
    rw [hMin] at hFuel
    rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
    have hfRest : min rem' rest.length + 2 ≤ f' := by
      simpa only [Nat.add_right_comm] using hf'
    simp only [List.isEmpty_cons, Bool.not_false, Nat.zero_lt_succ, decide_true, Bool.and_true] at h10
    have hPre : ∃ env1 cPre, evalPurePrefix 3 extractCollidingBody env {} =
        some (.seq (.call 12 (cryptoBaseId + idPrimKemDecaps) [1, 11]) extractPostCallStmt, env1, cPre) ∧
        env1 0 = .bytes ct ∧ env1 1 = .bytes sk ∧ env1 3 = .bytes ss ∧ env1 4 = .bytes ct ∧
        env1 6 = .list (rest.map FVal.bytes) ∧ env1 7 = .nat rem' ∧
        env1 8 = .nat 0 ∧ env1 9 = .nat 1 ∧ env1 11 = .bytes candCt ∧
        env1 14 = .bool (!(chosenPk == pk)) ∧
        cPre.steps ≤ 4 ∧ cPre.bulk = 0 ∧ cPre.q = 0 ∧ cPre.heap ≤ 6 := by
      simp [extractCollidingBody, evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList,
        FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, MainSecurity.RAMBinOp.eval,
        h0, h1, h3, h4, h6, h7, h8, h9, h14, fcost_add_steps, fcost_add_bulk, fcost_add_q,
        fcost_add_heap]
    rcases hPre with ⟨env1, cPre, hPreEq, h10', h11, h13, h14', h16, h17, h18, h19, h111, h114, hsP, hbP, hqP, hhP⟩
    have hBody : EvalOk oracleSem p f' extractCollidingBody env (emitPrim (.kemDecaps sk candCt))
        (fun dec e1 c1 =>
          let win := decide (dec = some ss) && decide (candCt ≠ ct ∨ chosenPk ≠ pk)
          (if win then e1 0 = .bytes candCt ∧ e1 10 = .bool false
           else e1 0 = .bytes ct ∧ e1 1 = .bytes sk ∧ e1 3 = .bytes ss ∧ e1 4 = .bytes ct ∧
             e1 6 = .list (rest.map FVal.bytes) ∧ e1 7 = .nat rem' ∧ e1 8 = .nat 0 ∧ e1 9 = .nat 1 ∧
             e1 10 = .bool (!rest.isEmpty && decide (0 < rem')) ∧ e1 14 = .bool (!(chosenPk == pk))) ∧
          c1.q ≤ 1 ∧ (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            sk.length ≤ maxB → ss.length ≤ maxB → ct.length ≤ maxB → candCt.length ≤ maxB →
            c1.steps ≤ primUnitStep cS maxB + 22 ∧
            c1.bulk ≤ primUnitBulk cB maxB + 2 * maxB ∧
            c1.heap ≤ primUnitHeap cH maxB + 22)) := by
      refine EvalOk.peel_prefix hPreEq ?_
      rcases fuel_succ_of_add_le hfRest with ⟨f'', rfl, _⟩
      have hCall : EvalOk oracleSem p (f'' + 1) (.call 12 (cryptoBaseId + idPrimKemDecaps) [1, 11]) env1
          (emitPrim (.kemDecaps sk candCt))
          (fun dec e1 c1 => e1 = Function.update env1 12 (primAnsToFVal (.kemDecaps sk candCt) dec) ∧
            c1.q ≤ 1 ∧ (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → candCt.length ≤ maxB →
              c1.steps ≤ primUnitStep cS maxB ∧ c1.bulk ≤ primUnitBulk cB maxB ∧
              c1.heap ≤ primUnitHeap cH maxB)) := by
        refine EvalOk.call (cryptoInstalled_primFn hInst (.kemDecaps sk candCt)) rfl ?_
        rw [show List.map env1 [1, 11] = primQueryArgs (.kemDecaps sk candCt) by simp [primQueryArgs, h11, h111]]
        refine (eval_primFn_ok hO hC p f'' (.kemDecaps sk candCt)
          (by simp [primOverhead, FunVM.Lib.Crypto.prim2Overhead])).conseq rfl fun dec e0 c0 ⟨hRet, _, hq0, hc0⟩ =>
          ⟨by rw [hRet], by simp only [fcost_add_q, Nat.zero_add]; exact hq0, fun hB hsk hcnd => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc0 hB (primCap_kemDecaps_le hsk hcnd)
        dsimp only [primUnitStep, primUnitBulk, primUnitHeap]
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
        exact ⟨nat_const_add_le hs (rfl), Nat.le_trans hb (Nat.le_add_right _ _),
          Nat.le_trans hh (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)⟩
      refine (EvalOk.seq (comp2 := fun dec => pure dec)
        (post2 := fun _ _ _ dec e2 c2 =>
          let win := decide (dec = some ss) && decide (candCt ≠ ct ∨ chosenPk ≠ pk)
          (if win then e2 0 = .bytes candCt ∧ e2 10 = .bool false
           else e2 0 = .bytes ct ∧ e2 1 = .bytes sk ∧ e2 3 = .bytes ss ∧ e2 4 = .bytes ct ∧
             e2 6 = .list (rest.map FVal.bytes) ∧ e2 7 = .nat rem' ∧ e2 8 = .nat 0 ∧ e2 9 = .nat 1 ∧
             e2 10 = .bool (!rest.isEmpty && decide (0 < rem')) ∧ e2 14 = .bool (!(chosenPk == pk))) ∧
          c2.steps ≤ 16 ∧ c2.bulk ≤ ss.length + candCt.length ∧ c2.q = 0 ∧ c2.heap ≤ 16)
        hCall (fun dec e1 c1 ⟨he1, _, _⟩ => ?_)).conseq (by simp [bind_pure]) ?_
      · subst he1
        have hPostPure : ∃ e2 c2, evalPureBlock extractPostCallStmt
            (Function.update env1 12 (primAnsToFVal (.kemDecaps sk candCt) dec)) = some (e2, c2) ∧
            (if (decide (dec = some ss) && decide (candCt ≠ ct ∨ chosenPk ≠ pk)) then
               e2 0 = .bytes candCt ∧ e2 10 = .bool false
             else e2 0 = .bytes ct ∧ e2 1 = .bytes sk ∧ e2 3 = .bytes ss ∧ e2 4 = .bytes ct ∧
               e2 6 = .list (rest.map FVal.bytes) ∧ e2 7 = .nat rem' ∧ e2 8 = .nat 0 ∧ e2 9 = .nat 1 ∧
               e2 10 = .bool (!rest.isEmpty && decide (0 < rem')) ∧ e2 14 = .bool (!(chosenPk == pk))) ∧
            c2.steps ≤ 16 ∧ c2.bulk ≤ ss.length + candCt.length ∧ c2.q = 0 ∧ c2.heap ≤ 16 := by
          cases dec with
          | none =>
            cases rest <;>
              simp [extractPostCallStmt, extractCondStmt, evalPureBlock, FunVM.Lib.Crypto.seqList,
                FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, primAnsToFVal, optToFVal,
                h10', h11, h13, h14', h16, h17, h18, h19, h114,
                fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
          | some ds =>
            by_cases hds : ds = ss
            · subst hds
              by_cases hCh : chosenPk = pk
              · subst hCh
                by_cases hCt : candCt = ct
                · subst hCt
                  cases rest <;>
                    simp [extractPostCallStmt, extractCondStmt, evalPureBlock, FunVM.Lib.Crypto.seqList,
                      FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, primAnsToFVal, optToFVal,
                      h10', h11, h13, h14', h16, h17, h18, h19, h111, h114,
                      fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
                · simp [extractPostCallStmt, extractCondStmt, evalPureBlock, FunVM.Lib.Crypto.seqList,
                    FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, primAnsToFVal, optToFVal,
                    h13, h14', h19, h111, h114, hCt, 
                    fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
              · simp [extractPostCallStmt, extractCondStmt, evalPureBlock, FunVM.Lib.Crypto.seqList,
                  FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, primAnsToFVal, optToFVal,
                  h13, h19, h111, h114, hCh, beq_false_of_ne hCh,
                  fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
            · cases rest <;>
                simp [extractPostCallStmt, extractCondStmt, evalPureBlock, FunVM.Lib.Crypto.seqList,
                  FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval, primAnsToFVal, optToFVal,
                  h10', h11, h13, h14', h16, h17, h18, h19, h114, hds, 
                  fcost_add_steps, fcost_add_bulk, fcost_add_q, fcost_add_heap]
        rcases hPostPure with ⟨e2, c2, hEq, hBr, hs2, hb2, hq2, hh2⟩
        exact EvalOk.of_evalPureBlock (a := dec) hEq ⟨hBr, hs2, hb2, hq2, hh2⟩
      · intro dec e2 c2 ⟨_, _, c1a, c2', ⟨_, hq1, hc1⟩, ⟨hBr, hs2, hb2, hq2, hh2⟩, hceq⟩
        subst hceq
        refine ⟨hBr, by simp only [fcost_add_q, hqP, hq2, Nat.zero_add, Nat.add_zero]; exact hq1,
          fun {maxB} hSh hB hsk hss hct hcnd => ?_⟩
        obtain ⟨hs, hb, hh⟩ := hc1 hB hsk hcnd
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hbP, Nat.zero_add]
        exact ⟨nat_add_c_le hsP (Nat.add_le_add hs hs2) (rfl),
          Nat.add_le_add hb (Nat.le_trans hb2 (by rw [Nat.two_mul]; exact Nat.add_le_add hss hcnd)),
          nat_add_c_le hhP (Nat.add_le_add hh hh2) (rfl)⟩
    refine (EvalOk.whileTrue_step
      (comp2 := fun dec =>
        if decide (dec = some ss) && decide (candCt ≠ ct ∨ chosenPk ≠ pk) then pure candCt
        else extractCollidingSpec emitPrim rem' pk sk chosenPk ss ct rest)
      (post2 := fun _ _ _ out e2 c2 =>
        e2 0 = .bytes out ∧ (out = ct ∨ out ∈ candCt :: rest) ∧ c2.q ≤ min rem' rest.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk.length ≤ maxB → ss.length ≤ maxB → ct.length ≤ maxB →
          (∀ x ∈ rest, x.length ≤ maxB) →
          c2.steps ≤ min rem' rest.length * (primUnitStep cS maxB + 25) + 1 ∧
          c2.bulk ≤ min rem' rest.length * (primUnitBulk cB maxB + 2 * maxB) ∧
          c2.heap ≤ min rem' rest.length * (primUnitHeap cH maxB + 25)))
      h10 hBody (fun dec e1 c1 ⟨hSt, _, _⟩ => ?_)).conseq rfl ?_
    · cases hWin : (decide (dec = some ss) && decide (candCt ≠ ct ∨ chosenPk ≠ pk)) with
      | true =>
        simp only [hWin, ite_true] at hSt ⊢
        exact EvalOk.whileTrue_false hSt.2
          ⟨hSt.1, Or.inr List.mem_cons_self, Nat.zero_le _, fun _ _ _ _ _ _ => by simp⟩
      | false =>
        simp only [hWin, Bool.false_eq_true, ite_false] at hSt ⊢
        exact (eval_extractColliding_loop hO hC hInst pk sk chosenPk ss ct rem' rest f' e1
          hfRest
          hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.1
          hSt.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.2).conseq rfl
          fun out e2 c2 ⟨hRet, hMem, hq2, hc2⟩ =>
            ⟨hRet, hMem.imp id (List.mem_cons_of_mem _), hq2, hc2⟩
    · intro out e2 c ⟨_, _, c1, c2, ⟨_, hq1, hc1⟩, ⟨hRet, hMem, hq2, hc2⟩, hceq⟩
      subst hceq
      refine ⟨hRet, hMem, ?_, fun hSh hB hsk hss hct hall => ?_⟩
      · simp only [fcost_add_q, hMin, Nat.zero_add]; rw [Nat.add_comm c1.q]; exact Nat.add_le_add hq2 hq1
      · obtain ⟨hs1, hb1, hh1⟩ := hc1 hSh hB hsk hss hct (hall candCt List.mem_cons_self)
        obtain ⟨hs2, hb2, hh2⟩ := hc2 hSh hB hsk hss hct (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hMin, Nat.zero_add]
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (min rem' rest.length * _), Nat.add_assoc (primUnitStep cS _ + 25)]
          exact Nat.add_le_add (nat_const_add_le hs1 (rfl)) hs2
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (min rem' rest.length * _)]
          exact Nat.add_le_add hb1 hb2
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (min rem' rest.length * _)]
          exact Nat.add_le_add (Nat.le_trans hh1 (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)) hh2

theorem eval_extractCollidingFn (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (qMax : Nat) (pk sk chosenPk ss ct : Bytes) (cands : List Bytes)
    {fuel : Nat} (hFuel : min qMax cands.length + 2 ≤ fuel) :
    EvalOk oracleSem p fuel (extractCollidingFn qMax).body
      (mkCalleeEnv [.bytes pk, .bytes sk, .bytes chosenPk, .bytes ss, .bytes ct,
        .list (cands.map FVal.bytes)])
      (extractCollidingSpec emitPrim qMax pk sk chosenPk ss ct cands)
      (fun out e' c =>
        e' 0 = .bytes out ∧ (out = ct ∨ out ∈ cands) ∧ c.q ≤ min qMax cands.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          pk.length ≤ maxB → sk.length ≤ maxB → chosenPk.length ≤ maxB →
          ss.length ≤ maxB → ct.length ≤ maxB → (∀ x ∈ cands, x.length ≤ maxB) →
          c.steps ≤ min qMax cands.length * (primUnitStep cS maxB + 25) + 20 ∧
          c.bulk ≤ min qMax cands.length * (primUnitBulk cB maxB + 2 * maxB) + maxB ∧
          c.heap ≤ min qMax cands.length * (primUnitHeap cH maxB + 25) + 20)) := by
  have hPre : ∃ env1 cPre, evalPurePrefix 10 (extractCollidingFn qMax).body
      (mkCalleeEnv [.bytes pk, .bytes sk, .bytes chosenPk, .bytes ss, .bytes ct,
        .list (cands.map FVal.bytes)]) {} =
      some (.whileTrue 10 extractCollidingBody, env1, cPre) ∧
      env1 0 = .bytes ct ∧ env1 1 = .bytes sk ∧ env1 3 = .bytes ss ∧ env1 4 = .bytes ct ∧
      env1 6 = .list (cands.map FVal.bytes) ∧ env1 7 = .nat qMax ∧
      env1 8 = .nat 0 ∧ env1 9 = .nat 1 ∧
      env1 10 = .bool (!cands.isEmpty && decide (0 < qMax)) ∧
      env1 14 = .bool (!(chosenPk == pk)) ∧
      cPre.steps ≤ 12 ∧ cPre.bulk ≤ chosenPk.length ∧ cPre.q = 0 ∧ cPre.heap ≤ 16 := by
    cases cands <;>
      (simp [extractCollidingFn, extractCollidingBody, extractPostCallStmt, extractCondStmt,
        evalPurePrefix, evalPureBlock, FunVM.Lib.Crypto.seqList, FunVM.Syntax.evalPureAtom,
        FunVM.Syntax.FBinOp.eval, mkCalleeEnv, fcost_add_steps, fcost_add_bulk, fcost_add_q,
        fcost_add_heap]
       by_cases h : chosenPk = pk <;> simp [h, beq_false_of_ne])
  rcases hPre with ⟨env1, cPre, hPreEq, h0, h1, h3, h4, h6, h7, h8, h9, h10, h14, hsP, hbP, hqP, hhP⟩
  refine EvalOk.peel_prefix hPreEq ((eval_extractColliding_loop hO hC hInst pk sk chosenPk ss ct
    qMax cands fuel env1 hFuel h0 h1 h3 h4 h6 h7 h8 h9 h10 h14).conseq rfl
    fun out e' c ⟨hRet, hMem, hq, hc⟩ =>
    ⟨hRet, hMem, by simp only [fcost_add_q, hqP, Nat.zero_add]; exact hq,
      fun hSh hB hpk hsk hch hss hct hall => ?_⟩)
  obtain ⟨hs, hb, hh⟩ := hc hSh hB hsk hss hct hall
  simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap]
  exact ⟨nat_add_c_le hsP hs (rfl),
    by rw [Nat.add_comm cPre.bulk]; exact Nat.add_le_add hb (Nat.le_trans hbP hch),
    Nat.le_trans (Nat.add_le_add hhP hh) (by rw [Nat.add_comm]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl)) _)⟩

end EvalOps

/-! ## 5. `simulateQ (primBaseImpl P)` and `EvalDistEq` Coupling Lemmas -/

private theorem simulateQ_sessionPartnerSpec_eval (P : Primitives) (a b : PartnerFields) :
    simulateQ (primBaseImpl P) (sessionPartnerSpec primQueryOp a b) =
      pure (P.pow8 a.ikA == P.pow8 b.ikA &&
            P.pow8 a.ikB == P.pow8 b.ikB &&
            P.pow8 a.spkB == P.pow8 b.spkB &&
            a.opkB?.map (fun _ => P.pow8 (a.opkB?.getD [])) == b.opkB?.map (fun _ => P.pow8 (b.opkB?.getD [])) &&
            a.ekA == b.ekA && a.pqspkB == b.pqspkB && a.kemCt == b.kemCt) := by
  dsimp only [sessionPartnerSpec]
  cases hEk : (a.ekA == b.ekA)
  · simp
  · cases hPq : (a.pqspkB == b.pqspkB)
    · simp
    · cases hCt : (a.kemCt == b.kemCt)
      · simp
      · cases haO : a.opkB? <;> cases hbO : b.opkB?
        · simp only [Option.isSome_none, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, simulateQ_bind, simulateQ_pow8EqSpec, pure_bind,
            Option.map_none, Bool.and_true]
          cases h1 : (P.pow8 a.ikA == P.pow8 b.ikA) <;> cases h2 : (P.pow8 a.ikB == P.pow8 b.ikB) <;>
            cases h3 : (P.pow8 a.spkB == P.pow8 b.spkB) <;> simp [simulateQ_pow8EqSpec, h2, h3]
        · simp
        · simp
        · simp only [Option.isSome_some, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, simulateQ_bind, simulateQ_pow8EqSpec, pure_bind,
            Option.map_some, Option.getD_some, Bool.and_true]
          cases h1 : (P.pow8 a.ikA == P.pow8 b.ikA) <;> cases h2 : (P.pow8 a.ikB == P.pow8 b.ikB) <;>
            cases h3 : (P.pow8 a.spkB == P.pow8 b.spkB) <;>
            simp [simulateQ_pow8EqSpec, h2, h3]

private theorem simulateQ_keyIndPartnerPrim {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    simulateQ (primBaseImpl P) (keyIndPartnerPrim s r) =
      pure (P.pow8 s.hdr.ikAPk == P.pow8 r.hdr.ikAPk &&
            P.pow8 s.peerIkPk == P.pow8 r.respIkPk &&
            P.pow8 s.peerSpkPk == P.pow8 r.spkPk &&
            s.peerOpkPk?.map (fun _ => P.pow8 (s.peerOpkPk?.getD [])) ==
              r.opkPk?.map (fun _ => P.pow8 (r.opkPk?.getD [])) &&
            s.hdr.ekAPk == r.hdr.ekAPk &&
            s.peerPqspkPk == r.pqspkPk &&
            s.hdr.kemCt == r.hdr.kemCt) := by
  simp only [keyIndPartnerPrim, simulateQ_bind, simulateQ_pure, simulateQ_primQ_pow8, pure_bind]

theorem simulateQ_sessionPartnerSpec_ir {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    simulateQ (primBaseImpl P) (sessionPartnerSpec primQueryOp (.ofInit s) (.ofResp r)) =
      simulateQ (primBaseImpl P) (keyIndPartnerPrim s r) := by
  rw [simulateQ_sessionPartnerSpec_eval, simulateQ_keyIndPartnerPrim]; rfl

theorem simulateQ_sessionPartnerSpec_ri {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (s : KeyIndInitiatorEntry S) :
    simulateQ (primBaseImpl P) (sessionPartnerSpec primQueryOp (.ofResp r) (.ofInit s)) =
      simulateQ (primBaseImpl P) (keyIndPartnerPrim s r) := by
  rw [simulateQ_sessionPartnerSpec_eval, simulateQ_keyIndPartnerPrim]
  have hSym : ∀ x y : Bytes, (x == y) = (y == x) := fun x y => by
    by_cases h : x = y; · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  have hSymO : ∀ x y : Option Bytes, (x == y) = (y == x) := fun x y => by
    by_cases h : x = y; · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  dsimp only [PartnerFields.ofResp, PartnerFields.ofInit]
  rw [hSym (P.pow8 r.hdr.ikAPk), hSym (P.pow8 r.respIkPk), hSym (P.pow8 r.spkPk),
    hSymO (r.opkPk?.map _), hSym r.hdr.ekAPk, hSym r.pqspkPk, hSym r.hdr.kemCt]

private theorem simulateQ_findPartnerSpec_gen {α : Type} (P : Primitives)
    (pfOf : α → PartnerFields) (xs : List α) (target : PartnerFields)
    (f : α → Bool)
    (hf : ∀ x, simulateQ (primBaseImpl P) (sessionPartnerSpec primQueryOp (pfOf x) target) = pure (f x)) :
    simulateQ (primBaseImpl P) (findPartnerSpec primQueryOp pfOf xs target) = pure (xs.find? f) := by
  induction xs with
  | nil => simp [findPartnerSpec]
  | cons x rest ih =>
    simp only [findPartnerSpec, simulateQ_bind, hf, pure_bind, List.find?_cons]
    cases f x <;> simp [ih]

theorem simulateQ_findPartnerSpec_init {S : Setup} (P : Primitives)
    (sessions : List (KeyIndInitiatorEntry S)) (r : KeyIndRespEntry S) (hLen : sessions.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (findPartnerSpec primQueryOp PartnerFields.ofInit sessions (.ofResp r)) =
      simulateQ (primBaseImpl P) (findMPrim (fun s => keyIndPartnerPrim s r) (sessions.take S.N_dh)) := by
  rw [List.take_of_length_le hLen]
  rw [simulateQ_findPartnerSpec_gen P PartnerFields.ofInit sessions (.ofResp r) _ (fun s => by
    rw [simulateQ_sessionPartnerSpec_ir, simulateQ_keyIndPartnerPrim])]
  rw [simulateQ_findMPrim P _ _ (fun s => simulateQ_keyIndPartnerPrim P s r)]

theorem simulateQ_findPartnerSpec_resp {S : Setup} (P : Primitives)
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S)
    (hLen : respSessions.length ≤ S.N_sess_tot) :
    simulateQ (primBaseImpl P) (findPartnerSpec primQueryOp PartnerFields.ofResp respSessions (.ofInit s)) =
      simulateQ (primBaseImpl P) (findMPrim (fun r => keyIndPartnerPrim s r) (respSessions.take S.N_sess_tot)) := by
  rw [List.take_of_length_le hLen]
  rw [simulateQ_findPartnerSpec_gen P PartnerFields.ofResp respSessions (.ofInit s) _ (fun r => by
    rw [simulateQ_sessionPartnerSpec_ri, simulateQ_keyIndPartnerPrim])]
  rw [simulateQ_findMPrim P _ _ (fun r => simulateQ_keyIndPartnerPrim P s r)]

theorem evalDistEq_evalRoSpec (P : Primitives) (roCache : List (Bytes × DRKey)) (k : Bytes) :
    EvalDistEq (simulateQ (primBaseImpl P) (evalRoSpec (W := primSpec) roCache k))
      (simulateQ (primBaseImpl P) (evalHkdfOrRoPrim true roCache k)) := by
  simp only [evalRoSpec, evalHkdfOrRoPrim, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases roCache.find? (fun p => p.1 == k) with
  | some pair => exact EvalDistEq.refl _
  | none =>
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_primBaseImpl_embedUnif]
    exact EvalDistEq.bind (evalDistEq_simulateQ_sampleDRKey96VM P) (fun _ => EvalDistEq.refl _)

theorem simulateQ_extractCollidingSpec (P : Primitives) (N : Nat)
    (pk sk chosenPk ss ct : Bytes) (recvRecs : List RecvKemRecord) :
    simulateQ (primBaseImpl P)
        (extractCollidingSpec primQueryOp N pk sk chosenPk ss ct (recvRecs.map fun r => r.kemCt)) =
      simulateQ (primBaseImpl P) (extractCollidingKemCtPrim N pk sk chosenPk ct ss recvRecs) := by
  have hTake : ∀ n (xs : List RecvKemRecord),
      simulateQ (primBaseImpl P)
        (extractCollidingSpec primQueryOp n pk sk chosenPk ss ct (xs.map fun r => r.kemCt)) =
      pure (match (xs.take n).find? (fun r =>
          decide (P.kemDecaps sk r.kemCt = some ss) && decide (r.kemCt ≠ ct ∨ chosenPk ≠ pk)) with
        | some r => r.kemCt | none => ct) := by
    intro n; induction n with
    | zero => intro xs; simp [extractCollidingSpec]
    | succ n' ih =>
      intro xs; cases xs with
      | nil => simp [extractCollidingSpec]
      | cons r rest =>
        simp only [List.map_cons, extractCollidingSpec, simulateQ_bind, simulateQ_primQueryOp_kemDecaps,
          pure_bind, List.take_succ_cons, List.find?_cons]
        cases (decide (P.kemDecaps sk r.kemCt = some ss) && decide (r.kemCt ≠ ct ∨ chosenPk ≠ pk)) <;>
          simp [ih rest]
  rw [hTake N recvRecs, extractCollidingKemCtPrim, simulateQ_bind]
  rw [simulateQ_findMPrim P _ (fun r =>
      decide (P.kemDecaps sk r.kemCt = some ss) && decide (r.kemCt ≠ ct ∨ chosenPk ≠ pk))
    (fun r => by simp only [isWinningKemShCrCtPrim, simulateQ_bind, simulateQ_pure,
      simulateQ_primQ_kemDecaps, pure_bind])]
  simp only [pure_bind]
  cases ((recvRecs.take N).find? fun r =>
      decide (P.kemDecaps sk r.kemCt = some ss) && decide (r.kemCt ≠ ct ∨ chosenPk ≠ pk)) <;> simp

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
