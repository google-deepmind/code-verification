/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk

/-!
# Send-Step Helpers and Receiver Trial Table Checkers (`SendTrials.lean`)
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials

open scoped DY.Libsignal.Composed
open DY (Bytes)
open DY.Libsignal.TripleRatchet (TRState messageVersion)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encSt encMsg)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained (m0Clean m1Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagSize dagOp dagBytes wmkInfo1Id wmkInfo2Id wmkInfo3Id
   honestSaltIds aliceBobAddrBytes sendPtTs sendPtBytes sendWmacId SendRow getSendRow
   TrialRow getTrialRow SeedEntry allSeedEntries)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
  (isKdfOp isConcatOp isTrunc8Op isLitOp isSymEncPtOp isTrWireOp checkDhRand)

def pqKeyOf (st : TRState) (cl ptTs : Nat) : Bytes :=
  (DY.Spqr.spqrSend st.spqr (rnd (ptTs + 1) cl)).2.1

def pqMsgOf (st : TRState) (cl ptTs : Nat) : Bytes :=
  (DY.Spqr.spqrSend st.spqr (rnd (ptTs + 1) cl)).2.2

def sendStOf (st : TRState) (cl ptTs : Nat) : TRState :=
  encSt st (rnd (ptTs + 1) cl)

def sendMsgOf (st : TRState) (cl ptTs : Nat) : Bytes :=
  encMsg st (rnd (ptTs + 1) cl) (pqKeyOf st cl ptTs) (rnd ptTs 32)

def cleanSendMsg (cls : Nat → Nat) : Nat → Bytes
  | 0 => m0Clean cls
  | _ => m1Clean cls

theorem sendPtBytes_len_lt8 {j : Nat} (hj : j < 2) : (sendPtBytes j).length < 8 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

def sendRowOk (j : Nat) (r : SendRow) : Bool :=
  let wmac_id := sendWmacId j
  let ptTs := sendPtTs j
  let ptBs := sendPtBytes j
  let addr := if j = 0 then aliceBobAddrBytes else []
  let c2_id := r.mkey_id - 1
  let c3_id := r.iv_id - 1
  decide (j < 2) &&
  decide (r.pk_id < dagSize) && decide (r.myIk_id < dagSize) && decide (r.peerIk_id < dagSize) &&
  decide (r.seed_id < dagSize) && decide (r.nck_id < dagSize) &&
  decide (r.salt_id < dagSize) && decide (r.pq_id < dagSize) &&
  decide (r.prk_id < dagSize) && decide (r.ckey_id < dagSize) && decide (c2_id < dagSize) &&
  decide (r.mkey_id < dagSize) && decide (c3_id < dagSize) && decide (r.iv_id < dagSize) &&
  decide (r.ct_id < dagSize) && decide (r.wire_id < dagSize) &&
  decide (r.mi_r_id < dagSize) && decide (r.mi_id < dagSize) &&
  decide (r.fmac_id < dagSize) && decide (r.mac_id < dagSize) && decide (wmac_id < dagSize) &&
  isKdfOp (dagOp r.seed_id) r.old_cks_id 2 &&
  isKdfOp (dagOp r.nck_id) r.old_cks_id 3 &&
  isLitOp (dagOp r.salt_id) (dagBytes r.salt_id) &&
  decide ((dagBytes r.salt_id).length = 32) &&
  isLitOp (dagOp r.pq_id) (dagBytes r.pq_id) &&
  isKdfOp (dagOp r.prk_id) r.salt_id r.seed_id &&
  isKdfOp (dagOp r.ckey_id) r.prk_id 13 &&
  isConcatOp (dagOp c2_id) r.ckey_id 14 &&
  isKdfOp (dagOp r.mkey_id) r.prk_id c2_id &&
  isConcatOp (dagOp c3_id) r.mkey_id 15 &&
  isKdfOp (dagOp r.iv_id) r.prk_id c3_id &&
  isSymEncPtOp (dagOp r.ct_id) r.ckey_id r.iv_id ptTs ptBs &&
  isTrWireOp (dagOp r.wire_id) messageVersion r.pk_id r.ctr r.prev r.ct_id r.pq_id addr &&
  isConcatOp (dagOp r.mi_r_id) r.peerIk_id r.wire_id &&
  isConcatOp (dagOp r.mi_id) r.myIk_id r.mi_r_id &&
  isKdfOp (dagOp r.fmac_id) r.mkey_id r.mi_id &&
  isTrunc8Op (dagOp r.mac_id) r.fmac_id &&
  isConcatOp (dagOp wmac_id) r.wire_id r.mac_id &&
  decide ((dagBytes r.mac_id).length = 8) &&
  decide ((dagBytes r.mac_id).take 4 ≠ compTag4) &&
  decide ((dagBytes r.wire_id).length < 2048)

theorem all_send_rows_ok : (List.range 2).all (fun j => sendRowOk j (getSendRow j)) = true := by
  decide +kernel

def trialRowMatches (salt seed pIk mIk wire : Nat) (r : TrialRow) : Bool :=
  decide (r.salt = salt) && decide (r.seed = seed) &&
  decide (r.pIk = pIk) && decide (r.mIk = mIk) && decide (r.wire = wire) &&
  decide (r.prk < dagSize) && isKdfOp (dagOp r.prk) salt seed &&
  decide (r.ck < dagSize) && isKdfOp (dagOp r.ck) r.prk wmkInfo1Id &&
  decide (r.c2 < dagSize) && isConcatOp (dagOp r.c2) r.ck wmkInfo2Id &&
  decide (r.mkId < dagSize) && isKdfOp (dagOp r.mkId) r.prk r.c2 &&
  decide (r.c3 < dagSize) && isConcatOp (dagOp r.c3) r.mkId wmkInfo3Id &&
  decide (r.iv < dagSize) && isKdfOp (dagOp r.iv) r.prk r.c3 &&
  decide (r.miR < dagSize) && isConcatOp (dagOp r.miR) mIk wire &&
  decide (r.mi < dagSize) && isConcatOp (dagOp r.mi) pIk r.miR &&
  decide (r.fmac < dagSize) && isKdfOp (dagOp r.fmac) r.mkId r.mi &&
  decide (r.mac < dagSize) && isTrunc8Op (dagOp r.mac) r.fmac

def seedEntryOk (e : SeedEntry) : Bool :=
  let (nSalts, seed, pIk, mIk, wire, ris) := e
  decide (ris.map (fun ri => (getTrialRow ri).salt) = honestSaltIds.take nSalts) &&
  ris.all (fun ri => trialRowMatches (getTrialRow ri).salt seed pIk mIk wire (getTrialRow ri))

def allSeedTuples : List (Nat × Nat × Nat × Nat × Nat) :=
  allSeedEntries.map fun (n, sd, p, m, w, _) => (n, sd, p, m, w)

private theorem allSeedEntries_ok_bool : allSeedEntries.all seedEntryOk = true := by
  decide +kernel

theorem all_seed_entries_ok : ∀ e ∈ allSeedEntries, seedEntryOk e = true :=
  List.all_eq_true.mp allSeedEntries_ok_bool

def checkCreateChain (rk_id s1 pk1 ts1 s2 pk2 ts2 dh_id prk_id rk2_id c2_id cks_id : Nat) : Bool :=
  decide (prk_id < dagSize) && decide (rk2_id < dagSize) &&
  decide (c2_id < dagSize) && decide (cks_id < dagSize) &&
  checkDhRand s1 pk1 s2 pk2 dh_id ts1 ts2 &&
  isKdfOp (dagOp prk_id) rk_id dh_id &&
  isKdfOp (dagOp rk2_id) prk_id 16 &&
  isConcatOp (dagOp c2_id) rk2_id 17 &&
  isKdfOp (dagOp cks_id) prk_id c2_id

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
