/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop

/-!
# Clean State Metadata Tables and Half-Round DAG Checks

Defines `ChainMeta`, `StateMeta`, `stateMetas`, `hrConfigMeta`, `hrStepCheck`, `initStates4`,
`prefixSaltsOf`, and proves `all_hr_steps_ok` and `all_stateMetas_chains_ok`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1

open scoped DY.Libsignal.Composed
open DY (Bytes)
open DY.Libsignal.TripleRatchet (TRState maxReceiverChains)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (stA0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagSize dagOp honestSaltIds)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials
  (isKdfOp isConcatOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (pqKeyOf stA1c stA2c pqKey0 pqKey1 stB1c hrConfig)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (sendPtTs recvDhsTs recvSkId)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (isRandOp isDhPkOp checkDhRand)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend
  (getSendRow)

def checkCreateChain (rk_id s1 pk1 ts1 s2 pk2 ts2 dh_id prk_id rk2_id c2_id cks_id : Nat) : Bool :=
  decide (prk_id < dagSize) && decide (rk2_id < dagSize) &&
  decide (c2_id < dagSize) && decide (cks_id < dagSize) &&
  checkDhRand s1 pk1 s2 pk2 dh_id ts1 ts2 &&
  isKdfOp (dagOp prk_id) rk_id dh_id &&
  isKdfOp (dagOp rk2_id) prk_id 16 &&
  isConcatOp (dagOp c2_id) rk2_id 17 &&
  isKdfOp (dagOp cks_id) prk_id c2_id

structure ChainMeta where
  ts : Nat
  pk_id : Nat
  ck_id : Nat
  index : UInt32
  rIdx : Nat
  deriving DecidableEq, Repr

/-- DAG node IDs and ratchet counters describing one of the 24 clean local `TRState`s. -/
structure StateMeta where
  isBob : Bool
  rk_id : Nat
  dhs_ts : Nat
  sk_id : Nat
  pk_id : Nat
  cks_id : Nat
  ns : UInt32
  pn : UInt32
  rIdx : Nat
  chains : List ChainMeta
  deriving DecidableEq, Repr

def stepSendMeta (m : StateMeta) (j : Nat) : StateMeta :=
  { m with cks_id := (getSendRow j).nck_id, ns := m.ns + 1 }

def stepRecvMeta (mR mS : StateMeta) (j m : Nat) : StateMeta :=
  let nsk := recvSkId m
  let cmNew : ChainMeta := ⟨mS.dhs_ts, mS.pk_id, (getSendRow j).nck_id, 1, mR.rIdx + 2⟩
  { isBob := mR.isBob, rk_id := nsk + 4, dhs_ts := recvDhsTs m, sk_id := nsk, pk_id := nsk + 1,
    cks_id := nsk + 6, ns := 0, pn := if mR.ns = 0 then 0 else mR.ns - 1, rIdx := mR.rIdx + 2,
    chains := (mR.chains ++ [cmNew]).drop ((mR.chains.length + 1) - maxReceiverChains) }

def meta0 : StateMeta := ⟨false, 93, 24, 67, 69, 95, 0, 0, 1, [⟨10, 29, 85, 0, 1⟩]⟩
def meta1 : StateMeta := stepSendMeta meta0 0
def meta2 : StateMeta := stepSendMeta meta1 1
def meta3 : StateMeta := ⟨true, 160, 45, 156, 157, 162, 0, 0, 2, [⟨24, 69, 125, 2, 2⟩]⟩

def hrConfigMeta : Nat → StateMeta × StateMeta
  | 0 => (meta3, meta2)
  | H + 1 =>
    let (mS, mR) := hrConfigMeta H
    (stepRecvMeta mR mS (2 + H) (1 + H), stepSendMeta mS (2 + H))

def hrMetas (H : Nat) : List StateMeta :=
  let (mS, mR) := hrConfigMeta H
  [stepSendMeta mS (2 + H), stepRecvMeta mR mS (2 + H) (1 + H)]

def stateMetas : List StateMeta :=
  [meta0, meta1, meta2, meta3] ++ (List.range 10).flatMap hrMetas

def getStateMeta (i : Nat) : StateMeta := stateMetas.getD i meta0

def hrStepCheck (H : Nat) : Bool :=
  let (mS, mR) := hrConfigMeta H
  let j := 2 + H
  let m := 1 + H
  let r := getSendRow j
  let nsk := recvSkId m
  let curLen := 55 + 14 * H
  (r.pk_id == mS.pk_id) &&
  (r.myIk_id == (if mS.isBob then 31 else 30)) &&
  (r.peerIk_id == (if mS.isBob then 30 else 31)) &&
  (r.old_cks_id == mS.cks_id) &&
  (r.ctr == mS.ns) &&
  (r.prev == mS.pn) &&
  (r.salt_id == honestSaltIds.getD (3 + H) 0) &&
  (sendPtTs j == curLen) &&
  (recvDhsTs m == curLen + 7) &&
  decide (nsk + 1 < dagSize) &&
  isRandOp (dagOp nsk) (curLen + 7) 32 &&
  isDhPkOp (dagOp (nsk + 1)) nsk &&
  checkCreateChain mS.rk_id mS.sk_id mS.pk_id mS.dhs_ts nsk (nsk + 1) (curLen + 7)
    (nsk + 2) (nsk + 3) (nsk + 4) (nsk + 5) (nsk + 6) &&
  mR.chains.all (fun cm => decide (cm.ts < mS.dhs_ts))

theorem all_hr_steps_ok : (List.range 10).all hrStepCheck = true := by
  decide +kernel

theorem all_stateMetas_chains_ok :
    stateMetas.all (fun m => !m.chains.isEmpty && m.chains.all (fun cm => decide (1 ≤ cm.rIdx))) = true := by
  decide +kernel

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hry⟩ := ih hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hry⟩

theorem forall₂_append_one {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {a : α} {b : β} (h : List.Forall₂ R xs ys) (hab : R a b) :
    List.Forall₂ R (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons hr _ ih => exact List.Forall₂.cons hr ih

def initStates4 (cls : Nat → Nat) : List (DY.PersistentLocalState.LocalState TRState) :=
  [⟨"alice", stA0⟩, ⟨"alice", stA1c cls⟩, ⟨"alice", stA2c cls⟩, ⟨"bob", stB1c cls⟩]

def prefixSaltsOf (cls : Nat → Nat) (H : Nat) : List Bytes :=
  [DY.Spqr.zeroKey, pqKey0 cls, pqKey1 cls] ++
    (List.range H).map fun h =>
      let (_, _, sSt_h, _) := hrConfig cls h
      pqKeyOf sSt_h (cls (2 + h)) (55 + 14 * h)

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1
