/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace

/-!
# Certified DAG Walk: Send-Step Tables and Coin-Length Independence

Defines `SendRow`, `sendRows`, `getSendRow`, `sendRowOk`, proves `all_send_rows_ok`, and proves
`encSt_toDRState`, `decSt0_toDRState`, and `hrConfig_toDRState` showing `.toDRState` is independent
of SPQR coin lengths.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open DY (Bytes)
open DY.Libsignal.TripleRatchet (TRState messageVersion)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagSize dagOp dagBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials
  (isKdfOp isConcatOp isTrunc8Op isLitOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0 (decSt0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (recvStOf hrConfig)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (aliceBobAddrBytes sendPtTs sendPtBytes sendWmacId)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (isSymEncPtOp isTrWireOp)

structure SendRow where
  pk_id : Nat
  myIk_id : Nat
  peerIk_id : Nat
  ctr : UInt32
  prev : UInt32
  old_cks_id : Nat
  seed_id : Nat
  nck_id : Nat
  salt_id : Nat
  pq_id : Nat
  prk_id : Nat
  ckey_id : Nat
  mkey_id : Nat
  iv_id : Nat
  ct_id : Nat
  wire_id : Nat
  mi_r_id : Nat
  mi_id : Nat
  fmac_id : Nat
  mac_id : Nat

def sendRows : List SendRow := [
  ⟨69, 30, 31, 0, 0, 95, 104, 105, 100, 101, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117⟩,
  ⟨69, 30, 31, 1, 0, 105, 124, 125, 120, 121, 126, 127, 129, 131, 132, 133, 134, 135, 136, 137⟩,
  ⟨157, 31, 30, 0, 0, 162, 169, 170, 165, 166, 171, 172, 174, 176, 177, 178, 179, 180, 181, 182⟩,
  ⟨250, 30, 31, 0, 1, 255, 262, 263, 258, 259, 264, 265, 267, 269, 270, 271, 272, 273, 274, 275⟩,
  ⟨406, 31, 30, 0, 0, 411, 418, 419, 414, 415, 420, 421, 423, 425, 426, 427, 428, 429, 430, 431⟩,
  ⟨641, 30, 31, 0, 0, 646, 653, 654, 649, 650, 655, 656, 658, 660, 661, 662, 663, 664, 665, 666⟩,
  ⟨971, 31, 30, 0, 0, 976, 983, 984, 979, 980, 985, 986, 988, 990, 991, 992, 993, 994, 995, 996⟩,
  ⟨1412, 30, 31, 0, 0, 1417, 1424, 1425, 1420, 1421, 1426, 1427, 1429, 1431, 1432, 1433, 1434, 1435, 1436, 1437⟩,
  ⟨1980, 31, 30, 0, 0, 1985, 1992, 1993, 1988, 1989, 1994, 1995, 1997, 1999, 2000, 2001, 2002, 2003, 2004, 2005⟩,
  ⟨2691, 30, 31, 0, 0, 2696, 2703, 2704, 2699, 2700, 2705, 2706, 2708, 2710, 2711, 2712, 2713, 2714, 2715, 2716⟩,
  ⟨3561, 31, 30, 0, 0, 3566, 3573, 3574, 3569, 3570, 3575, 3576, 3578, 3580, 3581, 3582, 3583, 3584, 3585, 3586⟩,
  ⟨4606, 30, 31, 0, 0, 4611, 4618, 4619, 4614, 4615, 4620, 4621, 4623, 4625, 4626, 4627, 4628, 4629, 4630, 4631⟩
]

def getSendRow (j : Nat) : SendRow :=
  sendRows[j]?.getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def sendRowOk (j : Nat) (r : SendRow) : Bool :=
  let wmac_id := sendWmacId j
  let ptTs := sendPtTs j
  let ptBs := sendPtBytes j
  let addr := if j < 2 then aliceBobAddrBytes else []
  let c2_id := r.mkey_id - 1
  let c3_id := r.iv_id - 1
  decide (j < 12) &&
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

theorem all_send_rows_ok : (List.range 12).all (fun j => sendRowOk j (getSendRow j)) = true := by
  decide +kernel

abbrev cls0 : Nat → Nat := fun _ => 0

theorem encSt_toDRState {st₁ st₂ : TRState} {c₁ c₂ : Bytes}
    (h : st₁.toDRState = st₂.toDRState) :
    (encSt st₁ c₁).toDRState = (encSt st₂ c₂).toDRState := by
  cases st₁; cases st₂; dsimp only at h; subst h; rfl

theorem decSt0_toDRState {st₁ st₂ : TRState} {p dhs pq₁ pq₂ : Bytes}
    (h : st₁.toDRState = st₂.toDRState) :
    (decSt0 st₁ p dhs pq₁).toDRState = (decSt0 st₂ p dhs pq₂).toDRState := by
  cases st₁; cases st₂; dsimp only at h; subst h; rfl

theorem hrConfig_toDRState (cls : Nat → Nat) :
    ∀ h : Nat,
      (hrConfig cls h).1 = (hrConfig cls0 h).1 ∧
      (hrConfig cls h).2.1 = (hrConfig cls0 h).2.1 ∧
      (hrConfig cls h).2.2.1.toDRState = (hrConfig cls0 h).2.2.1.toDRState ∧
      (hrConfig cls h).2.2.2.toDRState = (hrConfig cls0 h).2.2.2.toDRState
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | h + 1 => by
    have ⟨hm, hp, hs, hr⟩ := hrConfig_toDRState cls h
    rcases h1 : hrConfig cls h with ⟨me1, peer1, s1, r1⟩
    rcases h0 : hrConfig cls0 h with ⟨me0, peer0, s0, r0s⟩
    rw [h1, h0] at hm hp hs hr
    dsimp only at hm hp hs hr
    have hdhs : s1.dhs = s0.dhs := congrArg (·.dhs) hs
    simp only [hrConfig, h1, h0, hm, hp]
    refine ⟨trivial, trivial, ?_, encSt_toDRState hs⟩
    unfold recvStOf; rw [hdhs]
    exact decSt0_toDRState hr

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend
