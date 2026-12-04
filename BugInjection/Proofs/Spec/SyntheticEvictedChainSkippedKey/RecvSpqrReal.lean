/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert2
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert3
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert4
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert5
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert6
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert7
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert8
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Certified Real SPQR V1 Schedule and `gamma` Bridges for `EvictedChainSkippedKeyCli`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal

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

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics concretizeAll concretizeSpqrRecvKey concretizeSpqrRecvState
   concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState gamma gamma' litOf opaqueNode
   spqrKeyBytes spqrKeyNode)
open DY.Libsignal.Composed.Refinement.Cli (RealSpqrMatch)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSt recvSt rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (keys1)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma_spqrChainKey_real gamma_spqrInit_real spqrChainKeyFast spqrInitFast)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (ValidCoinLens whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (honestSaltIds)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha
  (bytesEq bytesEq_eq_beq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (sendC64Id sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (pqKeyOf pqMsgOf sendStOf)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra (extraOwnSaltFor)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits
  (authKeyReal bytesEq_eq checkRecvStepHybrid checkSend0Hybrid checkSendStepHybrid litInitB2A
   litSt0 litSt1 litSt2 litSt3 litSt4 litSt5 litSt6 litSt7 litSt8 litSt9 litSt10 litSt11 litSt12 litSt13 litSt14 litSt15 litSt16 litSt17 litSt18 litSt19 litSt20 litSt21 litSt22 litSt23 lits24 ownKeyItemHybrid sendCoinsReal
   spqrRecvHybrid spqrRecvKeyHybrid spqrRecvKeyHybrid_eq_real spqrRecvStateHybrid
   spqrRecvStateHybrid_eq_real spqrSendHybrid spqrSendKeyHybrid spqrSendKeyHybrid_eq_real
   spqrSendMsgHybrid spqrSendMsgHybrid_eq_real spqrSendStateHybrid spqrSendStateHybrid_eq_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert0
  (bob3_ck2_ok bob3_recv_ok hr_recv_0_ok hr_send_0_ok hr_recv_1_ok hr_send_1_ok hr_recv_2_ok hr_send_2_ok hr_recv_3_ok hr_send_3_ok hr_recv_4_ok hr_send_4_ok hr_recv_5_ok hr_send_5_ok hr_recv_6_ok hr_send_6_ok hr_recv_7_ok hr_send_7_ok hr_recv_8_ok hr_send_8_ok hr_recv_9_ok hr_send_9_ok initA2B_ok initB2A_ok send0_step_ok send1_step_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert1
  (ownKey_fast_5 ownKey_fast_7 ownKey_fast_9)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert2
  (ownKey_fast_11 ownKey_fast_13)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert3
  (ownKey_fast_15)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert4
  (ownKey_fast_17)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert5
  (ownKey_fast_19)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert6
  (ownKey_fast_21)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert7
  (ownKey_fast_23)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert8
  (ownKey_fast_24)

export Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra
  (extraOwnSaltFor)
export Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits
  (authKeyReal sendCoinsReal spqrRecvStateHybrid spqrSendStateHybrid)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-- Canonical 64-byte send-coin schedule matching all 12 CLI `.send` coin buffers. -/
@[expose] def clsReal : Nat → Nat := fun _ => 64

theorem validCoinLens_clsReal : ValidCoinLens clsReal :=
  fun _ _ => Or.inr (Or.inr rfl)

theorem realSpqrSemantics_of_match {S : OpaqueSymbolSemantics} (h : RealSpqrMatch S) :
    RealSpqrSemantics S := by
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · exact h.1
  · exact h.2.1

/-! ## 1. Clean SPQR State Schedule -/

@[expose] def spqrInitA2BBytes : HwBytes := spqrInitFast authKeyReal [0x00#8]

@[expose] def spqrInitB2ABytes : HwBytes := spqrInitFast authKeyReal [0x01#8]

@[expose] noncomputable def stA0SpqrBytes : HwBytes := spqrInitA2BBytes

@[expose] noncomputable def stA1SpqrBytes : HwBytes :=
  spqrSendStateHybrid stA0SpqrBytes (sendCoinsReal 0)

@[expose] noncomputable def stA2SpqrBytes : HwBytes :=
  spqrSendStateHybrid stA1SpqrBytes (sendCoinsReal 1)

@[expose] noncomputable def stB1SpqrBytes : HwBytes :=
  spqrRecvStateHybrid spqrInitB2ABytes (dagBytesReal (getSendRow 1).pq_id)

@[expose] noncomputable def hrSpqrBytes : Nat → HwBytes × HwBytes
  | 0 => (stB1SpqrBytes, stA2SpqrBytes)
  | h + 1 =>
    let (sB, rB) := hrSpqrBytes h
    (spqrRecvStateHybrid rB (dagBytesReal (getSendRow (2 + h)).pq_id),
     spqrSendStateHybrid sB (sendCoinsReal (2 + h)))

@[expose] noncomputable def sendSpqrStateBytes (j : Nat) : HwBytes :=
  if j = 0 then stA0SpqrBytes
  else if j = 1 then stA1SpqrBytes
  else (hrSpqrBytes (j - 2)).1

@[expose] noncomputable def allSpqrBytes24 : List HwBytes :=
  [stA0SpqrBytes, stA1SpqrBytes, stA2SpqrBytes, stB1SpqrBytes] ++
    (List.range 10).flatMap fun h =>
      let (sB, rB) := hrSpqrBytes h
      [spqrSendStateHybrid sB (sendCoinsReal (2 + h)),
       spqrRecvStateHybrid rB (dagBytesReal (getSendRow (2 + h)).pq_id)]

/-! ## 2. Step Certificate Elimination & State Schedule Assembly -/

private theorem checkSendStepHybrid_elim {st nextSt : HwBytes} {j : Nat}
    (h : checkSendStepHybrid st nextSt j = true) :
    spqrSendStateHybrid st (sendCoinsReal j) = nextSt ∧
    ((spqrKeyBytes (spqrSendKeyHybrid st (sendCoinsReal j)) ==
        dagBytesReal (getSendRow j).salt_id) &&
     (spqrSendMsgHybrid st (sendCoinsReal j) ==
        dagBytesReal (getSendRow j).pq_id)) = true := by
  unfold checkSendStepHybrid at h
  unfold spqrSendStateHybrid spqrSendKeyHybrid spqrSendMsgHybrid
  rcases hs : spqrSendHybrid st (sendCoinsReal j) with _ | ⟨st', k, m⟩
  · rw [hs] at h; cases h
  · rw [hs] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hst, hk⟩, hm⟩ := h
    refine ⟨bytesEq_eq hst, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨bytesEq_eq hk, bytesEq_eq hm⟩

private theorem stA0_eq : stA0SpqrBytes = litSt0 := bytesEq_eq initA2B_ok
private theorem initB2A_eq : spqrInitB2ABytes = litInitB2A := bytesEq_eq initB2A_ok

private theorem send0_elim :
    stA1SpqrBytes = litSt1 ∧
    ((spqrKeyBytes (spqrChainKeyFast authKeyReal [0x00#8] [0x01#8, 0x00#8, 0x00#8, 0x00#8]) ==
        dagBytesReal (getSendRow 0).salt_id) &&
     (spqrSendMsgHybrid stA0SpqrBytes (sendCoinsReal 0) ==
        dagBytesReal (getSendRow 0).pq_id)) = true := by
  have h := send0_step_ok
  unfold checkSend0Hybrid at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hck, hmatch⟩ := h
  rcases hs : spqrSendHybrid litSt0 (sendCoinsReal 0) with _ | ⟨st', _, m⟩
  · rw [hs] at hmatch; cases hmatch
  · rw [hs] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    refine ⟨?_, ?_⟩
    · unfold stA1SpqrBytes spqrSendStateHybrid
      rw [stA0_eq, hs]
      exact bytesEq_eq hmatch.1
    · rw [stA0_eq]
      unfold spqrSendMsgHybrid
      rw [hs]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨bytesEq_eq hck, bytesEq_eq hmatch.2⟩

private theorem stA1_eq : stA1SpqrBytes = litSt1 := send0_elim.1
private theorem send0_spqr_ok :
    ((spqrKeyBytes (spqrChainKeyFast authKeyReal [0x00#8] [0x01#8, 0x00#8, 0x00#8, 0x00#8]) ==
        dagBytesReal (getSendRow 0).salt_id) &&
     (spqrSendMsgHybrid stA0SpqrBytes (sendCoinsReal 0) ==
        dagBytesReal (getSendRow 0).pq_id)) = true := send0_elim.2

private theorem stA2_eq : stA2SpqrBytes = litSt2 := by
  unfold stA2SpqrBytes
  rw [stA1_eq]
  exact (checkSendStepHybrid_elim send1_step_ok).1

private theorem stB1_eq : stB1SpqrBytes = litSt3 := by
  unfold stB1SpqrBytes
  rw [initB2A_eq]
  exact bytesEq_eq bob3_recv_ok

private theorem hrSpqrBytes_0_eq : hrSpqrBytes 0 = (litSt3, litSt2) := by
  unfold hrSpqrBytes
  rw [stB1_eq, stA2_eq]

private theorem hrSpqrBytes_1_eq : hrSpqrBytes 1 = (litSt5, litSt4) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_0_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_0_ok, (checkSendStepHybrid_elim hr_send_0_ok).1]
private theorem hrSpqrBytes_2_eq : hrSpqrBytes 2 = (litSt7, litSt6) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_1_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_1_ok, (checkSendStepHybrid_elim hr_send_1_ok).1]
private theorem hrSpqrBytes_3_eq : hrSpqrBytes 3 = (litSt9, litSt8) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_2_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_2_ok, (checkSendStepHybrid_elim hr_send_2_ok).1]
private theorem hrSpqrBytes_4_eq : hrSpqrBytes 4 = (litSt11, litSt10) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_3_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_3_ok, (checkSendStepHybrid_elim hr_send_3_ok).1]
private theorem hrSpqrBytes_5_eq : hrSpqrBytes 5 = (litSt13, litSt12) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_4_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_4_ok, (checkSendStepHybrid_elim hr_send_4_ok).1]
private theorem hrSpqrBytes_6_eq : hrSpqrBytes 6 = (litSt15, litSt14) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_5_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_5_ok, (checkSendStepHybrid_elim hr_send_5_ok).1]
private theorem hrSpqrBytes_7_eq : hrSpqrBytes 7 = (litSt17, litSt16) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_6_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_6_ok, (checkSendStepHybrid_elim hr_send_6_ok).1]
private theorem hrSpqrBytes_8_eq : hrSpqrBytes 8 = (litSt19, litSt18) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_7_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_7_ok, (checkSendStepHybrid_elim hr_send_7_ok).1]
private theorem hrSpqrBytes_9_eq : hrSpqrBytes 9 = (litSt21, litSt20) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_8_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_8_ok, (checkSendStepHybrid_elim hr_send_8_ok).1]
private theorem hrSpqrBytes_10_eq : hrSpqrBytes 10 = (litSt23, litSt22) := by
  unfold hrSpqrBytes
  rw [hrSpqrBytes_9_eq]
  dsimp only
  rw [bytesEq_eq hr_recv_9_ok, (checkSendStepHybrid_elim hr_send_9_ok).1]

private theorem sends1_11_spqr_ok :
    ((List.range 11).all fun k =>
      let j := k + 1
      (spqrKeyBytes (spqrSendKeyHybrid (sendSpqrStateBytes j) (sendCoinsReal j)) ==
        dagBytesReal (getSendRow j).salt_id) &&
      (spqrSendMsgHybrid (sendSpqrStateBytes j) (sendCoinsReal j) ==
        dagBytesReal (getSendRow j).pq_id)) = true := by
  simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, sendSpqrStateBytes, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceSub,
    stA1_eq,
    hrSpqrBytes_0_eq, hrSpqrBytes_1_eq, hrSpqrBytes_2_eq, hrSpqrBytes_3_eq, hrSpqrBytes_4_eq,
    hrSpqrBytes_5_eq, hrSpqrBytes_6_eq, hrSpqrBytes_7_eq, hrSpqrBytes_8_eq, hrSpqrBytes_9_eq,
    (checkSendStepHybrid_elim send1_step_ok).2,
    (checkSendStepHybrid_elim hr_send_0_ok).2, (checkSendStepHybrid_elim hr_send_1_ok).2,
    (checkSendStepHybrid_elim hr_send_2_ok).2, (checkSendStepHybrid_elim hr_send_3_ok).2,
    (checkSendStepHybrid_elim hr_send_4_ok).2, (checkSendStepHybrid_elim hr_send_5_ok).2,
    (checkSendStepHybrid_elim hr_send_6_ok).2, (checkSendStepHybrid_elim hr_send_7_ok).2,
    (checkSendStepHybrid_elim hr_send_8_ok).2, (checkSendStepHybrid_elim hr_send_9_ok).2]

private theorem allSpqrBytes24_eq : allSpqrBytes24 = lits24 := by
  unfold allSpqrBytes24 lits24
  simp only [List.range_succ, List.range_zero, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.cons_append, Nat.reduceAdd,
    stA0_eq, stA1_eq, stA2_eq, stB1_eq,
    hrSpqrBytes_0_eq, hrSpqrBytes_1_eq, hrSpqrBytes_2_eq, hrSpqrBytes_3_eq, hrSpqrBytes_4_eq,
    hrSpqrBytes_5_eq, hrSpqrBytes_6_eq, hrSpqrBytes_7_eq, hrSpqrBytes_8_eq, hrSpqrBytes_9_eq,
    (checkSendStepHybrid_elim hr_send_0_ok).1, bytesEq_eq hr_recv_0_ok,
    (checkSendStepHybrid_elim hr_send_1_ok).1, bytesEq_eq hr_recv_1_ok,
    (checkSendStepHybrid_elim hr_send_2_ok).1, bytesEq_eq hr_recv_2_ok,
    (checkSendStepHybrid_elim hr_send_3_ok).1, bytesEq_eq hr_recv_3_ok,
    (checkSendStepHybrid_elim hr_send_4_ok).1, bytesEq_eq hr_recv_4_ok,
    (checkSendStepHybrid_elim hr_send_5_ok).1, bytesEq_eq hr_recv_5_ok,
    (checkSendStepHybrid_elim hr_send_6_ok).1, bytesEq_eq hr_recv_6_ok,
    (checkSendStepHybrid_elim hr_send_7_ok).1, bytesEq_eq hr_recv_7_ok,
    (checkSendStepHybrid_elim hr_send_8_ok).1, bytesEq_eq hr_recv_8_ok,
    (checkSendStepHybrid_elim hr_send_9_ok).1, bytesEq_eq hr_recv_9_ok]

private noncomputable def ownKeyAtOk (k : Nat) : Bool :=
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
  let msgB := dagBytesReal (getSendRow j).pq_id
  (List.range k).all fun i =>
    let stB := allSpqrBytes24.getD i []
    ((honestSaltIds.take nSalts).any fun s_id =>
      spqrKeyBytes (spqrRecvKeyHybrid stB msgB) == dagBytesReal s_id) ||
    match extraOwnSaltFor k with
    | some eb => spqrKeyBytes (spqrRecvKeyHybrid stB msgB) == eb
    | none => false

private theorem ownKeyAtOk_of_c1 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert1.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert1.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c2 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert2.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert2.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c3 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert3.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert3.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c4 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert4.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert4.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c5 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert5.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert5.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c6 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert6.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert6.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c7 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert7.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert7.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeyAtOk_of_c8 {k : Nat}
    (h : ∀ {i : Nat}, i < k → RecvSpqrRealCert8.ownKeyOrExtra k i = true) :
    ownKeyAtOk k = true := by
  unfold ownKeyAtOk
  rw [allSpqrBytes24_eq]
  apply List.all_eq_true.mpr
  intro i hi
  have hf := h (List.mem_range.mp hi)
  unfold RecvSpqrRealCert8.ownKeyOrExtra ownKeyItemHybrid at hf
  simp only [Bool.or_eq_true] at hf ⊢
  rcases hf with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    refine List.any_eq_true.mpr ⟨s_id, hmem, ?_⟩
    rwa [bytesEq_eq_beq] at hbeq
  · right
    cases he : extraOwnSaltFor k with
    | none => simp only [he] at hex; cases hex
    | some eb =>
      simp only [he] at hex ⊢
      rwa [bytesEq_eq_beq] at hex

private theorem ownKeys_spqr_ok : whisperOrReplayIndices.all ownKeyAtOk = true := by
  simp only [whisperOrReplayIndices, List.all_cons, List.all_nil, Bool.and_true,
    ownKeyAtOk_of_c1 ownKey_fast_5,
    ownKeyAtOk_of_c1 ownKey_fast_7,
    ownKeyAtOk_of_c1 ownKey_fast_9,
    ownKeyAtOk_of_c2 ownKey_fast_11,
    ownKeyAtOk_of_c2 ownKey_fast_13,
    ownKeyAtOk_of_c3 ownKey_fast_15,
    ownKeyAtOk_of_c4 ownKey_fast_17,
    ownKeyAtOk_of_c5 ownKey_fast_19,
    ownKeyAtOk_of_c6 ownKey_fast_21,
    ownKeyAtOk_of_c7 ownKey_fast_23,
    ownKeyAtOk_of_c8 ownKey_fast_24]

/-! ## 3. Unconditional `gamma'` & `gamma` Bridges via `mlkemFastHybrid` -/

private theorem gamma'_spqrSendState_hybrid (interp : ExternInterpretation)
    {S : OpaqueSymbolSemantics} (g : Ghost) (hSpqr : RealSpqrSemantics S) (st coins : Bytes) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendState.SubF Bytes).pack) =
      let cst := gamma' interp S g st
      let cc := gamma' interp S g coins
      opaqueNode (spqrSendStateHybrid cst.bytes cc.bytes) [cst, cc] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendState]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g coins])
    ((congrFun (congrFun hSpqr.2.2.1 _) _).trans (spqrSendStateHybrid_eq_real _ _).symm)

private theorem gamma'_spqrSendKey_hybrid (interp : ExternInterpretation)
    {S : OpaqueSymbolSemantics} (g : Ghost) (hSpqr : RealSpqrSemantics S) (st coins : Bytes) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendKey.SubF Bytes).pack) =
      let cst := gamma' interp S g st
      let cc := gamma' interp S g coins
      spqrKeyNode (spqrSendKeyHybrid cst.bytes cc.bytes) [cst, cc] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendKey]
  exact congrArg (fun x => spqrKeyNode x [gamma' interp S g st, gamma' interp S g coins])
    ((congrFun (congrFun hSpqr.2.2.2.1 _) _).trans (spqrSendKeyHybrid_eq_real _ _).symm)

private theorem gamma'_spqrSendMsg_hybrid (interp : ExternInterpretation)
    {S : OpaqueSymbolSemantics} (g : Ghost) (hSpqr : RealSpqrSemantics S) (st coins : Bytes) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF Bytes).pack) =
      let cst := gamma' interp S g st
      let cc := gamma' interp S g coins
      opaqueNode (spqrSendMsgHybrid cst.bytes cc.bytes) [cst, cc] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendMsg]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g coins])
    ((congrFun (congrFun hSpqr.2.2.2.2.1 _) _).trans (spqrSendMsgHybrid_eq_real _ _).symm)

private theorem gamma'_spqrRecvState_hybrid (interp : ExternInterpretation)
    {S : OpaqueSymbolSemantics} (g : Ghost) (hSpqr : RealSpqrSemantics S) (st msg : Bytes) :
    gamma' interp S g (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF Bytes).pack) =
      let cst := gamma' interp S g st
      let cm := gamma' interp S g msg
      opaqueNode (spqrRecvStateHybrid cst.bytes cm.bytes) [cst, cm] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrRecvState]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g msg])
    ((congrFun (congrFun hSpqr.2.2.2.2.2.1 _) _).trans (spqrRecvStateHybrid_eq_real _ _).symm)

private theorem gamma'_spqrRecvKey_hybrid (interp : ExternInterpretation)
    {S : OpaqueSymbolSemantics} (g : Ghost) (hSpqr : RealSpqrSemantics S) (st msg : Bytes) :
    gamma' interp S g (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF Bytes).pack) =
      let cst := gamma' interp S g st
      let cm := gamma' interp S g msg
      spqrKeyNode (spqrRecvKeyHybrid cst.bytes cm.bytes) [cst, cm] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvKey S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrRecvKey]
  exact congrArg (fun x => spqrKeyNode x [gamma' interp S g st, gamma' interp S g msg])
    ((congrFun (congrFun hSpqr.2.2.2.2.2.2 _) _).trans (spqrRecvKeyHybrid_eq_real _ _).symm)

/-! ## 4. Symbolic `gamma'` & `gamma` Reductions Along the Clean Run -/

attribute [local irreducible] hrSpqrBytes allSpqrBytes24

theorem spqrSend_shapes_real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (spqr coins : Bytes) :
    (gamma' interp S g (DY.Spqr.spqrSend spqr coins).2.1).shape =
      litOf (gamma interp S g (DY.Spqr.spqrSend spqr coins).2.1) ∧
    (gamma' interp S g (DY.Spqr.spqrSend spqr coins).2.2).shape =
      litOf (gamma interp S g (DY.Spqr.spqrSend spqr coins).2.2) := by
  unfold DY.Spqr.spqrSend; dsimp only
  split
  · constructor
    · unfold gamma gamma'
      dsimp only [DY.Spqr.spqrChainKey]
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S)
        (concretizeAll interp S g)]
      rfl
    · unfold gamma gamma'
      rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
      rfl
  · constructor
    · unfold gamma gamma'
      rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)]
      rfl
    · unfold gamma gamma'
      rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
      rfl

theorem not_initState_sendStOf (st : TRState) (cl curLen : Nat) :
    (sendStOf st cl curLen).spqr.view? DY.Spqr.InitState.SubF = none := by
  unfold sendStOf encSt DY.Spqr.spqrSend
  exact DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _

theorem not_initState_recvSt (spqr pqm : Bytes) :
    (recvSt spqr pqm).view? DY.Spqr.InitState.SubF = none := by
  unfold recvSt
  exact DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _

theorem gamma_spqrA2B (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    gamma interp S g spqrA2B = [0x00#8] := by
  unfold spqrA2B DY.Spqr.encodeSpqrDirectionParams
  rw [gamma_literalToBytes_eq]; rfl

theorem gamma_spqrB2A (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    gamma interp S g spqrB2A = [0x01#8] := by
  unfold spqrB2A DY.Spqr.encodeSpqrDirectionParams
  rw [gamma_literalToBytes_eq]; rfl

theorem gamma_encodeSpqrIndex_1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 1) = [0x01#8, 0x00#8, 0x00#8, 0x00#8] := by
  unfold DY.Spqr.encodeSpqrIndexTerm
  rw [gamma_literalToBytes_eq]; rfl

theorem gamma_encodeSpqrIndex_2 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 2) = [0x02#8, 0x00#8, 0x00#8, 0x00#8] := by
  unfold DY.Spqr.encodeSpqrIndexTerm
  rw [gamma_literalToBytes_eq]; rfl

theorem gamma_spqrInit_a2b_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S)
    (hpqr : gamma interp S g keys1.pqr = authKeyReal) :
    gamma interp S g (DY.Spqr.spqrInit keys1.pqr spqrA2B) = spqrInitA2BBytes := by
  rw [gamma_spqrInit_real interp g hSpqr, hpqr, gamma_spqrA2B]
  rfl

theorem gamma_spqrInit_b2a_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S)
    (hpqr : gamma interp S g keys1.pqr = authKeyReal) :
    gamma interp S g (DY.Spqr.spqrInit keys1.pqr spqrB2A) = spqrInitB2ABytes := by
  rw [gamma_spqrInit_real interp g hSpqr, hpqr, gamma_spqrB2A]
  rfl

theorem gamma_sendStep_spqr_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {st : TRState} {j : Nat} (hj12 : j < 12)
    (hst : gamma interp S g st.spqr = sendSpqrStateBytes j)
    (hcoins : gamma interp S g (rnd (sendPtTs j + 1) 64) = sendCoinsReal j)
    (hinit : (j = 0 → st.spqr = DY.Spqr.spqrInit keys1.pqr spqrA2B ∧
                      gamma interp S g keys1.pqr = authKeyReal) ∧
             (0 < j → st.spqr.view? DY.Spqr.InitState.SubF = none)) :
    gamma interp S g (sendStOf st 64 (sendPtTs j)).spqr =
      spqrSendStateHybrid (sendSpqrStateBytes j) (sendCoinsReal j) ∧
    gamma interp S g (pqKeyOf st 64 (sendPtTs j)) = dagBytesReal (getSendRow j).salt_id ∧
    gamma interp S g (pqMsgOf st 64 (sendPtTs j)) = dagBytesReal (getSendRow j).pq_id := by
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨hst0, hpqr⟩ := hinit.1 rfl
    have hc := send0_spqr_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hkey_eq, hmsg_eq⟩ := hc
    have hsb0 : sendSpqrStateBytes 0 = stA0SpqrBytes := rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold sendStOf encSt DY.Spqr.spqrSend gamma
      dsimp only
      rw [gamma'_spqrSendState_hybrid interp g hSpqr]
      dsimp only [opaqueNode]
      change spqrSendStateHybrid (gamma interp S g st.spqr)
          (gamma interp S g (rnd (sendPtTs 0 + 1) 64)) = _
      rw [hst, hcoins]
    · unfold pqKeyOf
      rw [hst0, Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas.spqrSend_key_init,
          gamma_spqrChainKey_real interp g hSpqr, hpqr, gamma_spqrA2B, gamma_encodeSpqrIndex_1]
      exact hkey_eq
    · unfold pqMsgOf DY.Spqr.spqrSend gamma
      dsimp only
      rw [gamma'_spqrSendMsg_hybrid interp g hSpqr]
      dsimp only [opaqueNode]
      change spqrSendMsgHybrid (gamma interp S g st.spqr)
          (gamma interp S g (rnd (sendPtTs 0 + 1) 64)) = _
      rw [hst, hsb0, hcoins]; exact hmsg_eq
  · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hnone := hinit.2 hj_pos
    have hk_lt : j - 1 < 11 := by omega
    have hc := List.all_eq_true.mp sends1_11_spqr_ok (j - 1) (List.mem_range.mpr hk_lt)
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hkey_eq, hmsg_eq⟩ := hc
    refine ⟨?_, ?_, ?_⟩
    · unfold sendStOf encSt DY.Spqr.spqrSend gamma
      dsimp only
      rw [gamma'_spqrSendState_hybrid interp g hSpqr]
      dsimp only [opaqueNode]
      change spqrSendStateHybrid (gamma interp S g st.spqr)
          (gamma interp S g (rnd (sendPtTs j + 1) 64)) = _
      rw [hst, hcoins]
    · unfold pqKeyOf DY.Spqr.spqrSend
      rw [hnone]; dsimp only
      unfold gamma
      rw [gamma'_spqrSendKey_hybrid interp g hSpqr]
      dsimp only [spqrKeyNode, opaqueNode]
      change spqrKeyBytes (spqrSendKeyHybrid (gamma interp S g st.spqr)
          (gamma interp S g (rnd (sendPtTs j + 1) 64))) = _
      rw [hst, hcoins]; exact hkey_eq
    · unfold pqMsgOf DY.Spqr.spqrSend gamma
      dsimp only
      rw [gamma'_spqrSendMsg_hybrid interp g hSpqr]
      dsimp only [opaqueNode]
      change spqrSendMsgHybrid (gamma interp S g st.spqr)
          (gamma interp S g (rnd (sendPtTs j + 1) 64)) = _
      rw [hst, hcoins]; exact hmsg_eq

theorem gamma_recvSt_bob3_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {pqm : Bytes}
    (hpqr : gamma interp S g keys1.pqr = authKeyReal)
    (hpqm : gamma interp S g pqm = dagBytesReal (getSendRow 1).pq_id) :
    gamma interp S g (recvSt (DY.Spqr.spqrInit keys1.pqr spqrB2A) pqm) = stB1SpqrBytes := by
  have hst := gamma_spqrInit_b2a_real interp g hSpqr hpqr
  unfold recvSt gamma
  rw [gamma'_spqrRecvState_hybrid interp g hSpqr]
  dsimp only [opaqueNode]
  change spqrRecvStateHybrid
      (gamma interp S g (DY.Spqr.spqrInit keys1.pqr spqrB2A)) (gamma interp S g pqm) = _
  rw [hst, hpqm]; rfl

theorem gamma_bob3_chainKey2_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S)
    (hpqr : gamma interp S g keys1.pqr = authKeyReal) :
    gamma interp S g (DY.Spqr.spqrChainKey keys1.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)) =
      dagBytesReal 120 := by
  rw [gamma_spqrChainKey_real interp g hSpqr, hpqr, gamma_spqrA2B, gamma_encodeSpqrIndex_2]
  exact bytesEq_eq bob3_ck2_ok

theorem gamma_recvSt_hr_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {h : Nat} (_hh : h < 10)
    {spqr pqm : Bytes}
    (hst : gamma interp S g spqr = (hrSpqrBytes h).2)
    (hpqm : gamma interp S g pqm = dagBytesReal (getSendRow (2 + h)).pq_id) :
    gamma interp S g (recvSt spqr pqm) =
      spqrRecvStateHybrid (hrSpqrBytes h).2
        (dagBytesReal (getSendRow (2 + h)).pq_id) := by
  unfold recvSt gamma
  rw [gamma'_spqrRecvState_hybrid interp g hSpqr]
  dsimp only [opaqueNode]
  change spqrRecvStateHybrid (gamma interp S g spqr) (gamma interp S g pqm) = _
  rw [hst, hpqm]

theorem gamma_ownKey_in_honestSalts_real (interp : ExternInterpretation)
    {S : OpaqueSymbolSemantics} (g : Ghost) (hSpqr : RealSpqrSemantics S) {k i : Nat}
    (hk : k ∈ whisperOrReplayIndices) (hi : i < k)
    {spqr pqm : Bytes}
    (hst : gamma interp S g spqr = allSpqrBytes24.getD i [])
    (hpqm : gamma interp S g pqm =
      dagBytesReal (getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).pq_id) :
    let term := ({ st := spqr, msg := pqm } : DY.Spqr.RecvKey.SubF Bytes).pack
    (∃ s_id ∈ honestSaltIds.take (if k = 24 then 13 else (k - 5) / 2 + 4),
      gamma interp S g term = dagBytesReal s_id) ∨
    (∃ eb, extraOwnSaltFor k = some eb ∧ gamma interp S g term = eb) := by
  have hk_ok := List.all_eq_true.mp ownKeys_spqr_ok k hk
  have hi_ok := List.all_eq_true.mp hk_ok i (List.mem_range.mpr hi)
  have hterm :
      gamma interp S g (({ st := spqr, msg := pqm } : DY.Spqr.RecvKey.SubF Bytes).pack) =
        spqrKeyBytes (spqrRecvKeyHybrid (allSpqrBytes24.getD i [])
          (dagBytesReal (getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).pq_id)) := by
    unfold gamma
    rw [gamma'_spqrRecvKey_hybrid interp g hSpqr]
    dsimp only [spqrKeyNode, opaqueNode]
    change spqrKeyBytes (spqrRecvKeyHybrid (gamma interp S g spqr) (gamma interp S g pqm)) = _
    rw [hst, hpqm]
  simp only [Bool.or_eq_true] at hi_ok
  rcases hi_ok with hany | hex
  · left
    obtain ⟨s_id, hmem, hbeq⟩ := List.any_eq_true.mp hany
    exact ⟨s_id, hmem, hterm.trans (beq_iff_eq.mp hbeq)⟩
  · right
    rcases he : extraOwnSaltFor k with _ | eb
    · rw [he] at hex; cases hex
    · rw [he] at hex
      exact ⟨eb, rfl, hterm.trans (beq_iff_eq.mp hex)⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
