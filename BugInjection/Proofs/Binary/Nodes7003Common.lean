/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.NodesShiftReadyCommon
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession

/-!
# Shared Seed-7003 Keygen Shift-Lift Helpers (`Nodes7003Common.lean`)

Factors the seed-7003 (`Dag7003Nodes` / `Clean2BobStart7003`) structural `ShiftTermReady`
certificates, TR state proxy-root certificates, `noPostPqSt_7003`, Event-2 `bobStart` read
collision discharge, and `NoRand32_1` memo-shape combinators shared by
`DecryptCloneNotPersisted` and `SignalMsgCanonicalMac`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Binary.Nodes7003Common

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (TRState computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit
   trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics ProtocolSetup Step concretizeAll concretizeConcat concretizeDh
   concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemSS concretizeLit
   concretizeRandom concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrSendKey
   concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym concretizeTrWire concretizeTrunc
   gamma' node opaqueNode randTerm runTrace setupTrace spqrKeyNode storedSecrets)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup StepReadsCollisionOnKeygen realOpaqueSem)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady shiftTermReady_agree_dhPk shiftTermReady_computeMac shiftTermReady_concat
   shiftTermReady_createChain_dhPk shiftTermReady_dhPk shiftTermReady_kdfCk shiftTermReady_kemEncap
   shiftTermReady_kemPk_16 shiftTermReady_lit shiftTermReady_pqxdhKdf shiftTermReady_rand
   shiftTermReady_rand_32 shiftTermReady_serializedIk shiftTermReady_spqrChainKey
   shiftTermReady_spqrInit shiftTermReady_spqrRecvSt shiftTermReady_spqrSend shiftTermReady_sym
   shiftTermReady_trMsgKeys shiftTermReady_trStateProxyRoots_oneRecv shiftTermReady_trWire)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encSig1Pure key0Pure o1Pure pqMsg1Pure
   stA0Pure stA1Pure stB1Pure stB1Pure_cks_eq stB1Pure_rk_eq stB1Pure_sid_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (pqSecrets7003)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (getMessageSentAt_le lastSent_t5_t6Clean m1Clean_props runTrace_ssClean2 setupTrace_eq_t4
   ssClean2 storedSecrets_append storedSecrets_t5 t5_sent_25_26 t6Clean xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003 (t6Clean_length)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen extraDelta)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (shiftGhost transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftStep shiftTraceRel_setup)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (StepsShiftOk sim_steps)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo (noPostPqSt_of_storedSecrets_len)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (not_stepReadsCollision_bobStart_of_shift)

/-! ## 1. Shared Seed-7003 `IsDhSk7003` & `ShiftTermReady` Bundle -/

@[expose] def IsDhSk7003 (b : Bytes) : Prop :=
  b = tRnd 0 32 ∨ b = tRnd 5 32 ∨ b = tRnd 10 32 ∨
  b = tRnd 22 32 ∨ b = tRnd 24 32 ∨ b = tRnd 38 32

structure Base7003TermsReady : Prop where
  ek : ShiftTermReady IsDhSk7003 o1Pure.ek
  ct : ShiftTermReady IsDhSk7003 o1Pure.ct
  rkInit : ShiftTermReady IsDhSk7003 o1Pure.keys.rk
  ckInit : ShiftTermReady IsDhSk7003 o1Pure.keys.ck
  pqrInit : ShiftTermReady IsDhSk7003 o1Pure.keys.pqr
  stA0MyIk : ShiftTermReady IsDhSk7003 stA0Pure.myIk
  stA0PeerIk : ShiftTermReady IsDhSk7003 stA0Pure.peerIk
  stA0Rk : ShiftTermReady IsDhSk7003 stA0Pure.rk
  stA0Dhs : ShiftTermReady IsDhSk7003 stA0Pure.dhs
  stA0Cks : ShiftTermReady IsDhSk7003 stA0Pure.cks
  stA0Sid : ShiftTermReady IsDhSk7003 stA0Pure.sid
  stA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr
  spk : ShiftTermReady IsDhSk7003 (dhPk (tRnd 10 32))
  pk4 : ShiftTermReady IsDhSk7003 (dhPk (tRnd 24 32))
  pk5 : ShiftTermReady IsDhSk7003 (dhPk dhsBPure)
  key0 : ShiftTermReady IsDhSk7003 key0Pure
  pqMsg1 : ShiftTermReady IsDhSk7003 (pqMsg1Pure 64)
  stA1Cks : ShiftTermReady IsDhSk7003 (stA1Pure 64).cks
  stA1Spqr : ShiftTermReady IsDhSk7003 (stA1Pure 64).spqr
  wire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire
  encMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64)
  seedA0 : ShiftTermReady IsDhSk7003 (kdfCk stA0Pure.cks).2
  stB1MyIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).myIk
  stB1PeerIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).peerIk
  stB1Rk : ShiftTermReady IsDhSk7003 (stB1Pure 64).rk
  stB1Dhs : ShiftTermReady IsDhSk7003 (stB1Pure 64).dhs
  stB1Cks : ShiftTermReady IsDhSk7003 (stB1Pure 64).cks
  stB1Sid : ShiftTermReady IsDhSk7003 (stB1Pure 64).sid
  stB1Spqr : ShiftTermReady IsDhSk7003 (stB1Pure 64).spqr
  cB'Ck : ShiftTermReady IsDhSk7003 (cB'Pure 64).chainKey

theorem base7003TermsReady : Base7003TermsReady := by
  have hr0 : ShiftTermReady IsDhSk7003 (tRnd 0 32) := shiftTermReady_rand_32 0
  have hr5 : ShiftTermReady IsDhSk7003 (tRnd 5 32) := shiftTermReady_rand_32 5
  have hr10 : ShiftTermReady IsDhSk7003 (tRnd 10 32) := shiftTermReady_rand_32 10
  have hr22 : ShiftTermReady IsDhSk7003 (tRnd 22 32) := shiftTermReady_rand_32 22
  have hr23 : ShiftTermReady IsDhSk7003 (tRnd 23 32) := shiftTermReady_rand_32 23
  have hr24 : ShiftTermReady IsDhSk7003 (tRnd 24 32) := shiftTermReady_rand_32 24
  have hr31 : ShiftTermReady IsDhSk7003 (tRnd 31 32) := shiftTermReady_rand_32 31
  have hr32 : ShiftTermReady IsDhSk7003 (tRnd 32 64) := shiftTermReady_rand (Or.inr (by omega)) (by omega)
  have hr38 : ShiftTermReady IsDhSk7003 (tRnd 38 32) := shiftTermReady_rand_32 38
  have hP0 : IsDhSk7003 (tRnd 0 32) := Or.inl rfl
  have hP5 : IsDhSk7003 (tRnd 5 32) := Or.inr (Or.inl rfl)
  have hP10 : IsDhSk7003 (tRnd 10 32) := Or.inr (Or.inr (Or.inl rfl))
  have hP22 : IsDhSk7003 (tRnd 22 32) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hP24 : IsDhSk7003 (tRnd 24 32) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hP38 : IsDhSk7003 (tRnd 38 32) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hT0 := (transparent_randTerm 0 32).mpr (by decide)
  have hT5 := (transparent_randTerm 5 32).mpr (by decide)
  have hT10 := (transparent_randTerm 10 32).mpr (by decide)
  have hT22 := (transparent_randTerm 22 32).mpr (by decide)
  have hT24 := (transparent_randTerm 24 32).mpr (by decide)
  have hT38 := (transparent_randTerm 38 32).mpr (by decide)
  have hpk0 := shiftTermReady_dhPk hr0
  have hpk1 := shiftTermReady_dhPk hr5
  have hpk2 := shiftTermReady_dhPk hr10
  have hek := shiftTermReady_dhPk hr22
  have hpk4 := shiftTermReady_dhPk hr24
  have hpk5 := shiftTermReady_dhPk hr38
  have ⟨hct, hss⟩ := shiftTermReady_kemEncap (shiftTermReady_kemPk_16 (P := IsDhSk7003)) hr23
  have hdh1 := shiftTermReady_agree_dhPk hr10 hr0 hT10 hT0 hP10 hP0
  have hdh2 := shiftTermReady_agree_dhPk hr5 hr22 hT5 hT22 hP5 hP22
  have hdh3 := shiftTermReady_agree_dhPk hr10 hr22 hT10 hT22 hP10 hP22
  have hikm : ShiftTermReady IsDhSk7003
      (pqxdhIkm (agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2) := by
    unfold pqxdhIkm; dsimp only
    exact shiftTermReady_concat (shiftTermReady_lit _)
      (shiftTermReady_concat hdh1 (shiftTermReady_concat hdh2 (shiftTermReady_concat hdh3 hss)))
  have ⟨hrkI, hckI, hpqrI⟩ := shiftTermReady_pqxdhKdf hikm
  have hmyIkA := shiftTermReady_serializedIk hpk0
  have hpeerIkA := shiftTermReady_serializedIk hpk1
  have ⟨hstA0Rk, hstA0Cks⟩ := shiftTermReady_createChain_dhPk hrkI hr10 hr24 hT10 hT24 hP10 hP24
  have hstA0Sid := shiftTermReady_concat hpk4 hrkI
  have hstA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr :=
    shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)
  have hkey0 : ShiftTermReady IsDhSk7003 key0Pure :=
    shiftTermReady_spqrChainKey hpqrI (shiftTermReady_lit _) (shiftTermReady_lit _)
  have ⟨hstA1Spqr, _, hpqMsg1⟩ := shiftTermReady_spqrSend hstA0Spqr hr32
  have ⟨hstA1Cks, hseedA0⟩ := shiftTermReady_kdfCk hstA0Cks
  have ⟨ha0Ck, ha0Mk, ha0Iv⟩ := shiftTermReady_trMsgKeys hkey0 hseedA0
  have hwire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire :=
    shiftTermReady_trWire hpk4 (shiftTermReady_sym ha0Ck ha0Iv hr31) hpqMsg1
  have hencMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64) :=
    shiftTermReady_concat hwire1 (shiftTermReady_computeMac ha0Mk hmyIkA hpeerIkA hwire1)
  have ⟨hstB1Rk_raw, hstB1Cks_raw⟩ :=
    shiftTermReady_createChain_dhPk hstA0Rk hr24 hr38 hT24 hT38 hP24 hP38
  have hstB1Rk : ShiftTermReady IsDhSk7003 (stB1Pure 64).rk := by
    rw [stB1Pure_rk_eq 64]; exact hstB1Rk_raw
  have hstB1Cks : ShiftTermReady IsDhSk7003 (stB1Pure 64).cks := by
    rw [stB1Pure_cks_eq 64]; exact hstB1Cks_raw
  have hstB1Sid : ShiftTermReady IsDhSk7003 (stB1Pure 64).sid := by
    rw [stB1Pure_sid_eq 64]; exact hstA0Sid
  have hstB1Spqr : ShiftTermReady IsDhSk7003 (stB1Pure 64).spqr :=
    shiftTermReady_spqrRecvSt (shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)) hpqMsg1
  have hcB'Ck : ShiftTermReady IsDhSk7003 (cB'Pure 64).chainKey := by
    rw [cB'Pure_chainKey_eq 64]; exact hstA1Cks
  exact {
    ek := hek, ct := hct, rkInit := hrkI, ckInit := hckI, pqrInit := hpqrI,
    stA0MyIk := hmyIkA, stA0PeerIk := hpeerIkA, stA0Rk := hstA0Rk, stA0Dhs := hr24,
    stA0Cks := hstA0Cks, stA0Sid := hstA0Sid, stA0Spqr := hstA0Spqr,
    spk := hpk2, pk4 := hpk4, pk5 := hpk5, key0 := hkey0, pqMsg1 := hpqMsg1,
    stA1Cks := hstA1Cks, stA1Spqr := hstA1Spqr, wire1 := hwire1, encMsg1 := hencMsg1,
    seedA0 := hseedA0, stB1MyIk := hpeerIkA, stB1PeerIk := hmyIkA, stB1Rk := hstB1Rk,
    stB1Dhs := hr38, stB1Cks := hstB1Cks, stB1Sid := hstB1Sid, stB1Spqr := hstB1Spqr,
    cB'Ck := hcB'Ck
  }

/-! ## 2. Shared TR State Proxy-Root & `noPostPqSt_7003` & Event-2 Read Helpers -/

theorem stA0_proxyRoots_ready :
    ∀ u ∈ trStateProxyRoots ⟨"alice", stA0Pure⟩, ShiftTermReady IsDhSk7003 u := by
  have tr := base7003TermsReady
  exact shiftTermReady_trStateProxyRoots_oneRecv "alice" stA0Pure _ rfl fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tr.stA0MyIk
    · exact tr.stA0PeerIk
    · exact tr.stA0Rk
    · exact tr.stA0Dhs
    · exact tr.stA0Cks
    · exact tr.stA0Sid
    · exact tr.stA0Spqr
    · exact tr.spk
    · exact tr.ckInit

theorem stA1_proxyRoots_ready :
    ∀ u ∈ trStateProxyRoots ⟨"alice", stA1Pure 64⟩, ShiftTermReady IsDhSk7003 u := by
  have tr := base7003TermsReady
  exact shiftTermReady_trStateProxyRoots_oneRecv "alice" (stA1Pure 64) _ rfl fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tr.stA0MyIk
    · exact tr.stA0PeerIk
    · exact tr.stA0Rk
    · exact tr.stA0Dhs
    · exact tr.stA1Cks
    · exact tr.stA0Sid
    · exact tr.stA1Spqr
    · exact tr.spk
    · exact tr.ckInit

theorem stB1_proxyRoots_ready :
    ∀ u ∈ trStateProxyRoots ⟨"bob", stB1Pure 64⟩, ShiftTermReady IsDhSk7003 u := by
  have tr := base7003TermsReady
  exact shiftTermReady_trStateProxyRoots_oneRecv "bob" (stB1Pure 64) (cB'Pure 64) rfl fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tr.stB1MyIk
    · exact tr.stB1PeerIk
    · exact tr.stB1Rk
    · exact tr.stB1Dhs
    · exact tr.stB1Cks
    · exact tr.stB1Sid
    · exact tr.stB1Spqr
    · exact tr.pk4
    · exact tr.cB'Ck

theorem storedSecrets_t4 : storedSecrets t4 = pqSecrets7003 := by
  have h45 : storedSecrets t5 = storedSecrets t4 := by
    unfold t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
    dsimp only
    simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact h45.symm.trans storedSecrets_t5

theorem noPostPqSt_7003 {r0 : ProtocolSetup} {tr0 : ExecTrace}
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpref : setupTrace r0 ≤ tr0) (hsec : storedSecrets tr0 = pqSecrets7003) :
    ∀ i, baseLen false ≤ i → tr0.getLocalStateAt PQXDHState i = none := by
  have hlen4 : (setupTrace r0).length = baseLen false := by
    rw [setupTrace_eq_t4 ha hb hopk, t4_length]; rfl
  have hsec0 : storedSecrets (setupTrace r0) = pqSecrets7003 := by
    rw [setupTrace_eq_t4 ha hb hopk]; exact storedSecrets_t4
  intro i hi
  exact noPostPqSt_of_storedSecrets_len hpref (by rw [hsec, hsec0]) i (hlen4.symm ▸ hi)

theorem not_stepReadsCollision_ev2_7003
    {interp interp' : ExternInterpretation} {ks : KeygenSetup}
    {w : Symbolic.BugInjection.PQXDHSpqrSetup}
    {dirA dirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {vis₁N : List DY.Libsignal.Composed.Refinement.VisEntry} {saltsN : List Bytes}
    {inp : HwBytes} {pKg : PreKeyFields}
    (hcompat : KeygenCompatLegacy ks w dirA dirB)
    (hwf2 : DY.Libsignal.Composed.Refinement.StepsWF (ssClean2 64)
      (setupTrace (compRecordsReal interp' w)))
    (hsh2 : StepsShiftOk (ssClean2 64) (setupTrace (compRecordsReal interp' w)))
    (hopk : w.withOpk = false)
    (hparse : parsePreKeyWire inp = some pKg)
    (hNoKyber : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen
      interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) pKg
      (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.shiftPreKeyRep
        (baseLen w.withOpk) (extraDelta w.withOpk) (xClean 64))) :
    ¬ StepReadsCollisionOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks
        ((ssClean2 64).map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))))
      vis₁N saltsN inp
      (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)
        Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003.m2Clean) := by
  let r0 := compRecordsReal interp' w
  have ha0 : r0.alice = "alice" := rfl
  have hb0 : r0.bob = "bob" := rfl
  have hopk0 : r0.withOpk = false := hopk
  have hsetupRel := shiftTraceRel_setup ks r0 hcompat.1 hcompat.2.1
    (by simp [r0, compRecordsReal]) hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
  have hr2 := (sim_steps (ssClean2 64) hsetupRel hwf2 hsh2).2
  have hle56 : t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
  have hek25 : (runTrace r0 (ssClean2 64)).getMessageSentAt 25 = some (xClean 64).ek := by
    rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact getMessageSentAt_le hle56 t5_sent_25_26.1
  have hct26 : (runTrace r0 (ssClean2 64)).getMessageSentAt 26 = some (xClean 64).ct := by
    rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact getMessageSentAt_le hle56 t5_sent_25_26.2
  have hmsg37 : (runTrace r0 (ssClean2 64)).getMessageSentAt 37 = some (xClean 64).msg := by
    rw [runTrace_ssClean2 ha0 hb0 hopk0]
    have hls := lastSent_t5_t6Clean 64
    unfold DY.Libsignal.Composed.Refinement.lastSent at hls
    rw [t6Clean_length, Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.if_pos'
      (by rw [t5_length]; omega)] at hls
    exact hls
  exact not_stepReadsCollision_bobStart_of_shift hr2 hparse hek25 hct26 hmsg37 hNoKyber

/-! ## 3. Direct `NoRand32_1` Predicate (Replaces 600-Line `noRandSize1Bool`) -/

/-- Memo invariant excluding `randTerm 32 1` (`dagShape 57`) from `(gamma' interp S g t).memo`. -/
@[expose] def NoRand32_1 (t : Bytes) : Prop :=
  ∀ interp S g, ∀ y ∈ (gamma' interp S g t).memo, y.2.1 ≠ randTerm 32 1

private theorem pack_ne_randTerm {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F Bytes) (hnone : (DY.BytesView.pack x).view? DY.Random.Random = none)
    {ts sz : Nat} : DY.BytesView.pack x ≠ randTerm ts sz := by
  intro heq
  have hv := congrArg (fun b : Bytes => b.view? DY.Random.Random) heq
  rw [hnone] at hv; dsimp only [randTerm] at hv; rw [DY.BytesView.view_pack] at hv; cases hv

theorem noRand32_1_rand {ts sz : Nat} (h : sz ≠ 1) : NoRand32_1 (randTerm ts sz) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ timestamp := ts, size := sz } : DY.Random.Random Bytes).pack).memo at hy
  unfold gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)] at hy
  dsimp only [concretizeRandom] at hy
  by_cases hz : sz = 0
  · simp only [hz, ↓reduceIte] at hy; cases hy
  · simp only [hz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hy
    subst hy; intro heq
    have hv := congrArg (fun b : Bytes => b.view? DY.Random.Random) heq
    dsimp only [randTerm] at hv; rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    injection hv with hv'; exact h (congrArg DY.Random.Random.size hv')

theorem noRand32_1_lit (ba : ByteArray) : NoRand32_1 (DY.Literal.literalToBytes ba) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ lit := ba } : DY.Literal.Literal.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq concretizeLit (concretizeAll i S g)] at hy
  simp only [concretizeLit, node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
  exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)

theorem noRand32_1_concat {a b : Bytes} (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (DY.Concat.concat a b) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)] at hy
  simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact ha i S g y h
  · exact hb i S g y h

theorem noRand32_1_dhPk {s : Bytes} (hs : NoRand32_1 s) : NoRand32_1 (dhPk s) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ sk := s } : DY.DiffieHellman.DhPk.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)] at hy
  simp only [concretizeDhPk, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons] at hy
  rcases hy with rfl | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact hs i S g y h

private theorem noRand32_1_dh_pack {p s : Bytes} (hp : NoRand32_1 p) (hs : NoRand32_1 s) :
    NoRand32_1 (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF Bytes).pack) := by
  intro i S g y hy; unfold gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)] at hy
  simp only [concretizeDh, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact hp i S g y h
  · exact hs i S g y h

theorem noRand32_1_agree_dhPk {a b : Bytes} (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (agree (dhPk a) b) := by
  have hnorm : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
    dsimp only [DY.X25519.normalizeX25519Key, dhPk, DY.DiffieHellman.CanDH.dhPk]
    rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := a } : DY.DiffieHellman.DhPk.SubF Bytes)]
  unfold agree; rw [hnorm]
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
    DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view_pack]; dsimp only; split
  · exact noRand32_1_dh_pack (noRand32_1_dhPk ha) hb
  · exact noRand32_1_dh_pack (noRand32_1_dhPk hb) ha

theorem noRand32_1_kdf {a b : Bytes} (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (DY.KdfExtract.kdfExtract a b) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)] at hy
  simp only [concretizeKdf, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact ha i S g y h
  · exact hb i S g y h

theorem noRand32_1_sym {k iv m : Bytes} (hk : NoRand32_1 k) (hiv : NoRand32_1 iv) (hm : NoRand32_1 m) :
    NoRand32_1 (DY.SymEnc.symEnc k iv m) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g)] at hy
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h | h | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact hk i S g y h
  · exact hiv i S g y h
  · exact hm i S g y h

theorem noRand32_1_trunc {a : Bytes} (ha : NoRand32_1 a) : NoRand32_1 (DY.Trunc.trunc8 a) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ input := a } : DY.Trunc.Trunc8.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)] at hy
  simp only [concretizeTrunc, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons] at hy
  rcases hy with rfl | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact ha i S g y h

theorem noRand32_1_kemPk {s : Bytes} (hs : NoRand32_1 s) : NoRand32_1 (kemPk s) := by
  intro i S g y hy
  change y ∈ (gamma' i S g ({ sk := s } : DY.PQKem.Pk.SubF Bytes).pack).memo at hy
  unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll i S g)] at hy
  simp only [concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  exact hs i S g y hy

theorem noRand32_1_kemEncap {pk e : Bytes} (hpk : NoRand32_1 pk) (he : NoRand32_1 e) :
    NoRand32_1 (kemEncap pk e).1 ∧ NoRand32_1 (kemEncap pk e).2 := by
  refine ⟨fun i S g y hy => ?_, fun i S g y hy => ?_⟩
  · change y ∈ (gamma' i S g ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF Bytes).pack).memo at hy
    unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)] at hy
    dsimp only [concretizeKemEncap] at hy; split at hy
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h | h
      · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
      · exact hpk i S g y h
      · exact he i S g y h
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      exact hy.elim (hpk i S g y) (he i S g y)
  · change y ∈ (gamma' i S g ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF Bytes).pack).memo at hy
    unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)] at hy
    dsimp only [concretizeKemSS] at hy; split at hy
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h | h
      · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
      · exact hpk i S g y h
      · exact he i S g y h
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      exact hy.elim (hpk i S g y) (he i S g y)

theorem noRand32_1_spqrInit {a p : Bytes} (ha : NoRand32_1 a) (hp : NoRand32_1 p) :
    NoRand32_1 (spqrInit a p) := by
  intro i S g y hy; unfold spqrInit gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll i S g)] at hy
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  exact hy.elim (ha i S g y) (hp i S g y)

theorem noRand32_1_spqrChainKey {a p idx : Bytes} (ha : NoRand32_1 a) (hp : NoRand32_1 p)
    (hi : NoRand32_1 idx) : NoRand32_1 (DY.Spqr.spqrChainKey a p idx) := by
  intro i S g y hy; unfold DY.Spqr.spqrChainKey gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll i S g)] at hy
  simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  rcases hy with h | h | h
  · exact ha i S g y h
  · exact hp i S g y h
  · exact hi i S g y h

theorem noRand32_1_spqrSend {st c : Bytes} (hst : NoRand32_1 st) (hc : NoRand32_1 c) :
    NoRand32_1 (spqrSend st c).1 ∧ NoRand32_1 (spqrSend st c).2.2 := by
  refine ⟨fun i S g y hy => ?_, fun i S g y hy => ?_⟩
  · change y ∈ (gamma' i S g ({ st := st, coins := c } : DY.Spqr.SendState.SubF Bytes).pack).memo at hy
    unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll i S g)] at hy
    simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hy
    exact hy.elim (hst i S g y) (hc i S g y)
  · change y ∈ (gamma' i S g ({ st := st, coins := c } : DY.Spqr.SendMsg.SubF Bytes).pack).memo at hy
    unfold gamma' at hy; rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll i S g)] at hy
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hy
    exact hy.elim (hst i S g y) (hc i S g y)

theorem noRand32_1_trWire {v : UInt8} {n p : UInt32} {rk ct pq : Bytes}
    {var : DY.TrWire.EncodingVariation}
    (hrk : NoRand32_1 rk) (hct : NoRand32_1 ct) (hpq : NoRand32_1 pq) :
    NoRand32_1 (DY.TrWire.trWireMsg v rk n p ct pq var) := by
  intro i S g y hy
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_trWireMsg] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h | h | h
  · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · exact hrk i S g y h
  · exact hct i S g y h
  · exact hpq i S g y h

theorem noRand32_1_kdfCk {ck : Bytes} (h : NoRand32_1 ck) :
    NoRand32_1 (kdfCk ck).1 ∧ NoRand32_1 (kdfCk ck).2 :=
  ⟨noRand32_1_kdf h (noRand32_1_lit _), noRand32_1_kdf h (noRand32_1_lit _)⟩

theorem noRand32_1_hkdf123 {prk info : Bytes} (hp : NoRand32_1 prk) (hi : NoRand32_1 info) :
    NoRand32_1 (hkdfBlock1 prk info) ∧ NoRand32_1 (hkdfBlock2 prk info) ∧
    NoRand32_1 (hkdfBlock3 prk info) := by
  have hb1 : NoRand32_1 (hkdfBlock1 prk info) :=
    noRand32_1_kdf hp (noRand32_1_concat hi (noRand32_1_lit _))
  have hb2 : NoRand32_1 (hkdfBlock2 prk info) :=
    noRand32_1_kdf hp (noRand32_1_concat hb1 (noRand32_1_concat hi (noRand32_1_lit _)))
  have hb3 : NoRand32_1 (hkdfBlock3 prk info) :=
    noRand32_1_kdf hp (noRand32_1_concat hb2 (noRand32_1_concat hi (noRand32_1_lit _)))
  exact ⟨hb1, hb2, hb3⟩

theorem noRand32_1_createChain_dhPk {rk a b : Bytes}
    (hrk : NoRand32_1 rk) (ha : NoRand32_1 a) (hb : NoRand32_1 b) :
    NoRand32_1 (createChain rk (dhPk a) b).1 ∧ NoRand32_1 (createChain rk (dhPk a) b).2 := by
  have h := noRand32_1_hkdf123 (noRand32_1_kdf hrk (noRand32_1_agree_dhPk ha hb))
    (noRand32_1_lit "WhisperRatchet".toUTF8)
  exact ⟨h.1, h.2.1⟩

theorem noRand32_1_trMsgKeys {s m : Bytes} (hs : NoRand32_1 s) (hm : NoRand32_1 m) :
    NoRand32_1 (trMsgKeys s m).cipherKey ∧ NoRand32_1 (trMsgKeys s m).macKey ∧
    NoRand32_1 (trMsgKeys s m).iv :=
  noRand32_1_hkdf123 (noRand32_1_kdf hs hm) (noRand32_1_lit "WhisperMessageKeys".toUTF8)

theorem noRand32_1_computeMac {mk ikS ikR w : Bytes}
    (hmk : NoRand32_1 mk) (hS : NoRand32_1 ikS) (hR : NoRand32_1 ikR) (hw : NoRand32_1 w) :
    NoRand32_1 (computeMac mk ikS ikR w) :=
  noRand32_1_trunc (noRand32_1_kdf hmk (noRand32_1_concat hS (noRand32_1_concat hR hw)))

theorem noRand32_1_pqxdhKdf {ikm : Bytes} (h : NoRand32_1 ikm) :
    NoRand32_1 (pqxdhKdf ikm).rk ∧ NoRand32_1 (pqxdhKdf ikm).ck ∧ NoRand32_1 (pqxdhKdf ikm).pqr :=
  noRand32_1_hkdf123 (noRand32_1_kdf (noRand32_1_lit _) h) (noRand32_1_lit _)

end BugInjection.Proofs.Binary.Nodes7003Common
