/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma

/-!
# Structural `ShiftOkEv`, `TrialCtxOk`, `hNoPost`, and Anchor Suffixes for `EvictedChainSkippedKey`

Discharges all `NoDhFlip`-free structural shift preconditions uniformly across the 24-call clean
prefix (`ssClean`) for Call 3 (`bobStart`) and every `k ∈ whisperOrReplayIndices`:
1. `noPostPqSt_ssClean_3` and `noPostPqSt_ssClean_whisper`;
2. `ShiftOkEv` (`DhNormalized ∧ NoOpaqueInDh ∧ StrictShiftSafe ∧ NoRand11_17 ∧
   ∀ b ∈ dhSkSubterms t, ∃ ts ∈ allDhTs, b = randTerm ts 32`) closed over `allStates24`,
   `allSalts13`, `cleanSendMsg`, `visClean`, `bobTrials`, and `whisperTrials`;
3. `TrialCtxOk` for Call 3 (`bobTrials`) and every `k ∈ whisperOrReplayIndices` (`whisperTrials`);
4. `allStates24_anchor_ends0100` (`[0x01, 0x00] <:+ gamma ... (stateAnchorPair ls).2`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemDecap kemEncap kemPk kemRejKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (PQXDHState agree discontinuity errToOption pqxdhIkm pqxdhKdf pqxdhLabel serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain findRecvChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte maxReceiverChains messageVersion
   parseTrSignalMsg recvChainFor setRecvChain skippedSeeds spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup Step TrialCtx VisEntry
   availableStates bobTrials gamma gamma' honestSaltsOf ownKeys plaintextTerms preKeySpqrIndex
   randTerm runTrace setupPublic setupSecret setupTrace storedSecrets storedStates trialTerms
   whisperTrials)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (setup)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts (allDhTs)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (kemDecap_kemEncap)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (agree_comm createChain_comm encMsg encSig parse_encMsg ratchetState recvSt rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (cB'' dhsA dhsB1 ikA ikB keys1 o1 pqskB seedB0 spkB stA0 t4 t4_length)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
  (pqSecretsList t1Pure t2Pure t3Pure t4Pure t4_eq_pure)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_append_eq concatPrefixes_cons concatPrefixes_nil
   slowNat_serialize_succ slowNat_serialize_zero slowString_serialize_eq uint32_serialize_singleton)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
  (setupPublic_0 setupPublic_2 setupSecret_1 setupSecret_2)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_concat)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanPreKeyRep cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoSetup
  (setupSecret_r0_4 setupTrace_r0_eq_t4)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (bobTrials_eq_r0_real cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real honestSaltsOf_eq_r0_real
   runTrace_eq_r0_real setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
  (decSt0 storedSecrets_append_pub)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (allSalts13 allStates24 bobSkipEntry cleanSendMsg hrConfig hrStates pqKey1 pqKeyOf pqMsgOf
   recvStOf sendMsgOf sendStOf stA1c stA2c stB1c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_3 summary_at_whisperOrReplay whisperTrials_eq_of_skipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0 (sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (agree_dhPk createChain_dhPk norm_dhPk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma (o1_ct_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal (clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (nSendsClean visClean_eq_r0_real visClean_pts_and_sends)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (baseLen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 dhNormalized_concat dhNormalized_dh dhNormalized_dhPk
   dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk dhNormalized_kemSS dhNormalized_lit
   dhNormalized_randTerm dhNormalized_spqrChainKey dhNormalized_spqrInit dhNormalized_spqrRecvKey
   dhNormalized_spqrRecvSt dhNormalized_spqrSendKey dhNormalized_spqrSendMsg dhNormalized_spqrSendSt
   dhNormalized_sym dhNormalized_trWire dhNormalized_trunc dhSkSubterms dhSkSubterms_concat
   dhSkSubterms_dhPk dhSkSubterms_dh_pack dhSkSubterms_kdf dhSkSubterms_kemEncap dhSkSubterms_kemPk
   dhSkSubterms_kemSS dhSkSubterms_lit dhSkSubterms_rand dhSkSubterms_spqrChainKey
   dhSkSubterms_spqrInit dhSkSubterms_spqrRecvKey dhSkSubterms_spqrRecvSt dhSkSubterms_spqrSendKey
   dhSkSubterms_spqrSendMsg dhSkSubterms_spqrSendSt dhSkSubterms_sym dhSkSubterms_trWire
   dhSkSubterms_trunc noOpaqueInDh_concat noOpaqueInDh_dh noOpaqueInDh_dhPk noOpaqueInDh_kdf
   noOpaqueInDh_kemEncap noOpaqueInDh_kemPk noOpaqueInDh_kemSS noOpaqueInDh_lit
   noOpaqueInDh_randTerm noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit noOpaqueInDh_spqrRecvKey
   noOpaqueInDh_spqrRecvSt noOpaqueInDh_spqrSendKey noOpaqueInDh_spqrSendMsg
   noOpaqueInDh_spqrSendSt noOpaqueInDh_sym noOpaqueInDh_trWire noOpaqueInDh_trunc
   noRand11_17_concat noRand11_17_dh noRand11_17_dhPk noRand11_17_kdf noRand11_17_kemEncap
   noRand11_17_kemPk noRand11_17_kemSS noRand11_17_lit noRand11_17_randTerm
   noRand11_17_spqrChainKey noRand11_17_spqrInit noRand11_17_spqrRecvKey noRand11_17_spqrRecvSt
   noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrSendSt noRand11_17_sym
   noRand11_17_trWire noRand11_17_trunc shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg
   shiftSafe_spqrSendSt shiftSafe_trWire transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (dhNormalized_spqrRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk StrictShiftSafe macLenOk_computeMac strictShiftSafe_concat strictShiftSafe_dh
   strictShiftSafe_dhPk strictShiftSafe_kdf strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
   strictShiftSafe_kemSS strictShiftSafe_lit strictShiftSafe_randTerm strictShiftSafe_spqrInit
   strictShiftSafe_spqrRecv strictShiftSafe_sym strictShiftSafe_trunc)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (le_runSteps noPostPqSt_of_storedSecrets_len)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol (TrialCtxOk)

/-! ## 1. `hNoPost` (`getLocalStateAt PQXDHState i = none` for `i ≥ 22`) -/

private theorem storedSecrets_t4_eq : storedSecrets t4 = pqSecretsList := by
  have hnil : storedSecrets DY.Trace.nil = [] := by
    unfold storedSecrets; simp [DY.Trace.length_eq_1]
  rw [t4_eq_pure]
  simp only [t4Pure, t3Pure, t2Pure, t1Pure,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr,
    storedSecrets_append_pub, hnil,
    Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0.length_append,
    DY.Trace.length_eq_1]
  rfl

private theorem noPostPqSt_of_eq_pqSecrets {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {ss : List Step}
    (hfit : evictedCompFitsReal iw r)
    (hsec : storedSecrets (runTrace r0 ss) = pqSecretsList) :
    ∀ i, baseLen setup.withOpk ≤ i → (runTrace r ss).getLocalStateAt PQXDHState i = none := by
  have hsetup_len : (setupTrace r).length = baseLen setup.withOpk := by
    rw [setupTrace_eq_r0_real hfit, setupTrace_r0_eq_t4, t4_length]; rfl
  have hlen : (storedSecrets (runTrace r ss)).length = (storedSecrets (setupTrace r)).length := by
    rw [runTrace_eq_r0_real hfit, setupTrace_eq_r0_real hfit, setupTrace_r0_eq_t4,
        hsec, storedSecrets_t4_eq]
  intro i hi
  exact noPostPqSt_of_storedSecrets_len (le_runSteps ss (setupTrace r)) hlen i (hsetup_len ▸ hi)

theorem noPostPqSt_ssClean_3 {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) :
    ∀ i, baseLen setup.withOpk ≤ i →
      (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getLocalStateAt PQXDHState i = none :=
  noPostPqSt_of_eq_pqSecrets hfit (summary_at_3 clsReal cleanSpqrIdxs).2.1

theorem noPostPqSt_ssClean_whisper {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {k : Nat}
    (hfit : evictedCompFitsReal iw r) (hk : k ∈ whisperOrReplayIndices) :
    ∀ i, baseLen setup.withOpk ≤ i →
      (runTrace r (ssClean clsReal cleanSpqrIdxs k)).getLocalStateAt PQXDHState i = none :=
  noPostPqSt_of_eq_pqSecrets hfit (summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).2.1

/-! ## 2. `NoDhFlip`-Free Structural `ShiftOkEv` Closure -/

/-- Term preconditions for `ShiftLiftGamma.gamma'_memo_shiftTerm` plus bounded DH secret keys in
`allDhTs` (so any flipped M3 `dhPk` entry lands inside `dagBytesReal`). -/
@[expose] def ShiftOkEv (t : Bytes) : Prop :=
  DhNormalized t ∧
  NoOpaqueInDh t ∧
  StrictShiftSafe t ∧
  NoRand11_17 t ∧
  ∀ b ∈ dhSkSubterms t, ∃ ts ∈ allDhTs, b = randTerm ts 32

private theorem sm_lit (ba : ByteArray) : ShiftOkEv (DY.Literal.literalToBytes ba) :=
  ⟨dhNormalized_lit ba, noOpaqueInDh_lit ba, strictShiftSafe_lit ba, noRand11_17_lit ba,
   fun _ hb => by
     change _ ∈ dhSkSubterms ({ lit := ba } : DY.Literal.Literal.SubF Bytes).pack at hb
     rw [dhSkSubterms_lit] at hb; cases hb⟩

private theorem sm_litStr (s : String) : ShiftOkEv (lit s) := sm_lit _
private theorem sm_litByte (b : UInt8) : ShiftOkEv (litByte b) := sm_lit _

private theorem sm_rand32 (ts : Nat) : ShiftOkEv (randTerm ts 32) :=
  ⟨dhNormalized_randTerm ts 32, noOpaqueInDh_randTerm ts 32,
   strictShiftSafe_randTerm (by omega), (noRand11_17_randTerm ts 32).mpr (by omega),
   fun _ hb => by
     change _ ∈ dhSkSubterms ({ timestamp := ts, size := 32 } : DY.Random.Random Bytes).pack at hb
     rw [dhSkSubterms_rand] at hb; cases hb⟩

private theorem sm_rand_ge22 {ts sz : Nat} (hts : 22 ≤ ts) : ShiftOkEv (randTerm ts sz) :=
  ⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz,
   strictShiftSafe_randTerm (Or.inr (by omega)), (noRand11_17_randTerm ts sz).mpr (by omega),
   fun _ hb => by
     change _ ∈ dhSkSubterms ({ timestamp := ts, size := sz } : DY.Random.Random Bytes).pack at hb
     rw [dhSkSubterms_rand] at hb; cases hb⟩

private theorem sm_concat {l r : Bytes} (hl : ShiftOkEv l) (hr : ShiftOkEv r) :
    ShiftOkEv (DY.Concat.concat l r) :=
  ⟨dhNormalized_concat.mpr ⟨hl.1, hr.1⟩, noOpaqueInDh_concat.mpr ⟨hl.2.1, hr.2.1⟩,
   strictShiftSafe_concat.mpr ⟨hl.2.2.1, hr.2.2.1⟩,
   noRand11_17_concat.mpr ⟨hl.2.2.2.1, hr.2.2.2.1⟩,
   fun b hb => by
     rw [dhSkSubterms_concat, List.mem_append] at hb
     rcases hb with hb | hb
     · exact hl.2.2.2.2 b hb
     · exact hr.2.2.2.2 b hb⟩

private theorem sm_dhPk {s : Bytes} (hs : ShiftOkEv s) : ShiftOkEv (dhPk s) :=
  ⟨dhNormalized_dhPk.mpr hs.1, noOpaqueInDh_dhPk.mpr hs.2.1,
   strictShiftSafe_dhPk.mpr hs.2.2.1, noRand11_17_dhPk.mpr hs.2.2.2.1,
   fun b hb => by rw [dhSkSubterms_dhPk] at hb; exact hs.2.2.2.2 b hb⟩

private theorem dhSkSubterms_randTerm_eq (ts sz : Nat) : dhSkSubterms (randTerm ts sz) = [] :=
  dhSkSubterms_rand ⟨ts, sz⟩

private theorem sm_dh_rand {t1 t2 : Nat} (ht1 : t1 ∈ allDhTs) (ht2 : t2 ∈ allDhTs) :
    ShiftOkEv (DY.DiffieHellman.dh (dhPk (randTerm t1 32)) (randTerm t2 32)) := by
  have h1 : ShiftOkEv (randTerm t1 32) := sm_rand32 t1
  have h2 : ShiftOkEv (randTerm t2 32) := sm_rand32 t2
  have hp1 : ShiftOkEv (dhPk (randTerm t1 32)) := sm_dhPk h1
  refine ⟨dhNormalized_dh hp1.1 h2.1,
    noOpaqueInDh_dh hp1.2.1 h2.2.1 (fun s hs => by
      have hseq : s = randTerm t1 32 :=
        (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
      rw [hseq]
      exact ⟨(transparent_randTerm t1 32).mpr (by decide),
             (transparent_randTerm t2 32).mpr (by decide)⟩),
    strictShiftSafe_dh hp1.2.2.1 h2.2.2.1,
    noRand11_17_dh hp1.2.2.2.1 h2.2.2.2.1,
    fun b hb => ?_⟩
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk, DY.BytesView.view_pack] at hb
  split at hb
  · rw [dhSkSubterms_dh_pack] at hb
    dsimp only at hb
    rw [DY.BytesView.view_pack] at hb
    change b ∈ [randTerm t2 32] ++ dhSkSubterms (dhPk (randTerm t1 32)) ++
      dhSkSubterms (randTerm t2 32) at hb
    rw [dhSkSubterms_dhPk, dhSkSubterms_randTerm_eq t1 32, dhSkSubterms_randTerm_eq t2 32] at hb
    simp only [List.append_nil, List.mem_singleton] at hb
    exact ⟨t2, ht2, hb⟩
  · rw [dhSkSubterms_dh_pack] at hb
    dsimp only at hb
    rw [DY.BytesView.view_pack] at hb
    change b ∈ [randTerm t1 32] ++ dhSkSubterms (dhPk (randTerm t2 32)) ++
      dhSkSubterms (randTerm t1 32) at hb
    rw [dhSkSubterms_dhPk, dhSkSubterms_randTerm_eq t2 32, dhSkSubterms_randTerm_eq t1 32] at hb
    simp only [List.append_nil, List.mem_singleton] at hb
    exact ⟨t1, ht1, hb⟩

private theorem sm_kdf {a b : Bytes} (ha : ShiftOkEv a) (hb : ShiftOkEv b) :
    ShiftOkEv (DY.KdfExtract.kdfExtract a b) :=
  ⟨dhNormalized_kdf.mpr ⟨ha.1, hb.1⟩, noOpaqueInDh_kdf.mpr ⟨ha.2.1, hb.2.1⟩,
   strictShiftSafe_kdf.mpr ⟨ha.2.2.1, hb.2.2.1⟩,
   noRand11_17_kdf.mpr ⟨ha.2.2.2.1, hb.2.2.2.1⟩,
   fun u hu => by
     rw [dhSkSubterms_kdf, List.mem_append] at hu
     rcases hu with hu | hu
     · exact ha.2.2.2.2 u hu
     · exact hb.2.2.2.2 u hu⟩

private theorem sm_sym {k iv m : Bytes} (hk : ShiftOkEv k) (hi : ShiftOkEv iv) (hm : ShiftOkEv m) :
    ShiftOkEv (DY.SymEnc.symEnc k iv m) :=
  ⟨dhNormalized_sym.mpr ⟨hk.1, hi.1, hm.1⟩, noOpaqueInDh_sym.mpr ⟨hk.2.1, hi.2.1, hm.2.1⟩,
   strictShiftSafe_sym.mpr ⟨hk.2.2.1, hi.2.2.1, hm.2.2.1⟩,
   noRand11_17_sym.mpr ⟨hk.2.2.2.1, hi.2.2.2.1, hm.2.2.2.1⟩,
   fun u hu => by
     rw [dhSkSubterms_sym, List.mem_append, List.mem_append] at hu
     rcases hu with (hu | hu) | hu
     · exact hk.2.2.2.2 u hu
     · exact hi.2.2.2.2 u hu
     · exact hm.2.2.2.2 u hu⟩

private theorem sm_trunc {a : Bytes} (ha : ShiftOkEv a) : ShiftOkEv (DY.Trunc.trunc8 a) :=
  ⟨dhNormalized_trunc.mpr ha.1, noOpaqueInDh_trunc.mpr ha.2.1,
   strictShiftSafe_trunc.mpr ha.2.2.1, noRand11_17_trunc.mpr ha.2.2.2.1,
   fun u hu => by rw [dhSkSubterms_trunc] at hu; exact ha.2.2.2.2 u hu⟩

private theorem sm_kemPk16 : ShiftOkEv (kemPk (randTerm 16 64)) :=
  ⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64),
   noOpaqueInDh_kemPk.mpr (noOpaqueInDh_randTerm 16 64),
   strictShiftSafe_kemPk_16,
   noRand11_17_kemPk.mpr ((noRand11_17_randTerm 16 64).mpr (by decide)),
   fun u hu => by rw [dhSkSubterms_kemPk, dhSkSubterms_randTerm_eq 16 64] at hu; cases hu⟩

private theorem sm_kemEncap {pk e : Bytes} (hpk : ShiftOkEv pk) (he : ShiftOkEv e) :
    ShiftOkEv (kemEncap pk e).1 := by
  let x : DY.PQKem.Encap.SubF Bytes := ⟨pk, e⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_kemEncap.mpr ⟨hpk.1, he.1⟩, noOpaqueInDh_kemEncap.mpr ⟨hpk.2.1, he.2.1⟩,
    strictShiftSafe_kemEncap hpk.2.2.1 he.2.2.1,
    noRand11_17_kemEncap.mpr ⟨hpk.2.2.2.1, he.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_kemEncap, List.mem_append] at hu
      rcases hu with hu | hu
      · exact hpk.2.2.2.2 u hu
      · exact he.2.2.2.2 u hu⟩

private theorem sm_kemSS {pk e : Bytes} (hpk : ShiftOkEv pk) (he : ShiftOkEv e) :
    ShiftOkEv (kemEncap pk e).2 := by
  let x : DY.PQKem.SharedSecret.SubF Bytes := ⟨pk, e⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_kemSS.mpr ⟨hpk.1, he.1⟩, noOpaqueInDh_kemSS.mpr ⟨hpk.2.1, he.2.1⟩,
    strictShiftSafe_kemSS hpk.2.2.1 he.2.2.1,
    noRand11_17_kemSS.mpr ⟨hpk.2.2.2.1, he.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_kemSS, List.mem_append] at hu
      rcases hu with hu | hu
      · exact hpk.2.2.2.2 u hu
      · exact he.2.2.2.2 u hu⟩

private theorem sm_trWire (v : UInt8) {rk ct pq : Bytes} (c pc : UInt32)
    (evv : DY.TrWire.EncodingVariation)
    (hrk : ShiftOkEv rk) (hct : ShiftOkEv ct) (hpq : ShiftOkEv pq) :
    ShiftOkEv (DY.TrWire.trWireMsg v rk c pc ct pq evv) := by
  let x : DY.TrWire.TrWireMsg.SubF Bytes := ⟨v, rk, c, pc, ct, pq, evv⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_trWire.mpr ⟨hrk.1, hct.1, hpq.1⟩,
    noOpaqueInDh_trWire.mpr ⟨hrk.2.1, hct.2.1, hpq.2.1⟩,
    fun i ks g => (shiftSafe_trWire i ks g).mpr ⟨hrk.2.2.1 i ks g, hct.2.2.1 i ks g, hpq.2.2.1 i ks g⟩,
    noRand11_17_trWire.mpr ⟨hrk.2.2.2.1, hct.2.2.2.1, hpq.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_trWire, List.mem_append, List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · exact hrk.2.2.2.2 u hu
      · exact hct.2.2.2.2 u hu
      · exact hpq.2.2.2.2 u hu⟩

private theorem sm_spqrInit {ak params : Bytes} (h1 : ShiftOkEv ak) (h2 : ShiftOkEv params) :
    ShiftOkEv (DY.Spqr.spqrInit ak params) := by
  let x : DY.Spqr.InitState.SubF Bytes := ⟨ak, params⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_spqrInit.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrInit.mpr ⟨h1.2.1, h2.2.1⟩,
    fun i ks g => (shiftSafe_spqrInit i ks g).mpr ⟨h1.2.2.1 i ks g, h2.2.2.1 i ks g⟩,
    noRand11_17_spqrInit.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_spqrInit, List.mem_append] at hu
      rcases hu with hu | hu
      · exact h1.2.2.2.2 u hu
      · exact h2.2.2.2.2 u hu⟩

private theorem sm_spqrSendSt {st coins : Bytes} (h1 : ShiftOkEv st) (h2 : ShiftOkEv coins) :
    ShiftOkEv (DY.Spqr.spqrSend st coins).1 := by
  let x : DY.Spqr.SendState.SubF Bytes := ⟨st, coins⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_spqrSendSt.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrSendSt.mpr ⟨h1.2.1, h2.2.1⟩,
    fun i ks g => (shiftSafe_spqrSendSt i ks g).mpr ⟨h1.2.2.1 i ks g, h2.2.2.1 i ks g⟩,
    noRand11_17_spqrSendSt.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_spqrSendSt, List.mem_append] at hu
      rcases hu with hu | hu
      · exact h1.2.2.2.2 u hu
      · exact h2.2.2.2.2 u hu⟩

private theorem sm_spqrSendKey {st coins : Bytes} (h1 : ShiftOkEv st) (h2 : ShiftOkEv coins) :
    ShiftOkEv (DY.Spqr.spqrSend st coins).2.1 := by
  simp only [DY.Spqr.spqrSend]
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    let x : DY.Spqr.SendKey.SubF Bytes := ⟨st, coins⟩
    change ShiftOkEv x.pack
    exact ⟨dhNormalized_spqrSendKey.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrSendKey.mpr ⟨h1.2.1, h2.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendKey i ks g).mpr ⟨h1.2.2.1 i ks g, h2.2.2.1 i ks g⟩,
      noRand11_17_spqrSendKey.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
      fun u hu => by
        rw [dhSkSubterms_spqrSendKey, List.mem_append] at hu
        rcases hu with hu | hu
        · exact h1.2.2.2.2 u hu
        · exact h2.2.2.2.2 u hu⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp] at h1
    have h1a : DhNormalized x.authKey ∧ DhNormalized x.params := dhNormalized_spqrInit.mp h1.1
    have h1b : NoOpaqueInDh x.authKey ∧ NoOpaqueInDh x.params := noOpaqueInDh_spqrInit.mp h1.2.1
    have h1c : StrictShiftSafe x.authKey ∧ StrictShiftSafe x.params :=
      ⟨fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h1.2.2.1 i ks g)).1,
       fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h1.2.2.1 i ks g)).2⟩
    have h1d : NoRand11_17 x.authKey ∧ NoRand11_17 x.params := noRand11_17_spqrInit.mp h1.2.2.2.1
    let y : DY.Spqr.ChainKey.SubF Bytes :=
      { authKey := x.authKey, params := x.params, idx := DY.Spqr.encodeSpqrIndexTerm 1 }
    change ShiftOkEv y.pack
    have hidx : ShiftOkEv (DY.Spqr.encodeSpqrIndexTerm 1) := sm_lit _
    exact ⟨dhNormalized_spqrChainKey.mpr ⟨h1a.1, h1a.2, hidx.1⟩,
      noOpaqueInDh_spqrChainKey.mpr ⟨h1b.1, h1b.2, hidx.2.1⟩,
      fun i ks g => (shiftSafe_spqrChainKey i ks g).mpr
        ⟨h1c.1 i ks g, h1c.2 i ks g, hidx.2.2.1 i ks g⟩,
      noRand11_17_spqrChainKey.mpr ⟨h1d.1, h1d.2, hidx.2.2.2.1⟩,
      fun u hu => by
        rw [dhSkSubterms_spqrChainKey] at hu
        dsimp only [y] at hu
        rw [List.mem_append, List.mem_append] at hu
        rcases hu with (hu | hu) | hu
        · exact h1.2.2.2.2 u (by rw [dhSkSubterms_spqrInit]; exact List.mem_append_left _ hu)
        · exact h1.2.2.2.2 u (by rw [dhSkSubterms_spqrInit]; exact List.mem_append_right _ hu)
        · exact hidx.2.2.2.2 u hu⟩

private theorem sm_spqrSendMsg {st coins : Bytes} (h1 : ShiftOkEv st) (h2 : ShiftOkEv coins) :
    ShiftOkEv (DY.Spqr.spqrSend st coins).2.2 := by
  let x : DY.Spqr.SendMsg.SubF Bytes := ⟨st, coins⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_spqrSendMsg.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrSendMsg.mpr ⟨h1.2.1, h2.2.1⟩,
    fun i ks g => (shiftSafe_spqrSendMsg i ks g).mpr ⟨h1.2.2.1 i ks g, h2.2.2.1 i ks g⟩,
    noRand11_17_spqrSendMsg.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_spqrSendMsg, List.mem_append] at hu
      rcases hu with hu | hu
      · exact h1.2.2.2.2 u hu
      · exact h2.2.2.2.2 u hu⟩

private theorem sm_spqrRecvSt {st msg : Bytes} (h1 : ShiftOkEv st) (h2 : ShiftOkEv msg) :
    ShiftOkEv (recvSt st msg) := by
  let x : DY.Spqr.RecvState.SubF Bytes := ⟨st, msg⟩
  change ShiftOkEv x.pack
  exact ⟨dhNormalized_spqrRecvSt.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrRecvSt.mpr ⟨h1.2.1, h2.2.1⟩,
    fun i ks g => (shiftSafe_spqrRecvSt i ks g).mpr ⟨h1.2.2.1 i ks g, h2.2.2.1 i ks g⟩,
    noRand11_17_spqrRecvSt.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
    fun u hu => by
      rw [dhSkSubterms_spqrRecvSt, List.mem_append] at hu
      rcases hu with hu | hu
      · exact h1.2.2.2.2 u hu
      · exact h2.2.2.2.2 u hu⟩

private theorem sm_hmac {k m : Bytes} (hk : ShiftOkEv k) (hm : ShiftOkEv m) :
    ShiftOkEv (hmac k m) := sm_kdf hk hm

private theorem sm_hkdfBlock1 {prk info : Bytes} (h1 : ShiftOkEv prk) (h2 : ShiftOkEv info) :
    ShiftOkEv (hkdfBlock1 prk info) :=
  sm_hmac h1 (sm_concat h2 (sm_litByte 1))

private theorem sm_hkdfBlock2 {prk info : Bytes} (h1 : ShiftOkEv prk) (h2 : ShiftOkEv info) :
    ShiftOkEv (hkdfBlock2 prk info) :=
  sm_hmac h1 (sm_concat (sm_hkdfBlock1 h1 h2) (sm_concat h2 (sm_litByte 2)))

private theorem sm_hkdfBlock3 {prk info : Bytes} (h1 : ShiftOkEv prk) (h2 : ShiftOkEv info) :
    ShiftOkEv (hkdfBlock3 prk info) :=
  sm_hmac h1 (sm_concat (sm_hkdfBlock2 h1 h2) (sm_concat h2 (sm_litByte 3)))

private theorem sm_kdfCk {ck : Bytes} (h : ShiftOkEv ck) :
    ShiftOkEv (kdfCk ck).1 ∧ ShiftOkEv (kdfCk ck).2 :=
  ⟨sm_hmac h (sm_litByte 2), sm_hmac h (sm_litByte 1)⟩

private theorem sm_kdfRk {rk dhOut : Bytes} (h1 : ShiftOkEv rk) (h2 : ShiftOkEv dhOut) :
    ShiftOkEv (kdfRk rk dhOut).1 ∧ ShiftOkEv (kdfRk rk dhOut).2 :=
  ⟨sm_hkdfBlock1 (sm_hmac h1 h2) (sm_litStr "WhisperRatchet"),
   sm_hkdfBlock2 (sm_hmac h1 h2) (sm_litStr "WhisperRatchet")⟩

private theorem sm_createChain_dh {rk : Bytes} {t1 t2 : Nat}
    (hrk : ShiftOkEv rk) (ht1 : t1 ∈ allDhTs) (ht2 : t2 ∈ allDhTs) :
    ShiftOkEv (createChain rk (dhPk (randTerm t1 32)) (randTerm t2 32)).1 ∧
    ShiftOkEv (createChain rk (dhPk (randTerm t1 32)) (randTerm t2 32)).2 := by
  rw [show randTerm t1 32 = rnd t1 32 from rfl, show randTerm t2 32 = rnd t2 32 from rfl,
      createChain_dhPk]
  exact sm_kdfRk hrk (sm_dh_rand ht1 ht2)

private theorem sm_trMsgKeys {salt seed : Bytes} (h1 : ShiftOkEv salt) (h2 : ShiftOkEv seed) :
    ShiftOkEv (trMsgKeys salt seed).cipherKey ∧
    ShiftOkEv (trMsgKeys salt seed).macKey ∧
    ShiftOkEv (trMsgKeys salt seed).iv :=
  ⟨sm_hkdfBlock1 (sm_hmac h1 h2) (sm_litStr "WhisperMessageKeys"),
   sm_hkdfBlock2 (sm_hmac h1 h2) (sm_litStr "WhisperMessageKeys"),
   sm_hkdfBlock3 (sm_hmac h1 h2) (sm_litStr "WhisperMessageKeys")⟩

private theorem sm_computeMac {mk sIk rIk w : Bytes}
    (h1 : ShiftOkEv mk) (h2 : ShiftOkEv sIk) (h3 : ShiftOkEv rIk) (h4 : ShiftOkEv w) :
    ShiftOkEv (computeMac mk sIk rIk w) :=
  sm_trunc (sm_hmac h1 (sm_concat h2 (sm_concat h3 h4)))

private theorem sm_chainKeyAt {ck : Bytes} (hck : ShiftOkEv ck) :
    ∀ n, ShiftOkEv (chainKeyAt ck n)
  | 0 => hck
  | n + 1 => sm_chainKeyAt (sm_kdfCk hck).1 n

private theorem sm_consumeMessageKey {c : RecvChain} {n : UInt32} {seed : Bytes} {c' : RecvChain}
    (hck : ShiftOkEv c.chainKey) (h : consumeMessageKey c n = some (seed, c')) :
    ShiftOkEv seed ∧ ShiftOkEv c'.chainKey := by
  unfold consumeMessageKey at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · injection h with hpair
        have hs := congrArg Prod.fst hpair
        have hc := congrArg Prod.snd hpair
        dsimp only at hs hc
        subst hs; subst hc
        have hcat := sm_chainKeyAt hck (n.toNat - c.index.toNat)
        exact ⟨(sm_kdfCk hcat).2, (sm_kdfCk hcat).1⟩

private theorem sm_skippedSeeds {c : RecvChain} {n : UInt32} (hck : ShiftOkEv c.chainKey) :
    ∀ s ∈ skippedSeeds c n, ShiftOkEv s := by
  unfold skippedSeeds
  intro s hs
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  exact (sm_kdfCk (sm_chainKeyAt hck k)).2

private theorem sm_trialTerms {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, ShiftOkEv s)
    (hwire : ShiftOkEv msg.wire) (hct : ShiftOkEv msg.ciphertext)
    (hpIk : ShiftOkEv ctx.peerIk) (hmIk : ShiftOkEv ctx.myIk)
    (hextra : ∀ u ∈ ctx.extra, ShiftOkEv u)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftOkEv sd) :
    ∀ t ∈ trialTerms salts msg ctx, ShiftOkEv t := by
  unfold trialTerms
  cases hs : ctx.seed? with
  | none =>
    simp only [List.append_nil]
    exact hextra
  | some sd =>
    have hsd := hseed sd hs
    intro t ht
    rcases List.mem_append.mp ht with hex | hflat
    · exact hextra t hex
    · obtain ⟨salt, hsalt, hmt⟩ := List.mem_flatMap.mp hflat
      have hmk := sm_trMsgKeys (hsalts salt hsalt) hsd
      rcases List.mem_append.mp hmt with h4 | hdec_m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · exact hmk.1
        · exact hmk.2.1
        · exact hmk.2.2
        · exact sm_computeMac hmk.2.1 hpIk hmIk hwire
      · have hdec := Option.mem_toList.mp hdec_m
        dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
        split at hdec <;> try cases hdec
        next key' iv' msg' hx =>
          split_ifs at hdec
          cases hdec
          have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF msg.ciphertext
          change msg.ciphertext.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := t } at hx
          rw [hx] at hpv
          rw [← hpv] at hct
          exact ⟨(dhNormalized_sym.mp hct.1).2.2,
            (noOpaqueInDh_sym.mp hct.2.1).2.2,
            (strictShiftSafe_sym.mp hct.2.2.1).2.2,
            (noRand11_17_sym.mp hct.2.2.2.1).2.2,
            fun u hu => hct.2.2.2.2 u (by
              change u ∈ dhSkSubterms (DY.SymEnc.symEnc key' iv' t)
              rw [dhSkSubterms_sym]
              exact List.mem_append_right _ hu)⟩

private theorem sm_concatPrefixes {ps : List Bytes} {tail : Bytes}
    (hps : ∀ p ∈ ps, ShiftOkEv p) (ht : ShiftOkEv tail) :
    ShiftOkEv (_root_.Comparse.concatPrefixes ps tail) := by
  induction ps with
  | nil => rw [concatPrefixes_nil]; exact ht
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    exact sm_concat (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))

private theorem sm_bool_ser (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      ShiftOkEv u := by
  obtain ⟨ba, _, heq⟩ := bool_serialize_singleton b
  rw [heq]; intro u hu; rw [List.mem_singleton] at hu; subst hu; exact sm_lit ba

private theorem sm_slowNat_ser :
    ∀ (n : Nat) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      ShiftOkEv u
  | 0, u, hu => by rw [slowNat_serialize_zero] at hu; exact sm_bool_ser false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ, List.mem_append] at hu
    rcases hu with h1 | h2
    · exact sm_bool_ser true u h1
    · exact sm_slowNat_ser n u h2

private theorem sm_uint32_ser (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x,
      ShiftOkEv u := by
  obtain ⟨ba, _, heq⟩ := uint32_serialize_singleton x
  rw [heq]; intro u hu; rw [List.mem_singleton] at hu; subst hu; exact sm_lit ba

private theorem sm_slowString_ser (s : String) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s,
      ShiftOkEv u := by
  rw [slowString_serialize_eq]; intro u hu
  rcases List.mem_append.mp hu with h1 | h2
  · exact sm_slowNat_ser _ u h1
  · rw [List.mem_singleton] at h2; subst h2; exact sm_lit _

private theorem sm_recvTailTerm (c : RecvChain) : ShiftOkEv (recvTailTerm c) := by
  unfold recvTailTerm
  refine sm_concatPrefixes (fun u hu => ?_) (sm_lit ByteArray.empty)
  rcases List.mem_append.mp hu with h1 | h2
  · exact sm_uint32_ser c.index u h1
  · exact sm_slowNat_ser c.rIdx u h2

private theorem mem_of_getLast?_eq_some {α : Type} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by simp at h
  | [_], a, h => by simp at h; subst h; exact List.mem_cons_self
  | x :: _ :: _, _, h => List.mem_cons_of_mem x (mem_of_getLast?_eq_some h)

private theorem sm_trStateProxyRoots {ls : DY.PersistentLocalState.LocalState TRState}
    (hmyIk : ShiftOkEv ls.state.myIk) (hpeerIk : ShiftOkEv ls.state.peerIk)
    (hrk : ShiftOkEv ls.state.rk) (hdhs : ShiftOkEv ls.state.dhs)
    (hcks : ShiftOkEv ls.state.cks) (hsid : ShiftOkEv ls.state.sid)
    (hspqr : ShiftOkEv ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, ShiftOkEv c.ratchetKey ∧ ShiftOkEv c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, ShiftOkEv r := by
  have hanc : ShiftOkEv (stateAnchorPair ls).1 ∧ ShiftOkEv (stateAnchorPair ls).2 := by
    unfold stateAnchorPair
    cases hl : ls.state.recv.getLast? with
    | none => exact ⟨hspqr, sm_lit ByteArray.empty⟩
    | some c => exact ⟨(hrecv c (mem_of_getLast?_eq_some hl)).2, sm_recvTailTerm c⟩
  intro r hr
  unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · exact sm_bool_ser true r h1
  · exact sm_bool_ser false r h2
  · exact sm_slowString_ser _ r h3
  · exact sm_slowString_ser _ r h4
  · rcases h5 with rfl | rfl | rfl | rfl | rfl
    · exact hmyIk
    · exact hpeerIk
    · exact hrk
    · exact hdhs
    · exact hcks
  · exact sm_uint32_ser _ r h6
  · exact sm_uint32_ser _ r h7
  · subst h8; exact hsid
  · exact sm_slowNat_ser _ r h9
  · rcases h10 with rfl | rfl | rfl | rfl
    · exact hspqr
    · exact sm_lit ByteArray.empty
    · exact hanc.1
    · exact hanc.2
  · obtain ⟨c, hc, hrc⟩ := h11
    rcases hrc with ((rfl | rfl) | hidx) | hridx
    · exact (hrecv c hc).1
    · exact (hrecv c hc).2
    · exact sm_uint32_ser _ r hidx
    · exact sm_slowNat_ser _ r hridx

/-! ## 3. Structural Handshake Base & Uniform `CleanStateShiftOk` Over `allStates24` -/

private theorem ev_handshake_base_shiftOkEv :
    ShiftOkEv o1.ek ∧
    ShiftOkEv o1.ct ∧
    ShiftOkEv keys1.rk ∧
    ShiftOkEv keys1.ck ∧
    ShiftOkEv keys1.pqr ∧
    ShiftOkEv stA0.myIk ∧
    ShiftOkEv stA0.peerIk ∧
    ShiftOkEv stA0.rk ∧
    ShiftOkEv stA0.dhs ∧
    ShiftOkEv stA0.cks ∧
    ShiftOkEv stA0.sid ∧
    ShiftOkEv stA0.spqr := by
  have hek_eq : o1.ek = dhPk (randTerm 22 32) := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [t4_length]; rfl
  have hek : ShiftOkEv o1.ek := hek_eq ▸ sm_dhPk (sm_rand32 22)
  have hct : ShiftOkEv o1.ct := o1_ct_eq ▸ sm_kemEncap sm_kemPk16 (sm_rand32 23)
  have hss : ShiftOkEv (kemEncap (kemPk pqskB) (randTerm 23 32)).2 :=
    sm_kemSS sm_kemPk16 (sm_rand32 23)
  have hikm : ShiftOkEv
      (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (randTerm 22 32))
        (agree (dhPk spkB) (randTerm 22 32)) none (kemEncap (kemPk pqskB) (randTerm 23 32)).2) := by
    unfold pqxdhIkm discontinuity
    rw [show randTerm 22 32 = rnd 22 32 from rfl,
        agree_dhPk spkB ikA, agree_dhPk ikB (rnd 22 32), agree_dhPk spkB (rnd 22 32)]
    exact sm_concat (sm_lit _)
      (sm_concat (sm_dh_rand (t1 := 10) (t2 := 0) (by decide) (by decide))
        (sm_concat (sm_dh_rand (t1 := 5) (t2 := 22) (by decide) (by decide))
          (sm_concat (sm_dh_rand (t1 := 10) (t2 := 22) (by decide) (by decide)) hss)))
  have hkeys_eq : keys1 = pqxdhKdf
      (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (randTerm 22 32))
        (agree (dhPk spkB) (randTerm 22 32)) none (kemEncap (kemPk pqskB) (randTerm 23 32)).2) := by
    dsimp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [t4_length]; rfl
  have hprk : ShiftOkEv (hmac zeroSalt _) := sm_hmac (sm_lit _) hikm
  have hrk : ShiftOkEv keys1.rk := hkeys_eq ▸ sm_hkdfBlock1 hprk (sm_lit _)
  have hck : ShiftOkEv keys1.ck := hkeys_eq ▸ sm_hkdfBlock2 hprk (sm_lit _)
  have hpqr : ShiftOkEv keys1.pqr := hkeys_eq ▸ sm_hkdfBlock3 hprk (sm_lit _)
  have hmyIk : ShiftOkEv stA0.myIk := sm_concat (sm_litByte 0x05) (sm_dhPk (sm_rand32 0))
  have hpeerIk : ShiftOkEv stA0.peerIk := sm_concat (sm_litByte 0x05) (sm_dhPk (sm_rand32 5))
  have hcc := sm_createChain_dh hrk (t1 := 10) (t2 := 24) (by decide) (by decide)
  have hsid : ShiftOkEv stA0.sid := sm_concat (sm_dhPk (sm_rand32 24)) hrk
  have hspqr : ShiftOkEv stA0.spqr := sm_spqrInit hpqr (sm_lit _)
  exact ⟨hek, hct, hrk, hck, hpqr, hmyIk, hpeerIk, hcc.1, sm_rand32 24, hcc.2, hsid, hspqr⟩

private structure CleanStateShiftOk (st : TRState) : Prop where
  myIk : ShiftOkEv st.myIk
  peerIk : ShiftOkEv st.peerIk
  rk : ShiftOkEv st.rk
  dhs : ∃ ts ∈ allDhTs, st.dhs = randTerm ts 32
  cks : ShiftOkEv st.cks
  sid : ShiftOkEv st.sid
  spqr : ShiftOkEv st.spqr
  recv_ne : st.recv ≠ []
  recv_ok : ∀ c ∈ st.recv,
    (∃ ts ∈ allDhTs, c.ratchetKey = dhPk (randTerm ts 32)) ∧
    ShiftOkEv c.chainKey ∧
    1 ≤ c.rIdx

private theorem cleanStateShiftOk_stA0 : CleanStateShiftOk stA0 := by
  have hb := ev_handshake_base_shiftOkEv
  refine ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    ⟨24, by decide, rfl⟩,
    hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    by decide, fun c hc => ?_⟩
  change c ∈ [{ ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }] at hc
  rw [List.mem_singleton] at hc; subst hc
  exact ⟨⟨10, by decide, rfl⟩, hb.2.2.2.1, by decide⟩

private theorem cleanStateShiftOk_sendStOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    CleanStateShiftOk (sendStOf st cl curLen) :=
  ⟨hst.myIk, hst.peerIk, hst.rk, hst.dhs, (sm_kdfCk hst.cks).1, hst.sid,
   sm_spqrSendSt hst.spqr (sm_rand_ge22 (by omega)), hst.recv_ne, hst.recv_ok⟩

private theorem cleanStateShiftOk_pqKeyOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    ShiftOkEv (pqKeyOf st cl curLen) :=
  sm_spqrSendKey hst.spqr (sm_rand_ge22 (by omega))

private theorem cleanStateShiftOk_pqMsgOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    ShiftOkEv (pqMsgOf st cl curLen) :=
  sm_spqrSendMsg hst.spqr (sm_rand_ge22 (by omega))

private theorem cleanStateShiftOk_sendMsgOf {st : TRState} {cl curLen : Nat}
    (hst : CleanStateShiftOk st) (hlen : 22 ≤ curLen) :
    ShiftOkEv (sendMsgOf st cl curLen) := by
  unfold sendMsgOf encMsg
  obtain ⟨ts, _, hdhs⟩ := hst.dhs
  have hmk := sm_trMsgKeys (cleanStateShiftOk_pqKeyOf (cl := cl) hst hlen) (sm_kdfCk hst.cks).2
  have hct := sm_sym hmk.1 hmk.2.2 (sm_rand32 curLen)
  have hwire := sm_trWire messageVersion st.ns st.pn DY.TrWire.canonicalVariation
    (hdhs ▸ sm_dhPk (sm_rand32 ts)) hct (cleanStateShiftOk_pqMsgOf (cl := cl) hst hlen)
  exact sm_concat hwire (sm_computeMac hmk.2.1 hst.myIk hst.peerIk hwire)

private theorem cleanStateShiftOk_stA1c : CleanStateShiftOk (stA1c clsReal) :=
  cleanStateShiftOk_sendStOf cleanStateShiftOk_stA0 (by decide)

private theorem cleanStateShiftOk_stA2c : CleanStateShiftOk (stA2c clsReal) :=
  cleanStateShiftOk_sendStOf cleanStateShiftOk_stA1c (by decide)

private theorem cleanStateShiftOk_stB1c : CleanStateShiftOk (stB1c clsReal) := by
  have hb := ev_handshake_base_shiftOkEv
  have hcc1 := sm_createChain_dh hb.2.2.1 (t1 := 24) (t2 := 10) (by decide) (by decide)
  have hcc2 := sm_createChain_dh hcc1.1 (t1 := 24) (t2 := 45) (by decide) (by decide)
  have hmyIk : ShiftOkEv (stB1c clsReal).myIk :=
    sm_concat (sm_litByte 0x05) (sm_dhPk (sm_rand32 5))
  have hpeerIk : ShiftOkEv (stB1c clsReal).peerIk :=
    sm_concat (sm_litByte 0x05) (sm_dhPk (sm_rand32 0))
  have hsid : ShiftOkEv (stB1c clsReal).sid := by
    have hsid_eq : (stB1c clsReal).sid = stA0.sid := by
      show DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsA)) keys1.rk = _
      rw [norm_dhPk dhsA]; rfl
    rw [hsid_eq]
    exact hb.2.2.2.2.2.2.2.2.2.2.1
  have hspqr : ShiftOkEv (stB1c clsReal).spqr :=
    sm_spqrRecvSt (sm_spqrInit hb.2.2.2.2.1 (sm_lit _))
      (cleanStateShiftOk_pqMsgOf cleanStateShiftOk_stA1c (by decide))
  refine ⟨hmyIk, hpeerIk, hcc2.1, ⟨45, by decide, rfl⟩, hcc2.2, hsid, hspqr, by decide,
    fun c hc => ?_⟩
  change c ∈ [cB''] at hc
  rw [List.mem_singleton] at hc; subst hc
  exact ⟨⟨24, by decide, rfl⟩, (sm_kdfCk (sm_kdfCk hcc1.2).1).1, by decide⟩

private theorem cleanStateShiftOk_recvStOf {rSt sSt : TRState} {cl curLen : Nat}
    (hr : CleanStateShiftOk rSt) (hs : CleanStateShiftOk sSt)
    (hlen : 22 ≤ curLen) (hnewTs : curLen + 7 ∈ allDhTs) :
    CleanStateShiftOk (recvStOf rSt sSt cl curLen) := by
  obtain ⟨tsR, htsR, hdhsR⟩ := hr.dhs
  obtain ⟨tsS, htsS, hdhsS⟩ := hs.dhs
  have hcc1 := sm_createChain_dh hr.rk htsS htsR
  have hcc2 := sm_createChain_dh hcc1.1 htsS hnewTs
  have hrecv_ne : (recvStOf rSt sSt cl curLen).recv ≠ [] := by
    unfold recvStOf decSt0 setRecvChain ratchetState
    dsimp only [DY.Libsignal.TripleRatchet.pushRecvChain]
    intro hnil
    have hlen_eq := congrArg List.length hnil
    simp only [List.length_map, List.length_drop, List.length_append, List.length_singleton,
      List.length_nil] at hlen_eq
    have hmax : maxReceiverChains = 5 := rfl
    omega
  refine ⟨hr.myIk, hr.peerIk, ?_, ⟨curLen + 7, hnewTs, rfl⟩, ?_, hr.sid, ?_, hrecv_ne, ?_⟩
  · change ShiftOkEv (createChain (createChain rSt.rk (dhPk sSt.dhs) rSt.dhs).1 (dhPk sSt.dhs)
      (rnd (curLen + 7) 32)).1
    rw [hdhsR, hdhsS]; exact hcc2.1
  · change ShiftOkEv (createChain (createChain rSt.rk (dhPk sSt.dhs) rSt.dhs).1 (dhPk sSt.dhs)
      (rnd (curLen + 7) 32)).2
    rw [hdhsR, hdhsS]; exact hcc2.2
  · exact sm_spqrRecvSt hr.spqr (cleanStateShiftOk_pqMsgOf (cl := cl) hs hlen)
  · intro c hc
    unfold recvStOf decSt0 setRecvChain ratchetState at hc
    dsimp only [DY.Libsignal.TripleRatchet.pushRecvChain] at hc
    obtain ⟨y, hy_drop, rfl⟩ := List.mem_map.mp hc
    have hy := List.mem_of_mem_drop hy_drop
    split_ifs
    · refine ⟨⟨tsS, htsS, by rw [hdhsS]⟩, ?_, by dsimp only; omega⟩
      dsimp only
      rw [hdhsR, hdhsS]
      exact (sm_kdfCk hcc1.2).1
    · rcases List.mem_append.mp hy with hy_old | hy_new
      · exact hr.recv_ok y hy_old
      · rw [List.mem_singleton] at hy_new; subst hy_new
        refine ⟨⟨tsS, htsS, by rw [hdhsS]⟩, ?_, by dsimp only; omega⟩
        dsimp only
        rw [hdhsR, hdhsS]
        exact hcc1.2

private theorem hr_newDhsTs_mem {h : Nat} (hh : h < 10) : 55 + 14 * h + 7 ∈ allDhTs := by
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 by
    omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hrConfig_shiftOk :
    ∀ h ≤ 10,
      CleanStateShiftOk (hrConfig clsReal h).2.2.1 ∧
      CleanStateShiftOk (hrConfig clsReal h).2.2.2
  | 0, _ => ⟨cleanStateShiftOk_stB1c, cleanStateShiftOk_stA2c⟩
  | h + 1, hh => by
    obtain ⟨hs, hr⟩ := hrConfig_shiftOk h (by omega)
    unfold hrConfig
    rcases hrc : hrConfig clsReal h with ⟨me, peer, sSt, rSt⟩
    rw [hrc] at hs hr
    exact ⟨cleanStateShiftOk_recvStOf hr hs (by omega) (hr_newDhsTs_mem (by omega)),
           cleanStateShiftOk_sendStOf hs (by omega)⟩

private theorem allStates24_cleanShiftOk :
    ∀ ls ∈ allStates24 clsReal, CleanStateShiftOk ls.state := by
  intro ls hls
  unfold allStates24 at hls
  rcases List.mem_append.mp hls with hinit | hhr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl | rfl | rfl
    · exact cleanStateShiftOk_stA0
    · exact cleanStateShiftOk_stA1c
    · exact cleanStateShiftOk_stA2c
    · exact cleanStateShiftOk_stB1c
  · obtain ⟨h, hh_mem, hls_h⟩ := List.mem_flatMap.mp hhr
    have hh : h < 10 := List.mem_range.mp hh_mem
    obtain ⟨hs, hr⟩ := hrConfig_shiftOk h (by omega)
    unfold hrStates at hls_h
    rcases hrc : hrConfig clsReal h with ⟨me, peer, sSt, rSt⟩
    rw [hrc] at hs hr hls_h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls_h
    rcases hls_h with rfl | rfl
    · exact cleanStateShiftOk_sendStOf hs (by omega)
    · exact cleanStateShiftOk_recvStOf hr hs (by omega) (hr_newDhsTs_mem hh)

theorem allStates24_trStateProxyRoots_shiftOk {ls : DY.PersistentLocalState.LocalState TRState}
    (hls : ls ∈ allStates24 clsReal) :
    ∀ r ∈ trStateProxyRoots ls, ShiftOkEv r := by
  have hok := allStates24_cleanShiftOk ls hls
  obtain ⟨ts, _, hdhs⟩ := hok.dhs
  exact sm_trStateProxyRoots hok.myIk hok.peerIk hok.rk (hdhs ▸ sm_rand32 ts)
    hok.cks hok.sid hok.spqr fun c hc => by
      obtain ⟨⟨ts_c, _, hrk_c⟩, hck_c, _⟩ := hok.recv_ok c hc
      exact ⟨hrk_c ▸ sm_dhPk (sm_rand32 ts_c), hck_c⟩

theorem allSalts13_shiftOk : ∀ s ∈ allSalts13 clsReal, ShiftOkEv s := by
  intro s hs
  unfold allSalts13 at hs
  rcases List.mem_append.mp hs with hinit | hhr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl | rfl
    · exact sm_lit _
    · exact cleanStateShiftOk_pqKeyOf cleanStateShiftOk_stA0 (by decide)
    · exact cleanStateShiftOk_pqKeyOf cleanStateShiftOk_stA1c (by decide)
  · obtain ⟨h, hh_mem, rfl⟩ := List.mem_map.mp hhr
    have hh : h < 10 := List.mem_range.mp hh_mem
    obtain ⟨hs_st, _⟩ := hrConfig_shiftOk h (by omega)
    exact cleanStateShiftOk_pqKeyOf hs_st (by omega)

theorem cleanSendMsg_shiftOk {j : Nat} (hj : j < 12) :
    ShiftOkEv (cleanSendMsg clsReal j) := by
  unfold cleanSendMsg
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte]; exact cleanStateShiftOk_sendMsgOf cleanStateShiftOk_stA0 (by decide)
  · by_cases hj1 : j = 1
    · simp only [hj1, ↓reduceIte]; exact cleanStateShiftOk_sendMsgOf cleanStateShiftOk_stA1c (by decide)
    · simp only [hj0, hj1, ↓reduceIte]
      obtain ⟨hs_st, _⟩ := hrConfig_shiftOk (j - 2) (by omega)
      exact cleanStateShiftOk_sendMsgOf hs_st (by omega)

theorem visClean_sends_and_pts_shiftOk {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {k : Nat}
    (hfit : evictedCompFitsReal iw r) (hk : k ≤ 24) :
    (∀ u ∈ ((visClean r clsReal k).filter (·.kind == .send)).flatMap (·.terms), ShiftOkEv u) ∧
    (∀ u ∈ plaintextTerms (visClean r clsReal k), ShiftOkEv u) := by
  rw [visClean_eq_r0_real hfit]
  obtain ⟨hpts, hsends⟩ := visClean_pts_and_sends k hk
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rcases hsends u hu with rfl | rfl | ⟨j, hj, rfl⟩
    · exact ev_handshake_base_shiftOkEv.1
    · exact ev_handshake_base_shiftOkEv.2.1
    · have hj12 : j < 12 := by unfold nSendsClean at hj; split at hj <;> (try split at hj) <;> omega
      exact cleanSendMsg_shiftOk hj12
  · rw [hpts] at hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact sm_rand32 (sendPtTs j)

/-! ## 4. `bobTrials` & `whisperTrials` `ShiftOkEv` + `TrialCtxOk` -/

@[expose] def bobCtx3Local (cls : Nat → Nat) (p : PreKeyFields) : TrialCtx :=
  let own := ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys1.pqr spqrB2A)
    (pqMsgOf (stA1c cls) (cls 1) 38) (preKeySpqrIndex p)).map (·.2)).toList
  { peerIk := serializedIk (dhPk ikA)
    myIk := serializedIk (dhPk ikB)
    extra := [keys1.rk, keys1.ck, keys1.pqr, stA0.cks, (stA2c cls).cks, (kdfCk stA0.cks).2]
    ownSalts := own
    seed? := some (kdfCk (stA1c cls).cks).2 }

theorem bobTrials_at_3_or_nil_local (cls : Nat → Nat) (tr : ExecTrace) (p : PreKeyFields)
    (hpId : p.preKeyId = none) :
    let x : PreKeyRep := ⟨o1.ek, o1.ct, cleanSendMsg cls 1⟩
    let msg1 := encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)
    bobTrials r0 tr p x msg1 = [] ∨ bobTrials r0 tr p x msg1 = [bobCtx3Local cls p] := by
  dsimp only
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm ProtocolSetup.spkSecTerm
    ProtocolSetup.ikBSecTerm ProtocolSetup.pqskSecTerm
  rw [hpId]; dsimp only
  split
  · exact .inl rfl
  · right
    have hp0 : setupPublic r0 0 = dhPk ikA := setupPublic_0 (r := r0) (by decide)
    have hp2 : setupPublic r0 2 = dhPk ikB := setupPublic_2 (r := r0) (by decide)
    have hs1 : setupSecret r0 1 = ikB := setupSecret_1 (r := r0) (by decide)
    have hs2 : setupSecret r0 2 = spkB := setupSecret_2 (r := r0) (by decide)
    have hs4 : setupSecret r0 4 = pqskB := setupSecret_r0_4
    rw [hp0, hp2, hs1, hs2, hs4]
    have hct_eq : o1.ct = (kemEncap (kemPk pqskB) (rnd 23 32)).1 := o1_ct_eq
    have hek_eq : o1.ek = dhPk (rnd 22 32) := by
      dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
      rw [t4_length]; rfl
    have hss : (errToOption (kemDecap pqskB o1.ct)).getD (kemRejKey pqskB o1.ct) =
        (kemEncap (kemPk pqskB) (rnd 23 32)).2 := by
      rw [hct_eq, kemDecap_kemEncap]; rfl
    rw [hss]
    have hkeys : pqxdhKdf (pqxdhIkm (agree (dhPk ikA) spkB) (agree o1.ek ikB)
        (agree o1.ek spkB) (Option.map (agree o1.ek) none)
        (kemEncap (kemPk pqskB) (rnd 23 32)).2) = keys1 := by
      rw [hek_eq]
      dsimp only [Option.map, keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement]
      rw [t4_length]
      rw [agree_comm ikA spkB, agree_comm (rnd 22 32) ikB, agree_comm (rnd 22 32) spkB]
      rfl
    rw [hkeys]
    have hrk : (encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)).ratchetKey =
        dhPk dhsA := rfl
    have hcnt : (encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)).counter = 1 := rfl
    have hpqm : (encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)).pqRatchet =
        pqMsgOf (stA1c cls) (cls 1) 38 := rfl
    rw [hrk, hcnt, hpqm]
    have hcc : (createChain keys1.rk (dhPk dhsA) spkB).2 = stA0.cks := by
      change (createChain keys1.rk (dhPk dhsA) spkB).2 = (createChain keys1.rk (dhPk spkB) dhsA).2
      rw [createChain_comm keys1.rk dhsA spkB]
    rw [hcc]; rfl

theorem cleanPreKeyRep_at_3_shift_props {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {p : PreKeyFields}
    (hfit : evictedCompFitsReal iw r) (hpId : p.preKeyId = none) :
    let x0 := cleanPreKeyRep r clsReal cleanSpqrIdxs
    let msg1 := encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)
    let tr0 := runTrace r (ssClean clsReal cleanSpqrIdxs 3)
    let salts0 := honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3)
    ShiftOkEv x0.ek ∧
    ShiftOkEv x0.ct ∧
    ShiftOkEv x0.msg ∧
    parseTrSignalMsg x0.msg = some msg1 ∧
    MacLenOk msg1.mac ∧
    (∀ u ∈ [x0.ek, x0.ct, x0.msg] ++ (bobTrials r tr0 p x0 msg1).flatMap (trialTerms salts0 msg1),
      ShiftOkEv u) ∧
    (∀ ctx ∈ bobTrials r tr0 p x0 msg1, TrialCtxOk ctx) := by
  have hx_eq : cleanPreKeyRep r clsReal cleanSpqrIdxs = ⟨o1.ek, o1.ct, cleanSendMsg clsReal 1⟩ :=
    (cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans
      (summary_at_3 clsReal cleanSpqrIdxs).2.2.2
  have htr_eq : runTrace r (ssClean clsReal cleanSpqrIdxs 3) =
      runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) := runTrace_eq_r0_real hfit _
  have hsalts_eq : honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3) = (allSalts13 clsReal).take 3 :=
    (honestSaltsOf_eq_r0_real hfit _).trans (summary_at_3 clsReal cleanSpqrIdxs).2.2.1
  have hb := ev_handshake_base_shiftOkEv
  have hmsg_ok := cleanSendMsg_shiftOk (j := 1) (by decide)
  have hparse : parseTrSignalMsg (cleanSendMsg clsReal 1) =
      some (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)) :=
    parse_encMsg _ _ _ _
  have hmac_ok : MacLenOk (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)).mac :=
    macLenOk_computeMac _ _ _ _
  have hbt := bobTrials_at_3_or_nil_local clsReal (runTrace r0 (ssClean clsReal cleanSpqrIdxs 3)) p hpId
  have hst1 := cleanStateShiftOk_stA1c
  have hpqm1 := cleanStateShiftOk_pqMsgOf (cl := clsReal 1) (curLen := 38) hst1 (by decide)
  refine ⟨hx_eq ▸ hb.1, hx_eq ▸ hb.2.1, hx_eq ▸ hmsg_ok, hx_eq ▸ hparse, hmac_ok, ?_, ?_⟩
  · intro u hu
    rw [hx_eq, bobTrials_eq_r0_real hfit, htr_eq, hsalts_eq] at hu
    rcases List.mem_append.mp hu with hhead | hflat
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl | rfl
      · exact hb.1
      · exact hb.2.1
      · exact hmsg_ok
    · rcases hbt with hnil | hsingle
      · rw [hnil] at hflat; cases hflat
      · rw [hsingle] at hflat
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat
        have hmk1 := sm_trMsgKeys (cleanStateShiftOk_pqKeyOf (cl := clsReal 1) (curLen := 38) hst1 (by decide))
          (sm_kdfCk hst1.cks).2
        have hct1 := sm_sym hmk1.1 hmk1.2.2 (sm_rand32 38)
        have hwire1 := sm_trWire messageVersion (stA1c clsReal).ns (stA1c clsReal).pn
          DY.TrWire.canonicalVariation (sm_dhPk (sm_rand32 24)) hct1 hpqm1
        refine sm_trialTerms
          (fun s hs => allSalts13_shiftOk s (List.mem_of_mem_take hs))
          hwire1 hct1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 ?_ ?_ u hflat
        · intro e he
          dsimp only [bobCtx3Local] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hb.2.2.1
          · exact hb.2.2.2.1
          · exact hb.2.2.2.2.1
          · exact hb.2.2.2.2.2.2.2.2.2.1
          · exact cleanStateShiftOk_stA2c.cks
          · exact (sm_kdfCk hb.2.2.2.2.2.2.2.2.2.1).2
        · intro sd hsd
          dsimp only [bobCtx3Local] at hsd
          injection hsd with hsd; subst hsd
          exact (sm_kdfCk hst1.cks).2
  · intro ctx hctx
    rw [hx_eq, bobTrials_eq_r0_real hfit, htr_eq] at hctx
    rcases hbt with hnil | hsingle
    · rw [hnil] at hctx; cases hctx
    · rw [hsingle, List.mem_singleton] at hctx; subst hctx
      have hsd1 := (sm_kdfCk hst1.cks).2
      refine ⟨hb.2.2.2.2.2.1.1, hb.2.2.2.2.2.1.2.2.1,
        hb.2.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.1.2.2.1, ?_, fun sd hsd => ?_⟩
      · intro k hk
        dsimp only [bobCtx3Local] at hk
        obtain ⟨res, hres, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hk)
        have hinit_dh : DhNormalized (DY.Spqr.spqrInit keys1.pqr spqrB2A) :=
          (dhNormalized_spqrInit (x := { authKey := keys1.pqr, params := spqrB2A })).mpr
            ⟨hb.2.2.2.2.1.1, dhNormalized_lit _⟩
        have hinit_s : StrictShiftSafe (DY.Spqr.spqrInit keys1.pqr spqrB2A) :=
          strictShiftSafe_spqrInit hb.2.2.2.2.1.2.2.1 (strictShiftSafe_lit _)
        exact ⟨(dhNormalized_spqrRecv hinit_dh hpqm1.1 hres).2,
               (strictShiftSafe_spqrRecv hinit_s hpqm1.2.2.1 hres).2⟩
      · dsimp only [bobCtx3Local] at hsd
        injection hsd with hsd; subst hsd
        exact ⟨hsd1.1, hsd1.2.2.1⟩

theorem cleanRecvTerm_whisper_shift_props {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hk : k ∈ whisperOrReplayIndices) :
    let t0 := cleanRecvTerm r clsReal cleanSpqrIdxs k
    let tr0 := runTrace r (ssClean clsReal cleanSpqrIdxs k)
    let salts0 := honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k)
    ∃ msg0 : TRSignalMsg,
      ShiftOkEv t0 ∧
      parseTrSignalMsg t0 = some msg0 ∧
      MacLenOk msg0.mac ∧
      (∀ u ∈ t0 :: (whisperTrials interp r S g tr0 msg0).flatMap (trialTerms salts0 msg0),
        ShiftOkEv u) ∧
      (∀ ctx ∈ whisperTrials interp r S g tr0 msg0, TrialCtxOk ctx) := by
  have hsum := summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk
  set j := if k = 24 then 0 else (k - 5) / 2 + 2
  have hj12 : j < 12 := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ht0_eq : cleanRecvTerm r clsReal cleanSpqrIdxs k = cleanSendMsg clsReal j :=
    (cleanRecvTerm_eq_r0_real hfit clsReal cleanSpqrIdxs k).trans hsum.2.2.2.2
  have htr_eq : runTrace r (ssClean clsReal cleanSpqrIdxs k) =
      runTrace r0 (ssClean clsReal cleanSpqrIdxs k) := runTrace_eq_r0_real hfit _
  have hsalts_eq : honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k) =
      (allSalts13 clsReal).take (if k = 24 then 13 else (k - 5) / 2 + 4) :=
    (honestSaltsOf_eq_r0_real hfit _).trans hsum.2.2.2.1
  obtain ⟨sSt, curLen, hsSt_ok, hcur_ge, hsend_eq⟩ :
      ∃ (sSt : TRState) (curLen : Nat),
        CleanStateShiftOk sSt ∧ 22 ≤ curLen ∧
        cleanSendMsg clsReal j = sendMsgOf sSt (clsReal j) curLen := by
    by_cases hk24 : k = 24
    · have hj0 : j = 0 := by simp [j, hk24]
      exact ⟨stA0, 31, cleanStateShiftOk_stA0, by decide, by rw [hj0]; rfl⟩
    · have hj_ge : 2 ≤ j := by dsimp only [j]; simp only [hk24, ↓reduceIte]; omega
      obtain ⟨hs_st, _⟩ := hrConfig_shiftOk (j - 2) (by omega)
      refine ⟨(hrConfig clsReal (j - 2)).2.2.1, 55 + 14 * (j - 2), hs_st, by omega, ?_⟩
      unfold cleanSendMsg
      simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
      have hj_eq : 2 + (j - 2) = j := by omega
      rw [hj_eq]
  let msg0 := encSig sSt (rnd (curLen + 1) (clsReal j))
    (pqKeyOf sSt (clsReal j) curLen) (rnd curLen 32)
  have hparse : parseTrSignalMsg (cleanRecvTerm r clsReal cleanSpqrIdxs k) = some msg0 := by
    rw [ht0_eq, hsend_eq]; exact parse_encMsg _ _ _ _
  have ht0_ok : ShiftOkEv (cleanRecvTerm r clsReal cleanSpqrIdxs k) :=
    ht0_eq ▸ cleanSendMsg_shiftOk hj12
  obtain ⟨tsM, htsM, hdhsM⟩ := hsSt_ok.dhs
  have hpqmM := cleanStateShiftOk_pqMsgOf (cl := clsReal j) (curLen := curLen) hsSt_ok hcur_ge
  have hmkM := sm_trMsgKeys (cleanStateShiftOk_pqKeyOf (cl := clsReal j) (curLen := curLen) hsSt_ok hcur_ge)
    (sm_kdfCk hsSt_ok.cks).2
  have hctM := sm_sym hmkM.1 hmkM.2.2 (sm_rand32 curLen)
  have hwireM := sm_trWire messageVersion sSt.ns sSt.pn DY.TrWire.canonicalVariation
    (hdhsM ▸ sm_dhPk (sm_rand32 tsM)) hctM hpqmM
  have htr_w : whisperTrials interp r S g (runTrace r (ssClean clsReal cleanSpqrIdxs k)) msg0 =
      whisperTrials interp r0 S g (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) msg0 := by
    unfold whisperTrials ownKeys availableStates storedStates
    rw [htr_eq, setupTrace_eq_r0_real hfit]
  have hctx_all : ∀ ctx ∈ whisperTrials interp r S g (runTrace r (ssClean clsReal cleanSpqrIdxs k)) msg0,
      ShiftOkEv ctx.peerIk ∧ ShiftOkEv ctx.myIk ∧
      (∀ e ∈ ctx.extra, ShiftOkEv e) ∧
      (∀ s ∈ ctx.ownSalts, DhNormalized s ∧ StrictShiftSafe s) ∧
      (∀ sd, ctx.seed? = some sd → ShiftOkEv sd) := by
    intro ctx hctx
    rw [htr_w, whisperTrials_eq_of_skipped] at hctx
    have hver : msg0.version = messageVersion := rfl
    simp only [hver, ↓reduceIte] at hctx
    obtain ⟨st, hst_avail, hctx_st⟩ := List.mem_flatMap.mp hctx
    unfold availableStates at hst_avail
    obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_avail
    rw [hsum.1] at hls_mem
    have hls_ok := allStates24_cleanShiftOk ls (List.mem_of_mem_take hls_mem)
    have hown_ok : ∀ s ∈ ownKeys r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) ls.state msg0,
        DhNormalized s ∧ StrictShiftSafe s := by
      intro s hs
      unfold ownKeys at hs
      obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hs
      have hst'_a := (List.mem_filter.mp hst'_f).1
      unfold availableStates at hst'_a
      obtain ⟨ls', hls'_m, rfl⟩ := List.mem_map.mp hst'_a
      rw [hsum.1] at hls'_m
      have hls'_ok := allStates24_cleanShiftOk ls' (List.mem_of_mem_take hls'_m)
      exact ⟨(dhNormalized_spqrRecvKey (x := { st := ls'.state.spqr, msg := msg0.pqRatchet })).mpr
               ⟨hls'_ok.spqr.1, hpqmM.1⟩,
             fun i ks g' =>
               (shiftSafe_spqrRecvKey i ks g' (x := { st := ls'.state.spqr, msg := msg0.pqRatchet })).mpr
                 ⟨hls'_ok.spqr.2.2.1 i ks g', hpqmM.2.2.1 i ks g'⟩⟩
    rw [List.map_append] at hctx_st
    rcases List.mem_append.mp hctx_st with hchains | hskip_c
    · rcases List.mem_append.mp hchains with hexist | hnew
      · obtain ⟨c, hc_filt, rfl⟩ := List.mem_map.mp hexist
        have hc_mem := (List.mem_filter.mp hc_filt).1
        have hck_ok := (hls_ok.recv_ok c hc_mem).2.1
        cases hcmk : consumeMessageKey c msg0.counter with
        | none =>
          exact ⟨hls_ok.peerIk, hls_ok.myIk,
            (fun e he => by rw [List.mem_singleton] at he; subst he; exact hck_ok),
            (fun _ hs => by cases hs),
            (fun _ hs => by cases hs)⟩
        | some sc =>
          obtain ⟨sd, c'⟩ := sc
          obtain ⟨hsd_ok, hc'_ok⟩ := sm_consumeMessageKey hck_ok hcmk
          refine ⟨hls_ok.peerIk, hls_ok.myIk, fun e he => ?_, hown_ok,
            fun sd' hs => by injection hs with hs; subst hs; exact hsd_ok⟩
          rcases List.mem_append.mp he with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact hck_ok
            · exact hc'_ok
          · exact sm_skippedSeeds hck_ok e h2
      · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hnew
        have hck_ok : ShiftOkEv c.chainKey := by
          unfold recvChainFor at hc_mem
          cases hfind : findRecvChain ls.state.toDRState.recv msg0.ratchetKey with
          | some _ => rw [hfind] at hc_mem; cases hc_mem
          | none =>
            rw [hfind] at hc_mem; dsimp only at hc_mem
            cases hlo : DY.X25519.x25519LowOrder msg0.ratchetKey with
            | true => rw [hlo] at hc_mem; cases hc_mem
            | false =>
              rw [hlo] at hc_mem
              simp only [Bool.false_eq_true, ↓reduceIte] at hc_mem
              rw [List.mem_singleton] at hc_mem; subst hc_mem
              dsimp only
              obtain ⟨tsL, htsL, hdhsL⟩ := hls_ok.dhs
              change ShiftOkEv (createChain ls.state.rk (dhPk sSt.dhs) ls.state.dhs).2
              rw [hdhsM, hdhsL]
              exact (sm_createChain_dh hls_ok.rk htsM htsL).2
        cases hcmk : consumeMessageKey c msg0.counter with
        | none =>
          exact ⟨hls_ok.peerIk, hls_ok.myIk,
            (fun e he => by rw [List.mem_singleton] at he; subst he; exact hck_ok),
            (fun _ hs => by cases hs),
            (fun _ hs => by cases hs)⟩
        | some sc =>
          obtain ⟨sd, c'⟩ := sc
          obtain ⟨hsd_ok, hc'_ok⟩ := sm_consumeMessageKey hck_ok hcmk
          refine ⟨hls_ok.peerIk, hls_ok.myIk, fun e he => ?_, hown_ok,
            fun sd' hs => by injection hs with hs; subst hs; exact hsd_ok⟩
          rcases List.mem_append.mp he with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact hck_ok
            · exact hc'_ok
          · exact sm_skippedSeeds hck_ok e h2
    · rw [hsum.2.2.1] at hskip_c
      obtain ⟨entry, hentry, hsome⟩ := List.mem_filterMap.mp hskip_c
      rw [List.mem_singleton] at hentry; subst hentry
      unfold bobSkipEntry at hsome; dsimp only at hsome
      split at hsome
      · injection hsome with hctx_eq; subst hctx_eq
        have hseedB0_ok : ShiftOkEv seedB0 := by
          have hcc := sm_createChain_dh ev_handshake_base_shiftOkEv.2.2.1 (t1 := 24) (t2 := 10)
            (by decide) (by decide)
          exact (sm_kdfCk hcc.2).2
        refine ⟨hls_ok.peerIk, hls_ok.myIk, (fun _ he => by cases he), fun s hs => ?_,
          fun sd' hs => (by injection hs with hs; subst hs; exact hseedB0_ok)⟩
        split at hs
        · exact hown_ok s hs
        · cases hs
      · cases hsome
  have hsalts_ok : ∀ s ∈ honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k), ShiftOkEv s := by
    rw [hsalts_eq]; intro s hs; exact allSalts13_shiftOk s (List.mem_of_mem_take hs)
  refine ⟨msg0, ht0_ok, hparse, macLenOk_computeMac _ _ _ _, fun u hu => ?_, fun ctx hctx => ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hflat
    · exact ht0_ok
    · obtain ⟨ctx, hctx, hu_t⟩ := List.mem_flatMap.mp hflat
      obtain ⟨hpIk, hmIk, hextra, _, hsd⟩ := hctx_all ctx hctx
      exact sm_trialTerms hsalts_ok hwireM hctM hpIk hmIk hextra hsd u hu_t
  · obtain ⟨hpIk, hmIk, _, hown, hsd⟩ := hctx_all ctx hctx
    exact ⟨hpIk.1, hpIk.2.2.1, hmIk.1, hmIk.2.2.1, hown,
      fun sd hs => ⟨(hsd sd hs).1, (hsd sd hs).2.2.1⟩⟩

/-! ## 5. Anchor `[0x01, 0x00]` Suffix Property on `allStates24` -/

private theorem bool_ser_false_local :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false =
      [litByte 0] := by
  obtain ⟨_, _, rfl, heq⟩ := bool_serialize_singleton_head false; exact heq

private theorem bool_ser_true_local :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true =
      [litByte 1] := by
  obtain ⟨_, _, rfl, heq⟩ := bool_serialize_singleton_head true; exact heq

private theorem slowNat_pos_split_local :
    ∀ (r : Nat),
      ∃ mid : List Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize (r + 1) =
          mid ++ [litByte 1, litByte 0]
  | 0 => ⟨[], by rw [slowNat_serialize_succ, slowNat_serialize_zero,
      bool_ser_true_local, bool_ser_false_local]; rfl⟩
  | r + 1 => by
    obtain ⟨mid, ih⟩ := slowNat_pos_split_local r
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, ih, List.append_assoc]⟩

private theorem gamma_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (ps : List Bytes) {s : Bytes} {sfx : HwBytes},
      sfx <:+ gamma interp S g s →
      sfx <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)
  | [], _, _, h => by rw [concatPrefixes_nil]; exact h
  | p :: ps, s, sfx, h => by
    rw [concatPrefixes_cons, gamma_concat]
    obtain ⟨pfx, hpfx⟩ := gamma_concatPrefixes_suffix ps h
    exact ⟨gamma interp S g p ++ pfx, by rw [List.append_assoc, hpfx]⟩

private theorem gamma_recvTailTerm_ends0100 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) := by
  have hr_eq : c.rIdx = (c.rIdx - 1) + 1 := by omega
  obtain ⟨mid, hmid⟩ := slowNat_pos_split_local (c.rIdx - 1)
  set s0 := DY.Concat.concat (litByte 0) (_root_.Comparse.BytesLike.empty : Bytes)
  set s1 := DY.Concat.concat (litByte 1) s0
  have hs1 : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1, s0]
    rw [gamma_concat, gamma_concat]
    have h1 : gamma interp S g (litByte 1) = [0x01#8] :=
      Symbolic.BugInjection.Proofs.RealPrims.NoCollision.gamma_litByte_eq interp S g 1
    have h0 : gamma interp S g (litByte 0) = [0x00#8] :=
      Symbolic.BugInjection.Proofs.RealPrims.NoCollision.gamma_litByte_eq interp S g 0
    have he : gamma interp S g (_root_.Comparse.BytesLike.empty : Bytes) = [] := by
      unfold gamma
      change (gamma' interp S g (DY.Literal.literalToBytes ByteArray.empty)).bytes = []
      rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes]; rfl
    rw [h1, h0, he]; rfl
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++
          mid) s1 := by
    unfold recvTailTerm
    rw [hr_eq, hmid, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  exact gamma_concatPrefixes_suffix _ ⟨[], by rw [List.nil_append, hs1]⟩

theorem allStates24_anchor_ends0100 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState TRState} (hls : ls ∈ allStates24 clsReal) :
    [0x01#8, 0x00#8] <:+
      gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2 := by
  have hok := allStates24_cleanShiftOk ls hls
  cases hl : ls.state.recv.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hok.recv_ne
  | some cLast =>
    have hmem := mem_of_getLast?_eq_some hl
    have hr := (hok.recv_ok cLast hmem).2.2
    have hanc : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
      unfold stateAnchorPair; rw [hl]
    rw [hanc]
    obtain ⟨pfx, hpfx⟩ := gamma_recvTailTerm_ends0100 (interp := interp) (S := S) (g := g) hr
    exact ⟨gamma interp S g cLast.chainKey ++ pfx, by rw [List.append_assoc, hpfx]⟩

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk
