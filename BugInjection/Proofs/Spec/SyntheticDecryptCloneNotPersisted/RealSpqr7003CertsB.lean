/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.SpqrEval
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsA
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Kernel SPQR & MAC Certificates Part B (`RealSpqr7003CertsB.lean`)

Isolates post-send `spqrSendStateFast` + `spqrRecvFast` kernel evaluations, the concrete trial MAC
inequality `trialAAMacBytes ≠ realBytesOf mac1M1Id`, and cached `setup7003.aliceId` X25519 public
key equality so every module stays well below `-M 4096`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsB

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (hmacSha256Fast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrInitFast spqrSendStateFast spqrRecvFuelOk spqrRecvKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (setup7003 pqrBytes coins1Bytes pqMsg1Bytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
  (pk0Id pqrInitId pqMsg1Id wmkInfo1Id wmkInfo2Id ik0sId ik1sId seedAA0Id wire1M1Id mac1M1Id)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (realBytesOf x25519PubBytesFast7003 x25519PubBytesFast7003_eq)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsA
  (kRecvABytes)

theorem spqrRecvFuelOk_stA1_0 :
    spqrRecvFuelOk 0
      (spqrSendStateFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64))
      pqMsg1Bytes = true := by
  rfl_kernel

private theorem spqrRecvKeyFast_stA1_0_beq :
    (spqrRecvKeyFast 0
      (spqrSendStateFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64))
      pqMsg1Bytes == kRecvABytes) = true := by
  rfl_kernel

theorem spqrRecvKeyFast_stA1_0 :
    spqrRecvKeyFast 0
      (spqrSendStateFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64))
      pqMsg1Bytes = kRecvABytes :=
  beq_iff_eq.mp spqrRecvKeyFast_stA1_0_beq

@[expose] def trialAAMacBytes : HwBytes :=
  forceListBV8 (hmacSha256Fast (spqrKeyBytes kRecvABytes) (realBytesOf seedAA0Id)) fun prk =>
  forceListBV8 (hmacSha256Fast prk (realBytesOf wmkInfo1Id)) fun ck =>
  forceListBV8 (hmacSha256Fast prk (ck ++ realBytesOf wmkInfo2Id)) fun mk =>
  (hmacSha256Fast mk (realBytesOf ik1sId ++ (realBytesOf ik0sId ++ realBytesOf wire1M1Id))).take 8

private theorem trialAAMacBytes_bne_mac1 :
    (trialAAMacBytes != realBytesOf mac1M1Id) = true := by
  rfl_kernel

theorem trialAAMacBytes_ne_mac1 : trialAAMacBytes ≠ realBytesOf mac1M1Id :=
  bne_iff_ne.mp trialAAMacBytes_bne_mac1

private theorem x25519Pub7003_aliceId_beq_pk0 :
    (x25519PubBytesFast7003 setup7003.aliceId == realBytesOf pk0Id) = true := by
  rfl_kernel

theorem x25519Pub_aliceId_eq_pk0 :
    x25519PubBytesFast setup7003.aliceId = realBytesOf pk0Id := by
  rw [← x25519PubBytesFast7003_eq]
  exact beq_iff_eq.mp x25519Pub7003_aliceId_beq_pk0

private theorem realBytesOf_pqrInitId_beq : (realBytesOf pqrInitId == pqrBytes) = true := by
  rfl_kernel

theorem realBytesOf_pqrInitId : realBytesOf pqrInitId = pqrBytes :=
  beq_iff_eq.mp realBytesOf_pqrInitId_beq

private theorem realBytesOf_pqMsg1Id_beq : (realBytesOf pqMsg1Id == pqMsg1Bytes) = true := by
  rfl_kernel

theorem realBytesOf_pqMsg1Id : realBytesOf pqMsg1Id = pqMsg1Bytes :=
  beq_iff_eq.mp realBytesOf_pqMsg1Id_beq

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsB
