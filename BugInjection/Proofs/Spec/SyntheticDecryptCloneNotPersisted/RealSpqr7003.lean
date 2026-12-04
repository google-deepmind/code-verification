/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsA
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsB
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Symbolic SPQR & Trial-MAC Bridges for `DecryptCloneNotPersisted` (`RealSpqr7003.lean`)

Connects `RealSpqrMatch S` to `SemPinned2 S 64` and refutes the trial-AA `computeMac` equality on
Alice's `ownKeys` `RecvKey` terms using the private kernel certificates in `RealSpqr7003Certs{A,B}`,
keeping `SpqrEval` out of the public import closure of `RealCleanNoCol*`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003

unseal DY.Bytes

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.TripleRatchet
  (createChain kdfCk hmac hkdfBlock1 hkdfBlock2 trMsgKeys computeMac spqrA2B)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics gamma gamma' secretBytes spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast interp_x25519Pub_real gamma'_literalToBytes
   gamma_concat gamma_hmac_real gamma_trunc8)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (realSpqrInit_eq_spqrInitB spqrInitFast spqrInitFast_eq_real
   realSpqrChainKey_eq_spqrChainKeyB spqrChainKeyFast spqrChainKeyFast_eq_real
   realSpqrSendMsg_eq_spqrSendMsgB spqrSendMsgFast spqrSendMsgFast_eq_real_of_ok
   spqrSendFuelOk spqrSendStateFast spqrRecvFuelOk spqrRecvKeyFast
   gamma_spqrInit_real gamma'_spqrSendState_real gamma'_spqrRecvKey_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (setup7003 pqrBytes coins1Bytes pqMsg1Bytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (SemPinned2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
  (pk0Id pqskBId pqpkId wmkInfo1Id wmkInfo2Id ik0sId ik1sId seedAA0Id wire1M1Id)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (gClean7003 o1Pure stA0Pure pqMsg1Pure stA1Pure encSig1Pure)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
  (realBytesOf gamma_of_realTermAt realCoins32_safe_and_gamma
   RealCommonNodes mkRealCommonNodes RealM1Nodes)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsA
  (kRecvABytes spqrSendFuelOk_pqr_a2b_2 spqrChainKeyFast_pqr_a2b_1 spqrSendMsgFast_pqr_a2b_2
   spqrRecvFuelOk_stA0_0 spqrRecvKeyFast_stA0_0)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsB
  (spqrRecvFuelOk_stA1_0 spqrRecvKeyFast_stA1_0 trialAAMacBytes trialAAMacBytes_ne_mac1
   x25519Pub_aliceId_eq_pk0 realBytesOf_pqrInitId realBytesOf_pqMsg1Id)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem semPinned2_64_of_realSpqrMatch {S : OpaqueSymbolSemantics}
    (hSpqr : RealSpqrMatch S) : SemPinned2 S 64 := by
  have hSpqr' : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.RealSpqrSemantics S := hSpqr
  refine ⟨Or.inr (Or.inr rfl), ?_, ?_⟩
  · have hck : S.chainKey pqrBytes [0#8] [1#8, 0#8, 0#8, 0#8] =
        spqrChainKeyFast pqrBytes [0#8] [1#8, 0#8, 0#8, 0#8] := by
      rw [hSpqr'.2.1, realSpqrChainKey_eq_spqrChainKeyB, ← spqrChainKeyFast_eq_real]
    rw [hck]
    exact spqrChainKeyFast_pqr_a2b_1
  · have hinit : S.init pqrBytes [0#8] = spqrInitFast pqrBytes [0#8] := by
      rw [hSpqr'.1, realSpqrInit_eq_spqrInitB, ← spqrInitFast_eq_real]
    have hsm : S.sendMsg (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64) =
        spqrSendMsgFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64) := by
      rw [hSpqr'.2.2.2.2.1, realSpqrSendMsg_eq_spqrSendMsgB,
          ← spqrSendMsgFast_eq_real_of_ok spqrSendFuelOk_pqr_a2b_2]
    rw [hinit, hsm]
    exact spqrSendMsgFast_pqr_a2b_2

theorem hikA_pub_eq_pk0 {interp : ExternInterpretation} {r : ProtocolSetup}
    (hs0 : secretBytes r 0 = setup7003.aliceId) (hReal : RealPrimsMatch interp) :
    DY.Libsignal.Composed.Refinement.pubBytes interp r.ikASecBytes = realBytesOf pk0Id := by
  unfold DY.Libsignal.Composed.Refinement.pubBytes
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
  rw [hs0]
  have hlen : setup7003.aliceId.length = 32 := by decide
  rw [interp_x25519Pub_real hReal hlen]
  exact x25519Pub_aliceId_eq_pk0

private theorem gamma_ownA_eq_kRecvA {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId) (hsem2 : SemPinned2 S 64) :
    let g := gClean7003 false 64 0
    gamma interp S g (({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes kRecvABytes ∧
    gamma interp S g (({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes kRecvABytes := by
  let g := gClean7003 false 64 0
  have hSpqr' : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.RealSpqrSemantics S := hSpqr
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have ha2b : gamma interp S g spqrA2B = [0#8] := by
    unfold spqrA2B DY.Spqr.encodeSpqrDirectionParams gamma
    rw [gamma'_literalToBytes]; rfl
  have hpqr : gamma interp S g o1Pure.keys.pqr = pqrBytes :=
    (gamma_of_realTermAt cn.pqrInit).trans realBytesOf_pqrInitId
  have hstA0_gam : gamma interp S g stA0Pure.spqr = spqrInitFast pqrBytes [0#8] := by
    change gamma interp S g (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B) = _
    rw [gamma_spqrInit_real interp g hSpqr', hpqr, ha2b]
  have hc64_gam : gamma interp S g (tRnd 32 64) = coins1Bytes.take 64 :=
    (realCoins32_safe_and_gamma (interp := interp) (S := S) (pts := [tRnd 31 32]) (Nat.le_refl 64)).2
  have hok_send : spqrSendFuelOk 2 (gamma interp S g stA0Pure.spqr)
      (gamma interp S g (tRnd 32 64)) = true := by
    rw [hstA0_gam, hc64_gam]; exact spqrSendFuelOk_pqr_a2b_2
  have hstA1_gam : gamma interp S g (stA1Pure 64).spqr =
      spqrSendStateFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64) := by
    change (gamma' interp S g (({ st := stA0Pure.spqr, coins := tRnd 32 64 } :
      DY.Spqr.SendState.SubF DY.Bytes).pack)).bytes = _
    rw [gamma'_spqrSendState_real interp g hSpqr' hok_send]
    change spqrSendStateFast 2 (gamma interp S g stA0Pure.spqr)
      (gamma interp S g (tRnd 32 64)) = _
    rw [hstA0_gam, hc64_gam]
  have hpqMsg_gam : gamma interp S g (pqMsg1Pure 64) = pqMsg1Bytes :=
    (gamma_of_realTermAt cn.pqMsg1).trans realBytesOf_pqMsg1Id
  have hok_r0 : spqrRecvFuelOk 0 (gamma interp S g stA0Pure.spqr)
      (gamma interp S g (pqMsg1Pure 64)) = true := by
    rw [hstA0_gam, hpqMsg_gam]; exact spqrRecvFuelOk_stA0_0
  have hok_r1 : spqrRecvFuelOk 0 (gamma interp S g (stA1Pure 64).spqr)
      (gamma interp S g (pqMsg1Pure 64)) = true := by
    rw [hstA1_gam, hpqMsg_gam]; exact spqrRecvFuelOk_stA1_0
  refine ⟨?_, ?_⟩
  · change (gamma' interp S g (({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } :
      DY.Spqr.RecvKey.SubF DY.Bytes).pack)).bytes = spqrKeyBytes kRecvABytes
    rw [gamma'_spqrRecvKey_real interp g hSpqr' hok_r0]
    change spqrKeyBytes (spqrRecvKeyFast 0 (gamma interp S g stA0Pure.spqr)
      (gamma interp S g (pqMsg1Pure 64))) = _
    rw [hstA0_gam, hpqMsg_gam, spqrRecvKeyFast_stA0_0]
  · change (gamma' interp S g (({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } :
      DY.Spqr.RecvKey.SubF DY.Bytes).pack)).bytes = spqrKeyBytes kRecvABytes
    rw [gamma'_spqrRecvKey_real interp g hSpqr' hok_r1]
    change spqrKeyBytes (spqrRecvKeyFast 0 (gamma interp S g (stA1Pure 64).spqr)
      (gamma interp S g (pqMsg1Pure 64))) = _
    rw [hstA1_gam, hpqMsg_gam, spqrRecvKeyFast_stA1_0]

private theorem gamma_computeMac_trialAA_ne_mac1 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {pts : List DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (cn : RealCommonNodes interp S pts 64)
    (mn : RealM1Nodes interp S pts 64)
    {k_own : DY.Bytes}
    (hk : gamma interp S (gClean7003 false 64 0) k_own = spqrKeyBytes kRecvABytes) :
    let g := gClean7003 false 64 0
    let seed := (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2
    gamma interp S g
        (computeMac (trMsgKeys k_own seed).macKey
          stA0Pure.peerIk stA0Pure.myIk (encSig1Pure 64).2.wire) ≠
      gamma interp S g (encSig1Pure 64).2.mac := by
  intro g seed
  have hprk : gamma interp S g (hmac k_own seed) =
      hmacSha256Fast (spqrKeyBytes kRecvABytes) (realBytesOf seedAA0Id) := by
    rw [gamma_hmac_real S g hReal, hk, gamma_of_realTermAt mn.seedAA0]
  have hw1 : gamma interp S g
      (DY.Concat.concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
        (DY.Libsignal.TripleRatchet.litByte 1)) = realBytesOf wmkInfo1Id :=
    gamma_of_realTermAt cn.wmkInfo1
  have hw2 : gamma interp S g
      (DY.Concat.concat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
        (DY.Libsignal.TripleRatchet.litByte 2)) = realBytesOf wmkInfo2Id :=
    gamma_of_realTermAt cn.wmkInfo2
  have hck : gamma interp S g
      (hkdfBlock1 (hmac k_own seed) (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")) =
      hmacSha256Fast (hmacSha256Fast (spqrKeyBytes kRecvABytes) (realBytesOf seedAA0Id))
        (realBytesOf wmkInfo1Id) := by
    unfold hkdfBlock1
    rw [gamma_hmac_real S g hReal, hprk, hw1]
  have hmk : gamma interp S g (trMsgKeys k_own seed).macKey =
      hmacSha256Fast (hmacSha256Fast (spqrKeyBytes kRecvABytes) (realBytesOf seedAA0Id))
        (hmacSha256Fast (hmacSha256Fast (spqrKeyBytes kRecvABytes) (realBytesOf seedAA0Id))
          (realBytesOf wmkInfo1Id) ++ realBytesOf wmkInfo2Id) := by
    dsimp only [trMsgKeys]
    unfold hkdfBlock2
    rw [gamma_hmac_real S g hReal, gamma_concat, hprk, hck, hw2]
  have hpIk : gamma interp S g stA0Pure.peerIk = realBytesOf ik1sId :=
    gamma_of_realTermAt cn.ik1s
  have hmIk : gamma interp S g stA0Pure.myIk = realBytesOf ik0sId :=
    gamma_of_realTermAt cn.ik0s
  have hwire : gamma interp S g (encSig1Pure 64).2.wire = realBytesOf wire1M1Id :=
    gamma_of_realTermAt mn.wire1
  have hmac_lhs : gamma interp S g
      (computeMac (trMsgKeys k_own seed).macKey
        stA0Pure.peerIk stA0Pure.myIk (encSig1Pure 64).2.wire) = trialAAMacBytes := by
    unfold computeMac trialAAMacBytes
    simp only [forceListBV8_eq]
    rw [gamma_trunc8, gamma_hmac_real S g hReal, gamma_concat, gamma_concat,
        hmk, hpIk, hmIk, hwire]
  rw [hmac_lhs, gamma_of_realTermAt mn.mac1]
  exact trialAAMacBytes_ne_mac1

theorem gamma_computeMac_ownA_ne_mac1 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {pts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId) (hsem2 : SemPinned2 S 64)
    (cn : RealCommonNodes interp S pts 64)
    (mn : RealM1Nodes interp S pts 64)
    {k_own : DY.Bytes}
    (hk_own : k_own ∈
      [ ({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
        ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ]) :
    let g := gClean7003 false 64 0
    let seed := (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2
    gamma interp S g
        (computeMac (trMsgKeys k_own seed).macKey
          stA0Pure.peerIk stA0Pure.myIk (encSig1Pure 64).2.wire) ≠
      gamma interp S g (encSig1Pure 64).2.mac := by
  intro g seed
  obtain ⟨hrk0, hrk1⟩ := gamma_ownA_eq_kRecvA hc hReal hSpqr hkpk hsem2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_own
  rcases hk_own with rfl | rfl
  · exact gamma_computeMac_trialAA_ne_mac1 hReal cn mn hrk0
  · exact gamma_computeMac_trialAA_ne_mac1 hReal cn mn hrk1

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003
