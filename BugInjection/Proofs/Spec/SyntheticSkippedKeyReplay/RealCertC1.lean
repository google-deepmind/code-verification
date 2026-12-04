/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Kernel Certificates C1: SPQR V1 Initial ML-KEM-768 Send (`a0 -> a1`)

Reuses the kernel-verified `CompHooks0RealMlkem.mlkem768Hybrid_eq` certificate on `mlkemSeed1`
(`ev1.coins.take 64 = mlkemSeed1`) so `RealCertC1` avoids re-evaluating `SampleNTT` / Keccak
inside `mlkem768Incremental.keyPair` and stays well under `< 2 GiB` RSS.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open Symbolic.BugInjection
open CryptoGames.MLKEM (mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1
  (KEY_GENERATION_SEED_SIZE MlKem States bytesToVector? decodeState send
   spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi toSpqrModel)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open DY.Libsignal (HwBytes)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOfSha spqrDepsWithMac_hmacFnOfSha spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrSendB spqrSendMsgB spqrSendStateB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  (mlkemDk1 mlkemDk1_length mlkemSeed0 mlkemSeed1 mlkemSeed1_length)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (sha256CompressFast_eq_spqr)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (mlkem768Bounded realSpqrSendMsg realSpqrSendMsg_eq_spqrSendMsgB
   realSpqrSendState realSpqrSendState_eq_spqrSendStateB)

@[expose] def mlkem768Fast1 : MlKem where
  keyPair seed :=
    if seed.toList == mlkemSeed1 then
      ⟨mlkemDk1, mlkemDk1_length⟩
    else
      (mlkem768Bounded 0).keyPair seed
  encaps1 := (mlkem768Bounded 0).encaps1
  encaps2 := (mlkem768Bounded 0).encaps2
  decaps := (mlkem768Bounded 0).decaps
  validPk := (mlkem768Bounded 0).validPk

private theorem mlkemSeed1_ne_seed0 : (mlkemSeed1 == mlkemSeed0) = false := by
  decide +kernel

private theorem mlkemSeed1_beq_self : (mlkemSeed1 == mlkemSeed1) = true := by
  decide +kernel

private theorem mlkem768Fast1_keyPair_seed1 (seed : List.Vector (BitVec 8) 64)
    (hs : seed.toList = mlkemSeed1) :
    mlkem768Fast1.keyPair seed = mlkem768Incremental.keyPair seed := by
  have hhyb : mlkem768Hybrid.keyPair seed = mlkem768Incremental.keyPair seed :=
    congrArg (fun K => K.keyPair seed) mlkem768Hybrid_eq
  rw [← hhyb]
  unfold mlkem768Fast1 mlkem768Hybrid
  dsimp only
  rw [hs, mlkemSeed1_ne_seed0, mlkemSeed1_beq_self]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem mlkem768Fast1_fromSeed_seed1 (seed : List.Vector (BitVec 8) 64)
    (hs : seed.toList = mlkemSeed1) :
    mlkem768Fast1.fromSeed seed = mlkem768Incremental.fromSeed seed := by
  have hkp := mlkem768Fast1_keyPair_seed1 seed hs
  apply Prod.ext
  · apply List.Vector.eq; rw [MlKem.fromSeed_hdr, MlKem.fromSeed_hdr, hkp]
  · apply Prod.ext
    · apply List.Vector.eq; rw [MlKem.fromSeed_ek, MlKem.fromSeed_ek, hkp]
    · rw [MlKem.fromSeed_dk, MlKem.fromSeed_dk, hkp]

@[expose] def isKeysUnsampledFast (st : HwBytes) : Bool :=
  match decodeState (spqrDeps sha256CompressFast mlkem768Fast1) st with
  | .ok statePb =>
    match statePb.inner with
    | some pb =>
      match States.from_pb spqrPolyApi (spqrAuthApi sha256CompressFast) pb with
      | .ok (.keysUnsampled _) => true
      | _ => false
    | none => false
  | .error _ => false

private theorem spqrSendB_fast1_eq_real {st coins : HwBytes}
    (hku : isKeysUnsampledFast st = true)
    (hc : coins.take 64 = mlkemSeed1) :
    spqrSendB sha256CompressFast mlkem768Fast1 (hmacFnOfSha sha256CompressFast) st coins =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins := by
  have hstep :
      spqrSendB sha256CompressFast mlkem768Fast1 (hmacFnOfSha sha256CompressFast) st coins =
        spqrSendB sha256CompressFast mlkem768Incremental (hmacFnOfSha sha256CompressFast) st coins := by
    unfold isKeysUnsampledFast at hku
    unfold spqrSendB spqrV1WithMac
    rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
    suffices hsend :
        (send (spqrDeps sha256CompressFast mlkem768Fast1) (spqrHkdfWith sha256CompressFast) st coins).1 =
          (send (spqrDeps sha256CompressFast mlkem768Incremental) (spqrHkdfWith sha256CompressFast) st coins).1 by
      unfold toSpqrModel
      dsimp only
      rw [hsend]
    unfold send
    have hdec : decodeState (spqrDeps sha256CompressFast mlkem768Fast1) st =
        decodeState (spqrDeps sha256CompressFast mlkem768Incremental) st := by
      unfold decodeState spqrDeps
      dsimp only
      cases st.isEmpty
      · rcases CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | _ <;> rfl
      · rfl
    rcases hd : decodeState (spqrDeps sha256CompressFast mlkem768Fast1) st with _ | statePb
    · rw [hd] at hku; cases hku
    · rw [hd] at hku
      have hd2 : decodeState (spqrDeps sha256CompressFast mlkem768Incremental) st = .ok statePb :=
        hdec.symm.trans hd
      rw [hd2]
      dsimp only at hku ⊢
      rcases hinner : statePb.inner with _ | pb
      · rfl
      · rw [hinner] at hku
        dsimp only [spqrDeps] at hku ⊢
        rcases hst : States.from_pb spqrPolyApi (spqrAuthApi sha256CompressFast) pb with err | st0
        · cases err <;> rfl
        · rw [hst] at hku
          dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
          cases st0 with
          | keysUnsampled s =>
            suffices hst_send :
                (States.keysUnsampled s).send mlkem768Fast1 coins =
                  (States.keysUnsampled s).send mlkem768Incremental coins by
              rw [hst_send]
              rcases (States.keysUnsampled s).send mlkem768Incremental coins with (_ | _) | ⟨_, _⟩ <;> rfl
            unfold States.send
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
              CryptoVerification.LibsignalSpqrV1.generate
              KEY_GENERATION_SEED_SIZE
            dsimp only
            rcases hvec : bytesToVector? 64 (coins.take 64) with _ | seed
            · rfl
            · have hveq : seed.toList = mlkemSeed1 := by
                unfold bytesToVector? at hvec
                split_ifs at hvec with hlen
                injection hvec with hs
                rw [← hs]
                exact hc
              dsimp only
              rw [mlkem768Fast1_fromSeed_seed1 seed hveq]
          | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _
          | noHeaderReceived _ | headerReceived _ | ct1Sampled _ | ekReceivedCt1Sampled _
          | ct1Acknowledged _ | ct2Sampled _ =>
            cases hku
  exact hstep.trans <|
    congrArg (fun F => spqrSendB F mlkem768Incremental (hmacFnOfSha F) st coins)
      sha256CompressFast_eq_spqr

theorem cert_spqrA0_unsampled : isKeysUnsampledFast lit_spqrA0 = true := by
  decide +kernel

theorem cert_coins1_eq_mlkemSeed1 : ev1.coins.take 64 = mlkemSeed1 := by
  decide +kernel

private theorem mlkemSeed1_take64 : mlkemSeed1.take 64 = mlkemSeed1 := by
  decide +kernel

theorem cert_spqr_send1_fast :
    spqrSendB sha256CompressFast mlkem768Fast1 (hmacFnOfSha sha256CompressFast)
      lit_spqrA0 mlkemSeed1 =
      some (lit_spqrA1, lit_spqrK1, dagBytes 22) := by
  decide +kernel

theorem realSpqrSendState_a0_eq :
    realSpqrSendState lit_spqrA0 (ev1.coins.take 64) = lit_spqrA1 := by
  have hreal := (spqrSendB_fast1_eq_real cert_spqrA0_unsampled mlkemSeed1_take64).symm.trans
    cert_spqr_send1_fast
  rw [cert_coins1_eq_mlkemSeed1, congrFun (congrFun realSpqrSendState_eq_spqrSendStateB _) _]
  unfold spqrSendStateB
  rw [hreal]

theorem realSpqrSendMsg_a0_eq :
    realSpqrSendMsg lit_spqrA0 (ev1.coins.take 64) = dagBytes 22 := by
  have hreal := (spqrSendB_fast1_eq_real cert_spqrA0_unsampled mlkemSeed1_take64).symm.trans
    cert_spqr_send1_fast
  rw [cert_coins1_eq_mlkemSeed1, congrFun (congrFun realSpqrSendMsg_eq_spqrSendMsgB _) _]
  unfold spqrSendMsgB
  rw [hreal]

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
