/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCertsData
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrSend1
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrSend2
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrRecvB
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrSend5
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp40
public import BugInjection.Proofs.Spec.Common443.WsIdx1Prefix81EnumDefs
public import BugInjection.Historical.WeakState.Witness
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Aggregated Pre-Certified Real SPQR V1 & Fast Trace Constants for `Cheval26WeakStateIdx1`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts

open CryptoGames.MLKEM (mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1
  (KEY_GENERATION_SEED_SIZE MlKem States bytesToVector? decodeState send spqrAuthApi spqrDeps
   spqrHkdfWith spqrPolyApi toSpqrModel)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open DY.Libsignal (HwBytes)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOfSha spqrDepsWithMac_hmacFnOfSha spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrSendB spqrSendKeyB spqrSendMsgB spqrSendStateB)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  (mlkemSeed0 mlkemSeed1 mlkemSeed2)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (sha256CompressFast_eq_spqr)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (realSpqrSendKey realSpqrSendKey_eq_spqrSendKeyB realSpqrSendMsg realSpqrSendMsg_eq_spqrSendMsgB
   realSpqrSendState realSpqrSendState_eq_spqrSendStateB spqrSendKeyFast spqrSendMsgFast
   spqrSendStateFast)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40 (ptAt rngAt)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs (bobRng41Bytes)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts (hexBytes_ofList hexDigit)

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCertsData
  (pqr1Cert pqr2Cert st0Cert_s1 st0BobCert_s1 ck1Cert_s1 ck2Cert_s1
   st1Cert_s1 key1Cert_s1 pqMsg1Cert_s1 st2Cert_s1 salt2RawCert_s1 pqMsg2Cert_s1
   stBCert_s1 st0Cert_s2 ck1Cert_s2 st1Cert_s2 key5Cert_s2 pqMsg1Cert_s2
   st0Cert_s1_eq st0BobCert_s1_eq ck1Cert_s1_eq ck2Cert_s1_eq salt2Raw_eq_ck2_s1
   st0Cert_s2_eq ck1Cert_s2_eq send2_s1_fuelOk recvB_s1_fuelOk)
export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrRecvB (recvB_s1_state)

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCertsData
  (mlkem768HybridFast rng36Cert rng79Cert spqrSendHybridFast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend1 (send1_s1_hybrid)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend2 (send2_s1_fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend5 (send5_s2_hybrid)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

elab "rb_chars_of_hex" t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  let sLit ← Lean.Meta.whnf (← Lean.Meta.whnf e).getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

elab "rb_str_of_hex" t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  Lean.Meta.whnf (← Lean.Meta.whnf e).getAppArgs[0]!

@[expose] def rng1Chars : List Char := rb_chars_of_hex (rngAt 1)
@[expose] def rng34Chars : List Char := rb_chars_of_hex (rngAt 34)
@[expose] def pt35Chars : List Char := rb_chars_of_hex (ptAt 35)
@[expose] def rng36Chars : List Char := rb_chars_of_hex (rngAt 36)
@[expose] def pt38Chars : List Char := rb_chars_of_hex (WsIdx1CensusDefs.ptAt 38)
@[expose] def rng41Chars : List Char := rb_chars_of_hex bobRng41Bytes
@[expose] def rng44Chars : List Char := rb_chars_of_hex (rngAt 44)
@[expose] def rng77Chars : List Char := rb_chars_of_hex (rngAt 77)
@[expose] def pt78Chars : List Char := rb_chars_of_hex (ptAt 78)
@[expose] def rng79Chars : List Char := rb_chars_of_hex (rngAt 79)

abbrev aliceIdFast : HwBytes := Witnesses.Cheval26WeakStateIdx1Cli.setup.aliceId
abbrev bobIdFast : HwBytes := Witnesses.Cheval26WeakStateIdx1Cli.setup.bobId
abbrev spkFast : HwBytes := Witnesses.Cheval26WeakStateIdx1Cli.setup.spk
@[expose] def pqskFast : HwBytes := fillFresh 16 64
@[expose] def rng1Fast : HwBytes := hexBytes.go hexDigit rng1Chars
@[expose] def rng34Fast : HwBytes := hexBytes.go hexDigit rng34Chars
@[expose] def pt35Fast : HwBytes := hexBytes.go hexDigit pt35Chars
@[expose] def rng36Fast : HwBytes := hexBytes.go hexDigit rng36Chars
@[expose] def pt38Fast : HwBytes := hexBytes.go hexDigit pt38Chars
@[expose] def rng41Fast : HwBytes := hexBytes.go hexDigit rng41Chars
@[expose] def rng44Fast : HwBytes := hexBytes.go hexDigit rng44Chars
@[expose] def rng77Fast : HwBytes := hexBytes.go hexDigit rng77Chars
@[expose] def pt78Fast : HwBytes := hexBytes.go hexDigit pt78Chars
@[expose] def rng79Fast : HwBytes := hexBytes.go hexDigit rng79Chars

private theorem rng1_str : (rb_str_of_hex (rngAt 1)) = String.ofList rng1Chars := rfl
private theorem rng34_str : (rb_str_of_hex (rngAt 34)) = String.ofList rng34Chars := rfl
private theorem pt35_str : (rb_str_of_hex (ptAt 35)) = String.ofList pt35Chars := rfl
private theorem rng36_str : (rb_str_of_hex (rngAt 36)) = String.ofList rng36Chars := rfl
private theorem pt38_str : (rb_str_of_hex (WsIdx1CensusDefs.ptAt 38)) = String.ofList pt38Chars := rfl
private theorem rng41_str : (rb_str_of_hex bobRng41Bytes) = String.ofList rng41Chars := rfl
private theorem rng44_str : (rb_str_of_hex (rngAt 44)) = String.ofList rng44Chars := rfl
private theorem rng77_str : (rb_str_of_hex (rngAt 77)) = String.ofList rng77Chars := rfl
private theorem pt78_str : (rb_str_of_hex (ptAt 78)) = String.ofList pt78Chars := rfl
private theorem rng79_str : (rb_str_of_hex (rngAt 79)) = String.ofList rng79Chars := rfl

theorem aliceId_eq_fast : Witnesses.Cheval26WeakStateIdx1Cli.setup.aliceId = aliceIdFast := rfl
theorem bobId_eq_fast : Witnesses.Cheval26WeakStateIdx1Cli.setup.bobId = bobIdFast := rfl
theorem spk_eq_fast : Witnesses.Cheval26WeakStateIdx1Cli.setup.spk = spkFast := rfl
theorem rngAt1_eq_fast : rngAt 1 = rng1Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng1Chars; rw [rng1_str, hexBytes_ofList]
theorem rngAt34_eq_fast : rngAt 34 = rng34Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng34Chars; rw [rng34_str, hexBytes_ofList]
theorem ptAt35_eq_fast : ptAt 35 = pt35Fast := by
  change hexBytes _ = hexBytes.go hexDigit pt35Chars; rw [pt35_str, hexBytes_ofList]
theorem rngAt36_eq_fast : rngAt 36 = rng36Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng36Chars; rw [rng36_str, hexBytes_ofList]
theorem ptAt38_eq_fast : WsIdx1CensusDefs.ptAt 38 = pt38Fast := by
  change hexBytes _ = hexBytes.go hexDigit pt38Chars; rw [pt38_str, hexBytes_ofList]
theorem bobRng41_eq_fast : bobRng41Bytes = rng41Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng41Chars; rw [rng41_str, hexBytes_ofList]
theorem rngAt44_eq_fast : rngAt 44 = rng44Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng44Chars; rw [rng44_str, hexBytes_ofList]
theorem rngAt77_eq_fast : rngAt 77 = rng77Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng77Chars; rw [rng77_str, hexBytes_ofList]
theorem ptAt78_eq_fast : ptAt 78 = pt78Fast := by
  change hexBytes _ = hexBytes.go hexDigit pt78Chars; rw [pt78_str, hexBytes_ofList]
theorem rngAt79_eq_fast : rngAt 79 = rng79Fast := by
  change hexBytes _ = hexBytes.go hexDigit rng79Chars; rw [rng79_str, hexBytes_ofList]

private theorem rng36Fast_eq_cert : rng36Fast = rng36Cert := by decide +kernel
private theorem rng79Fast_eq_cert : rng79Fast = rng79Cert := by decide +kernel

private def isKeysUnsampledHybrid (st : HwBytes) : Bool :=
  let D := spqrDeps sha256CompressFast mlkem768HybridFast
  match decodeState D st with
  | .ok statePb =>
    match statePb.inner with
    | some pb =>
      match States.from_pb spqrPolyApi (spqrAuthApi sha256CompressFast) pb with
      | .ok (.keysUnsampled _) => true
      | _ => false
    | none => false
  | .error _ => false

private theorem mlkem768HybridFast_fromSeed_eq {seed : List.Vector (BitVec 8) 64}
    (hs : (seed.toList == mlkemSeed1 || seed.toList == mlkemSeed2) = true) :
    mlkem768HybridFast.fromSeed seed = mlkem768Incremental.fromSeed seed := by
  have hkp : mlkem768HybridFast.keyPair seed = mlkem768Incremental.keyPair seed := by
    rw [← mlkem768Hybrid_eq]
    unfold mlkem768HybridFast mlkem768Hybrid
    dsimp only
    cases h0 : (seed.toList == mlkemSeed0)
    · cases h1 : (seed.toList == mlkemSeed1)
      · cases h2 : (seed.toList == mlkemSeed2)
        · rw [h1, h2] at hs; cases hs
        · rfl
      · rfl
    · rfl
  apply Prod.ext
  · apply List.Vector.eq; rw [MlKem.fromSeed_hdr, MlKem.fromSeed_hdr, hkp]
  · apply Prod.ext
    · apply List.Vector.eq; rw [MlKem.fromSeed_ek, MlKem.fromSeed_ek, hkp]
    · rw [MlKem.fromSeed_dk, MlKem.fromSeed_dk, hkp]

private theorem spqrSendHybridFast_eq_real {st coins : HwBytes}
    (hku : isKeysUnsampledHybrid st = true)
    (hs : (coins.take 64 == mlkemSeed1 || coins.take 64 == mlkemSeed2) = true) :
    spqrSendHybridFast st coins =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins := by
  have hforce : spqrSendHybridFast st coins =
      spqrSendB sha256CompressFast mlkem768HybridFast (hmacFnOfSha sha256CompressFast) st coins := by
    unfold spqrSendHybridFast
    rcases spqrSendB sha256CompressFast mlkem768HybridFast
      (hmacFnOfSha sha256CompressFast) st coins with _ | ⟨st', k, m⟩
    · rfl
    · simp only [forceListBV8_eq, id_eq]
  rw [hforce]
  refine Eq.trans ?_
    (congrArg (fun F => spqrSendB F mlkem768Incremental (hmacFnOfSha F) st coins)
      sha256CompressFast_eq_spqr)
  unfold isKeysUnsampledHybrid at hku
  unfold spqrSendB spqrV1WithMac
  rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
  suffices hsend :
      (send (spqrDeps sha256CompressFast mlkem768HybridFast) (spqrHkdfWith sha256CompressFast)
        st coins).1 =
      (send (spqrDeps sha256CompressFast mlkem768Incremental) (spqrHkdfWith sha256CompressFast)
        st coins).1 by
    unfold toSpqrModel; dsimp only; rw [hsend]
  unfold send
  have hdec : decodeState (spqrDeps sha256CompressFast mlkem768HybridFast) st =
      decodeState (spqrDeps sha256CompressFast mlkem768Incremental) st := by
    unfold decodeState spqrDeps; dsimp only
    cases st.isEmpty
    · rcases CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | _ <;> rfl
    · rfl
  dsimp only at hku
  rcases hd : decodeState (spqrDeps sha256CompressFast mlkem768HybridFast) st with _ | statePb
  · rw [hd] at hdec; rw [← hdec]
  · rw [hd] at hku
    have hd2 : decodeState (spqrDeps sha256CompressFast mlkem768Incremental) st = .ok statePb :=
      hdec.symm.trans hd
    rw [hd2]; dsimp only at hku ⊢
    rcases hi : statePb.inner with _ | pb
    · rfl
    · rw [hi] at hku
      dsimp only [spqrDeps] at hku ⊢
      rcases hst : States.from_pb spqrPolyApi (spqrAuthApi sha256CompressFast) pb with err | st0
      · cases err <;> rfl
      · rw [hst] at hku
        cases st0 <;> try (dsimp only at hku; cases hku)
        rename_i s0
        dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
        suffices hst_send :
            (States.keysUnsampled s0).send mlkem768HybridFast coins =
              (States.keysUnsampled s0).send mlkem768Incremental coins by
          rw [hst_send]
          rcases (States.keysUnsampled s0).send mlkem768Incremental coins with
            (_ | _) | ⟨_, _⟩ <;> rfl
        unfold States.send
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
          CryptoVerification.LibsignalSpqrV1.generate
          KEY_GENERATION_SEED_SIZE
        dsimp only
        rcases hvec : bytesToVector? 64 (coins.take 64) with _ | seed
        · rfl
        · have hveq : seed.toList = coins.take 64 := by
            unfold bytesToVector? at hvec
            split_ifs at hvec with hlen
            injection hvec with hseed; rw [← hseed]; rfl
          dsimp only
          rw [mlkem768HybridFast_fromSeed_eq (hveq.symm ▸ hs)]

private theorem st0Cert_s1_ku : isKeysUnsampledHybrid st0Cert_s1 = true := by decide +kernel
private theorem st0Cert_s2_ku : isKeysUnsampledHybrid st0Cert_s2 = true := by decide +kernel
private theorem rng36Cert_seedOk :
    (rng36Cert.take 64 == mlkemSeed1 || rng36Cert.take 64 == mlkemSeed2) = true := by decide +kernel
private theorem rng79Cert_seedOk :
    (rng79Cert.take 64 == mlkemSeed1 || rng79Cert.take 64 == mlkemSeed2) = true := by decide +kernel

private theorem send1_s1_spqrSendB :
    spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st0Cert_s1 rng36Cert =
      some (st1Cert_s1, key1Cert_s1, pqMsg1Cert_s1) :=
  (spqrSendHybridFast_eq_real st0Cert_s1_ku rng36Cert_seedOk).symm.trans send1_s1_hybrid

private theorem send5_s2_spqrSendB :
    spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st0Cert_s2 rng79Cert =
      some (st1Cert_s2, key5Cert_s2, pqMsg1Cert_s2) :=
  (spqrSendHybridFast_eq_real st0Cert_s2_ku rng79Cert_seedOk).symm.trans send5_s2_hybrid

theorem send1_s1_real_state :
    realSpqrSendState st0Cert_s1 rng36Fast = st1Cert_s1 := by
  rw [rng36Fast_eq_cert, realSpqrSendState_eq_spqrSendStateB]
  unfold spqrSendStateB; rw [send1_s1_spqrSendB]

theorem send1_s1_real_key :
    realSpqrSendKey st0Cert_s1 rng36Fast = key1Cert_s1 := by
  rw [rng36Fast_eq_cert, realSpqrSendKey_eq_spqrSendKeyB]
  unfold spqrSendKeyB; rw [send1_s1_spqrSendB]

theorem send1_s1_real_msg :
    realSpqrSendMsg st0Cert_s1 rng36Fast = pqMsg1Cert_s1 := by
  rw [rng36Fast_eq_cert, realSpqrSendMsg_eq_spqrSendMsgB]
  unfold spqrSendMsgB; rw [send1_s1_spqrSendB]

theorem send2_s1_state :
    spqrSendStateFast defaultKyberFuel st1Cert_s1 [] = st2Cert_s1 := by
  unfold spqrSendStateFast; rw [send2_s1_fast]

theorem send2_s1_key :
    spqrSendKeyFast defaultKyberFuel st1Cert_s1 [] = salt2RawCert_s1 := by
  unfold spqrSendKeyFast; rw [send2_s1_fast]

theorem send2_s1_msg :
    spqrSendMsgFast defaultKyberFuel st1Cert_s1 [] = pqMsg2Cert_s1 := by
  unfold spqrSendMsgFast; rw [send2_s1_fast]

theorem send5_s2_real_state :
    realSpqrSendState st0Cert_s2 rng79Fast = st1Cert_s2 := by
  rw [rng79Fast_eq_cert, realSpqrSendState_eq_spqrSendStateB]
  unfold spqrSendStateB; rw [send5_s2_spqrSendB]

theorem send5_s2_real_key :
    realSpqrSendKey st0Cert_s2 rng79Fast = key5Cert_s2 := by
  rw [rng79Fast_eq_cert, realSpqrSendKey_eq_spqrSendKeyB]
  unfold spqrSendKeyB; rw [send5_s2_spqrSendB]

theorem send5_s2_real_msg :
    realSpqrSendMsg st0Cert_s2 rng79Fast = pqMsg1Cert_s2 := by
  rw [rng79Fast_eq_cert, realSpqrSendMsg_eq_spqrSendMsgB]
  unfold spqrSendMsgB; rw [send5_s2_spqrSendB]

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
