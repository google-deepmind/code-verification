/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.Mlkem768Eval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt

/-!
# Real SPQR V1 Semantics, Computable Bounded-Fuel Evaluators, and `gamma'` Bridges

Defines `RealSpqrSemantics S` (pinning the 7 `DY.Spqr.*` fields of `OpaqueSymbolSemantics` to real
`LibsignalSpqrV1` at `realCrypto.F`, `realPqxdhPrims.K`, and real HMAC-SHA-256), constructs a
computable bounded-fuel `MlKem` (`mlkem768Bounded`) and computable SPQR V1 evaluators
(`spqrInitFast`, `spqrChainKeyFast`, `spqrSendFast`, `spqrRecvFast`), proves unconditional
soundness for `spqrInitFast` and `spqrChainKeyFast` and exact per-call bounded-fuel soundness
(`spqrSendFuelOk`, `spqrRecvFuelOk`) for `spqrSendFast` and `spqrRecvFast`, and provides `gamma'`
and `gamma` reduction lemmas across all 7 `DY.Spqr.*` constructors.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.SpqrEval

open DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.MLKEM (mlkem768Incremental toByteVec)
open CryptoVerification.LibsignalSpqrV1
  (CIPHERTEXT2_SIZE DECAPSULATION_KEY_SIZE CIPHERTEXT1_SIZE DEFAULT_CHAIN_PARAMS
   KEY_GENERATION_SEED_SIZE SHARED_SECRET_SIZE Chain MlKem States bytesToVector? decodeState
   initialState msgPreamble recv send spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1
   spqrV1Recv toSpqrModel toSpqrRecvModel)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics concretizeAll concretizeSpqrChainKey
   concretizeSpqrInit concretizeSpqrRecvKey concretizeSpqrRecvState concretizeSpqrSendKey
   concretizeSpqrSendMsg concretizeSpqrSendState gamma gamma' opaqueNode spqrKeyBytes spqrKeyNode)
open Symbolic.Swarm.SHARED.HookAuth
  (hmacFnOfSha spqrDepsWithMac spqrDepsWithMac_hmacFnOfSha spqrV1RecvWithMac spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes
  (spqrChainKeyB spqrDirOfParams? spqrIdxOfBytes? spqrInitB spqrRecvB spqrRecvKeyB spqrRecvStateB
   spqrSendB spqrSendKeyB spqrSendMsgB spqrSendStateB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (sha256CompressFast hmacPureFast hmacPureFast_eq_fast)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (sha256CompressFast_eq_spqr)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.Mlkem768Eval
  (mlkem768DecapsBounded mlkem768Decaps_eq_of_bounded mlkem768Encaps1Bounded
   mlkem768Encaps1_eq_of_bounded mlkem768Encaps2Fast mlkem768Encaps2Fast_eq
   mlkem768KeyPairBounded mlkem768KeyPair_eq_of_bounded mlkem768ValidPkFast mlkem768ValidPkFast_eq)

/-! ## 1. `RealSpqrSemantics` Predicate (Matching `RealSpqrMatch`) -/

@[expose] noncomputable def realSpqrInit (k p : HwBytes) : HwBytes :=
  match spqrDirOfParams? p with
  | some dir =>
      match initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
        { direction := dir
          version := .v1
          minVersion := .v1
          authKey := k
          chainParams := DEFAULT_CHAIN_PARAMS } with
      | .ok st => st
      | .error _ => []
  | none => []

@[expose] def realSpqrChainKey (k p idxBytes : HwBytes) : HwBytes :=
  match spqrDirOfParams? p, spqrIdxOfBytes? idxBytes with
  | some dir, some idx =>
      match Chain.new (spqrHkdfWith realCrypto.F) k dir.switch DEFAULT_CHAIN_PARAMS.intoPb with
      | .ok chain0 =>
          match chain0.recvKey (spqrHkdfWith realCrypto.F) 0#64 idx with
          | .ok (_, key) => key
          | .error _ => []
      | .error _ => []
  | _, _ => []

@[expose] noncomputable def realSpqrSendState (st coins : HwBytes) : HwBytes :=
  match (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (st', _, _) => st'
  | none => []

@[expose] noncomputable def realSpqrSendKey (st coins : HwBytes) : HwBytes :=
  match (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (_, some v, _) => v.toList
  | _ => []

@[expose] noncomputable def realSpqrSendMsg (st coins : HwBytes) : HwBytes :=
  match (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (_, _, msg) => msg
  | none => []

@[expose] noncomputable def realSpqrRecvState (st msg : HwBytes) : HwBytes :=
  match (spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | .ok (st', _) => st'
  | .error _ => []

@[expose] noncomputable def realSpqrRecvKey (st msg : HwBytes) : HwBytes :=
  match (spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | .ok (_, some k) => k
  | _ => []

/-- Agreement of `S : OpaqueSymbolSemantics` on all seven SPQR operations (`init`, `chainKey`,
`sendState`, `sendKey`, `sendMsg`, `recvState`, `recvKey`) with the closed SPQR V1 byte model
(`CryptoVerification.LibsignalSpqrV1`) instantiated at `realCrypto.F` and `realPqxdhPrims.K`
(matching `RealSpqrMatch S` in `ElfBinding.lean` definitionally). -/
@[expose] def RealSpqrSemantics (S : OpaqueSymbolSemantics) : Prop :=
  S.init = realSpqrInit ∧
  S.chainKey = realSpqrChainKey ∧
  S.sendState = realSpqrSendState ∧
  S.sendKey = realSpqrSendKey ∧
  S.sendMsg = realSpqrSendMsg ∧
  S.recvState = realSpqrRecvState ∧
  S.recvKey = realSpqrRecvKey

/-- Alias matching `DY.Libsignal.Composed.Refinement.Cli.RealSpqrMatch` in `csutton/spec-real-spqr`. -/
abbrev RealSpqrMatch (S : OpaqueSymbolSemantics) : Prop := RealSpqrSemantics S

theorem realSpqrInit_eq_spqrInitB :
    realSpqrInit = spqrInitB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) := by
  funext k p
  unfold realSpqrInit spqrInitB
  rw [spqrDepsWithMac_hmacFnOfSha]
  rfl

theorem realSpqrChainKey_eq_spqrChainKeyB :
    realSpqrChainKey = spqrChainKeyB realCrypto.F := by
  funext k p idxBytes
  unfold realSpqrChainKey spqrChainKeyB
  rfl

theorem realSpqrSendState_eq_spqrSendStateB :
    realSpqrSendState =
      spqrSendStateB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) := by
  funext st coins
  unfold realSpqrSendState spqrSendStateB spqrSendB spqrV1WithMac
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq, spqrDepsWithMac_hmacFnOfSha]
  rcases (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K)
    (spqrHkdfWith realCrypto.F)).send st coins with _ | ⟨st', _ | v, m⟩ <;> rfl

theorem realSpqrSendKey_eq_spqrSendKeyB :
    realSpqrSendKey =
      spqrSendKeyB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) := by
  funext st coins
  unfold realSpqrSendKey spqrSendKeyB spqrSendB spqrV1WithMac
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq, spqrDepsWithMac_hmacFnOfSha]
  rcases (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K)
    (spqrHkdfWith realCrypto.F)).send st coins with _ | ⟨st', _ | v, m⟩ <;> rfl

theorem realSpqrSendMsg_eq_spqrSendMsgB :
    realSpqrSendMsg =
      spqrSendMsgB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) := by
  funext st coins
  unfold realSpqrSendMsg spqrSendMsgB spqrSendB spqrV1WithMac
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq, spqrDepsWithMac_hmacFnOfSha]
  rcases (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K)
    (spqrHkdfWith realCrypto.F)).send st coins with _ | ⟨st', _ | v, m⟩ <;> rfl

theorem realSpqrRecvState_eq_spqrRecvStateB :
    realSpqrRecvState =
      spqrRecvStateB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) := by
  funext st msg
  unfold realSpqrRecvState spqrRecvStateB spqrRecvB spqrV1RecvWithMac
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq, spqrDepsWithMac_hmacFnOfSha]
  rcases (toSpqrRecvModel (spqrDeps realCrypto.F realPqxdhPrims.K)
    (spqrHkdfWith realCrypto.F)).recv st msg with _ | ⟨st', _ | k⟩ <;> rfl

theorem realSpqrRecvKey_eq_spqrRecvKeyB :
    realSpqrRecvKey =
      spqrRecvKeyB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) := by
  funext st msg
  unfold realSpqrRecvKey spqrRecvKeyB spqrRecvB spqrV1RecvWithMac
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq, spqrDepsWithMac_hmacFnOfSha]
  rcases (toSpqrRecvModel (spqrDeps realCrypto.F realPqxdhPrims.K)
    (spqrHkdfWith realCrypto.F)).recv st msg with _ | ⟨st', _ | k⟩ <;> rfl

/-! ## 2. Computable Bounded-Fuel `MlKem` (`mlkem768Bounded`) -/

/-- Computable bounded-fuel `MlKem` backed by `maxExtra`-bounded `SampleNTT` runners for `keyPair`,
`encaps1`, `encaps2`, `decaps`, and `validPk`. -/
@[expose] def mlkem768Bounded (maxExtra : Nat) : MlKem where
  keyPair seed :=
    match mlkem768KeyPairBounded maxExtra seed.toList with
    | some dk => toByteVec 2400 dk
    | none => List.Vector.replicate 2400 0#8
  encaps1 hdr rand :=
    match mlkem768Encaps1Bounded maxExtra hdr rand.toList with
    | some (some (ct1, es, ss)) => some (toByteVec 960 ct1, toByteVec 2080 es, toByteVec 32 ss)
    | _ => none
  encaps2 es ek :=
    toByteVec 128 (mlkem768Encaps2Fast es.toList ek.toList)
  decaps dk ct1 ct2 :=
    match mlkem768DecapsBounded maxExtra dk.toList ct1.toList ct2.toList with
    | some ss => toByteVec 32 ss
    | none => List.Vector.replicate 32 0#8
  validPk hdr ek :=
    mlkem768ValidPkFast hdr ek

private theorem vec_eq_of_toByteVec {n : Nat} (v : List.Vector (BitVec 8) n) {bs : HwBytes}
    (h : v.toList = bs) : toByteVec n bs = v := by
  apply List.Vector.eq
  have hlen : bs.length = n := h ▸ v.2
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs.toByteVec_toList_of_length hlen, h]

theorem mlkem768Bounded_validPk_eq (maxExtra : Nat) :
    (mlkem768Bounded maxExtra).validPk = mlkem768Incremental.validPk := by
  funext hdr ek
  exact mlkem768ValidPkFast_eq hdr ek

theorem mlkem768Bounded_encaps2_eq (maxExtra : Nat) :
    (mlkem768Bounded maxExtra).encaps2 = mlkem768Incremental.encaps2 := by
  funext es ek
  exact (vec_eq_of_toByteVec (mlkem768Incremental.encaps2 es ek) (mlkem768Encaps2Fast_eq es ek))

@[expose] def keyPairSeedFuelOk (maxExtra : Nat) (s : HwBytes) : Bool :=
  (mlkem768KeyPairBounded maxExtra s).isSome

theorem mlkem768Bounded_keyPair_eq_of_ok {maxExtra : Nat} (seed : List.Vector (BitVec 8) 64)
    (hok : keyPairSeedFuelOk maxExtra seed.toList = true) :
    (mlkem768Bounded maxExtra).keyPair seed = mlkem768Incremental.keyPair seed := by
  unfold keyPairSeedFuelOk at hok
  unfold mlkem768Bounded
  dsimp only
  rcases hkp : mlkem768KeyPairBounded maxExtra seed.toList with _ | dk
  · rw [hkp] at hok; cases hok
  · exact vec_eq_of_toByteVec _ (mlkem768KeyPair_eq_of_bounded seed hkp)

theorem mlkem768Bounded_fromSeed_eq_of_ok {maxExtra : Nat} (seed : List.Vector (BitVec 8) 64)
    (hok : keyPairSeedFuelOk maxExtra seed.toList = true) :
    (mlkem768Bounded maxExtra).fromSeed seed = mlkem768Incremental.fromSeed seed := by
  have hkp := mlkem768Bounded_keyPair_eq_of_ok seed hok
  apply Prod.ext
  · apply List.Vector.eq; rw [MlKem.fromSeed_hdr, MlKem.fromSeed_hdr, hkp]
  · apply Prod.ext
    · apply List.Vector.eq; rw [MlKem.fromSeed_ek, MlKem.fromSeed_ek, hkp]
    · rw [MlKem.fromSeed_dk, MlKem.fromSeed_dk, hkp]

theorem mlkem768Bounded_encaps1_eq_of_ok {maxExtra : Nat} (hdr : HwBytes)
    (rand : List.Vector (BitVec 8) 32)
    (hok : (mlkem768Encaps1Bounded maxExtra hdr rand.toList).isSome = true) :
    (mlkem768Bounded maxExtra).encaps1 hdr rand = mlkem768Incremental.encaps1 hdr rand := by
  rcases he : mlkem768Encaps1Bounded maxExtra hdr rand.toList with _ | res
  · rw [he] at hok; cases hok
  · have hsound := mlkem768Encaps1_eq_of_bounded hdr rand he
    unfold mlkem768Bounded
    dsimp only
    rw [he]
    rcases res with _ | ⟨ct1, es, ss⟩
    · cases hinc : mlkem768Incremental.encaps1 hdr rand with
      | none => rfl
      | some v => rw [hinc] at hsound; cases hsound
    · cases hinc : mlkem768Incremental.encaps1 hdr rand with
      | none => rw [hinc] at hsound; cases hsound
      | some v =>
        rcases v with ⟨v1, v2, v3⟩
        rw [hinc] at hsound
        dsimp only [Option.map] at hsound
        injection hsound with hprod
        injection hprod with h1 h23
        injection h23 with h2 h3
        dsimp only
        rw [vec_eq_of_toByteVec v1 h1, vec_eq_of_toByteVec v2 h2, vec_eq_of_toByteVec v3 h3]

theorem mlkem768Bounded_decaps_eq_of_ok {maxExtra : Nat}
    (dk : List.Vector (BitVec 8) 2400)
    (ct1 : List.Vector (BitVec 8) 960)
    (ct2 : List.Vector (BitVec 8) 128)
    (hok : (mlkem768DecapsBounded maxExtra dk.toList ct1.toList ct2.toList).isSome = true) :
    (mlkem768Bounded maxExtra).decaps dk ct1 ct2 = mlkem768Incremental.decaps dk ct1 ct2 := by
  rcases hd : mlkem768DecapsBounded maxExtra dk.toList ct1.toList ct2.toList with _ | ss
  · rw [hd] at hok; cases hok
  · unfold mlkem768Bounded
    dsimp only
    rw [hd]
    exact vec_eq_of_toByteVec _ (mlkem768Decaps_eq_of_bounded dk ct1 ct2 hd)

/-! ## 3. Computable SPQR V1 Evaluators (`Init`, `ChainKey`, `Send`, `Recv`) & Soundness -/

private theorem hmacPureFn_eq_hmacFnOfSha :
    (fun k d => some (hmacPureFast k d)) = hmacFnOfSha sha256CompressFast := by
  funext k d
  unfold hmacFnOfSha
  exact congrArg some (hmacPureFast_eq_fast k d)

/-- Fast computable `spqrInitB` (0 `SampleNTT` calls, unconditionally equal to real SPQR V1). -/
@[expose] def spqrInitFast (k p : HwBytes) : HwBytes :=
  spqrInitB sha256CompressFast (mlkem768Bounded 0) (fun k d => some (hmacPureFast k d)) k p

/-- Fast computable `spqrChainKeyB` (0 `SampleNTT` calls, unconditionally equal to real SPQR V1). -/
@[expose] def spqrChainKeyFast (k p idxBytes : HwBytes) : HwBytes :=
  spqrChainKeyB sha256CompressFast k p idxBytes

private theorem spqrInitFastWith_eq (F : CryptoGames.LibsignalSession.ShaCompress) (k p : HwBytes) :
    spqrInitB F (mlkem768Bounded 0) (hmacFnOfSha F) k p =
      spqrInitB F mlkem768Incremental (hmacFnOfSha F) k p := by
  unfold spqrInitB
  cases spqrDirOfParams? p with
  | none => rfl
  | some _ =>
    unfold initialState CryptoVerification.LibsignalSpqrV1.initInner spqrDepsWithMac
    rfl

theorem spqrInitFast_eq_real (k p : HwBytes) :
    spqrInitFast k p = spqrInitB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) k p :=
  (congrArg (fun m => spqrInitB sha256CompressFast (mlkem768Bounded 0) m k p)
      hmacPureFn_eq_hmacFnOfSha).trans <|
  (spqrInitFastWith_eq sha256CompressFast k p).trans <|
    congrArg (fun F => spqrInitB F mlkem768Incremental (hmacFnOfSha F) k p)
      sha256CompressFast_eq_spqr

theorem spqrChainKeyFast_eq_real (k p idxBytes : HwBytes) :
    spqrChainKeyFast k p idxBytes = spqrChainKeyB realCrypto.F k p idxBytes :=
  congrArg (fun F => spqrChainKeyB F k p idxBytes) sha256CompressFast_eq_spqr

@[expose] def spqrSendFuelOkWith (F : CryptoGames.LibsignalSession.ShaCompress)
    (maxExtra : Nat) (st coins : HwBytes) : Bool :=
  let D := spqrDeps F (mlkem768Bounded maxExtra)
  match decodeState D st with
  | .error _ => true
  | .ok statePb =>
    match statePb.inner with
    | none => true
    | some pb =>
      match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
      | .ok (.keysUnsampled _) =>
        decide (coins.length < KEY_GENERATION_SEED_SIZE) ||
          keyPairSeedFuelOk maxExtra (coins.take KEY_GENERATION_SEED_SIZE)
      | .ok (.headerReceived s) =>
        decide (coins.length < SHARED_SECRET_SIZE) ||
          (mlkem768Encaps1Bounded maxExtra s.uc.hdr (coins.take SHARED_SECRET_SIZE)).isSome
      | _ => true

/-- Per-call bounded-fuel check for `spqrSendFast maxExtra st coins` (checks `SampleNTT` only in
`keysUnsampled` with `64 ≤ coins.length` or `headerReceived` with `32 ≤ coins.length`). -/
@[expose] def spqrSendFuelOk (maxExtra : Nat) (st coins : HwBytes) : Bool :=
  spqrSendFuelOkWith sha256CompressFast maxExtra st coins

/-- Computable bounded-fuel runner for `spqrSendB` (forces 32-byte output key `k` while avoiding
eager protobuf varint forcing on `st'` / `m`). -/
@[expose] def spqrSendFast (maxExtra : Nat) (st coins : HwBytes) :
    Option (HwBytes × HwBytes × HwBytes) :=
  match spqrSendB sha256CompressFast (mlkem768Bounded maxExtra)
      (fun k d => some (hmacPureFast k d)) st coins with
  | some (st', k, m) => some (st', forceListBV8 k id, m)
  | none => none

@[expose] def spqrSendStateFast (maxExtra : Nat) (st coins : HwBytes) : HwBytes :=
  match spqrSendFast maxExtra st coins with
  | some (st', _, _) => st'
  | none => []

@[expose] def spqrSendKeyFast (maxExtra : Nat) (st coins : HwBytes) : HwBytes :=
  match spqrSendFast maxExtra st coins with
  | some (_, k, _) => k
  | none => []

@[expose] def spqrSendMsgFast (maxExtra : Nat) (st coins : HwBytes) : HwBytes :=
  match spqrSendFast maxExtra st coins with
  | some (_, _, m) => m
  | none => []

private theorem spqrSendB_bounded_eq_of_ok (F : CryptoGames.LibsignalSession.ShaCompress)
    {maxExtra : Nat} {st coins : HwBytes}
    (hok : spqrSendFuelOkWith F maxExtra st coins = true) :
    spqrSendB F (mlkem768Bounded maxExtra) (hmacFnOfSha F) st coins =
      spqrSendB F mlkem768Incremental (hmacFnOfSha F) st coins := by
  unfold spqrSendFuelOkWith at hok
  unfold spqrSendB spqrV1WithMac
  rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
  suffices hsend : (send (spqrDeps F (mlkem768Bounded maxExtra)) (spqrHkdfWith F) st coins).1 =
      (send (spqrDeps F mlkem768Incremental) (spqrHkdfWith F) st coins).1 by
    unfold toSpqrModel
    dsimp only
    rw [hsend]
  unfold send
  have hdec : decodeState (spqrDeps F (mlkem768Bounded maxExtra)) st =
      decodeState (spqrDeps F mlkem768Incremental) st := by
    unfold decodeState spqrDeps
    dsimp only
    cases st.isEmpty
    · rcases CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | _ <;> rfl
    · rfl
  dsimp only at hok
  rcases hd : decodeState (spqrDeps F (mlkem768Bounded maxExtra)) st with e | statePb
  · rw [hd] at hdec; rw [← hdec]
  · rw [hd] at hok
    have hd2 : decodeState (spqrDeps F mlkem768Incremental) st = .ok statePb := hdec.symm.trans hd
    rw [hd2]
    dsimp only at hok ⊢
    rcases hinner : statePb.inner with _ | pb
    · rfl
    · rw [hinner] at hok
      dsimp only [spqrDeps] at hok ⊢
      rcases hst : States.from_pb spqrPolyApi (spqrAuthApi F) pb with err | st0
      · cases err <;> rfl
      · rw [hst] at hok
        dsimp only [CryptoVerification.LibsignalSpqrV1.liftStatesResult]
        suffices hst_send : st0.send (mlkem768Bounded maxExtra) coins =
            st0.send mlkem768Incremental coins by
          rw [hst_send]
          rcases st0.send mlkem768Incremental coins with (_ | _) | ⟨sOut, tape'⟩ <;> rfl
        cases st0 with
        | keysUnsampled s =>
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
          unfold KEY_GENERATION_SEED_SIZE at hok
          unfold States.send
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
            CryptoVerification.LibsignalSpqrV1.generate
            KEY_GENERATION_SEED_SIZE
          dsimp only at hok ⊢
          rcases hvec : bytesToVector? 64 (coins.take 64) with _ | seed
          · rfl
          · rcases hok with hlt | hseedOk
            · unfold bytesToVector? at hvec
              split_ifs at hvec with hlen
              rw [List.length_take] at hlen; omega
            · have hveq : seed.toList = coins.take 64 := by
                unfold bytesToVector? at hvec
                split_ifs at hvec with hlen
                injection hvec with hs; rw [← hs]; rfl
              rw [← hveq] at hseedOk
              dsimp only
              rw [mlkem768Bounded_fromSeed_eq_of_ok seed hseedOk]
        | headerReceived s =>
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
          unfold SHARED_SECRET_SIZE at hok
          unfold States.send
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1
            CryptoVerification.LibsignalSpqrV1.encaps1
            SHARED_SECRET_SIZE
          dsimp only at hok ⊢
          rcases hvec : bytesToVector? 32 (coins.take 32) with _ | rand
          · rfl
          · rcases hok with hlt | hencOk
            · unfold bytesToVector? at hvec
              split_ifs at hvec with hlen
              rw [List.length_take] at hlen; omega
            · have hveq : rand.toList = coins.take 32 := by
                unfold bytesToVector? at hvec
                split_ifs at hvec with hlen
                injection hvec with hr; rw [← hr]; rfl
              rw [← hveq] at hencOk
              dsimp only
              rw [mlkem768Bounded_encaps1_eq_of_ok s.uc.hdr rand hencOk]
        | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _
        | noHeaderReceived _ | ct1Sampled _ | ekReceivedCt1Sampled _ | ct1Acknowledged _
        | ct2Sampled _ => rfl

private theorem forceSendKeyOut_eq (o : Option (HwBytes × HwBytes × HwBytes)) :
    (match o with
     | some (st', k, m) => some (st', forceListBV8 k id, m)
     | none => none) = o := by
  rcases o with _ | ⟨st', k, m⟩
  · rfl
  · simp only [forceListBV8_eq, id_eq]

theorem spqrSendFast_eq_real_of_ok {maxExtra : Nat} {st coins : HwBytes}
    (hok : spqrSendFuelOk maxExtra st coins = true) :
    spqrSendFast maxExtra st coins =
      spqrSendB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins :=
  (forceSendKeyOut_eq _).trans <|
    (congrArg (fun m => spqrSendB sha256CompressFast (mlkem768Bounded maxExtra) m st coins)
      hmacPureFn_eq_hmacFnOfSha).trans <|
    (spqrSendB_bounded_eq_of_ok sha256CompressFast hok).trans <|
    congrArg (fun F => spqrSendB F mlkem768Incremental (hmacFnOfSha F) st coins)
      sha256CompressFast_eq_spqr

theorem spqrSendStateFast_eq_real_of_ok {maxExtra : Nat} {st coins : HwBytes}
    (hok : spqrSendFuelOk maxExtra st coins = true) :
    spqrSendStateFast maxExtra st coins =
      spqrSendStateB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins :=
  congrArg (fun o => match o with | some (st', _, _) => st' | none => [])
    (spqrSendFast_eq_real_of_ok hok)

theorem spqrSendKeyFast_eq_real_of_ok {maxExtra : Nat} {st coins : HwBytes}
    (hok : spqrSendFuelOk maxExtra st coins = true) :
    spqrSendKeyFast maxExtra st coins =
      spqrSendKeyB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins :=
  congrArg (fun o => match o with | some (_, k, _) => k | none => [])
    (spqrSendFast_eq_real_of_ok hok)

theorem spqrSendMsgFast_eq_real_of_ok {maxExtra : Nat} {st coins : HwBytes}
    (hok : spqrSendFuelOk maxExtra st coins = true) :
    spqrSendMsgFast maxExtra st coins =
      spqrSendMsgB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st coins :=
  congrArg (fun o => match o with | some (_, _, m) => m | none => [])
    (spqrSendFast_eq_real_of_ok hok)

@[expose] def decodeV1State (st : HwBytes) :
    Except CryptoVerification.LibsignalSpqrV1.Error
      (CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB
        CryptoVerification.LibsignalSpqrV1.V1State) :=
  if st.isEmpty then .ok {}
  else
    match CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with
    | .ok s => .ok (CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb s)
    | .error _ => .error .stateDecode

@[expose] def spqrRecvFuelOkWith (F : CryptoGames.LibsignalSession.ShaCompress)
    (maxExtra : Nat) (st msg : HwBytes) : Bool :=
  match msgPreamble msg, decodeV1State st with
  | .ok pm, .ok prePb =>
    let curVer : BitVec 8 := (CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8
    if pm.version != curVer then
      true
    else
      match prePb.inner with
      | none => true
      | some pb =>
        match CryptoVerification.LibsignalSpqrV1.Message.deserialize spqrPolyApi pm.epoch pm.remaining,
              States.from_pb spqrPolyApi (spqrAuthApi F) pb with
        | .ok sckaMsg, .ok (.ekSentCt1Received s) =>
          if sckaMsg.epoch != s.epoch then true
          else
            match sckaMsg.payload with
            | .ct2 chunk =>
              match spqrPolyApi.add_chunk s.receiving_ct2 chunk with
              | .ok dec' =>
                match spqrPolyApi.decoded_message dec' with
                | .ok (some ct2Full) =>
                  decide (ct2Full.length < CIPHERTEXT2_SIZE) ||
                  decide (s.uc.dk.length != DECAPSULATION_KEY_SIZE) ||
                  decide (s.uc.ct1.length != CIPHERTEXT1_SIZE) ||
                  (mlkem768DecapsBounded maxExtra s.uc.dk s.uc.ct1
                    (ct2Full.take CIPHERTEXT2_SIZE)).isSome
                | _ => true
              | .error _ => true
            | _ => true
        | _, _ => true
  | _, _ => true

/-- Per-call bounded-fuel check for `spqrRecvFast maxExtra st msg` (checks `SampleNTT` ONLY when
`st` is in `ekSentCt1Received` and `msg` completes `ct2` decoding; returns `true` immediately with
0 `SampleNTT` calls on `spqrInit` and all non-`ct2`-completion steps!). -/
@[expose] def spqrRecvFuelOk (maxExtra : Nat) (st msg : HwBytes) : Bool :=
  spqrRecvFuelOkWith sha256CompressFast maxExtra st msg

/-- Computable bounded-fuel runner for `spqrRecvB`. -/
@[expose] def spqrRecvFast (maxExtra : Nat) (st msg : HwBytes) :
    Option (HwBytes × Option HwBytes) :=
  match spqrRecvB sha256CompressFast (mlkem768Bounded maxExtra)
      (fun k d => some (hmacPureFast k d)) st msg with
  | some (st', some k) => some (st', some (forceListBV8 k id))
  | some (st', none) => some (st', none)
  | none => none

@[expose] def spqrRecvStateFast (maxExtra : Nat) (st msg : HwBytes) : HwBytes :=
  match spqrRecvFast maxExtra st msg with
  | some (st', _) => st'
  | none => []

@[expose] def spqrRecvKeyFast (maxExtra : Nat) (st msg : HwBytes) : HwBytes :=
  match spqrRecvFast maxExtra st msg with
  | some (_, some k) => k
  | _ => []

private theorem states_recv_congr_non_ekSent {maxExtra : Nat}
    {F : CryptoGames.LibsignalSession.ShaCompress}
    {st0 : States spqrPolyApi (spqrAuthApi F)}
    {sckaMsg : CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi}
    (hne : ∀ s, st0 ≠ .ekSentCt1Received s) :
    st0.recv (mlkem768Bounded maxExtra) sckaMsg = st0.recv mlkem768Incremental sckaMsg := by
  have hvp := mlkem768Bounded_validPk_eq maxExtra
  have he2 := mlkem768Bounded_encaps2_eq maxExtra
  have hek : ∀ ek hdr,
      CryptoVerification.LibsignalSpqrV1.ek_matches_header (mlkem768Bounded maxExtra) ek hdr =
        CryptoVerification.LibsignalSpqrV1.ek_matches_header mlkem768Incremental ek hdr := by
    intro ek hdr
    unfold CryptoVerification.LibsignalSpqrV1.ek_matches_header MlKem.validPkBytes
    rw [hvp]
  have hsct2 : ∀ (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)),
      u.send_ct2 (mlkem768Bounded maxExtra) = u.send_ct2 mlkem768Incremental := by
    intro u
    unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.send_ct2
      CryptoVerification.LibsignalSpqrV1.encaps2
    rw [he2]
  cases st0 with
  | ekSentCt1Received s => exact absurd rfl (hne s)
  | keysUnsampled _ | keysSampled _ | headerSent _ | ct1Received _
  | noHeaderReceived _ | headerReceived _ | ct2Sampled _ => rfl
  | ct1Sampled s =>
    unfold States.recv
    dsimp only
    split_ifs
    · rfl
    · rfl
    · rcases sckaMsg.payload with _ | _ | chunk | chunk | _ | _ | _ <;> try rfl
      · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek
        simp only [hek, hsct2]
      · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek
        simp only [hek, hsct2]
  | ekReceivedCt1Sampled s =>
    unfold States.recv
    dsimp only
    split_ifs
    · rfl
    · rfl
    · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack
      rw [hsct2]
    · rfl
  | ct1Acknowledged s =>
    unfold States.recv
    dsimp only
    split_ifs
    · rfl
    · rfl
    · rcases sckaMsg.payload with _ | _ | chunk | chunk | _ | _ | _ <;> try rfl
      · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek
        simp only [hek, hsct2]
      · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek
        simp only [hek, hsct2]

private def decodeStateOf {V1PB : Type}
    (decSt : HwBytes → Except Unit (CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1PB))
    (s : HwBytes) :
    Except CryptoVerification.LibsignalSpqrV1.Error
      (CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1PB) :=
  if s.isEmpty then .ok {}
  else
    match decSt s with
    | .ok st => .ok st
    | .error () => .error .stateDecode

private theorem ite_congr_same {α : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {t₁ e₁ t₂ e₂ : α} (hc : c₁ ↔ c₂)
    (ht : c₁ → t₁ = t₂) (he : ¬ c₁ → e₁ = e₂) :
    (if c₁ then t₁ else e₁) = (if c₂ then t₂ else e₂) := by
  cases ‹Decidable c₁› with
  | isTrue h1 =>
    cases ‹Decidable c₂› with
    | isTrue _ => exact ht h1
    | isFalse hn2 => exact absurd (hc.mp h1) hn2
  | isFalse hn1 =>
    cases ‹Decidable c₂› with
    | isTrue h2 => exact absurd (hc.mpr h2) hn1
    | isFalse _ => exact he hn1

@[reducible] private def matchExcept {ε α β : Type} (x : Except ε α) (fe : ε → β) (fo : α → β) : β :=
  match x with
  | Except.error e => fe e
  | Except.ok a => fo a

private theorem except_bind_congr {ε α β : Type} {x₁ x₂ : Except ε α} {f₁ f₂ : α → Except ε β}
    (hx : x₁ = x₂) (hf : ∀ a : α, x₂ = Except.ok a → f₁ a = f₂ a) :
    matchExcept x₁ Except.error f₁ = matchExcept x₂ Except.error f₂ := by
  subst hx
  rcases x₁ with e | a
  · rfl
  · exact hf a rfl

private theorem ite_true_eq {α : Type} {c : Prop} [inst : Decidable c] (hc : c) (x y : α) :
    (if c then x else y) = x := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnc => exact absurd hc hnc

private theorem ite_false_eq {α : Type} {c : Prop} [inst : Decidable c] (hnc : ¬ c) (x y : α) :
    (if c then x else y) = y := by
  cases inst with
  | isTrue hc => exact absurd hc hnc
  | isFalse _ => rfl

private theorem recv_congr_deps
    {V1PB St Msg : Type}
    (decSt : HwBytes → Except Unit (CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1PB))
    (encSt : CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1PB → HwBytes)
    (fromPb : V1PB → CryptoVerification.LibsignalSpqrV1.SpqrApiResult St)
    (intoPb : St → V1PB)
    (ss₁ ss₂ : St → HwBytes → CryptoVerification.LibsignalSpqrV1.SpqrApiResult
      (Msg × Option CryptoVerification.LibsignalSpqrV1.EpochSecret × St) × HwBytes)
    (sr₁ sr₂ : St → Msg → CryptoVerification.LibsignalSpqrV1.SpqrApiResult
      (Option CryptoVerification.LibsignalSpqrV1.EpochSecret × St))
    (mSer : Msg → BitVec 32 → HwBytes)
    (mDes : CryptoVerification.LibsignalSpqrV1.Epoch → HwBytes →
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult Msg)
    (mEp : Msg → CryptoVerification.LibsignalSpqrV1.Epoch)
    (initIn : CryptoVerification.LibsignalSpqrV1.Direction → HwBytes →
      Except CryptoVerification.LibsignalSpqrV1.SpqrApiPanic V1PB)
    (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    (state rawMsg : HwBytes)
    (hsr : ∀ pm (prePb : CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1PB) (pb : V1PB)
        sckaMsg st0,
      msgPreamble rawMsg = .ok pm →
      decodeStateOf decSt state = .ok prePb →
      ((pm.version == (CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8) = true ∧
        prePb.inner = some pb ∨
       (pm.version == (CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8) = false ∧
        ∃ vn dir, prePb.versionNegotiation = some vn ∧
          CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction = some dir ∧
          initIn dir vn.authKey = .ok pb) →
      mDes pm.epoch pm.remaining = .ok sckaMsg →
      fromPb pb = .ok st0 →
      sr₁ st0 sckaMsg = sr₂ st0 sckaMsg) :
    recv ⟨V1PB, decSt, encSt, St, fromPb, intoPb, Msg, ss₁, sr₁, mSer, mDes, mEp, initIn⟩
        hkdf state rawMsg =
      recv ⟨V1PB, decSt, encSt, St, fromPb, intoPb, Msg, ss₂, sr₂, mSer, mDes, mEp, initIn⟩
        hkdf state rawMsg := by
  have hdec₁ :
      decodeState ⟨V1PB, decSt, encSt, St, fromPb, intoPb, Msg, ss₁, sr₁, mSer, mDes, mEp, initIn⟩
        state = decodeStateOf decSt state := by
    unfold decodeState decodeStateOf; dsimp only; rcases decSt state with ⟨⟨⟩⟩ | st <;> simp
  have hdec₂ :
      decodeState ⟨V1PB, decSt, encSt, St, fromPb, intoPb, Msg, ss₂, sr₂, mSer, mDes, mEp, initIn⟩
        state = decodeStateOf decSt state := by
    unfold decodeState decodeStateOf; dsimp only; rcases decSt state with ⟨⟨⟩⟩ | st <;> simp
  unfold recv
  rcases hpm : msgPreamble rawMsg with _ | pm
  · rfl
  · dsimp only [Bind.bind, Except.bind]
    refine except_bind_congr (α := CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB V1PB)
      (congrArg CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError (hdec₁.trans hdec₂.symm))
      fun prePb hpre => ?_
    have hd : decodeStateOf decSt state = .ok prePb := by
      have hpre' : CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError
          (decodeStateOf decSt state) = .ok prePb :=
        (congrArg CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError hdec₂).symm.trans hpre
      unfold CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError at hpre'
      rcases h : decodeStateOf decSt state with _ | v <;> rw [h] at hpre' <;> cases hpre'
      rfl
    rcases prePb with ⟨inner, vn?, ch⟩
    dsimp only
    refine ite_congr_same Iff.rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr_same Iff.rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr_same Iff.rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr_same Iff.rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr_same Iff.rfl (fun hveq => ?_) (fun hveq => ?_)
    · dsimp only [pure, Except.pure]
      rcases inner with _ | pb
      · rfl
      · dsimp only
        rcases hdes : mDes pm.epoch pm.remaining with _ | sckaMsg
        · rfl
        · dsimp only
          rcases hst : fromPb pb with _ | st0
          · rfl
          · dsimp only
            rw [hsr pm ⟨some pb, vn?, ch⟩ pb sckaMsg st0 hpm hd (Or.inl ⟨hveq, rfl⟩) hdes hst]
    · refine ite_congr_same Iff.rfl (fun _ => rfl) fun _ => ?_
      rcases vn? with _ | vn
      · rfl
      · dsimp only [pure, Except.pure]
        rcases CryptoVerification.LibsignalSpqrV1.Version.fromU8? pm.version with _ | v
        · rfl
        · dsimp only
          rcases hdir : CryptoVerification.LibsignalSpqrV1.Direction.fromI32? vn.direction with _ | dir
          · rfl
          · dsimp only [CryptoVerification.LibsignalSpqrV1.initInner]
            cases v with
            | v0 => rfl
            | v1 =>
              rcases hin : initIn dir vn.authKey with _ | pb
              · rfl
              · dsimp only [Functor.map, Except.map,
                  CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic]
                refine except_bind_congr rfl fun _ _ => ?_
                rcases hdes : mDes pm.epoch pm.remaining with _ | sckaMsg
                · rfl
                · dsimp only
                  rcases hst : fromPb pb with _ | st0
                  · rfl
                  · dsimp only
                    rw [hsr pm ⟨inner, some vn, ch⟩ pb sckaMsg st0 hpm hd
                      (Or.inr ⟨Bool.eq_false_iff.mpr hveq, vn, dir, rfl, hdir, hin⟩) hdes hst]

private theorem spqrRecvB_bounded_eq_of_ok (F : CryptoGames.LibsignalSession.ShaCompress)
    {maxExtra : Nat} {st msg : HwBytes}
    (hok : spqrRecvFuelOkWith F maxExtra st msg = true) :
    spqrRecvB F (mlkem768Bounded maxExtra) (hmacFnOfSha F) st msg =
      spqrRecvB F mlkem768Incremental (hmacFnOfSha F) st msg := by
  unfold spqrRecvFuelOkWith at hok
  unfold spqrRecvB spqrV1RecvWithMac
  rw [spqrDepsWithMac_hmacFnOfSha, spqrDepsWithMac_hmacFnOfSha]
  suffices hrecv : recv (spqrDeps F (mlkem768Bounded maxExtra)) (spqrHkdfWith F) st msg =
      recv (spqrDeps F mlkem768Incremental) (spqrHkdfWith F) st msg by
    unfold toSpqrRecvModel; dsimp only; rw [hrecv]
  refine recv_congr_deps (V1PB := CryptoVerification.LibsignalSpqrV1.V1State)
    _ _ _ _ _ _ _ _ _ _ _ _ (spqrHkdfWith F) st msg ?_
  intro pm prePb pb sckaMsg st0 hpm hd hbranch hdes hfp
  suffices hst_recv : st0.recv (mlkem768Bounded maxExtra) sckaMsg =
      st0.recv mlkem768Incremental sckaMsg by
    rw [hst_recv]
  have hfp' : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 := by
    unfold CryptoVerification.LibsignalSpqrV1.liftStatesResult at hfp
    rcases h : States.from_pb spqrPolyApi (spqrAuthApi F) pb with (_ | _) | v <;>
      rw [h] at hfp <;> cases hfp
    rfl
  have hdes' : CryptoVerification.LibsignalSpqrV1.Message.deserialize
      spqrPolyApi pm.epoch pm.remaining = .ok sckaMsg := by
    rcases h : CryptoVerification.LibsignalSpqrV1.Message.deserialize
      spqrPolyApi pm.epoch pm.remaining with _ | m <;>
      rw [h] at hdes <;> cases hdes
    rfl
  rcases hbranch with ⟨hveq, hinner⟩ | ⟨_, vn, dir, _, _, hin⟩
  · have hvnot : (pm.version != (CryptoVerification.LibsignalSpqrV1.stateVersion prePb).toU8) =
        false := by
      unfold bne; rw [hveq]; rfl
    have hd' : decodeV1State st = .ok prePb := by
      unfold decodeV1State; unfold decodeStateOf at hd; dsimp only at hd
      rcases h : CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with _ | s <;>
        rw [h] at hd <;> exact hd
    dsimp only at hok
    rw [hpm, hd'] at hok
    dsimp only at hok
    rw [hvnot] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, hinner, hdes', hfp'] at hok
    by_cases hek : ∃ s, st0 = .ekSentCt1Received s
    · obtain ⟨s, rfl⟩ := hek
      dsimp only at hok
      unfold States.recv
      by_cases hep_gt : sckaMsg.epoch > s.epoch
      · simp [hep_gt]
      · simp only [hep_gt, ↓reduceIte]
        by_cases hep_lt : sckaMsg.epoch < s.epoch
        · simp [hep_lt]
        · simp only [hep_lt, ↓reduceIte]
          have hep_eq : sckaMsg.epoch = s.epoch := by bv_omega
          have hne_false : (sckaMsg.epoch != s.epoch) = false := by simp [hep_eq]
          rw [hne_false] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          rcases hpay : sckaMsg.payload with _ | _ | _ | _ | _ | _ | chunk <;> try rfl
          rw [hpay] at hok
          dsimp only at hok ⊢
          unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk
          have hne_uc : (sckaMsg.epoch != s.uc.epoch) = false := hne_false
          rw [hne_uc]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hadd : spqrPolyApi.add_chunk s.receiving_ct2 chunk with _ | dec'
          · rfl
          · rw [hadd] at hok
            dsimp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
              Bind.bind, Except.bind] at hok ⊢
            rcases hdm : spqrPolyApi.decoded_message dec' with _ | (_ | ct2Full)
            · rfl
            · rfl
            · rw [hdm] at hok
              dsimp only [Bind.bind, Except.bind] at hok ⊢
              if hlt128 : ct2Full.length < CIPHERTEXT2_SIZE then
                rw [ite_true_eq hlt128, ite_true_eq hlt128]
              else
              rw [ite_false_eq hlt128, ite_false_eq hlt128]
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
              unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.recv_ct2
                CryptoVerification.LibsignalSpqrV1.decaps
              unfold CIPHERTEXT2_SIZE at hlt128
              unfold CIPHERTEXT2_SIZE CIPHERTEXT1_SIZE DECAPSULATION_KEY_SIZE at hok ⊢
              rcases hct2v : bytesToVector? 128 (ct2Full.take 128) with _ | ct2Vec
              · unfold bytesToVector? at hct2v; split_ifs at hct2v with hlen
                rw [List.length_take] at hlen; omega
              · rcases hct1v : bytesToVector? 960 s.uc.ct1 with _ | ct1Vec
                · rfl
                · rcases hdkv : bytesToVector? 2400 s.uc.dk with _ | dkVec
                  · rfl
                  · have hdk_eq : dkVec.toList = s.uc.dk := by
                      unfold bytesToVector? at hdkv; split_ifs at hdkv
                      injection hdkv with h; rw [← h]; rfl
                    have hct1_eq : ct1Vec.toList = s.uc.ct1 := by
                      unfold bytesToVector? at hct1v; split_ifs at hct1v
                      injection hct1v with h; rw [← h]; rfl
                    have hct2_eq : ct2Vec.toList = ct2Full.take 128 := by
                      unfold bytesToVector? at hct2v; split_ifs at hct2v
                      injection hct2v with h; rw [← h]; rfl
                    rcases hok with ((hh | hh) | hh) | hdecOk
                    · exact absurd hh hlt128
                    · have hdk_len : s.uc.dk.length = 2400 := hdk_eq ▸ dkVec.toList_length
                      rw [hdk_len] at hh; exact absurd hh (by decide)
                    · have hct1_len : s.uc.ct1.length = 960 := hct1_eq ▸ ct1Vec.toList_length
                      rw [hct1_len] at hh; exact absurd hh (by decide)
                    · rw [← hdk_eq, ← hct1_eq, ← hct2_eq] at hdecOk
                      dsimp only
                      rw [mlkem768Bounded_decaps_eq_of_ok dkVec ct1Vec ct2Vec hdecOk]
    · exact states_recv_congr_non_ekSent (fun s hs => hek ⟨s, hs⟩)
  · have hne : ∀ s, st0 ≠ .ekSentCt1Received s := by
      cases dir with
      | a2b =>
        dsimp only at hin
        rcases hia : States.init_a spqrPolyApi (spqrAuthApi F) vn.authKey with _ | sInit <;>
          rw [hia] at hin <;> cases hin
        unfold States.init_a at hia
        dsimp only [Bind.bind, Except.bind] at hia
        rcases hku : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.new
            (spqrAuthApi F) vn.authKey with _ | ku <;>
          rw [hku] at hia <;> cases hia
        unfold States.into_pb States.from_pb at hfp'
        dsimp only [Bind.bind, Except.bind] at hfp'
        rcases hkufp : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb
            (spqrAuthApi F) ku.into_pb with _ | ku' <;>
          rw [hkufp] at hfp' <;> cases hfp'
        intro _ h; cases h
      | b2a =>
        dsimp only at hin
        rcases hib : States.init_b spqrPolyApi (spqrAuthApi F) vn.authKey with _ | sInit <;>
          rw [hib] at hin <;> cases hin
        unfold States.init_b at hib
        dsimp only [Bind.bind, Except.bind] at hib
        rcases hnh : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new
            spqrPolyApi (spqrAuthApi F) vn.authKey with _ | nh <;>
          rw [hnh] at hib <;> cases hib
        unfold States.into_pb States.from_pb at hfp'
        dsimp only [Bind.bind, Except.bind] at hfp'
        rcases hnhfp : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb
            spqrPolyApi (spqrAuthApi F) nh.into_pb with _ | nh' <;>
          rw [hnhfp] at hfp' <;> cases hfp'
        intro _ h; cases h
    exact states_recv_congr_non_ekSent hne

private theorem forceRecvKeyOut_eq (o : Option (HwBytes × Option HwBytes)) :
    (match o with
     | some (st', some k) => some (st', some (forceListBV8 k id))
     | some (st', none) => some (st', none)
     | none => none) = o := by
  rcases o with _ | ⟨st', _ | k⟩
  · rfl
  · rfl
  · simp only [forceListBV8_eq, id_eq]

theorem spqrRecvFast_eq_real_of_ok {maxExtra : Nat} {st msg : HwBytes}
    (hok : spqrRecvFuelOk maxExtra st msg = true) :
    spqrRecvFast maxExtra st msg =
      spqrRecvB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st msg :=
  (forceRecvKeyOut_eq _).trans <|
    (congrArg (fun m => spqrRecvB sha256CompressFast (mlkem768Bounded maxExtra) m st msg)
      hmacPureFn_eq_hmacFnOfSha).trans <|
    (spqrRecvB_bounded_eq_of_ok sha256CompressFast hok).trans <|
    congrArg (fun F => spqrRecvB F mlkem768Incremental (hmacFnOfSha F) st msg)
      sha256CompressFast_eq_spqr

theorem spqrRecvStateFast_eq_real_of_ok {maxExtra : Nat} {st msg : HwBytes}
    (hok : spqrRecvFuelOk maxExtra st msg = true) :
    spqrRecvStateFast maxExtra st msg =
      spqrRecvStateB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st msg :=
  congrArg (fun o => match o with | some (st', _) => st' | none => [])
    (spqrRecvFast_eq_real_of_ok hok)

theorem spqrRecvKeyFast_eq_real_of_ok {maxExtra : Nat} {st msg : HwBytes}
    (hok : spqrRecvFuelOk maxExtra st msg = true) :
    spqrRecvKeyFast maxExtra st msg =
      spqrRecvKeyB realCrypto.F realPqxdhPrims.K (hmacFnOfSha realCrypto.F) st msg :=
  congrArg (fun o => match o with | some (_, some k) => k | _ => [])
    (spqrRecvFast_eq_real_of_ok hok)

/-! ## 4. `gamma'` & `gamma` Reductions for All 7 `DY.Spqr.*` Constructors -/

theorem gamma'_spqrInit_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) (a p : DY.Bytes) :
    gamma' interp S g (DY.Spqr.spqrInit a p) =
      let ca := gamma' interp S g a
      let cp := gamma' interp S g p
      opaqueNode (spqrInitFast ca.bytes cp.bytes) [ca, cp] := by
  conv_lhs => unfold gamma' DY.Spqr.spqrInit
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrInit]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g a, gamma' interp S g p])
    ((congrFun (congrFun (hSpqr.1.trans realSpqrInit_eq_spqrInitB) _) _).trans
      (spqrInitFast_eq_real _ _).symm)

theorem gamma_spqrInit_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) (a p : DY.Bytes) :
    gamma interp S g (DY.Spqr.spqrInit a p) =
      spqrInitFast (gamma interp S g a) (gamma interp S g p) := by
  conv_lhs => unfold gamma
  rw [gamma'_spqrInit_real interp g hSpqr]; rfl

theorem gamma'_spqrChainKey_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) (a p i : DY.Bytes) :
    gamma' interp S g (DY.Spqr.spqrChainKey a p i) =
      let ca := gamma' interp S g a
      let cp := gamma' interp S g p
      let ci := gamma' interp S g i
      spqrKeyNode (spqrChainKeyFast ca.bytes cp.bytes ci.bytes) [ca, cp, ci] := by
  conv_lhs => unfold gamma' DY.Spqr.spqrChainKey
  rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrChainKey]
  exact congrArg (fun x => spqrKeyNode x
      [gamma' interp S g a, gamma' interp S g p, gamma' interp S g i])
    ((congrFun (congrFun (congrFun (hSpqr.2.1.trans realSpqrChainKey_eq_spqrChainKeyB) _) _) _).trans
      (spqrChainKeyFast_eq_real _ _ _).symm)

theorem gamma_spqrChainKey_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) (a p i : DY.Bytes) :
    gamma interp S g (DY.Spqr.spqrChainKey a p i) =
      spqrKeyBytes (spqrChainKeyFast (gamma interp S g a) (gamma interp S g p)
        (gamma interp S g i)) := by
  conv_lhs => unfold gamma
  rw [gamma'_spqrChainKey_real interp g hSpqr]; rfl

theorem gamma'_spqrSendState_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st coins : DY.Bytes}
    (hok : spqrSendFuelOk maxExtra (gamma interp S g st) (gamma interp S g coins) = true) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      let cst := gamma' interp S g st
      let cc := gamma' interp S g coins
      opaqueNode (spqrSendStateFast maxExtra cst.bytes cc.bytes) [cst, cc] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendState]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g coins])
    ((congrFun (congrFun (hSpqr.2.2.1.trans realSpqrSendState_eq_spqrSendStateB) _) _).trans
      (spqrSendStateFast_eq_real_of_ok hok).symm)

theorem gamma'_spqrSendKey_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st coins : DY.Bytes}
    (hok : spqrSendFuelOk maxExtra (gamma interp S g st) (gamma interp S g coins) = true) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack) =
      let cst := gamma' interp S g st
      let cc := gamma' interp S g coins
      spqrKeyNode (spqrSendKeyFast maxExtra cst.bytes cc.bytes) [cst, cc] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendKey]
  exact congrArg (fun x => spqrKeyNode x [gamma' interp S g st, gamma' interp S g coins])
    ((congrFun (congrFun (hSpqr.2.2.2.1.trans realSpqrSendKey_eq_spqrSendKeyB) _) _).trans
      (spqrSendKeyFast_eq_real_of_ok hok).symm)

theorem gamma'_spqrSendMsg_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st coins : DY.Bytes}
    (hok : spqrSendFuelOk maxExtra (gamma interp S g st) (gamma interp S g coins) = true) :
    gamma' interp S g (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      let cst := gamma' interp S g st
      let cc := gamma' interp S g coins
      opaqueNode (spqrSendMsgFast maxExtra cst.bytes cc.bytes) [cst, cc] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrSendMsg]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g coins])
    ((congrFun (congrFun (hSpqr.2.2.2.2.1.trans realSpqrSendMsg_eq_spqrSendMsgB) _) _).trans
      (spqrSendMsgFast_eq_real_of_ok hok).symm)

theorem gamma'_spqrRecvState_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st msg : DY.Bytes}
    (hok : spqrRecvFuelOk maxExtra (gamma interp S g st) (gamma interp S g msg) = true) :
    gamma' interp S g (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) =
      let cst := gamma' interp S g st
      let cm := gamma' interp S g msg
      opaqueNode (spqrRecvStateFast maxExtra cst.bytes cm.bytes) [cst, cm] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrRecvState]
  exact congrArg (fun x => opaqueNode x [gamma' interp S g st, gamma' interp S g msg])
    ((congrFun (congrFun (hSpqr.2.2.2.2.2.1.trans realSpqrRecvState_eq_spqrRecvStateB) _) _).trans
      (spqrRecvStateFast_eq_real_of_ok hok).symm)

theorem gamma'_spqrRecvKey_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st msg : DY.Bytes}
    (hok : spqrRecvFuelOk maxExtra (gamma interp S g st) (gamma interp S g msg) = true) :
    gamma' interp S g (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      let cst := gamma' interp S g st
      let cm := gamma' interp S g msg
      spqrKeyNode (spqrRecvKeyFast maxExtra cst.bytes cm.bytes) [cst, cm] := by
  conv_lhs => unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvKey S) (concretizeAll interp S g)]
  dsimp only [concretizeSpqrRecvKey]
  exact congrArg (fun x => spqrKeyNode x [gamma' interp S g st, gamma' interp S g msg])
    ((congrFun (congrFun (hSpqr.2.2.2.2.2.2.trans realSpqrRecvKey_eq_spqrRecvKeyB) _) _).trans
      (spqrRecvKeyFast_eq_real_of_ok hok).symm)

end Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
