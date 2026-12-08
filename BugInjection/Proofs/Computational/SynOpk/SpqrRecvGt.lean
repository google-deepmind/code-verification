/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs

/-!
# Zero-`SampleNTT` SPQR `Ordering::Greater` Message (`SynOpk.SpqrRecvGt`)

Defines the 3-byte SPQR wire message `spqrGtMsg := [2#8, 1#8, 0#8]` (`version = 2`, `epoch = 1`,
`index = 0`, `remaining = []`) and proves that on any fresh `spqrV1Init F K dir k` state (both
`.a2b` and `.b2a`), `spqr::recv` takes the `msg.version > currentVersion` (`Ordering::Greater`)
branch, returning `.ok { key := some [], state := st' }` (`recvKeyToSalt? = some none`) without
ever invoking `States::recv` or `mlkem768::decapsulate`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt

open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Bytes Chain Chunked.SendCt.NoHeaderReceived Direction MlKem SpqrApiResult States
  Version chainFrom initInner initialState libsignalChainParams_false libsignalSpqrParams
  msgPreamble recv recvKeyToSalt? spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1Init
  spqrV1InitialStateFor spqrV1Session spqrV1_eq stateVersion toSpqrModel
)
open CryptoVerification.SpqrV1Sync.ChainSync (chainFromVN_ok dparams)
open CryptoVerification.SpqrV1Sync.InSync (St decoderNew_eq freshDec)
open CryptoVerification.SpqrV1Sync.TopSync (decodeState_topBytes topBytes topPb vnOf)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_init topStateTight_length_le
)

/-- 3-byte SPQR wire message with `version = 2 > 1`, `epoch = 1`, `index = 0`, `remaining = []`. -/
def spqrGtMsg : Bytes := [2#8, 1#8, 0#8]

theorem msgPreamble_spqrGtMsg :
    msgPreamble spqrGtMsg = .ok ⟨2#8, 1#64, 0#32, []⟩ := by
  have hp : CryptoVerification.LibsignalSpqr.msgPreamble? spqrGtMsg =
      some ⟨2#8, 1#64, 0#32, []⟩ := by
    decide
  rw [show msgPreamble spqrGtMsg = _ from
    CryptoVerification.LibsignalSpqrV1.msg_preamble_eq_msgPreamble? spqrGtMsg, hp]
  rfl

private theorem spqrV1Init_eq_topBytes (F : ShaCompress) (K : MlKem) (dir : SpqrDirection)
    (k : BitVec 256) :
    ∃ st : St F,
      spqrV1Init F K dir k =
        topBytes F K st (some (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k))) none := by
  cases dir with
  | a2b =>
    refine ⟨.keysUnsampled
      { uc := { epoch := 1#64, auth := Authenticator.new F (keyToBytes32 k) 1#64 } }, rfl⟩
  | b2a =>
    have hdec : ∀ n, n = 96 → spqrPolyApi.decoder_new n = .ok (.ok (freshDec 96)) := by
      rintro n rfl
      simp only [spqrPolyApi, decoderNew_eq 96 (by decide), Except.mapError]
    have hb : States.init_b spqrPolyApi (spqrAuthApi F) (keyToBytes32 k) =
        .ok (.noHeaderReceived
          { uc := { epoch := 1#64, auth := Authenticator.new F (keyToBytes32 k) 1#64 },
            receiving_hdr := freshDec 96 }) := by
      simp only [States.init_b, Chunked.SendCt.NoHeaderReceived.new]
      rw [hdec]
      all_goals rfl
    refine ⟨.noHeaderReceived
      { uc := { epoch := 1#64, auth := Authenticator.new F (keyToBytes32 k) 1#64 },
        receiving_hdr := freshDec 96 }, ?_⟩
    simp only [spqrV1Init, spqrV1InitialStateFor, initialState, libsignalSpqrParams,
      libsignalChainParams_false, Direction.ofSpqrDirection, initInner, spqrDeps, hb,
      SpqrApiResult.ofPanic, topBytes, topPb, vnOf, dparams]
    rfl

/-- On any fresh `spqrV1Init F K dir k` state, `spqr::recv` on `spqrGtMsg` takes the
`Ordering::Greater` branch (`2 > 1`) and returns `.ok { key := some [], state := st' }`. -/
theorem spqrRecv_gt_init (F : ShaCompress) (K : MlKem) (dir : SpqrDirection) (k : BitVec 256) :
    ∃ st' : Bytes,
      recv (spqrDeps F K) (spqrHkdfWith F) (spqrV1Init F K dir k) spqrGtMsg =
        .ok { key := some [], state := st' } := by
  have hlen : (spqrV1Init F K dir k).length ≤ 286196 :=
    topStateTight_length_le F K (topStateTight_init F K dir k)
  obtain ⟨st, hbytes⟩ := spqrV1Init_eq_topBytes F K dir k
  have hlen64 :
      (topBytes F K st (some (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k))) none).length <
        2 ^ 64 := by
    rw [← hbytes]; omega
  have hdec := decodeState_topBytes F K st
    (some (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k))) none hlen64
  have hauth : (keyToBytes32 k).length = 32 := by simp [keyToBytes32]
  obtain ⟨ch0, hvn_ok, _⟩ := chainFromVN_ok F (keyToBytes32 k) (Direction.ofSpqrDirection dir)
    Version.v1.toI32 (fun _ => []) (fun _ => 0) (fun _ => ∅) (fun _ => rfl) (fun _ => rfl)
  have hch : chainFrom (spqrHkdfWith F) none
      (some (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k))) = .ok ch0 := by
    simpa [chainFrom, vnOf] using hvn_ok
  rw [hbytes]
  unfold recv
  simp only [msgPreamble_spqrGtMsg, hdec, SpqrApiResult.ofError, Bind.bind, Except.bind,
    topPb, stateVersion, Option.map_none]
  have hv1 : Version.v1.toU8 = 1#8 := by decide
  have hmin : (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k)).minVersion.truncate 8 =
      1#8 := by
    change Version.v1.toI32.truncate 8 = 1#8
    decide
  simp only [hv1, hmin, show ¬ ((2#8 : BitVec 8) < 1#8) by decide,
    show ((2#8 : BitVec 8) > 1#8) by decide, show (1#8 == (0#8 : BitVec 8)) = false from rfl,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hch]
  have hrk : ch0.recvKey (spqrHkdfWith F) 0#64 0#32 = .ok (ch0, []) := rfl
  rw [hrk]
  exact ⟨_, rfl⟩

/-- Session-level `(spqrV1Session F K).recv` on `spqrV1Init` and `spqrGtMsg` returns
`.ok (st', none)`. -/
theorem spqrV1Session_recv_gt_init (F : ShaCompress) (K : MlKem) (dir : SpqrDirection)
    (k : BitVec 256) :
    ∃ st' : Bytes,
      (spqrV1Session F K).recv (spqrV1Init F K dir k) spqrGtMsg = .ok (st', none) := by
  obtain ⟨st', hr⟩ := spqrRecv_gt_init F K dir k
  refine ⟨st', ?_⟩
  change (CryptoVerification.LibsignalSpqrV1.spqrV1 F K).recv (spqrV1Init F K dir k) spqrGtMsg = _
  rw [spqrV1_eq]
  simp [toSpqrModel, CryptoVerification.LibsignalSpqrV1.recvPanicsB, hr, recvKeyToSalt?]

/-- Session-level `(spqrV1Session F K).recvPanics` on `spqrV1Init` and `spqrGtMsg` is `false`. -/
theorem spqrV1Session_recvPanics_gt_init (F : ShaCompress) (K : MlKem) (dir : SpqrDirection)
    (k : BitVec 256) :
    (spqrV1Session F K).recvPanics (spqrV1Init F K dir k) spqrGtMsg = false := by
  obtain ⟨_, hr⟩ := spqrRecv_gt_init F K dir k
  change (CryptoVerification.LibsignalSpqrV1.spqrV1 F K).recvPanics
    (spqrV1Init F K dir k) spqrGtMsg = false
  rw [spqrV1_eq]
  simp [toSpqrModel, CryptoVerification.LibsignalSpqrV1.recvPanicsB, hr, recvKeyToSalt?]

/-- Fresh `spqrV1Init F K dir k` always encodes to a non-empty byte string. -/
theorem spqrV1Init_ne_nil (F : ShaCompress) (K : MlKem) (dir : SpqrDirection) (k : BitVec 256) :
    spqrV1Init F K dir k ≠ [] := by
  intro h0
  obtain ⟨st, hst⟩ := spqrV1Init_eq_topBytes F K dir k
  have hdec := decodeState_topBytes F K st
    (some (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k))) none
  rw [← hst, h0] at hdec
  have hdec' := hdec (by decide)
  have hnil : CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) [] = .ok default := rfl
  rw [hnil] at hdec'
  injection hdec' with hpb
  have hvn : (none : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB) =
      some (vnOf (Direction.ofSpqrDirection dir) (keyToBytes32 k)) :=
    congrArg CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB.versionNegotiation hpb
  cases hvn

end BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt
