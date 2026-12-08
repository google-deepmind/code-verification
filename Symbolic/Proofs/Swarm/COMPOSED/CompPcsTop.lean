/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPcsGlue -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompClosedInv -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Spqr
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompFsTop
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import DyLeanLemmas.DY.Bytes.Basic
public import DyLeanLemmas.DY.Trace.Monad

/-!
# Composed Post-Compromise Security

Proves `DY.Libsignal.Composed.Security.PostCompromiseSecurity` by instantiating
`TightClosedInv MsgEncWitnessAt` (`CompClosedInvW`), discharging the `messageEncrypt` step and the
handshake-excuse bridge via `handshakeExcusedAt_of_structured_hmac_zeroSalt`, and assembling
`ReachableCompPCSBundle`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain KeyComponent hmac createChain kdfCk
  setRecvChain zeroSalt computeMac)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles pqxdhKdf registerIdentity registerCorruptIdentity genSignedPrekey genPQPrekey
  genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK breakDH breakKEM
  invertDH invertKEM HandshakeKeysAt HandshakeWasCompromisedAt)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg trMsgKeys receiveSignalMsg
  logSkippedKeys logMessageKeyAndStore messageEncrypt messageEncryptAbort messageDecrypt
  messageDecryptSkipped exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompInv

/-! ## `CompClosedInvW` Instantiation (`MsgEncWitnessAt`) -/

/-- Trace invariant closing network messages and stored `TRState` SPQR states under
`CompTightClosedW`. -/
abbrev CompClosedInvW : ExecTrace → Prop := TightClosedInv MsgEncWitnessAt

private theorem closedW_preserves_messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat)
    (tr : ExecTrace) (hinv : SpqrInv tr) (hc : CompClosedInvW tr) :
    CompClosedInvW ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val :=
  tight_preserves_messageEncrypt_of MsgEncWitnessAt.mono (fun me st _ _ _ _ =>
      .inl ⟨me, _, _, st.spqr, CompTrace.at?_append_here _ (TRStE me _), rfl⟩)
    (fun _ _ _ _ _ _ =>
      .inr ⟨_, _, _, _, _, _, _, _, _, (CompTrace.baseAttackerKnows_append_net _ _ _).mpr (.inl rfl)⟩)
    me stateIdx coinsLen pqIdx tr hinv hc

theorem compClosedInvW_of_reachable {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability) : CompClosedInvW tr :=
  tightClosedInv_of_reachable MsgEncWitnessAt.mono closedW_preserves_messageEncrypt hr

/-- On any reachable trace `tr` of the composed model, every attacker-known term `t` belongs to
`CompTrClosed (CompPcsWitnessExposure tr)`. -/
theorem attackerKnows_implies_compTrClosed_witness {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability)
    {t : Bytes} (hk : t.AttackerKnows tr) : CompTrClosed (CompPcsWitnessExposure tr) t :=
  (TightClosedInv.of_attackerKnows (compClosedInvW_of_reachable hr) hk).to_compTrClosed

/-! ## Handshake Excuse Bridge over `CompPcsWitnessExposure` -/

section HandshakeWitnessBridge
unseal Bytes

theorem pub_of_msgEncWitnessAt {tr : ExecTrace} (hinv : SpqrInv tr) {r : Bytes}
    (hw : MsgEncWitnessAt tr r) : Pub tr r := by
  rcases hw with ⟨me, st, idx, s, hst, hspqr⟩ | ⟨v, rk, c, pc, k, iv, pq, ev, mac, hbase⟩
  · obtain ⟨_, _, _, _, _, _, hspqr_from, _, _, _⟩ := hinv.trStOK me st idx hst
    rw [hspqr] at hspqr_from
    generalize hq : (Spqr.spqrSend s r).1 = q at hspqr_from
    cases hspqr_from with
    | send _ hc =>
      have hv := congrArg (fun b : Bytes => b.view? Spqr.SendState.SubF) hq
      simp only [Spqr.spqrSend, BytesView.view_pack, Option.some.injEq, Spqr.SendState.SubF.mk.injEq] at hv
      exact hv.2 ▸ hc
    | _ => dsimp [Spqr.spqrSend, Spqr.spqrInit] at hq; exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)
  · exact CompPubInv.Pub.inv_enc hinv (CompPubInv.Pub.inv_trWire hinv (CompPubInv.Pub.inv_cat hinv (hinv.netPub _ hbase)).1).2.1

theorem compPcsWitnessExposure_mkRand_iff (tr : ExecTrace) (ts sz : Nat) : CompPcsWitnessExposure tr (mkRand ts sz) ↔
      ((mkRand ts sz).AttackerKnows tr ∨ MsgEncWitnessAt tr (mkRand ts sz)) :=
  structuredExposure_mkRand_iff MsgEncWitnessAt tr ts sz

end HandshakeWitnessBridge

/-- If `SpqrInv tr` holds and `CompTrClosed (CompPcsWitnessExposure tr) (hmac zeroSalt ikm)` holds
for a handshake at `doneIdx` (`HandshakeKeysAt tr doneIdx (pqxdhKdf ikm)`), then
`HandshakeWasCompromisedAt tr doneIdx` holds. -/
theorem handshakeExcusedAt_of_compTrClosed_witness_hmac_zeroSalt {tr : ExecTrace}
    (hinv : SpqrInv tr) {doneIdx : Nat} {ikm : Bytes} (hhk : HandshakeKeysAt tr doneIdx (pqxdhKdf ikm))
    (hclosed : CompTrClosed (CompPcsWitnessExposure tr) (hmac zeroSalt ikm)) :
    HandshakeWasCompromisedAt tr doneIdx :=
  handshakeExcusedAt_of_structured_hmac_zeroSalt hinv (fun _ _ => pub_of_msgEncWitnessAt hinv) hhk hclosed

/-! ## Schedule Bridges and Post-Compromise Security -/

theorem compEventScheduleOKFor_of_scheduleOK {tr : ExecTrace} {ev : TREvent} (h : CompEventScheduleOK tr ev) :
    CompPcsEngine.CompEventScheduleOKFor (CompSessionAt tr) tr ev := by
  cases ev with
  | MessageKey _ dir _ _ _ _ _ =>
    cases dir <;> {
      obtain ⟨hpos, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ := h
      exact ⟨hpos, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ }
  | ExposedRK _ _ _ =>
    obtain ⟨hpos, _, hshape, doneIdx, ikm, dh₁, hs, hrk⟩ := h
    exact ⟨hpos, hshape, doneIdx, ikm, dh₁, hs, hrk⟩
  | ExposedCKs _ _ _ _ | ExposedCKr _ _ _ _ | ExposedMK _ _ _ _ =>
    obtain ⟨hpos, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hck⟩ := h
    exact ⟨hpos, doneIdx, ikm, dh₁, ck₀, hs, hroot, hck⟩
  | _ => trivial

theorem compPcsWitnessExposure_iff_structuredFor (tr : ExecTrace) (b : Bytes) : CompPcsWitnessExposure tr b ↔
      CompPcsEngine.CompStructuredExposureFor (MsgEncWitnessAt tr) tr b := by
  constructor <;> (intro h; cases h <;> first
    | exact .rand ‹_› | exact .pqr | exact .exposedRK ‹_› ‹_›
    | exact .exposedCKs ‹_› ‹_› | exact .exposedCKr ‹_› ‹_› | exact .exposedMK ‹_› ‹_›)

/-- Every PQXDH handshake on a `SpqrInv` trace `tr` producing `(pqxdhKdf ikm).rk` is excused when
`hmac zeroSalt ikm` lies in `CompTrClosed (CompPcsWitnessExposure tr)`. -/
theorem handshakeRootCompromised_of_compTrClosed_witness_hmac_zeroSalt {tr : ExecTrace}
    (hInv : SpqrInv tr) {doneIdx : Nat} {ikm : Bytes} (hhk : HandshakeKeysAt tr doneIdx (pqxdhKdf ikm))
    (hcl : CompTrClosed (CompPcsWitnessExposure tr) (hmac zeroSalt ikm)) :
    DY.Libsignal.TripleRatchet.Cheval.HandshakeRootCompromised tr (pqxdhKdf ikm).rk :=
  handshakeRootCompromised_of_structured_hmac_zeroSalt hInv (fun _ _ => pub_of_msgEncWitnessAt hInv) hhk hcl (.inl rfl)

theorem reachableCompPCSBundle_of_reachable {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) :
    CompPcsEngine.ReachableCompPCSBundle tr := by
  have hSched := compScheduleInv_reachable hreach
  have hInv := spqrInv_of_reachable tr hreach
  have hdhs := honestDH_rand_of_reachable hreach
  have hexpDH := exposedDHs_rand_of_reachable hreach
  refine ⟨CompSessionAt tr, MsgEncWitnessAt tr, MsgEncWitnessAt tr,
    CompTrClosed (CompPcsEngine.CompStructuredExposureFor (MsgEncWitnessAt tr) tr),
    CompTrClosed (CompPcsEngine.CompPcsWitnessExposureFor (MsgEncWitnessAt tr) tr),
    fun hs => ⟨hs.2.1, hs.exists_dh⟩,
    fun ev hev => compEventScheduleOKFor_of_scheduleOK (hSched.eventOK ev hev),
    hdhs, hexpDH, pcsKdfClosureInv_compTrClosed _,
    fun t hk => CompTrClosed.mono (fun b hb => (compPcsWitnessExposure_iff_structuredFor tr b).mp hb)
      (attackerKnows_implies_compTrClosed_witness hreach hk),
    fun hhk hcl => handshakeRootCompromised_of_compTrClosed_witness_hmac_zeroSalt hInv hhk
      (CompTrClosed.mono (fun b hb => (compPcsWitnessExposure_iff_structuredFor tr b).mpr hb) hcl),
    pcsWitnessClosureInv_compTrClosed (not_witnessExposureFor_dh_pack hdhs hexpDH),
    fun t hk => CompTrClosed.mono (fun _ hb => hb.to_engineExposure hreach)
      (attackerKnows_implies_compTrClosed_witness hreach hk)⟩

/-- `PCSQuery tr` holds on every reachable trace `tr` of `DY.Libsignal.Composed`. -/
theorem post_compromise_security : DY.Libsignal.Composed.Security.PostCompromiseSecurity :=
  CompPcsEngine.post_compromise_security_of_compInvariants fun _ hreach => reachableCompPCSBundle_of_reachable hreach

end Symbolic.Swarm.COMPOSED.CompRatchet
