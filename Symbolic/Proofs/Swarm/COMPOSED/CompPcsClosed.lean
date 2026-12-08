/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompClosed -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
public import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Monad
public import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Composed DH-Share Origin Invariant and KDF-Closed Closure

Defines `IsCompDhsOf`, `CompPcsClosed`, and `CompDhsOriginInv`, showing on reachable composed
traces that every session DH ratchet secret is a fresh 32-byte random draw uniquely bound to its
session and ratchet index, and that stored states and network messages lie in `CompPcsClosed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain hmac createChain kdfCk chainKeyAt
  findRecvChain recvChainFor x25519LowOrder)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent guardTrace)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg receiveSignalMsg
  ensureReceiverChain dhRatchetStep verifyMacAndDecrypt logSkippedKeys guardTrace)
open DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompTrace

/-- A secret DH ratchet share `dhs` belongs to session `s` at sending ratchet index `rIdx` on `tr`
if it is stored in a `TRState` snapshot of `s`, logged in `HonestDH s dhs prevRIdx` with
`rIdx = prevRIdx + 2`, or logged in `ExposedDHs s dhs rIdx`. -/
@[expose] def IsCompDhsOf (tr : ExecTrace) (dhs : Bytes) (s : SessionInfo) (rIdx : Nat) : Prop :=
  (∃ st idx, StateStoredAt s.me st idx tr ∧ st.sessionInfo s.me = s ∧ st.dhs = dhs ∧ st.rIdx = rIdx) ∨
  (∃ prevRIdx, tr.EventLogged (TREvent.HonestDH s dhs prevRIdx) ∧ rIdx = prevRIdx + 2) ∨
  tr.EventLogged (TREvent.ExposedDHs s dhs rIdx)

theorem IsCompDhsOf.mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat} (h : IsCompDhsOf tr dhs s rIdx) : IsCompDhsOf tr' dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hdhs, hr⟩ | ⟨prev, hev, hr⟩ | hev
  · exact .inl ⟨st, idx, trStateStoredAt_mono hle hst, hs, hdhs, hr⟩
  · exact .inr (.inl ⟨prev, eventLogged_mono hle hev, hr⟩)
  · exact .inr (.inr (eventLogged_mono hle hev))

theorem isCompDhsOf_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append e) dhs s rIdx) : IsCompDhsOf tr dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hdhs, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl ⟨st, idx, trStateStoredAt_append_other hnone_st hst, hs, hdhs, hr⟩
  · exact .inr (.inl ⟨prev, ⟨k, eventLoggedAt_append_other hnone_tr hk⟩, hr⟩)
  · exact .inr (.inr ⟨k, eventLoggedAt_append_other hnone_tr hk⟩)

theorem isCompDhsOf_append_tr_inert {tr : ExecTrace} {ev : TREvent} (hne_hon : ∀ s dhs r, ev ≠ .HonestDH s dhs r)
    (hne_exp : ∀ s dhs r, ev ≠ .ExposedDHs s dhs r)
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TREvE ev)) dhs s rIdx) : IsCompDhsOf tr dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hdhs, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl ⟨st, idx, trStateStoredAt_append_other rfl hst, hs, hdhs, hr⟩
  · rcases eventLoggedAt_append_same hk with ⟨_, hk⟩ | ⟨_, heq⟩
    · exact .inr (.inl ⟨prev, ⟨k, hk⟩, hr⟩)
    · exact False.elim (hne_hon s dhs prev heq)
  · rcases eventLoggedAt_append_same hk with ⟨_, hk⟩ | ⟨_, heq⟩
    · exact .inr (.inr ⟨k, hk⟩)
    · exact False.elim (hne_exp s dhs rIdx heq)

theorem isCompDhsOf_append_trSt {tr : ExecTrace} {me : Participant} {st₀ : TRState}
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat} (h : IsCompDhsOf (tr.append (TRStE me st₀)) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx ∨ (dhs = st₀.dhs ∧ s = st₀.sessionInfo me ∧ rIdx = st₀.rIdx) := by
  rcases h with ⟨st, idx, hst, hs, hdhs, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · rcases trStateStoredAt_append_same hst with ⟨_, hst⟩ | ⟨_, hme, rfl⟩
    · exact .inl (.inl ⟨st, idx, hst, hs, hdhs, hr⟩)
    · exact .inr ⟨hdhs.symm, (hme ▸ hs).symm, hr.symm⟩
  · exact .inl (.inr (.inl ⟨prev, ⟨k, eventLoggedAt_append_other rfl hk⟩, hr⟩))
  · exact .inl (.inr (.inr ⟨k, eventLoggedAt_append_other rfl hk⟩))

theorem isCompDhsOf_append_honestDH {tr : ExecTrace} {s₀ : SessionInfo} {dhs₀ : Bytes} {prev₀ : Nat}
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TREvE (.HonestDH s₀ dhs₀ prev₀))) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx ∨ (dhs = dhs₀ ∧ s = s₀ ∧ rIdx = prev₀ + 2) := by
  rcases h with ⟨st, idx, hst, hs, hdhs, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl (.inl ⟨st, idx, trStateStoredAt_append_other rfl hst, hs, hdhs, hr⟩)
  · rcases eventLoggedAt_append_same hk with ⟨_, hk⟩ | ⟨_, heq⟩
    · exact .inl (.inr (.inl ⟨prev, ⟨k, hk⟩, hr⟩))
    · injection heq with hs_eq hdhs_eq hprev_eq; subst hs_eq hdhs_eq hprev_eq; exact .inr ⟨rfl, rfl, hr⟩
  · rcases eventLoggedAt_append_same hk with ⟨_, hk⟩ | ⟨_, heq⟩
    · exact .inl (.inr (.inr ⟨k, hk⟩))
    · cases heq

theorem isCompDhsOf_append_exposedDHs {tr : ExecTrace} {s₀ : SessionInfo} {dhs₀ : Bytes} {r₀ : Nat}
    (hex : IsCompDhsOf tr dhs₀ s₀ r₀)
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TREvE (.ExposedDHs s₀ dhs₀ r₀))) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hdhs, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl ⟨st, idx, trStateStoredAt_append_other rfl hst, hs, hdhs, hr⟩
  · rcases eventLoggedAt_append_same hk with ⟨_, hk⟩ | ⟨_, heq⟩
    · exact .inr (.inl ⟨prev, ⟨k, hk⟩, hr⟩)
    · cases heq
  · rcases eventLoggedAt_append_same hk with ⟨_, hk⟩ | ⟨_, heq⟩
    · exact .inr (.inr ⟨k, hk⟩)
    · injection heq with hs_eq hdhs_eq hr_eq; subst hs_eq hdhs_eq hr_eq; exact hex

/-- A random value `mkRand t sz` is allowed to be known by the attacker on `tr` only if it is
not a session DH ratchet secret (`¬ IsCompDhsOf`), or `ExposedDHs` was logged for it, or
`PQXDHEvent.BrokenDH` was logged. -/
@[expose] def AllowedRand (tr : ExecTrace) (t sz : Nat) : Prop := RandAt tr t sz ∧
  ((∀ s rIdx, ¬ IsCompDhsOf tr (mkRand t sz) s rIdx) ∨
   (∃ s rIdx, tr.EventLogged (TREvent.ExposedDHs s (mkRand t sz) rIdx)) ∨
   tr.EventLogged PQXDHEvent.BrokenDH)

theorem randAt_lt_length {tr : ExecTrace} {t sz : Nat} (h : RandAt tr t sz) : t < tr.length := by
  have hlt := Trace.at?_eq_some_implies_length_le (EntryT := Random.ExecEntryT) tr t
  unfold RandAt at h; rw [h] at hlt; exact hlt

theorem AllowedRand.mono_of_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    {t sz : Nat} (h : AllowedRand tr t sz) : AllowedRand tr' t sz := by
  refine ⟨randAt_mono hle h.1, ?_⟩
  have hlt : t < tr.length := randAt_lt_length h.1
  rcases h.2 with hnot | ⟨s, rIdx, hexp⟩ | hbrk
  · refine .inl fun s rIdx hdhs' => (hfresh (mkRand t sz) s rIdx hdhs').elim (hnot s rIdx) fun hne => hne t hlt sz rfl
  · exact .inr (.inl ⟨s, rIdx, eventLogged_mono hle hexp⟩)
  · exact .inr (.inr (eventLogged_mono hle hbrk))

/-- Inductive over-approximation of attacker-known terms on `tr` inverting `mkRand t sz` into
`AllowedRand tr t sz` and `PQKem.kemPk sk` for `invertKEM`, with unconditional `dhPk` and
`kdfExtract` constructors (`invertDH` is covered by `.brokenDH`). -/
inductive CompPcsClosed (tr : ExecTrace) : Bytes → Prop where
  | rand {t sz : Nat} (h : AllowedRand tr t sz) : CompPcsClosed tr (mkRand t sz)
  | brokenDH (h : tr.EventLogged PQXDHEvent.BrokenDH) (b : Bytes) : CompPcsClosed tr b
  | literal (bs : ByteArray) : CompPcsClosed tr (literalToBytes bs)
  | dhPk (sk : Bytes) : CompPcsClosed tr (DiffieHellman.dhPk sk)
  | dhPack (sk pk : Bytes) : CompPcsClosed tr (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)
  | kemPk {sk : Bytes} (hsk : CompPcsClosed tr sk) : CompPcsClosed tr (PQKem.kemPk sk)
  | kemEncap (pk e : Bytes) : CompPcsClosed tr (PQKem.kemEncap pk e).1
  | kemSs (pk e : Bytes) : CompPcsClosed tr (PQKem.kemEncap pk e).2
  | kemRejKey (sk ct : Bytes) : CompPcsClosed tr (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  | vk (sk : Bytes) : CompPcsClosed tr (DY.Signature.vk sk)
  | sign (sk nonce msg : Bytes) : CompPcsClosed tr (DY.Signature.sign sk nonce msg)
  | trunc8 (m : Bytes) : CompPcsClosed tr (DY.Trunc.trunc8 m)
  | kdf (salt ikm : Bytes) : CompPcsClosed tr (kdfExtract salt ikm)
  | concat {lhs rhs : Bytes} (hlhs : CompPcsClosed tr lhs) (hrhs : CompPcsClosed tr rhs) :
      CompPcsClosed tr (Concat.concat lhs rhs)
  | symEnc {k iv msg : Bytes} (hmsg : CompPcsClosed tr msg) : CompPcsClosed tr (DY.SymEnc.symEnc k iv msg)
  | variant {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : CompPcsClosed tr key) :
      CompPcsClosed tr (({ key := key, variation := v, torsion := t } : DY.X25519.Variant.SubF Bytes).pack)
  | trWireMsg {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
      {ev : DY.TrWire.EncodingVariation}
      (hrk : CompPcsClosed tr rk) (hct : CompPcsClosed tr ct) (hpq : CompPcsClosed tr pq) :
      CompPcsClosed tr (DY.TrWire.trWireMsg v rk c pc ct pq ev)
  | spqrInit {authKey params : Bytes} (hauth : CompPcsClosed tr authKey) (hparams : CompPcsClosed tr params) :
      CompPcsClosed tr (DY.Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) : CompPcsClosed tr (DY.Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : CompPcsClosed tr st) (hcoins : CompPcsClosed tr coins) :
      CompPcsClosed tr (({ st := st, coins := coins } : DY.Spqr.SendState.SubF Bytes).pack)
  | spqrSendKey (st coins : Bytes) :
      CompPcsClosed tr (({ st := st, coins := coins } : DY.Spqr.SendKey.SubF Bytes).pack)
  | spqrSendMsg (st coins : Bytes) :
      CompPcsClosed tr (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF Bytes).pack)
  | spqrRecvState {st msg : Bytes} (hst : CompPcsClosed tr st) (hmsg : CompPcsClosed tr msg) :
      CompPcsClosed tr (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF Bytes).pack)
  | spqrRecvKey (st msg : Bytes) : CompPcsClosed tr (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF Bytes).pack)

theorem CompPcsClosed.mono_of_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    {b : Bytes} (h : CompPcsClosed tr b) : CompPcsClosed tr' b := by
  induction h with
  | rand hr => exact .rand (hr.mono_of_fresh hle hfresh)
  | brokenDH hbrk b => exact .brokenDH (eventLogged_mono hle hbrk) b
  | literal _ => exact .literal _
  | dhPk _ => exact .dhPk _
  | dhPack _ _ => exact .dhPack _ _
  | kemPk _ ih => exact .kemPk ih
  | kemEncap _ _ => exact .kemEncap _ _
  | kemSs _ _ => exact .kemSs _ _
  | kemRejKey _ _ => exact .kemRejKey _ _
  | vk _ => exact .vk _
  | sign _ _ _ => exact .sign _ _ _
  | trunc8 _ => exact .trunc8 _
  | kdf _ _ => exact .kdf _ _
  | concat _ _ i1 i2 => exact .concat i1 i2
  | symEnc _ ih => exact .symEnc ih
  | variant v _ ih => exact .variant v ih
  | trWireMsg _ _ _ i1 i2 i3 => exact .trWireMsg i1 i2 i3
  | spqrInit _ _ i1 i2 => exact .spqrInit i1 i2
  | spqrChainKey _ _ _ => exact .spqrChainKey _ _ _
  | spqrSendState _ _ i1 i2 => exact .spqrSendState i1 i2
  | spqrSendKey _ _ => exact .spqrSendKey _ _
  | spqrSendMsg _ _ => exact .spqrSendMsg _ _
  | spqrRecvState _ _ i1 i2 => exact .spqrRecvState i1 i2
  | spqrRecvKey _ _ => exact .spqrRecvKey _ _

theorem CompPcsClosed.dh {tr : ExecTrace} (pk sk : Bytes) : CompPcsClosed tr (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]; split
  · split <;> exact .dhPack _ _
  · exact .dhPack _ _

section PcsClosedInversions

local macro "close_pcs_ne" hq:ident : tactic =>
  `(tactic| (
    try dsimp [mkRand, literalToBytes, Concat.concat, kdfExtract,
      DY.Trunc.trunc8, DY.TrWire.trWireMsg, DY.SymEnc.symEnc,
      DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      DY.Signature.vk, DY.Signature.sign, DY.Spqr.spqrInit, DY.Spqr.spqrChainKey] at $hq:ident
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none $hq)))

theorem CompPcsClosed.inv_rnd {tr : ExecTrace} {t sz : Nat} (h : CompPcsClosed tr (mkRand t sz)) :
    AllowedRand tr t sz ∨ tr.EventLogged PQXDHEvent.BrokenDH := by
  generalize hq : mkRand t sz = q at h
  cases h with
  | rand hr => obtain ⟨rfl, rfl⟩ := mkRand_inj hq; exact .inl hr
  | brokenDH hbrk => exact .inr hbrk
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_kemPk {tr : ExecTrace} {sk : Bytes}
    (h : CompPcsClosed tr (PQKem.kemPk sk)) : CompPcsClosed tr sk := by
  generalize hq : PQKem.kemPk sk = q at h
  cases h with
  | brokenDH hbrk => exact .brokenDH hbrk sk
  | kemPk hsk => obtain rfl := kemPk_inj hq; exact hsk
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_concat {tr : ExecTrace} {lhs rhs : Bytes} (h : CompPcsClosed tr (Concat.concat lhs rhs)) :
    CompPcsClosed tr lhs ∧ CompPcsClosed tr rhs := by
  generalize hq : Concat.concat lhs rhs = q at h
  cases h with
  | brokenDH hbrk => exact ⟨.brokenDH hbrk lhs, .brokenDH hbrk rhs⟩
  | concat hlhs hrhs => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hlhs, hrhs⟩
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_symEnc {tr : ExecTrace} {k iv msg : Bytes}
    (h : CompPcsClosed tr (DY.SymEnc.symEnc k iv msg)) : CompPcsClosed tr msg := by
  generalize hq : DY.SymEnc.symEnc k iv msg = q at h
  cases h with
  | brokenDH hbrk => exact .brokenDH hbrk msg
  | symEnc hmsg =>
    dsimp [DY.SymEnc.symEnc, DY.SymEnc.CanSymEnc.symEnc] at hq
    cases DY.BytesView.pack_inj.mp hq; exact hmsg
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_variant {tr : ExecTrace}
    {x : DY.X25519.Variant.SubF Bytes} (h : CompPcsClosed tr x.pack) :
    CompPcsClosed tr x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | brokenDH hbrk => exact .brokenDH hbrk x.key
  | variant v hkey => have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact hkey
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_trWireMsg {tr : ExecTrace}
    {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : DY.TrWire.EncodingVariation}
    (h : CompPcsClosed tr (DY.TrWire.trWireMsg v rk c pc ct pq ev)) :
    CompPcsClosed tr rk ∧ CompPcsClosed tr ct ∧ CompPcsClosed tr pq := by
  generalize hq : DY.TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | brokenDH hbrk => exact ⟨.brokenDH hbrk rk, .brokenDH hbrk ct, .brokenDH hbrk pq⟩
  | trWireMsg hrk hct hpq =>
    dsimp [DY.TrWire.trWireMsg, DY.TrWire.CanTrWireMsg.trWireMsg] at hq
    cases DY.BytesView.pack_inj.mp hq; exact ⟨hrk, hct, hpq⟩
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_spqrInit {tr : ExecTrace}
    {x : DY.Spqr.InitState.SubF Bytes} (h : CompPcsClosed tr x.pack) :
    CompPcsClosed tr x.authKey ∧ CompPcsClosed tr x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | brokenDH hbrk => exact ⟨.brokenDH hbrk x.authKey, .brokenDH hbrk x.params⟩
  | spqrInit hauth hparams =>
    dsimp [DY.Spqr.spqrInit] at hq; have hv := DY.BytesView.pack_inj.mp hq
    cases x; cases hv; exact ⟨hauth, hparams⟩
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_spqrSendState {tr : ExecTrace}
    {x : DY.Spqr.SendState.SubF Bytes} (h : CompPcsClosed tr x.pack) :
    CompPcsClosed tr x.st ∧ CompPcsClosed tr x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | brokenDH hbrk => exact ⟨.brokenDH hbrk x.st, .brokenDH hbrk x.coins⟩
  | spqrSendState hst hcoins => have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hst, hcoins⟩
  | _ => close_pcs_ne hq

theorem CompPcsClosed.inv_spqrRecvState {tr : ExecTrace}
    {x : DY.Spqr.RecvState.SubF Bytes} (h : CompPcsClosed tr x.pack) :
    CompPcsClosed tr x.st ∧ CompPcsClosed tr x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | brokenDH hbrk => exact ⟨.brokenDH hbrk x.st, .brokenDH hbrk x.msg⟩
  | spqrRecvState hst hmsg => have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hst, hmsg⟩
  | _ => close_pcs_ne hq

end PcsClosedInversions

theorem CompPcsClosed.normalizeX25519Key {tr : ExecTrace} {pk : Bytes}
    (h : CompPcsClosed tr pk) : CompPcsClosed tr (DY.X25519.normalizeX25519Key pk) :=
  composed_normalizeX25519Key CompPcsClosed.inv_variant h

theorem CompPcsClosed.x25519TorsionVariant {tr : ExecTrace}
    {key : Bytes} (v : Fin 4) (t : Fin 8) (hkey : CompPcsClosed tr key) :
    CompPcsClosed tr (DY.X25519.x25519TorsionVariant key v t) :=
  composed_x25519TorsionVariant CompPcsClosed.inv_variant (fun {_} v {_} h => .variant v h) v t hkey

theorem CompPcsClosed.spqrSendKey_of {tr : ExecTrace} (st coins : Bytes) :
    CompPcsClosed tr (DY.Spqr.spqrSend st coins).2.1 :=
  composed_spqrSendKey_of .spqrSendKey .spqrChainKey st coins

theorem CompPcsClosed.spqrRecvState_of {tr : ExecTrace} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : DY.Spqr.spqrRecv st msg idx = some r)
    (hst : CompPcsClosed tr st) (hm : CompPcsClosed tr msg) : CompPcsClosed tr r.1 :=
  DY.Spqr.spqrRecv_state st msg idx r hrecv ▸ .spqrRecvState hst hm

theorem CompPcsClosed.spqrRecvKey_of {tr : ExecTrace} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : DY.Spqr.spqrRecv st msg idx = some r) :
    CompPcsClosed tr r.2 :=
  composed_spqrRecvKey_of .literal .spqrRecvKey .spqrChainKey hrecv

private theorem compPcsClosed_ops (tr : ExecTrace) : ComposedClosureOps (CompPcsClosed tr) :=
  ⟨.literal, .concat, CompPcsClosed.inv_concat, fun _ => .dhPk _, fun _ => CompPcsClosed.dh _ _,
   fun _ _ => .kdf _ _, .symEnc, CompPcsClosed.inv_symEnc, .trunc8, CompPcsClosed.x25519TorsionVariant,
   CompPcsClosed.inv_variant, .kemPk, .kemEncap, fun pk e _ _ => .kemSs pk e,
   fun sk e _ => .kemSs (PQKem.kemPk sk) e, fun _ _ => .kemRejKey _ _, .vk, .sign,
   .spqrInit, .spqrChainKey, .spqrSendState, CompPcsClosed.spqrSendKey_of, .spqrSendMsg,
   CompPcsClosed.spqrRecvState_of, CompPcsClosed.spqrRecvKey_of, CompPcsClosed.inv_spqrInit,
   CompPcsClosed.inv_spqrSendState, CompPcsClosed.inv_spqrRecvState, .trWireMsg,
   CompPcsClosed.inv_trWireMsg⟩

theorem CompPcsClosed.attackerKnowledge_implies (tr : ExecTrace) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (CompPcsClosed tr) :=
  composed_attackerKnowledge_implies (compPcsClosed_ops tr)

theorem CompPcsClosed.of_attackerKnows {tr : ExecTrace} (hbase : ∀ b, tr.BaseAttackerKnows b → CompPcsClosed tr b)
    {b : Bytes} (hk : b.AttackerKnows tr) : CompPcsClosed tr b :=
  composed_of_attackerKnows (compPcsClosed_ops tr) hbase hk

theorem CompPcsClosed.parseTrSignalMsg_fields {tr : ExecTrace}
    {t : Bytes} {msg : TRSignalMsg} (ht : CompPcsClosed tr t)
    (hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg) :
    CompPcsClosed tr msg.wire ∧ CompPcsClosed tr msg.mac ∧ CompPcsClosed tr msg.ratchetKey ∧
      CompPcsClosed tr msg.ciphertext ∧ CompPcsClosed tr msg.pqRatchet :=
  composed_parseTrSignalMsg_fields CompPcsClosed.inv_concat CompPcsClosed.inv_trWireMsg ht hp

/-- Structural closure of a stored `TRState` snapshot under `CompPcsClosed`. -/
@[expose] def TRStateClosed (tr : ExecTrace) (st : TRState) : Prop := 1 ≤ st.rIdx ∧ CompPcsClosed tr st.rk ∧
  CompPcsClosed tr st.cks ∧
  (∀ c ∈ st.recv, CompPcsClosed tr c.chainKey) ∧
  CompPcsClosed tr st.spqr

theorem TRStateClosed.mono_of_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    {st : TRState} (h : TRStateClosed tr st) : TRStateClosed tr' st :=
  ⟨h.1, h.2.1.mono_of_fresh hle hfresh, h.2.2.1.mono_of_fresh hle hfresh,
   fun c hc => (h.2.2.2.1 c hc).mono_of_fresh hle hfresh,
   h.2.2.2.2.mono_of_fresh hle hfresh⟩

/-- Inductive invariant on reachable composed traces stating that every session DH ratchet secret
(`IsCompDhsOf`) is a 32-byte random draw uniquely bound to `(s, rIdx)`, and every stored state
field and network message is in `CompPcsClosed`. -/
structure CompDhsOriginInv (tr : ExecTrace) : Prop where
  dhs_rand : ∀ dhs s rIdx, IsCompDhsOf tr dhs s rIdx → ∃ t, RandAt tr t 32 ∧ dhs = mkRand t 32
  dhs_unique : ∀ dhs s₁ r₁ s₂ r₂, IsCompDhsOf tr dhs s₁ r₁ → IsCompDhsOf tr dhs s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂
  trSt_ok : ∀ p st idx, StateStoredAt p st idx tr → TRStateClosed tr st
  skipped_ok : ∀ s pk n seed rIdx src,
    tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) → CompPcsClosed tr seed
  pqxSt_ok : ∀ p st idx, PQXDHStoredAt tr p st idx → CompPcsClosed tr st.sk
  base_ok : ∀ b, tr.BaseAttackerKnows b → CompPcsClosed tr b

private theorem not_isCompDhsOf_nil {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf Trace.nil dhs s rIdx) : False := by
  rcases h with ⟨_, k, h, _⟩ | ⟨_, ⟨k, h⟩, _⟩ | ⟨k, h⟩
  · exact absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) k _).mp h).1 (DY.Trace.nil_length_not_lt k)
  · exact absurd (Trace.EventLoggedAt_implies_i_le_length _ k Trace.nil h) (DY.Trace.nil_length_not_lt k)
  · exact absurd (Trace.EventLoggedAt_implies_i_le_length _ k Trace.nil h) (DY.Trace.nil_length_not_lt k)

theorem CompDhsOriginInv.nil : CompDhsOriginInv Trace.nil where
  dhs_rand _ _ _ h := False.elim (not_isCompDhsOf_nil h)
  dhs_unique _ _ _ _ _ h _ := False.elim (not_isCompDhsOf_nil h)
  trSt_ok _ _ k h := absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) k _).mp h).1 (DY.Trace.nil_length_not_lt k)
  skipped_ok _ _ _ _ _ _ h := let ⟨k, hk⟩ := h; absurd (Trace.EventLoggedAt_implies_i_le_length _ k Trace.nil hk) (DY.Trace.nil_length_not_lt k)
  pqxSt_ok _ _ k h := absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) k _).mp h).1 (DY.Trace.nil_length_not_lt k)
  base_ok _ h := False.elim ((DY.Trace.BaseAttackerKnows_eq_1 _).mp h)

theorem CompDhsOriginInv.not_isCompDhsOf_of_ge {tr : ExecTrace} (hInv : CompDhsOriginInv tr)
    {t sz : Nat} (ht : tr.length ≤ t) (s : SessionInfo) (rIdx : Nat) :
    ¬ IsCompDhsOf tr (mkRand t sz) s rIdx := fun hdhs => by
  obtain ⟨t', hrnd', heq⟩ := hInv.dhs_rand _ s rIdx hdhs
  have hlt := randAt_lt_length hrnd'; obtain ⟨rfl, _⟩ := mkRand_inj heq; omega

private theorem CompDhsOriginInv.preserve_core {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    (hdhs_rand : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx → ∃ t, RandAt tr' t 32 ∧ dhs = mkRand t 32)
    (hdhs_unique : ∀ dhs s₁ r₁ s₂ r₂, IsCompDhsOf tr' dhs s₁ r₁ → IsCompDhsOf tr' dhs s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂)
    (htrSt : ∀ p st idx, StateStoredAt p st idx tr' → StateStoredAt p st idx tr ∨ TRStateClosed tr' st)
    (hsk : ∀ s pk n seed rIdx src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) ∨ CompPcsClosed tr' seed)
    (hpqx : ∀ p st idx, PQXDHStoredAt tr' p st idx → PQXDHStoredAt tr p st idx ∨ CompPcsClosed tr' st.sk)
    (hbase : ∀ b, tr'.BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed tr' b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv tr' := {
  dhs_rand := hdhs_rand
  dhs_unique := hdhs_unique
  trSt_ok := fun p st idx h => (htrSt p st idx h).elim (fun h₀ => (hInv.trSt_ok p st idx h₀).mono_of_fresh hle hfresh) id
  skipped_ok := fun s pk n seed rIdx src h =>
    (hsk s pk n seed rIdx src h).elim (fun h₀ => (hInv.skipped_ok s pk n seed rIdx src h₀).mono_of_fresh hle hfresh) id
  pqxSt_ok := fun p st idx h => (hpqx p st idx h).elim (fun h₀ => (hInv.pqxSt_ok p st idx h₀).mono_of_fresh hle hfresh) id
  base_ok := fun b h => (hbase b h).elim (fun h₀ => (hInv.base_ok b h₀).mono_of_fresh hle hfresh) id
}

theorem CompDhsOriginInv.preserve_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr') (t₀ : Nat) (s₀ : SessionInfo) (r₀ : Nat)
    (ht₀ : tr.length ≤ t₀) (hrnd₀ : RandAt tr' t₀ 32) (hdhs : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ (dhs = mkRand t₀ 32 ∧ s = s₀ ∧ rIdx = r₀))
    (htrSt : ∀ p st idx, StateStoredAt p st idx tr' → StateStoredAt p st idx tr ∨ TRStateClosed tr' st)
    (hsk : ∀ s pk n seed rIdx src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) ∨ CompPcsClosed tr' seed)
    (hpqx : ∀ p st idx, PQXDHStoredAt tr' p st idx → PQXDHStoredAt tr p st idx ∨ CompPcsClosed tr' st.sk)
    (hbase : ∀ b, tr'.BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed tr' b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv tr' :=
  hInv.preserve_core hle (fun dhs s rIdx h => (hdhs dhs s rIdx h).imp id fun ⟨hd, _, _⟩ t hlt sz heq => by
      obtain ⟨rfl, _⟩ := mkRand_inj (hd.symm.trans heq); omega)
    (fun dhs s rIdx h => (hdhs dhs s rIdx h).elim
      (fun h₀ => let ⟨t, hrnd, heq⟩ := hInv.dhs_rand dhs s rIdx h₀; ⟨t, randAt_mono hle hrnd, heq⟩)
      fun ⟨hd, _, _⟩ => ⟨t₀, hrnd₀, hd⟩)
    (fun dhs s₁ r₁ s₂ r₂ h₁ h₂ => by
      rcases hdhs dhs s₁ r₁ h₁ with h₁₀ | ⟨hdhs₁, rfl, rfl⟩ <;>
        rcases hdhs dhs s₂ r₂ h₂ with h₂₀ | ⟨hdhs₂, rfl, rfl⟩
      · exact hInv.dhs_unique dhs s₁ r₁ s₂ r₂ h₁₀ h₂₀
      · exact False.elim (hInv.not_isCompDhsOf_of_ge ht₀ s₁ r₁ (hdhs₂ ▸ h₁₀))
      · exact False.elim (hInv.not_isCompDhsOf_of_ge ht₀ s₂ r₂ (hdhs₁ ▸ h₂₀))
      · exact ⟨rfl, rfl⟩)
    htrSt hsk hpqx hbase

theorem CompDhsOriginInv.preserve_same {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hdhs : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx → IsCompDhsOf tr dhs s rIdx)
    (htrSt : ∀ p st idx, StateStoredAt p st idx tr' → StateStoredAt p st idx tr ∨ TRStateClosed tr' st)
    (hsk : ∀ s pk n seed rIdx src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) ∨ CompPcsClosed tr' seed)
    (hpqx : ∀ p st idx, PQXDHStoredAt tr' p st idx → PQXDHStoredAt tr p st idx ∨ CompPcsClosed tr' st.sk)
    (hbase : ∀ b, tr'.BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed tr' b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv tr' :=
  hInv.preserve_core hle (fun dhs s rIdx h => .inl (hdhs dhs s rIdx h))
    (fun dhs s rIdx h => let ⟨t, hrnd, heq⟩ := hInv.dhs_rand dhs s rIdx (hdhs dhs s rIdx h); ⟨t, randAt_mono hle hrnd, heq⟩)
    (fun dhs s₁ r₁ s₂ r₂ h₁ h₂ => hInv.dhs_unique dhs s₁ r₁ s₂ r₂ (hdhs dhs s₁ r₁ h₁) (hdhs dhs s₂ r₂ h₂))
    htrSt hsk hpqx hbase

theorem CompPcsClosed.mono_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    {b : Bytes} (h : CompPcsClosed tr b) : CompPcsClosed (tr.append e) b :=
  h.mono_of_fresh (Trace.append_le tr e) fun _ _ _ hdhs =>
    .inl (isCompDhsOf_append_other hnone_tr hnone_st hdhs)

theorem CompDhsOriginInv.append_rnd {tr : ExecTrace} (n : Nat) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (RndE n)) :=
  hInv.preserve_same (Trace.append_le tr _) (fun _ _ _ => isCompDhsOf_append_other rfl rfl)
    (fun _ _ _ h => .inl (trStateStoredAt_append_other rfl h))
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff rfl).mp h))
    (fun _ _ _ h => .inl (pqxdhStoredAt_append_other rfl h))
    (fun b h => .inl ((baseAttackerKnows_append_rnd tr n b).mp h))

theorem CompDhsOriginInv.fresh_rand_closed {tr : ExecTrace} (n : Nat) (hInv : CompDhsOriginInv tr) :
    CompPcsClosed (tr.append (RndE n)) (mkRand tr.length n) :=
  .rand ⟨randAt_here tr n, .inl fun s rIdx h =>
    hInv.not_isCompDhsOf_of_ge (Nat.le_refl _) s rIdx (isCompDhsOf_append_other rfl rfl h)⟩

theorem CompDhsOriginInv.append_pqEv {tr : ExecTrace} (ev : PQXDHEvent) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (PQEvE ev)) :=
  hInv.preserve_same (Trace.append_le tr _) (fun _ _ _ => isCompDhsOf_append_other rfl rfl)
    (fun _ _ _ h => .inl (trStateStoredAt_append_other rfl h))
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff rfl).mp h))
    (fun _ _ _ h => .inl (pqxdhStoredAt_append_other rfl h))
    (fun b h => .inl ((baseAttackerKnows_append_pqEv tr ev b).mp h))

theorem CompDhsOriginInv.append_net {tr : ExecTrace} {msg : Bytes}
    (hmsg : CompPcsClosed (tr.append (NetE msg)) msg) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (NetE msg)) :=
  hInv.preserve_same (Trace.append_le tr _) (fun _ _ _ => isCompDhsOf_append_other rfl rfl)
    (fun _ _ _ h => .inl (trStateStoredAt_append_other rfl h))
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff rfl).mp h))
    (fun _ _ _ h => .inl (pqxdhStoredAt_append_other rfl h))
    (fun b h => ((baseAttackerKnows_append_net tr msg b).mp h).elim (fun h' => .inr (h' ▸ hmsg)) .inl)

theorem CompDhsOriginInv.append_net_of {tr : ExecTrace} {msg : Bytes}
    (hmsg : CompPcsClosed tr msg) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (NetE msg)) :=
  hInv.append_net (hmsg.mono_append_other rfl rfl)

theorem CompDhsOriginInv.append_pqSt {tr : ExecTrace} (p : Participant) (st : PQXDHState)
    (hsk : CompPcsClosed tr st.sk) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (PQStE p st)) :=
  hInv.preserve_same (Trace.append_le tr _) (fun _ _ _ => isCompDhsOf_append_other rfl rfl)
    (fun _ _ _ h => .inl (trStateStoredAt_append_other rfl h))
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff rfl).mp h))
    (fun _ _ _ h => (pqxdhStoredAt_append_same h).elim (fun ⟨_, h₀⟩ => .inl h₀)
      fun ⟨_, _, rfl⟩ => .inr (hsk.mono_append_other rfl rfl))
    (fun b h => .inl ((baseAttackerKnows_append_pqSt tr p st b).mp h))

namespace CompDhsHelpers

/-- Trace specification for `logSkippedKeys`: records only `SkippedKeyStored` events whose seeds
are chain-key steps from `ck_base`, without storing any `TRState`. -/
structure LogSkippedSpec (s : SessionInfo) (pk : Bytes) (rIdx origIdx : Nat)
    (ck_base : Bytes) (k : Nat) (tr tr' : ExecTrace) : Prop where
  le : tr ≤ tr'
  len : tr'.length = tr.length + k
  stateStored : ∀ p st j, StateStoredAt p st j tr' → StateStoredAt p st j tr
  eventLogged : ∀ ev : TREvent, tr'.EventLogged ev → tr.EventLogged ev ∨
    ∃ n' seed', ev = TREvent.SkippedKeyStored s pk n' seed' rIdx origIdx ∧
      ∃ d, seed' = (kdfCk (chainKeyAt ck_base d)).2

theorem logSkippedKeys_spec (s : SessionInfo) (pk : Bytes) (rIdx origIdx : Nat) (ck_base : Bytes) :
    ∀ (ck : Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace), (∃ d, ck = chainKeyAt ck_base d) →
      ((logSkippedKeys s pk rIdx origIdx ck n k).run tr).1 = some () ∧
      LogSkippedSpec s pk rIdx origIdx ck_base k tr (((logSkippedKeys s pk rIdx origIdx ck n k).run tr).2.val)
  | _, _, 0, tr, _ => by
    rw [logSkippedKeys, DY.Traceful.run_pure]
    exact ⟨rfl, Trace.le_refl tr, (Nat.add_zero tr.length).symm, fun _ _ _ h => h, fun _ h => .inl h⟩
  | ck, n, k + 1, tr, ⟨d, hck⟩ => by
    let ev₀ := TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx origIdx
    let tr₁ := tr.append (TREvE ev₀)
    rw [logSkippedKeys, run_bind_fst, run_bind_snd]
    have hlog1 : ((ProtocolEvent.logEvent ev₀).run tr).1 = some () := by
      simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, run_bind_fst, DY.Traceful.run_pure]
      rw [DY.Traceful.run_mk]
    have hlog2 : ((ProtocolEvent.logEvent ev₀).run tr).2.val = tr₁ := by
      simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, run_bind_snd, DY.Traceful.run_pure]
      rw [DY.Traceful.run_mk]
    rw [hlog1, hlog2]; dsimp only
    obtain ⟨hfst, hle1, hlen1, hst1, hev1⟩ :=
      logSkippedKeys_spec s pk rIdx origIdx ck_base (kdfCk ck).1 (n + 1) k tr₁
        ⟨d + 1, by rw [hck, chainKeyAt_succ_eq_kdfCk_fst]⟩
    refine ⟨hfst, Trace.le_trans _ _ _ (Trace.append_le tr _) hle1, ?_,
      fun p st j hst => trStateStoredAt_append_other rfl (hst1 p st j hst), fun ev hev => ?_⟩
    · have hlen_tr₁ : tr₁.length = tr.length + 1 := by
        simp [tr₁, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rw [hlen1, hlen_tr₁]; omega
    · rcases hev1 ev hev with hev_tr₁ | hsk
      · exact ((eventLogged_append_same_iff (tr := tr) (ev₀ := ev₀) (ev := ev)).mp hev_tr₁).imp id
          fun heq => ⟨n, (kdfCk ck).2, heq.symm, d, by rw [hck]⟩
      · exact .inr hsk

theorem findRecvChain_some {recv : List RecvChain} {pk : Bytes} {c : RecvChain}
    (h : findRecvChain recv pk = some c) : c ∈ recv ∧ c.ratchetKey = pk :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem receiveSignalMsg_trace (msgH : Nat) (tr : ExecTrace) : ((receiveSignalMsg msgH).run tr).2.val = tr :=
  Preserves.receiveSignalMsg (Inv := fun t => t = tr) msgH tr rfl

theorem run_bind_receiveMessage {Inv : ExecTrace → Prop} {α : Type}
    (idx : Nat) {f : Bytes → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : ∀ msg, Inv ((f msg).run tr).2.val) :
    Inv ((Network.receiveMessage idx >>= f).run tr).2.val := by
  rw [run_bind_snd, receiveMessage_snd]; cases ((Network.receiveMessage idx).run tr).1 with
  | none => exact hInv
  | some msg => exact hf msg

theorem run_bind_verifyMacAndDecrypt {Inv : ExecTrace → Prop} {α : Type}
    (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) {f : Bytes → Traceful α} (tr : ExecTrace)
    (hInv : Inv tr) (hf : ∀ m, Inv ((f m).run tr).2.val) :
    Inv ((verifyMacAndDecrypt st msg pqSalt seed >>= f).run tr).2.val := by
  rw [run_bind_snd, verifyMacAndDecrypt_trace]
  cases ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 with
  | none => exact hInv
  | some m => exact hf m

theorem guardTrace_snd (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((guardTrace p).run tr).2.val = tr := by unfold guardTrace; rw [DY.Traceful.run_mk]

theorem run_bind_guardTrace {Inv : ExecTrace → Prop} {α : Type}
    (p : ExecTrace → Bool) {f : Unit → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : Inv ((f ()).run tr).2.val) :
    Inv ((guardTrace p >>= f).run tr).2.val := by
  rw [run_bind_snd, guardTrace_snd]; cases ((guardTrace p).run tr).1 with
  | none => exact hInv
  | some _ => exact hf

theorem guardOnTrace_snd (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]

theorem run_bind_guardOnTrace {Inv : ExecTrace → Prop} {α : Type}
    (p : ExecTrace → Bool) {f : Unit → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : Inv ((f ()).run tr).2.val) :
    Inv ((DY.Libsignal.PQXDH.guardTrace p >>= f).run tr).2.val := by
  rw [run_bind_snd, guardOnTrace_snd]; cases ((DY.Libsignal.PQXDH.guardTrace p).run tr).1 with
  | none => exact hInv
  | some _ => exact hf

theorem run_bind_genRand {Inv : ExecTrace → Prop} {α : Type} (sz : Nat) {f : Bytes → Traceful α} (tr : ExecTrace)
    (hf : Inv ((f (mkRand tr.length sz)).run (tr.append (RndE sz))).2.val) :
    Inv ((Random.genRand sz >>= f).run tr).2.val := by
  rw [run_genRand_bind_snd]; exact hf

theorem run_bind_sendMessage {Inv : ExecTrace → Prop} {α : Type} (key : Bytes) {f : Nat → Traceful α} (tr : ExecTrace)
    (hf : Inv ((f tr.length).run (tr.append (NetE key))).2.val) :
    Inv ((Network.sendMessage key >>= f).run tr).2.val := by
  simp only [run_bind_snd, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]
  rw [DY.Traceful.run_mk]; exact hf

theorem bind_getEntry_tr_eq {Inv : ExecTrace → Prop} {α : Type}
    (idx : Nat) {f : TREntry → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ ev, tr.EventLogged ev → Inv (((f ⟨ev⟩).run tr).2.val)) :
    Inv (((DY.getEntry idx >>= f).run tr).2.val) := by
  rw [run_bind_snd, DY.getEntry_eq_1, DY.Traceful.run_mk]; dsimp only
  rcases he : (tr.at? idx : Option TREntry) with _ | ⟨ev⟩
  · exact hInv
  · exact hf ev.ev ⟨idx, by rw [DY.Trace.EventLoggedAt_eq_1]; exact he⟩

theorem bind_ensureReceiverChain_empty {Inv : ExecTrace → Prop} {α : Type}
    (st₀ : TRState) (pk : Bytes) (tr₀ : ExecTrace)
    (hrecv : st₀.recv = []) (hns : st₀.ns = 0) (hrIdx : st₀.rIdx = 0) (hInv₀ : Inv tr₀)
    {f : TRState × RecvChain × Bool → Traceful α} (hf :
      let dhs' := mkRand tr₀.length 32
      let rk1 := (createChain st₀.rk pk st₀.dhs).1
      let ckr := (createChain st₀.rk pk st₀.dhs).2
      let rk2 := (createChain rk1 pk dhs').1
      let cks := (createChain rk1 pk dhs').2
      let c : RecvChain := { ratchetKey := pk, chainKey := ckr, index := 0, rIdx := 2 }
      let st : TRState := { st₀ with rk := rk2, dhs := dhs', cks := cks, ns := 0, pn := 0,
                                     rIdx := 2, recv := [c] }
      Inv (((f (st, c, true)).run (tr₀.append (RndE 32))).2.val)) :
    Inv (((ensureReceiverChain st₀ pk >>= f).run tr₀).2.val) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  unfold recvChainFor; sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  have hfind : findRecvChain st₀.recv pk = none := by rw [hrecv]; rfl
  rw [hfind]; dsimp only
  by_cases hlo : x25519LowOrder pk = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hlo h, run_bind_snd]
    simp [DY.Traceful.run_failure, hInv₀]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlo]; dsimp only; unfold _root_.guard
    have hlo' : (!x25519LowOrder pk) = true := by cases h : x25519LowOrder pk <;> simp_all
    rw [ite_eq_left_iff.mpr fun h => absurd hlo' h]
    simp only [run_bind_assoc_snd, run_pure_bind_snd, run_genRand_bind_snd]
    dsimp only at hf ⊢; rw [hrecv, hns, hrIdx]; exact hf

end CompDhsHelpers

end Symbolic.Swarm.COMPOSED.CompRatchet
