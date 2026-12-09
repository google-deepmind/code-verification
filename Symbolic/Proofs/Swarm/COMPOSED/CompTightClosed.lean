/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompClosed -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.Misc.Fixpoint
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
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Composed Tight Attacker-Knowledge Closure

Defines the parametric structured key-exposure predicate `StructuredExposure` and tight inductive
term closure `TightClosed` (refining `CompTrClosed` with invertible `dhPk` and `kemPk` witnesses),
together with the `MsgEncRandAt` instantiations `CompStructuredExposure` and `CompTightClosed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain createChain kdfCk chainKeyAt)
open DY.Libsignal.PQXDH (HandshakeKeys pqxdhKdf HandshakeKeysAt)
open DY.Libsignal.TripleRatchet (TREvent TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion

/-- Syntactic shape of keys exposed by Triple Ratchet `exposeKey` and `exposeSkipped` transitions. -/
@[expose] def IsScheduleKey (k : Bytes) : Prop := (∃ r p sk, k = (createChain r p sk).1) ∨
  (∃ r p sk, k = (createChain r p sk).2) ∨
  (∃ ikm, k = (pqxdhKdf ikm).ck) ∨
  (∃ c, k = (kdfCk c).1) ∨
  (∃ c, k = (kdfCk c).2)

theorem IsScheduleKey.exists_kdfExtract {k : Bytes} (h : IsScheduleKey k) : ∃ s m, k = kdfExtract s m := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact ⟨_, _, rfl⟩

theorem baseAttackerKnows_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (hb : tr.BaseAttackerKnows b) : tr'.BaseAttackerKnows b := by
  induction hle with
  | equal => exact hb
  | extend _ _ _ ih => rw [DY.Trace.BaseAttackerKnows_eq_2]; exact .inr ih

theorem attackerKnows_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (hk : b.AttackerKnows tr) : b.AttackerKnows tr' := by
  refine Bytes.AttackerKnows.is_least_fixpoint (fun x => x.AttackerKnows tr') b tr
    (fun x hx => Bytes.AttackerKnows.prove AttackerKnowledge.attackerKnowledge x tr' hx) (fun x hx => ?_) hk
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hx
  exact Bytes.AttackerKnows.prove_from_base x tr' (baseAttackerKnows_mono hle hx)

/-- Parametric structured exposure set: attacker-known or `MsgEnc`-marked random draws, initial
SPQR keys `(pqxdhKdf ikm).pqr`, and logged Triple Ratchet key exposures. -/
inductive StructuredExposure (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace) : Bytes → Prop
  | rand {ts sz : Nat} : (mkRand ts sz).AttackerKnows tr ∨ MsgEnc tr (mkRand ts sz) →
      StructuredExposure MsgEnc tr (mkRand ts sz)
  | pqr {ikm : Bytes} : StructuredExposure MsgEnc tr (pqxdhKdf ikm).pqr
  | exposedRK {s : SessionInfo} {rk : Bytes} {rIdx : Nat} : (∃ r p sk, rk = (createChain r p sk).1) →
      tr.EventLogged (TREvent.ExposedRK s rk rIdx) →
      StructuredExposure MsgEnc tr rk
  | exposedCKs {s : SessionInfo} {cks : Bytes} {n : UInt32} {rIdx : Nat} : IsScheduleKey cks →
      tr.EventLogged (TREvent.ExposedCKs s cks n rIdx) →
      StructuredExposure MsgEnc tr cks
  | exposedCKr {s : SessionInfo} {ckr : Bytes} {n : UInt32} {rIdx : Nat} : IsScheduleKey ckr →
      tr.EventLogged (TREvent.ExposedCKr s ckr n rIdx) →
      StructuredExposure MsgEnc tr ckr
  | exposedMK {s : SessionInfo} {seed : Bytes} {n : UInt32} {rIdx : Nat} : (∃ c, seed = (kdfCk c).2) →
      tr.EventLogged (TREvent.ExposedMK s seed n rIdx) →
      StructuredExposure MsgEnc tr seed

theorem StructuredExposure.exists_mkRand_or_kdfExtract {MsgEnc : ExecTrace → Bytes → Prop}
    {tr : ExecTrace} {b : Bytes} (h : StructuredExposure MsgEnc tr b) :
    (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m) := by
  rcases h with ⟨_⟩ | _ | ⟨⟨_, _, _, rfl⟩, _⟩ | ⟨hsk, _⟩ | ⟨hsk, _⟩ | ⟨⟨_, rfl⟩, _⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr hsk.exists_kdfExtract
  · exact .inr hsk.exists_kdfExtract
  · exact .inr ⟨_, _, rfl⟩

theorem isAtomic_structuredExposure (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace) :
    IsAtomicExposure (StructuredExposure MsgEnc tr) := fun _ hb =>
  hb.exists_mkRand_or_kdfExtract.elim (fun ⟨_, _, h⟩ => h ▸ isAtomic_mkRand _ _)
    (fun ⟨_, _, h⟩ => h ▸ isAtomic_kdfExtract _ _)

theorem StructuredExposure.mono {MsgEnc : ExecTrace → Bytes → Prop}
    (hMsgMono : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : StructuredExposure MsgEnc tr b) : StructuredExposure MsgEnc tr' b := by
  cases h with
  | rand hr => exact .rand (hr.imp (attackerKnows_mono hle) (hMsgMono hle))
  | pqr => exact .pqr
  | exposedRK hshape hev => exact .exposedRK hshape (CompTrace.eventLogged_mono hle hev)
  | exposedCKs hsk hev => exact .exposedCKs hsk (CompTrace.eventLogged_mono hle hev)
  | exposedCKr hsk hev => exact .exposedCKr hsk (CompTrace.eventLogged_mono hle hev)
  | exposedMK hseed hev => exact .exposedMK hseed (CompTrace.eventLogged_mono hle hev)

theorem isScheduleKey_chainKeyAt_createChain_snd (rk pk sk : Bytes) (n : Nat) :
    IsScheduleKey (chainKeyAt (createChain rk pk sk).2 n) := by
  cases n with
  | zero => exact .inr (.inl ⟨rk, pk, sk, rfl⟩)
  | succ m =>
    exact .inr (.inr (.inr (.inl ⟨chainKeyAt (createChain rk pk sk).2 m,
      chainKeyAt_succ_eq_kdfCk_fst (createChain rk pk sk).2 m⟩)))

theorem isScheduleKey_of_recvChainInv {tr : ExecTrace} (hinv : Symbolic.Swarm.COMPOSED.CompInv.SpqrInv tr)
    {j : Nat} {keys : HandshakeKeys} (hkeys : HandshakeKeysAt tr j keys)
    {c : RecvChain} (hc : Symbolic.Swarm.COMPOSED.CompPresTRExp.RecvChainInv keys c) :
    IsScheduleKey c.chainKey := by
  rcases hc with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨rkChain, pk, sk, n, _, hck⟩
  · obtain ⟨ikm, hikm⟩ := Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    exact .inr (.inr (.inl ⟨ikm, hck.trans (congrArg HandshakeKeys.ck hikm)⟩))
  · exact .inr (.inr (.inr (.inl ⟨chainKeyAt keys.ck n, hck.trans (chainKeyAt_succ_eq_kdfCk_fst keys.ck n)⟩)))
  · rw [hck]; exact isScheduleKey_chainKeyAt_createChain_snd rkChain pk sk n

/-! ## Parametric Tight Closure -/

/-- Parametric refinement of `CompTrClosed E` recording that the secret key inside any `dhPk` or
`kemPk` term is either a `mkRand` draw or itself in `TightClosed E`. -/
inductive TightClosed (E : Bytes → Prop) : Bytes → Prop where
  | exposed {b : Bytes} (h : E b) : TightClosed E b
  | literal (bs : ByteArray) : TightClosed E (literalToBytes bs)
  | dhPkRand {sk : Bytes} (h : ∃ ts sz, sk = mkRand ts sz) : TightClosed E (DiffieHellman.dhPk sk)
  | dhPkClosed {sk : Bytes} (h : TightClosed E sk) : TightClosed E (DiffieHellman.dhPk sk)
  | dhSk (sk pk : Bytes) (h : TightClosed E sk) :
      TightClosed E (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)
  | dhPeer (sk s : Bytes) (h : TightClosed E s) :
      TightClosed E (({ sk := sk, pk := DiffieHellman.dhPk s } : DiffieHellman.Dh.SubF Bytes).pack)
  | kemPkRand {sk : Bytes} (h : ∃ ts sz, sk = mkRand ts sz) : TightClosed E (PQKem.kemPk sk)
  | kemPkClosed {sk : Bytes} (h : TightClosed E sk) : TightClosed E (PQKem.kemPk sk)
  | kemEncap (pk e : Bytes) : TightClosed E (PQKem.kemEncap pk e).1
  | kemSs (pk e : Bytes) (hpk : TightClosed E pk) (he : TightClosed E e) : TightClosed E (PQKem.kemEncap pk e).2
  | kemSsKey (sk e : Bytes) (hsk : TightClosed E sk) : TightClosed E (PQKem.kemEncap (PQKem.kemPk sk) e).2
  | kemRejKey {sk ct : Bytes} (hsk : TightClosed E sk) (hct : TightClosed E ct) :
      TightClosed E (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  | vk (sk : Bytes) : TightClosed E (Signature.vk sk)
  | sign (sk nonce msg : Bytes) : TightClosed E (Signature.sign sk nonce msg)
  | trunc8 (m : Bytes) : TightClosed E (Trunc.trunc8 m)
  | kdf {salt ikm : Bytes} (hsalt : TightClosed E salt) (hikm : TightClosed E ikm) :
      TightClosed E (kdfExtract salt ikm)
  | concat {lhs rhs : Bytes} (hlhs : TightClosed E lhs) (hrhs : TightClosed E rhs) :
      TightClosed E (Concat.concat lhs rhs)
  | symEnc {k iv msg : Bytes} (hmsg : TightClosed E msg) : TightClosed E (SymEnc.symEnc k iv msg)
  | variant {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : TightClosed E key) :
      TightClosed E (({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes).pack)
  | trWireMsg {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
      {ev : TrWire.EncodingVariation}
      (hrk : TightClosed E rk) (hct : TightClosed E ct) (hpq : TightClosed E pq) :
      TightClosed E (TrWire.trWireMsg v rk c pc ct pq ev)
  | spqrInit {authKey params : Bytes} (hauth : TightClosed E authKey) (hparams : TightClosed E params) :
      TightClosed E (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) : TightClosed E (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : TightClosed E st) (hcoins : TightClosed E coins) :
      TightClosed E (({ st := st, coins := coins } : Spqr.SendState.SubF Bytes).pack)
  | spqrSendKey (st coins : Bytes) : TightClosed E (({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes).pack)
  | spqrSendMsg (st coins : Bytes) : TightClosed E (({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes).pack)
  | spqrRecvState {st msg : Bytes} (hst : TightClosed E st) (hmsg : TightClosed E msg) :
      TightClosed E (({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes).pack)
  | spqrRecvKey (st msg : Bytes) : TightClosed E (({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes).pack)

theorem TightClosed.dhPk {E : Bytes → Prop} {sk : Bytes}
    (h : (∃ ts sz, sk = mkRand ts sz) ∨ TightClosed E sk) : TightClosed E (DiffieHellman.dhPk sk) :=
  h.elim .dhPkRand .dhPkClosed

theorem TightClosed.kemPk {E : Bytes → Prop} {sk : Bytes}
    (h : (∃ ts sz, sk = mkRand ts sz) ∨ TightClosed E sk) : TightClosed E (PQKem.kemPk sk) :=
  h.elim .kemPkRand .kemPkClosed

theorem TightClosed.to_compTrClosed {E : Bytes → Prop} {b : Bytes} (h : TightClosed E b) : CompTrClosed E b := by
  induction h with
  | exposed h => exact .exposed h
  | dhPkRand _ | dhPkClosed _ _ => exact .dhPk _
  | kemPkRand _ | kemPkClosed _ _ => exact .kemPk _
  | _ => first
    | exact .literal _ | exact .dhSk _ _ ‹_› | exact .dhPeer _ _ ‹_›
    | exact .kemEncap _ _ | exact .kemSs _ _ ‹_› ‹_› | exact .kemSsKey _ _ ‹_›
    | exact .kemRejKey ‹_› ‹_› | exact .vk _ | exact .sign _ _ _ | exact .trunc8 _
    | exact .kdf ‹_› ‹_› | exact .concat ‹_› ‹_› | exact .symEnc ‹_›
    | exact .variant _ ‹_› | exact .trWireMsg ‹_› ‹_› ‹_›
    | exact .spqrInit ‹_› ‹_› | exact .spqrChainKey _ _ _
    | exact .spqrSendState ‹_› ‹_› | exact .spqrSendKey _ _ | exact .spqrSendMsg _ _
    | exact .spqrRecvState ‹_› ‹_› | exact .spqrRecvKey _ _

theorem TightClosed.mono_pred {E E' : Bytes → Prop} (hEE' : ∀ b, E b → E' b)
    {b : Bytes} (h : TightClosed E b) : TightClosed E' b := by
  induction h with
  | exposed h => exact .exposed (hEE' _ h)
  | _ => first
    | exact .literal _ | exact .dhPkRand ‹_› | exact .dhPkClosed ‹_›
    | exact .dhSk _ _ ‹_› | exact .dhPeer _ _ ‹_›
    | exact .kemPkRand ‹_› | exact .kemPkClosed ‹_›
    | exact .kemEncap _ _ | exact .kemSs _ _ ‹_› ‹_› | exact .kemSsKey _ _ ‹_›
    | exact .kemRejKey ‹_› ‹_› | exact .vk _ | exact .sign _ _ _ | exact .trunc8 _
    | exact .kdf ‹_› ‹_› | exact .concat ‹_› ‹_› | exact .symEnc ‹_›
    | exact .variant _ ‹_› | exact .trWireMsg ‹_› ‹_› ‹_›
    | exact .spqrInit ‹_› ‹_› | exact .spqrChainKey _ _ _
    | exact .spqrSendState ‹_› ‹_› | exact .spqrSendKey _ _ | exact .spqrSendMsg _ _
    | exact .spqrRecvState ‹_› ‹_› | exact .spqrRecvKey _ _

theorem TightClosed.dh {E : Bytes → Prop} {pk sk : Bytes} (hsk : TightClosed E sk) :
    TightClosed E (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]; split
  · rename_i sk2 _; split
    · exact .dhSk sk (DiffieHellman.dhPk sk2) hsk
    · exact .dhPeer sk2 sk hsk
  · exact .dhSk sk pk hsk

section TightInversions
unseal Bytes

local macro "close_tight_ne" hq:ident : tactic =>
  `(tactic| (
    try dsimp [literalToBytes, DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Trunc.trunc8, kdfExtract, Concat.concat,
      SymEnc.symEnc, TrWire.trWireMsg, Spqr.spqrInit, Spqr.spqrChainKey] at $hq:ident
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none $hq)))

local macro "close_atomic_exposed" hnone:term "," hq:ident : tactic =>
  `(tactic| (
    have hnone := $hnone
    rw [← $hq:ident] at hnone
    try dsimp [Concat.concat, SymEnc.symEnc, TrWire.trWireMsg, Spqr.spqrInit] at hnone
    rw [BytesView.view_pack] at hnone; cases hnone))

theorem TightClosed.inv_dhPk {E : Bytes → Prop}
    (hRK : ∀ b, E b → (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m))
    {sk : Bytes} (h : TightClosed E (DiffieHellman.dhPk sk)) :
    (∃ ts sz, sk = mkRand ts sz) ∨ TightClosed E sk := by
  generalize hq : DiffieHellman.dhPk sk = q at h
  cases h with
  | exposed hexp =>
    rcases hRK _ hexp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      (dsimp [DiffieHellman.dhPk, mkRand, kdfExtract] at hq; exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq))
  | dhPkRand hsk => obtain rfl := dhPk_inj hq; exact .inl hsk
  | dhPkClosed hsk => obtain rfl := dhPk_inj hq; exact .inr hsk
  | _ => close_tight_ne hq

theorem TightClosed.inv_kemPk {E : Bytes → Prop}
    (hRK : ∀ b, E b → (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m))
    {sk : Bytes} (h : TightClosed E (PQKem.kemPk sk)) :
    (∃ ts sz, sk = mkRand ts sz) ∨ TightClosed E sk := by
  generalize hq : PQKem.kemPk sk = q at h
  cases h with
  | exposed hexp =>
    rcases hRK _ hexp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      (dsimp [PQKem.kemPk, mkRand, kdfExtract] at hq; exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq))
  | kemPkRand hsk => obtain rfl := kemPk_inj hq; exact .inl hsk
  | kemPkClosed hsk => obtain rfl := kemPk_inj hq; exact .inr hsk
  | _ => close_tight_ne hq

theorem TightClosed.inv_concat {E : Bytes → Prop} (hE : IsAtomicExposure E) {lhs rhs : Bytes}
    (h : TightClosed E (Concat.concat lhs rhs)) : TightClosed E lhs ∧ TightClosed E rhs := by
  generalize hq : Concat.concat lhs rhs = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).1, hq
  | concat hlhs hrhs => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hlhs, hrhs⟩
  | _ => close_tight_ne hq

theorem TightClosed.inv_trWireMsg {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation}
    (h : TightClosed E (TrWire.trWireMsg v rk c pc ct pq ev)) :
    TightClosed E rk ∧ TightClosed E ct ∧ TightClosed E pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).2.2.2.1, hq
  | trWireMsg hrk hct hpq =>
    dsimp [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg] at hq
    cases DY.BytesView.pack_inj.mp hq; exact ⟨hrk, hct, hpq⟩
  | _ => close_tight_ne hq

theorem TightClosed.inv_symEnc {E : Bytes → Prop} (hE : IsAtomicExposure E) {k iv msg : Bytes}
    (h : TightClosed E (SymEnc.symEnc k iv msg)) : TightClosed E msg := by
  generalize hq : SymEnc.symEnc k iv msg = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).2.1, hq
  | symEnc hmsg =>
    dsimp [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hq
    cases DY.BytesView.pack_inj.mp hq; exact hmsg
  | _ => close_tight_ne hq

theorem TightClosed.inv_variant {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : X25519.Variant.SubF Bytes} (h : TightClosed E x.pack) : TightClosed E x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).2.2.1, hq
  | variant _ hkey => have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact hkey
  | _ => close_tight_ne hq

theorem TightClosed.inv_spqrInit {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : Spqr.InitState.SubF Bytes} (h : TightClosed E x.pack) :
    TightClosed E x.authKey ∧ TightClosed E x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).2.2.2.2.1, hq
  | spqrInit hauth hparams =>
    dsimp [Spqr.spqrInit] at hq; have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hauth, hparams⟩
  | _ => close_tight_ne hq

theorem TightClosed.inv_spqrSendState {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : Spqr.SendState.SubF Bytes} (h : TightClosed E x.pack) :
    TightClosed E x.st ∧ TightClosed E x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).2.2.2.2.2.1, hq
  | spqrSendState hst hcoins => have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hst, hcoins⟩
  | _ => close_tight_ne hq

theorem TightClosed.inv_spqrRecvState {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : Spqr.RecvState.SubF Bytes} (h : TightClosed E x.pack) :
    TightClosed E x.st ∧ TightClosed E x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exposed (hE _ hexp).2.2.2.2.2.2, hq
  | spqrRecvState hst hmsg => have hv := DY.BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hst, hmsg⟩
  | _ => close_tight_ne hq

end TightInversions

theorem TightClosed.normalizeX25519Key {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {pk : Bytes} (h : TightClosed E pk) : TightClosed E (X25519.normalizeX25519Key pk) :=
  composed_normalizeX25519Key (TightClosed.inv_variant hE) h

theorem TightClosed.x25519TorsionVariant {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {key : Bytes} (v : Fin 4) (t : Fin 8) (h : TightClosed E key) :
    TightClosed E (X25519.x25519TorsionVariant key v t) :=
  composed_x25519TorsionVariant (TightClosed.inv_variant hE) (fun {_} v {_} h => .variant v h) v t h

theorem TightClosed.spqrSendKey_of {E : Bytes → Prop} (st coins : Bytes) :
    TightClosed E (Spqr.spqrSend st coins).2.1 :=
  composed_spqrSendKey_of .spqrSendKey .spqrChainKey st coins

theorem TightClosed.spqrSendMsg_of {E : Bytes → Prop} (st coins : Bytes) :
    TightClosed E (Spqr.spqrSend st coins).2.2 := .spqrSendMsg st coins

theorem TightClosed.spqrRecvState_of {E : Bytes → Prop} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : TightClosed E st) (hm : TightClosed E msg) : TightClosed E r.1 :=
  Spqr.spqrRecv_state st msg idx r hrecv ▸ .spqrRecvState hst hm

theorem TightClosed.spqrRecvKey_of {E : Bytes → Prop} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r) : TightClosed E r.2 :=
  composed_spqrRecvKey_of .literal .spqrRecvKey .spqrChainKey hrecv

theorem TightClosed.closureOps {E : Bytes → Prop} (hE : IsAtomicExposure E) : ComposedClosureOps (TightClosed E) := {
  literal := .literal
  concat := .concat
  inv_concat := TightClosed.inv_concat hE
  dhPk := fun hsk => .dhPk (.inr hsk)
  dh := TightClosed.dh
  kdf := .kdf
  symEnc := .symEnc
  inv_symEnc := TightClosed.inv_symEnc hE
  trunc8 := .trunc8
  x25519TorsionVariant := TightClosed.x25519TorsionVariant hE
  inv_variant := TightClosed.inv_variant hE
  kemPk := fun hsk => .kemPk (.inr hsk)
  kemEncap := .kemEncap
  kemSs := .kemSs
  kemSsKey := .kemSsKey
  kemRejKey := .kemRejKey
  vk := .vk
  sign := .sign
  spqrInit := .spqrInit
  spqrChainKey := .spqrChainKey
  spqrSendState := .spqrSendState
  spqrSendKey_of := TightClosed.spqrSendKey_of
  spqrSendMsg := .spqrSendMsg
  spqrRecvState_of := TightClosed.spqrRecvState_of
  spqrRecvKey_of := TightClosed.spqrRecvKey_of
  inv_spqrInit := TightClosed.inv_spqrInit hE
  inv_spqrSendState := TightClosed.inv_spqrSendState hE
  inv_spqrRecvState := TightClosed.inv_spqrRecvState hE
  trWireMsg := .trWireMsg
  inv_trWireMsg := TightClosed.inv_trWireMsg hE
}

theorem TightClosed.attackerKnowledge_implies {E : Bytes → Prop} (hE : IsAtomicExposure E) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (TightClosed E) :=
  composed_attackerKnowledge_implies (TightClosed.closureOps hE)

theorem TightClosed.of_attackerKnows {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {tr : ExecTrace} (hbase : ∀ b, tr.BaseAttackerKnows b → TightClosed E b)
    {b : Bytes} (hk : b.AttackerKnows tr) : TightClosed E b :=
  composed_of_attackerKnows (TightClosed.closureOps hE) hbase hk

theorem TightClosed.parseTrSignalMsg_pqRatchet {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {t : Bytes} {msg : TRSignalMsg} (ht : TightClosed E t) (hp : parseTrSignalMsg t = some msg) :
    TightClosed E msg.pqRatchet :=
  (composed_parseTrSignalMsg_fields (TightClosed.inv_concat hE) (TightClosed.inv_trWireMsg hE) ht hp).2.2.2.2

/-! ## `CompStructuredExposure` and `CompTightClosed` Instantiations -/

/-- Atomic values exposed to the attacker at trace `tr`: attacker-known or message-encryption
random draws, initial SPQR keys `(pqxdhKdf ikm).pqr`, and logged Triple Ratchet key exposures. -/
abbrev CompStructuredExposure : ExecTrace → Bytes → Prop :=
  StructuredExposure Symbolic.Swarm.COMPOSED.CompInv.MsgEncRandAt

theorem isAtomic_compStructuredExposure (tr : ExecTrace) : IsAtomicExposure (CompStructuredExposure tr) :=
  isAtomic_structuredExposure _ tr

theorem CompStructuredExposure.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : CompStructuredExposure tr b) : CompStructuredExposure tr' b :=
  StructuredExposure.mono Symbolic.Swarm.COMPOSED.CompInv.MsgEncRandAt.mono hle h

theorem CompStructuredExposure.exists_mkRand_or_kdfExtract {tr : ExecTrace} {b : Bytes}
    (h : CompStructuredExposure tr b) :
    (∃ ts sz, b = mkRand ts sz) ∨ (∃ s m, b = kdfExtract s m) :=
  StructuredExposure.exists_mkRand_or_kdfExtract h

/-- Refinement of `CompTrClosed (CompStructuredExposure tr)` recording that the secret key inside
any `dhPk` or `kemPk` term is either a `mkRand` draw or itself in `CompTightClosed tr`. -/
abbrev CompTightClosed (tr : ExecTrace) : Bytes → Prop := TightClosed (CompStructuredExposure tr)

theorem CompTightClosed.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : CompTightClosed tr b) : CompTightClosed tr' b :=
  TightClosed.mono_pred (fun _ => CompStructuredExposure.mono hle) h

end Symbolic.Swarm.COMPOSED.CompRatchet
