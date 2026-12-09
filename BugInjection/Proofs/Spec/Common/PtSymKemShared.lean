/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import BugInjection.Proofs.Spec.Common443.CompMemoInjGtDraws
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.UA.HwKnows
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.Misc.Fixpoint
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Comparse.Basic
import DY.Comparse
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Explained-Prefix `SymEnc` and `PQKem` Argument-Length Invariant

Proves `prefixTerms_symKemOK`: on any explained CLI prefix under `ProtocolSetupWF r`, every
`DY.SymEnc.Enc.SubF`, `DY.PQKem.Encap.SubF`, or `DY.PQKem.SharedSecret.SubF` memo entry
`(u, sh, v) ∈ (gamma' i S g t).memo` of any `t ∈ prefixTerms r (runTrace r ss) vis` either satisfies
`u.AttackerKnows (runTrace r ss)` or has well-sized primitive arguments (`32`-byte AES key and
`≥ 16`-byte IV for `SymEnc`; `1568`-byte Kyber public key for `Encap` and `SharedSecret`).
-/


set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Common.PtSymKemShared

open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Refinement (sha256CompressFunction slice)
open DY.Libsignal.TripleRatchet
  (SessionInfo KeyDir KeyComponent RecvChain TRState TREvent TRSignalMsg parseTrSignalMsg
   lit hmac hkdfBlock1 hkdfBlock2 hkdfBlock3
   kdfRk createChain kdfCk chainKeyAt trMsgKeys computeMac trHonestWireMsg
   spqrB2A findRecvChain setRecvChain recvChainFor consumeMessageKey)
open DY.Libsignal.PQXDH
  (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles
   HandshakeKeys AliceHandshakeOut BobHandshakeOut zeroSalt pqxdhLabel
   serializedIk agree pqxdhIkm pqxdhKdf aliceAgreement bobAgreement extractDhSecretKey)
open DY.Libsignal.Composed (ComposedEvent reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF GhostAndSemMatchSetup OpaqueSymbolSemantics Ghost
   Step StepsWF VisEntry BundlePreKeyIds
   node opaqueNode concretizeRandom concretizeTrunc concretizeKemPk
   gAll gRandom gTrunc0 gKemPk
   gamma' gamma randTerm assumedInjective kyberKey
   newRandoms received aliceDraws aliceVis bobOpkPk bobVis encDraws encSendEntry decVis
   invertEntry stepView stepIn runSteps runTrace setupTrace setupPublic
   storedStates storedSecrets principalTerms
   runWrapped inputKind BytesMatchEntry RunMatches EnvMatches MatchesEventsAt Explains
   HwAttackerKnows plaintextTerms prefixTerms)
open DY.Libsignal.Composed.Refinement.Cli.UA
  (hwAttackerKnows_implies_attackerKnows_of_explains')
open Symbolic.BugInjection.Proofs.Common443.Census443Memo
  (MemoOK memoOK_lit memoOK_concat memoOK_dhPk memoOK_dhPk_elim memoOK_dh_pack
   memoOK_kdfExtract memoOK_symEnc memoOK_x25519Key
   memoOK_kemPk memoOK_spqrInit memoOK_spqrInit_elim memoOK_spqrChainKey
   memoOK_spqrSendState memoOK_spqrSendKey_pack memoOK_spqrSendMsg
   memoOK_spqrRecvState_pack memoOK_trWire)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_random ms_pack_kdf)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (bytes_rec_gAll memoOK_concat_elim memoOK_symEnc_elim memoOK_trWire_elim
   memoOK_kemEncap_fst memoOK_kemEncap_fst_elim memoOK_kemEncap_snd memoOK_kemRejKey
   memoOK_vk memoOK_sign memoOK_spqrRecvKey_pack memoOK_of_attackerKnows)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (StEntry TREntry PQStEntry PQEvEntry CEvEntry)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (kemDecap_eq_some_iff)
open Symbolic.Proofs.Swarm.UA.XlateSteps
  (stepIn_next invisible_eq_network network_preCond exposures_kind encSendEntry_kind)

/-- Invariant on a `gamma'` memo row `(u, sh, v)`: any `SymEnc`, `PQKem.Encap`, or
`PQKem.SharedSecret` root term is either attacker-known on `T` or evaluated on well-sized key/IV or
1568-byte Kyber public-key arguments. -/
@[expose] public def SymKemRowOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ e : DY.SymEnc.Enc.SubF DY.Bytes,
    x.1 = e.pack →
    x.1.AttackerKnows T ∨
      ((gamma i S g e.key).length = 32 ∧ 16 ≤ (gamma i S g e.iv).length)) ∧
  (∀ c : DY.PQKem.Encap.SubF DY.Bytes,
    x.1 = c.pack →
    x.1.AttackerKnows T ∨ (gamma i S g c.pk).length = 1568) ∧
  (∀ c : DY.PQKem.SharedSecret.SubF DY.Bytes,
    x.1 = c.pack →
    x.1.AttackerKnows T ∨ (gamma i S g c.pk).length = 1568)

@[expose] public def TermSymKemOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (b : DY.Bytes) : Prop :=
  MemoOK i S g (SymKemRowOK i S g T) b

section Algebra
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}

private theorem noSymKemRoot {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (y : F DY.Bytes)
    (h1 : DY.ALaCarte.SubFunctorTC.proj (f := DY.SymEnc.Enc.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) y) = none := by rfl)
    (h2 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.Encap.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) y) = none := by rfl)
    (h3 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.SharedSecret.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) y) = none := by rfl) :
    ∀ x : DY.Bytes × DY.Bytes × HwBytes, x.1 = DY.BytesView.pack y → SymKemRowOK i S g T x :=
  fun _ hx =>
    ⟨fun _ he =>
      False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans he) h1),
     fun _ hc =>
      False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) h2),
     fun _ hc =>
      False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) h3)⟩

private theorem termSymKemOK_rand (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (ts sz : Nat) : TermSymKemOK i S g T (randTerm ts sz) := by
  intro x hx; unfold randTerm at hx; rw [ms_pack_random i S g ⟨ts, sz⟩] at hx
  dsimp only [gRandom, concretizeRandom] at hx; split_ifs at hx
  · cases hx
  · simp only [node, List.flatMap_nil, List.mem_singleton] at hx; subst hx
    exact noSymKemRoot ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes) rfl rfl rfl _ rfl

private theorem termSymKemOK_lit (bs : ByteArray) :
    TermSymKemOK i S g T (DY.Literal.literalToBytes bs) :=
  memoOK_lit (noSymKemRoot ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes))

private theorem termSymKemOK_concat {a c : DY.Bytes}
    (ha : TermSymKemOK i S g T a) (hc : TermSymKemOK i S g T c) :
    TermSymKemOK i S g T (DY.Concat.concat a c) :=
  memoOK_concat (noSymKemRoot ({ lhs := a, rhs := c } : DY.Concat.Concat.SubF DY.Bytes)) ha hc

private theorem termSymKemOK_dhPk {sk : DY.Bytes} (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (DY.DiffieHellman.dhPk sk) :=
  memoOK_dhPk (noSymKemRoot ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)) hsk

private theorem termSymKemOK_dh {pk sk : DY.Bytes}
    (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (DY.DiffieHellman.dh pk sk) := by
  have hp : ∀ {a b : DY.Bytes}, TermSymKemOK i S g T a → TermSymKemOK i S g T b →
      TermSymKemOK i S g T (({ pk := a, sk := b } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
    fun ha hb => memoOK_dh_pack (noSymKemRoot ({ pk := _, sk := _ } : DY.DiffieHellman.Dh.SubF DY.Bytes)) ha hb
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]; split
  · rename_i sk2 heq; rw [heq] at hv; simp only at hv; subst hv; split
    · exact hp hpk hsk
    · exact hp (termSymKemOK_dhPk hsk) (memoOK_dhPk_elim hpk)
  · exact hp hpk hsk

private theorem termSymKemOK_hmac {k m : DY.Bytes}
    (hk : TermSymKemOK i S g T k) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (hmac k m) :=
  memoOK_kdfExtract (noSymKemRoot ({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)) hk hm

private theorem pack_view_eq {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {a b : F DY.Bytes} (h : DY.BytesView.pack a = DY.BytesView.pack b) : a = b := by
  have hv := congrArg (fun u : DY.Bytes => u.view? F) h
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  exact Option.some.inj hv

private theorem termSymKemOK_symEnc {k iv m : DY.Bytes}
    (hk_len : (gamma i S g k).length = 32) (hiv_len : 16 ≤ (gamma i S g iv).length)
    (hk : TermSymKemOK i S g T k) (hiv : TermSymKemOK i S g T iv) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (DY.SymEnc.symEnc k iv m) :=
  memoOK_symEnc (fun _ hx =>
    ⟨fun _ he => by cases pack_view_eq (F := DY.SymEnc.Enc.SubF) (hx.symm.trans he); exact Or.inr ⟨hk_len, hiv_len⟩,
     fun _ hc => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl),
     fun _ hc => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl)⟩) hk hiv hm

private theorem termSymKemOK_symDec {k iv ct m : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : TermSymKemOK i S g T ct) :
    TermSymKemOK i S g T m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
  split at hdec <;> try cases hdec
  next key' iv' _ hx =>
    split_ifs at hdec; cases hdec
    have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    change ct.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := m } at hx
    rw [hx] at hpv; rw [← hpv] at hct; exact memoOK_symEnc_elim (e := ⟨key', iv', m⟩) hct

private theorem termSymKemOK_kemEncap {pk e : DY.Bytes}
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : TermSymKemOK i S g T pk) (he : TermSymKemOK i S g T e) :
    TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).1 ∧ TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).2 :=
  ⟨memoOK_kemEncap_fst (fun _ hx =>
    ⟨fun _ he' => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans he') rfl),
     fun _ hc => by cases pack_view_eq (F := DY.PQKem.Encap.SubF) (hx.symm.trans hc); exact Or.inr hpk_len,
     fun _ hc => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl)⟩) hpk he,
   memoOK_kemEncap_snd (fun _ hx =>
    ⟨fun _ he' => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans he') rfl),
     fun _ hc => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl),
     fun _ hc => by cases pack_view_eq (F := DY.PQKem.SharedSecret.SubF) (hx.symm.trans hc); exact Or.inr hpk_len⟩) hpk he⟩

private theorem termSymKemOK_kemDecap {sk ct ss : DY.Bytes}
    (hpk_len : (gamma i S g (DY.PQKem.kemPk sk)).length = 1568)
    (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : TermSymKemOK i S g T ct) :
    TermSymKemOK i S g T ss := by
  obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec
  obtain ⟨hpk, he⟩ := memoOK_kemEncap_fst_elim (c := ⟨DY.PQKem.kemPk sk, e⟩) hct
  exact (termSymKemOK_kemEncap hpk_len hpk he).2

private theorem termSymKemOK_kemRejKey {sk ct : DY.Bytes}
    (hsk : TermSymKemOK i S g T sk) (hct : TermSymKemOK i S g T ct) :
    TermSymKemOK i S g T (DY.PQKem.kemRejKey sk ct) :=
  memoOK_kemRejKey (noSymKemRoot ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes)) hsk hct

private theorem memoOK_kemPk_elim {sk : DY.Bytes}
    (h : TermSymKemOK i S g T (DY.PQKem.kemPk sk)) : TermSymKemOK i S g T sk := fun x hx => by
  apply h x; unfold gamma' at hx ⊢
  rw [show DY.PQKem.kemPk sk = ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (gKemPk S) (gAll i S g)]
  simpa only [gKemPk, concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, bytes_rec_gAll] using hx

private theorem termSymKemOK_trWireMsg {v : UInt8} {rk : DY.Bytes} {c pc : UInt32}
    {ct pq : DY.Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : TermSymKemOK i S g T rk) (hct : TermSymKemOK i S g T ct) (hpq : TermSymKemOK i S g T pq) :
    TermSymKemOK i S g T (DY.TrWire.trWireMsg v rk c pc ct pq ev) :=
  memoOK_trWire (w := ⟨v, rk, c, pc, ct, pq, ev⟩)
    (noSymKemRoot (⟨v, rk, c, pc, ct, pq, ev⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes)) hrk hct hpq

private theorem termSymKemOK_spqrSend {st coins : DY.Bytes}
    (hst : TermSymKemOK i S g T st) (hc : TermSymKemOK i S g T coins) :
    TermSymKemOK i S g T (DY.Spqr.spqrSend st coins).1 ∧
    TermSymKemOK i S g T (DY.Spqr.spqrSend st coins).2.1 ∧
    TermSymKemOK i S g T (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨memoOK_spqrSendState hst hc, ?_, memoOK_spqrSendMsg hst hc⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend; dsimp only; split
  · next authKey params hx =>
    have hst' := hst; rw [hx] at hpv; rw [← hpv] at hst'
    obtain ⟨ha, hp⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
    exact memoOK_spqrChainKey ha hp (termSymKemOK_lit _)
  · exact memoOK_spqrSendKey_pack hst hc

private theorem termSymKemOK_spqrRecv {st msg st' key : DY.Bytes} {idx : UInt32}
    (hst : TermSymKemOK i S g T st) (hmsg : TermSymKemOK i S g T msg)
    (hrecv : DY.Spqr.spqrRecv st msg idx = some (st', key)) :
    TermSymKemOK i S g T st' ∧ TermSymKemOK i S g T key := by
  unfold DY.Spqr.spqrRecv at hrecv; split at hrecv
  · cases hrecv
  · have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hrecv; injection hrecv with hrecv'; injection hrecv' with h1 h2; subst h1 h2
      exact ⟨memoOK_spqrRecvState_pack hst hmsg, memoOK_spqrRecvKey_pack hst hmsg⟩
    | some x =>
      rw [hv] at hrecv hp; rcases x with ⟨authKey, params⟩; dsimp only at hrecv hp
      have hst' := hst; rw [← hp] at hst'
      obtain ⟨hk, _⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
      cases hd : DY.Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some _ =>
        rw [hd] at hrecv; injection hrecv with hrecv'; injection hrecv' with h1 h2; subst h1 h2
        refine ⟨memoOK_spqrRecvState_pack hst hmsg, ?_⟩
        split
        · exact termSymKemOK_lit _
        · exact memoOK_spqrChainKey hk (termSymKemOK_lit _) (termSymKemOK_lit _)

private theorem gamma_hmac_length (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k m : DY.Bytes) : (gamma i S g (hmac k m)).length = 32 := by
  change (gamma i S g (({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack)).length = 32
  unfold gamma; rw [ms_pack_kdf i S g ⟨k, m⟩]; exact length_hmacWith_32 (sha256CompressFunction i) _ _

private theorem termSymKemOK_hkdf123 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock1 prk info) ∧
    TermSymKemOK i S g T (hkdfBlock2 prk info) ∧
    TermSymKemOK i S g T (hkdfBlock3 prk info) :=
  have h1 := termSymKemOK_hmac hp (termSymKemOK_concat hi (termSymKemOK_lit _))
  have h2 := termSymKemOK_hmac hp (termSymKemOK_concat h1 (termSymKemOK_concat hi (termSymKemOK_lit _)))
  ⟨h1, h2, termSymKemOK_hmac hp (termSymKemOK_concat h2 (termSymKemOK_concat hi (termSymKemOK_lit _)))⟩

private theorem termSymKemOK_createChain {rk pk sk : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (createChain rk pk sk).1 ∧ TermSymKemOK i S g T (createChain rk pk sk).2 :=
  let h := termSymKemOK_hkdf123 (termSymKemOK_hmac hrk (termSymKemOK_dh (memoOK_x25519Key hpk) hsk)) (termSymKemOK_lit _)
  ⟨h.1, h.2.1⟩

private theorem termSymKemOK_kdfCk {ck : DY.Bytes} (hck : TermSymKemOK i S g T ck) :
    TermSymKemOK i S g T (kdfCk ck).1 ∧ TermSymKemOK i S g T (kdfCk ck).2 :=
  ⟨termSymKemOK_hmac hck (termSymKemOK_lit _), termSymKemOK_hmac hck (termSymKemOK_lit _)⟩

private theorem termSymKemOK_chainKeyAt :
    ∀ {ck : DY.Bytes} (n : Nat), TermSymKemOK i S g T ck → TermSymKemOK i S g T (chainKeyAt ck n)
  | _, 0, hck => hck
  | _, n + 1, hck => termSymKemOK_chainKeyAt n (termSymKemOK_kdfCk hck).1

private theorem termSymKemOK_trMsgKeys {pqSalt seed : DY.Bytes}
    (hpq : TermSymKemOK i S g T pqSalt) (hs : TermSymKemOK i S g T seed) :
    TermSymKemOK i S g T (trMsgKeys pqSalt seed).cipherKey ∧
    TermSymKemOK i S g T (trMsgKeys pqSalt seed).macKey ∧
    TermSymKemOK i S g T (trMsgKeys pqSalt seed).iv :=
  termSymKemOK_hkdf123 (termSymKemOK_hmac hpq hs) (termSymKemOK_lit _)

private theorem termSymKemOK_trunc8 {a : DY.Bytes} (ha : TermSymKemOK i S g T a) :
    TermSymKemOK i S g T (DY.Trunc.trunc8 a) := fun x hx => by
  unfold gamma' at hx
  rw [show DY.Trunc.trunc8 a = ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq gTrunc0 (gAll i S g)] at hx
  simp only [gTrunc0, concretizeTrunc, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, bytes_rec_gAll] at hx
  rcases hx with rfl | hchild
  · exact noSymKemRoot ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes) rfl rfl rfl _ rfl
  · exact ha x hchild

local instance termSymKemOK_compat : Comparse.BytesCompatiblePred (TermSymKemOK i S g T) where
  pred_empty := termSymKemOK_lit _
  pred_concat _ _ h1 h2 := termSymKemOK_concat h1 h2
  pred_split buf j hbuf := by
    simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf; exact memoOK_concat_elim hbuf
  pred_fromByteArray b := termSymKemOK_lit b

private def StateSymKem (st : TRState) : Prop :=
  TermSymKemOK i S g T st.myIk ∧ TermSymKemOK i S g T st.peerIk ∧ TermSymKemOK i S g T st.rk ∧
  TermSymKemOK i S g T st.dhs ∧ TermSymKemOK i S g T st.cks ∧ TermSymKemOK i S g T st.sid ∧
  TermSymKemOK i S g T st.spqr ∧
  ∀ c ∈ st.recv, TermSymKemOK i S g T c.ratchetKey ∧ TermSymKemOK i S g T c.chainKey

private theorem termSymKemOK_serialize_tr (ls : PersistentLocalState.LocalState TRState)
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) :
    TermSymKemOK i S g T (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1, ← Comparse.ExtensibleMessageFormat.wf_eq _ (TermSymKemOK i S g T) ls]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hst
  simpa [Comparse.ParseableSerializeable.mf, Comparse.ParseableSerializeableNE.mf] using
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem termSymKemOK_serialize_pq (ls : PersistentLocalState.LocalState PQXDHState)
    (hsk : TermSymKemOK i S g T ls.state.sk) : TermSymKemOK i S g T (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1, ← Comparse.ExtensibleMessageFormat.wf_eq _ (TermSymKemOK i S g T) ls]
  simpa [Comparse.ParseableSerializeable.mf] using hsk

private def EventSymKem : TREvent → Prop
  | .SkippedKeyStored _ pk _ seed _ _ => TermSymKemOK i S g T seed ∧ TermSymKemOK i S g T pk
  | .ExposedMK _ seed _ _ => TermSymKemOK i S g T seed
  | .ExposedSpqr _ spqr _ => TermSymKemOK i S g T spqr
  | .Received _ _ _ _ m => TermSymKemOK i S g T m
  | _ => True

private def PQStateSymKem (st : PQXDHState) : Prop :=
  TermSymKemOK i S g T st.sk ∧
    (st.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk st.sk)).length = 1568)

private def PQEventSymKem : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => TermSymKemOK i S g T ikPk ∧ TermSymKemOK i S g T vk
  | .BobDone _ _ _ _ _ _ _ ek _ _ => TermSymKemOK i S g T ek
  | _ => True

/-! ## Trace-Entry Invariant and Monadic Preservation -/

private def EntrySymKem (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TermSymKemOK i S g T e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e → StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : TREntry, TraceEntryHas.proj ent = some e → EventSymKem (i := i) (S := S) (g := g) (T := T) e.ev) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e → PQStateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : PQEvEntry, TraceEntryHas.proj ent = some e → PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev)

private def TraceEntriesSymKem (tr : ExecTrace) : Prop :=
  (∀ b, tr.BaseAttackerKnows b → TermSymKemOK i S g T b) ∧
  (∀ j (hj : j < tr.length), EntrySymKem (i := i) (S := S) (g := g) (T := T) (tr.at j hj))

private theorem traceEntriesSymKem_nil :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (DY.Trace.nil : ExecTrace) :=
  ⟨fun _ h => by rw [DY.Trace.BaseAttackerKnows_eq_1] at h; exact h.elim,
   fun _ hj => by simp [DY.Trace.length_eq_1] at hj⟩

private theorem traceEntriesSymKem_knows {tr : ExecTrace} (hle : tr ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {b : DY.Bytes} (hkn : b.AttackerKnows tr) : TermSymKemOK i S g T b :=
  memoOK_of_attackerKnows
    (fun x hak => let hakT := DY.Bytes.AttackerKnows_le x.1 _ _ hle hak
      ⟨fun _ _ => Or.inl hakT, fun _ _ => Or.inl hakT, fun _ _ => Or.inl hakT⟩)
    (fun x hni =>
      ⟨fun e he => (by have h : assumedInjective e.pack = true := by unfold assumedInjective; simp [DY.BytesView.view_pack]
                       rw [← he, hni] at h; cases h),
       fun c hc => (by have h : assumedInjective c.pack = true := by unfold assumedInjective; simp [DY.BytesView.view_pack]
                       rw [← hc, hni] at h; cases h),
       fun c hc => (by have h : assumedInjective c.pack = true := by unfold assumedInjective; simp [DY.BytesView.view_pack]
                       rw [← hc, hni] at h; cases h)⟩)
    htr.1 hkn

private theorem traceEntriesSymKem_append {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → TermSymKemOK i S g T b)
    (hent : EntrySymKem (i := i) (S := S) (g := g) (T := T) (TraceEntryHas.inj e))
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append e) := by
  refine ⟨hbase, fun j hj => ?_⟩
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]; exact htr.2 j hlt
  · have : j = tr.length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj; omega
    subst this
    simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2, DY.Trace.nil_length_not_lt,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hent

private theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

private theorem traceEntriesSymKem_append_noBase {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    {e : E}
    (hno : ∀ b, DY.Libsignal.Composed.baseAttackerKnowledge.attackerKnows tr (TraceEntryHas.inj e : ExecTrace.Entry) b = False)
    (hent : EntrySymKem (i := i) (S := S) (g := g) (T := T) (TraceEntryHas.inj e))
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append e) :=
  traceEntriesSymKem_append (fun b hb => by
    rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
    rcases hb with h0 | hb'
    · exact False.elim (Eq.mp (hno b) h0)
    · exact htr.1 b hb') hent htr

private theorem traceEntriesSymKem_append_rnd {tr : ExecTrace} (n : Nat)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (DY.Random.ExecEntryT.mk n)) :=
  traceEntriesSymKem_append_noBase
    (fun b => (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (DY.Random.ExecEntryT.mk n) : ExecTrace.Entry) b).trans
      (DY.Random.baseAttackerKnowledge_attackerKnows tr (DY.Random.ExecEntryT.mk n) b))
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr

private theorem traceEntriesSymKem_append_net {tr : ExecTrace} {msg : DY.Bytes}
    (hm : TermSymKemOK i S g T msg)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (Network.ExecEntryT.mk msg)) :=
  traceEntriesSymKem_append (fun b hb => by
    rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
    rcases hb with h0 | hb'
    · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
        (TraceEntryHas.inj (Network.ExecEntryT.mk msg) : ExecTrace.Entry) b).trans
        (DY.Network.baseAttackerKnowledge_attackerKnows tr (Network.ExecEntryT.mk msg) b)
      exact (Eq.mp h1 h0) ▸ hm
    · exact htr.1 b hb')
    ⟨(fun _ h => by rw [proj_inj] at h; cases Option.some.inj h; exact hm),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr

private theorem traceEntriesSymKem_append_pqst {tr : ExecTrace} (p : Participant) {st : PQXDHState}
    (hst : PQStateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (⟨⟨p, st⟩⟩ : PQStEntry)) :=
  traceEntriesSymKem_append_noBase (fun b => by
    let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : PQStEntry)
    exact (((DY.SubBaseAttackerKnowledge.combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal PQXDHState) tr e.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows (PersistentLocalState.State.baseAttackerKnowledge.internal PQXDHState) tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows (PersistentLocalState.LocalState PQXDHState) tr ⟨⟨p, st⟩⟩ b))
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by rw [proj_inj] at h; cases Option.some.inj h; exact hst), (fun _ h => by cases h)⟩ htr

private theorem traceEntriesSymKem_append_pqev {tr : ExecTrace} {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (⟨ev⟩ : PQEvEntry)) :=
  traceEntriesSymKem_append_noBase (fun b =>
    (DY.SubBaseAttackerKnowledge.combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (⟨ev⟩ : PQEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows PQXDHEvent tr ⟨ev⟩ b))
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by rw [proj_inj] at h; cases Option.some.inj h; exact hev)⟩ htr

private theorem at?_entry {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {j : Nat} {e : E}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    (h : (tr.at? j : Option E) = some e) :
    ∃ hj : j < tr.length, EntrySymKem (i := i) (S := S) (g := g) (T := T) (tr.at j hj) ∧
      TraceEntryHas.proj (tr.at j hj) = some e := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact ⟨hj, htr.2 j hj, h⟩
  · cases h

private theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 = match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).1 | none => none := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val = match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private def TSymKemAt (tr : ExecTrace) {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  (x.run tr).2.val ≤ T → TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

private def TSymKem {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q x

private theorem TSymKemAt.bind_read {tr : ExecTrace} {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β} (hsnd : (x.run tr).2.val = tr)
    (hx : TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₁ x)
    (hf : ∀ a, Q₁ a → TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₂ (f a)) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₂ (x >>= f) := by
  intro hle htr; rw [run_bind_snd] at hle ⊢; rw [run_bind_fst]; revert hle
  cases h1 : (x.run tr).1 with
  | none => intro _; rw [hsnd]; exact ⟨htr, fun _ hb => by cases hb⟩
  | some a =>
    rw [hsnd]; intro hle
    exact hf a ((hx (hsnd.symm ▸ DY.Trace.le_trans _ _ _ ((f a).run tr).2.property hle) htr).2 a h1) hle htr

private theorem TSymKemAt.bind {tr : ExecTrace} {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₁ x)
    (hf : ∀ a, Q₁ a → TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (f a)) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₂ (x >>= f) := by
  intro hle htr; rw [run_bind_snd] at hle ⊢; rw [run_bind_fst]; revert hle
  cases h1 : (x.run tr).1 with
  | none => intro hle; exact ⟨(hx hle htr).1, fun _ hb => by cases hb⟩
  | some a =>
    intro hle
    have h1' := hx (DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hle) htr
    exact hf a (h1'.2 a h1) (x.run tr).2.val hle h1'.1

private theorem TSymKem.pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (Pure.pure a) := fun _ _ htr => by
  rw [Traceful.run_pure]; exact ⟨htr, fun _ hb => Option.some.inj hb ▸ ha⟩

private theorem TSymKem.failure {α : Type} {Q : α → Prop} :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (Alternative.failure : Traceful α) := fun _ _ htr => by
  rw [Traceful.run_failure]; exact ⟨htr, fun _ hb => by cases hb⟩

private theorem TSymKem.bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TSymKem (i := i) (S := S) (g := g) (T := T) Q₁ x)
    (hf : ∀ a, Q₁ a → TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (f a)) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (x >>= f) := fun tr => TSymKemAt.bind (hx tr) hf

private theorem TSymKem.guardP (p : Prop) {_ : Decidable p} :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (@_root_.guard Traceful _ p _) := by
  unfold _root_.guard; split
  · exact TSymKem.pure trivial
  · exact TSymKem.failure

private theorem guardP_snd (p : Prop) {_ : Decidable p} (tr : ExecTrace) :
    ((@_root_.guard Traceful _ p _).run tr).2.val = tr := by
  unfold _root_.guard; split <;> first | rw [Traceful.run_pure] | rw [Traceful.run_failure]

private theorem TSymKem.guardTrace (p : ExecTrace → Bool) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.TripleRatchet.guardTrace p) :=
  fun _ _ htr => by unfold DY.Libsignal.TripleRatchet.guardTrace; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.requireTracePredicate (p : ExecTrace → Bool) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.PQXDH.guardTrace p) :=
  fun _ _ htr => by unfold DY.Libsignal.PQXDH.guardTrace; simp only [Traceful.run_mk]; split <;> exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.traceLength :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.TripleRatchet.traceLength :=
  fun _ _ htr => by unfold DY.Libsignal.TripleRatchet.traceLength; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.getEntry_of {E : Type} [ExecTraceTypes.Has E] {Q : E → Prop} (j : Nat)
    (hQ : ∀ ent (e : E), EntrySymKem (i := i) (S := S) (g := g) (T := T) ent →
      TraceEntryHas.proj ent = some e → Q e) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (DY.getEntry j) := fun _ _ htr => by
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun e he => let ⟨_, hent, hp⟩ := at?_entry htr he; hQ _ e hent hp⟩

private theorem TSymKem.receiveMessage (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (Network.receiveMessage j) := by
  rw [DY.Network.receiveMessage_eq_1]
  exact TSymKem.bind (TSymKem.getEntry_of j fun _ _ h => h.1 _) fun _ he => TSymKem.pure he

private theorem bind_snd_of_read {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} (hx : (x.run tr).2.val = tr) (hf : ∀ a, ((f a).run tr).2.val = tr) :
    ((x >>= f).run tr).2.val = tr := by
  rw [run_bind_snd]; cases (x.run tr).1 with
  | none => exact hx
  | some a => rw [hx]; exact hf a

private theorem receiveMessage_snd (j : Nat) (tr : ExecTrace) :
    ((Network.receiveMessage j).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1]
  exact bind_snd_of_read (by rw [DY.getEntry_eq_1, Traceful.run_mk]) fun _ => by rw [Traceful.run_pure]

private theorem TSymKemAt.receiveMessage (tr : ExecTrace) (j : Nat) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr
      (fun m => TermSymKemOK i S g T m ∧ tr.getMessageSentAt j = some m) (Network.receiveMessage j) := by
  intro _ htr; rw [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk]; dsimp only
  rcases hat : (tr.at? j : Option Network.ExecEntryT) with _ | ⟨msg⟩
  · exact ⟨htr, fun _ h => by cases h⟩
  · dsimp only; rw [Traceful.run_pure]; refine ⟨htr, fun a ha => ?_⟩
    cases Option.some.inj ha
    exact ⟨(at?_entry htr hat).2.1.1 _ (at?_entry htr hat).2.2, by rw [DY.Trace.getMessageSentAt_eq_1, hat]⟩

private theorem TSymKem.getLocalState (p : Participant) (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (StateSymKem (i := i) (S := S) (g := g) (T := T)) (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TSymKem.bind (TSymKem.bind (TSymKem.getEntry_of (E := StEntry) j fun _ _ h => h.2.1 _) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState TRState =>
      StateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst

private theorem TSymKem.getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun sk => TermSymKemOK i S g T sk ∧ (kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk sk)).length = 1568))
      (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  refine TSymKem.bind (TSymKem.bind (TSymKem.bind (TSymKem.getEntry_of (E := PQStEntry) stateIdx fun _ _ h => h.2.2.2.1 _) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState PQXDHState =>
      PQStateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst) fun s hst => ?_
  unfold _root_.guard; split
  · next hkind => exact TSymKem.bind (TSymKem.pure (Q := fun _ => True) trivial) fun _ _ =>
      TSymKem.pure ⟨hst.1, fun hk => hst.2 (hkind.trans hk)⟩
  · exact TSymKem.bind (TSymKem.failure (Q := fun _ => False)) fun _ h => False.elim h

private theorem getKey_snd (p : Participant) (stateIdx : Nat) (kind : KeyKind) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.getKey p stateIdx kind).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  refine bind_snd_of_read (bind_snd_of_read
    (bind_snd_of_read (by rw [DY.getEntry_eq_1, Traceful.run_mk]) fun _ => by rw [Traceful.run_pure])
    fun _ => bind_snd_of_read (guardP_snd _ tr) fun _ => by rw [Traceful.run_pure])
    fun _ => bind_snd_of_read (guardP_snd _ tr) fun _ => by rw [Traceful.run_pure]

private theorem TSymKem.lookupIdentity (p : Participant) (regIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun kv : DY.Bytes × DY.Bytes => TermSymKemOK i S g T kv.1 ∧ TermSymKemOK i S g T kv.2)
      (DY.Libsignal.PQXDH.lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine TSymKem.bind (TSymKem.getEntry_of (E := PQEvEntry) regIdx fun _ _ h => h.2.2.2.2 _) fun e he => ?_
  cases hev : e.ev with
  | IdentityRegistered p' _ _ _ => rw [hev] at he; exact TSymKem.bind (TSymKem.guardP (p' = p)) fun _ _ => TSymKem.pure he
  | _ => exact TSymKem.failure

private theorem lookupIdentity_snd (p : Participant) (regIdx : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.lookupIdentity p regIdx).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine bind_snd_of_read (by rw [DY.getEntry_eq_1, Traceful.run_mk]) fun e => ?_
  cases e.ev with
  | IdentityRegistered p' _ _ _ => exact bind_snd_of_read (guardP_snd (p' = p) tr) fun _ => by rw [Traceful.run_pure]
  | _ => rw [Traceful.run_failure]

private theorem TSymKem.genRand (n : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (DY.Random.genRand n) := fun tr _ htr => by
  rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]; dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_rnd n htr, fun _ ha => Option.some.inj ha ▸ termSymKemOK_rand i S g T tr.length n⟩

private theorem TSymKem.sendMessage {msg : DY.Bytes} (hm : TermSymKemOK i S g T msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (Network.sendMessage msg) := fun _ _ htr => by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesSymKem_append_net hm htr, fun _ _ => trivial⟩

private theorem TSymKem.storeLocalState (p : Participant) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (PersistentLocalState.storeLocalState p st) := fun tr _ htr => by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesSymKem_append_noBase (fun b => by
      let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : StEntry)
      exact (((DY.SubBaseAttackerKnowledge.combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
        (DY.SubBaseAttackerKnowledge.combine_attackerKnows (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal TRState) tr e.entry b)).trans
        (DY.SubBaseAttackerKnowledge.combine_attackerKnows (PersistentLocalState.State.baseAttackerKnowledge.internal TRState) tr e.entry.entry b)).trans
        (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows (PersistentLocalState.LocalState TRState) tr ⟨⟨p, st⟩⟩ b))
    ⟨(fun _ h => by cases h), (fun _ h => by rw [proj_inj] at h; cases Option.some.inj h; exact hst),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr, fun _ _ => trivial⟩

private theorem TSymKem.logEvent {ev : TREvent} (hev : EventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := fun tr _ htr => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]; dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_noBase (fun b =>
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) b).trans
        (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b))
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by rw [proj_inj] at h; cases Option.some.inj h; exact hev),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr, fun _ _ => trivial⟩

private theorem TSymKem.logPQEvent {ev : PQXDHEvent} (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := fun _ _ htr => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]; dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_pqev hev htr, fun _ _ => trivial⟩

private theorem TSymKem.logCEvent (ev : ComposedEvent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := fun tr _ htr => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]; dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_noBase (fun b =>
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (⟨ev⟩ : CEvEntry) : ExecTrace.Entry) b).trans
        (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows ComposedEvent tr ⟨ev⟩ b))
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr, fun _ _ => trivial⟩

/-! ## Triple-Ratchet & PQXDH Operations -/

private def TRSignalMsgSymKem (msg : TRSignalMsg) : Prop :=
  TermSymKemOK i S g T msg.wire ∧ TermSymKemOK i S g T msg.mac ∧
  TermSymKemOK i S g T msg.ratchetKey ∧ TermSymKemOK i S g T msg.ciphertext ∧ TermSymKemOK i S g T msg.pqRatchet

private theorem termSymKemOK_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : TermSymKemOK i S g T t) (hp : parseTrSignalMsg t = some msg) :
    TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T) msg := by
  unfold parseTrSignalMsg at hp; simp only [bind, Option.bind] at hp
  split at hp <;> try cases hp
  next p hsp =>
    rcases p with ⟨wire, mac⟩
    rw [← DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp] at ht
    obtain ⟨hw, hm⟩ := memoOK_concat_elim ht; dsimp only at hp
    split at hp <;> try cases hp
    next x hx =>
      have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
      change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hx; rw [hx] at hpv
      have h3 := memoOK_trWire_elim (w := x) (hpv.symm ▸ hw)
      exact ⟨hw, hm, h3.1, h3.2.1, h3.2.2⟩

private theorem TSymKem.receiveSignalMsg (msgIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine TSymKem.bind (TSymKem.receiveMessage msgIdx) fun t ht => ?_
  split
  · next msg hp => exact TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure (termSymKemOK_parseTrSignalMsg ht hp)
  · exact TSymKem.failure

private def ChainSymKem (c : RecvChain) : Prop :=
  TermSymKemOK i S g T c.ratchetKey ∧ TermSymKemOK i S g T c.chainKey

private theorem TSymKem.ensureReceiverChain {st : TRState} {pk : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) (hpk : TermSymKemOK i S g T pk) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun p : TRState × RecvChain × Bool =>
        StateSymKem (i := i) (S := S) (g := g) (T := T) p.1 ∧ ChainSymKem (i := i) (S := S) (g := g) (T := T) p.2.1)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only
    [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · next c hr =>
    refine TSymKem.pure ⟨hst, ?_⟩
    unfold recvChainFor at hr; split at hr
    · next c' hf =>
      injection hr with hr; injection hr with hc _; subst hc
      exact hst.2.2.2.2.2.2.2 c' (List.mem_of_find?_eq_some hf)
    · split at hr
      · cases hr
      · injection hr with hr; injection hr with hc _; subst hc
        exact ⟨hpk, (termSymKemOK_createChain hst.2.2.1 hpk hst.2.2.2.1).2⟩
  · simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only
      [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    refine TSymKem.bind
      (Q₁ := fun p : TRState × RecvChain => StateSymKem (i := i) (S := S) (g := g) (T := T) p.1 ∧ ChainSymKem (i := i) (S := S) (g := g) (T := T) p.2)
      (TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.bind (TSymKem.genRand 32) fun dhs hdhs => ?_)
      fun ⟨_, _⟩ h => TSymKem.pure h
    have hc1 := termSymKemOK_createChain hst.2.2.1 hpk hst.2.2.2.1
    have hc2 := termSymKemOK_createChain hc1.1 hpk hdhs
    have hc_new : ChainSymKem (i := i) (S := S) (g := g) (T := T)
        { ratchetKey := pk, chainKey := (createChain st.rk pk st.dhs).2, index := 0, rIdx := st.rIdx + 2 } := ⟨hpk, hc1.2⟩
    refine TSymKem.pure ⟨⟨hst.1, hst.2.1, hc2.1, hdhs, hc2.2, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, fun c' hc' => ?_⟩, hc_new⟩
    rcases List.mem_append.mp (List.mem_of_mem_drop hc') with hmem | hmem
    · exact hst.2.2.2.2.2.2.2 c' hmem
    · rcases List.mem_singleton.mp hmem with rfl; exact hc_new
  · exact TSymKem.failure

private theorem termSymKemOK_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : ChainSymKem (i := i) (S := S) (g := g) (T := T) c) (hcm : consumeMessageKey c counter = some (seed, c')) :
    TermSymKemOK i S g T seed ∧ ChainSymKem (i := i) (S := S) (g := g) (T := T) c' := by
  unfold consumeMessageKey at hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  have hck := termSymKemOK_kdfCk (termSymKemOK_chainKeyAt (counter.toNat - c.index.toNat) hc.2)
  exact ⟨hck.2, hc.1, hck.1⟩

private theorem stateSymKem_setRecvChain {st : TRState} {c' : RecvChain} {spqr' : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (hc' : ChainSymKem (i := i) (S := S) (g := g) (T := T) c') (hspqr' : TermSymKemOK i S g T spqr') :
    StateSymKem (i := i) (S := S) (g := g) (T := T) { st with recv := setRecvChain st.recv c', spqr := spqr' } :=
  ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', fun c hc => by
    obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc; split at heq <;> subst heq
    · exact hc'
    · exact hst.2.2.2.2.2.2.2 c₀ hc₀⟩

private theorem TSymKem.verifyMacAndDecrypt {st : TRState} {msg : TRSignalMsg} {pqSalt seed : DY.Bytes}
    (hmsg : TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T) msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) :=
  TSymKem.bind (TSymKem.guardP _) fun _ _ _ _ htr => by
    erw [Traceful.run_mk]; exact ⟨htr, fun _ hm => termSymKemOK_symDec hm hmsg.2.2.2.1⟩

private theorem TSymKem.logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (hpk : TermSymKemOK i S g T pk) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat), TermSymKemOK i S g T ck →
      TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => TSymKem.pure trivial
  | ck, n, k + 1, hck => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys; have hkdf := termSymKemOK_kdfCk hck
    exact TSymKem.bind (TSymKem.logEvent ⟨hkdf.2, hpk⟩) fun _ _ =>
      TSymKem.logSkippedKeys s pk rIdx src hpk (kdfCk ck).1 (n + 1) k hkdf.1

private theorem TSymKem.logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.storeLocalState me hst

private theorem TSymKem.messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst =>
    TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.bind (TSymKem.genRand 32) fun m hm =>
    TSymKem.bind (TSymKem.genRand coinsLen) fun coins hcoins => ?_
  have hspqr := termSymKemOK_spqrSend hst.2.2.2.2.2.2.1 hcoins
  refine TSymKem.bind (TSymKem.sendMessage hspqr.2.1) fun _ _ =>
    TSymKem.bind (TSymKem.receiveMessage pqIdx) fun pqSalt hpqSalt =>
    TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => ?_
  have hck := termSymKemOK_kdfCk hst.2.2.2.2.1
  have hkeys := termSymKemOK_trMsgKeys hpqSalt hck.2
  have hiv_len : (gamma i S g (trMsgKeys pqSalt (kdfCk st.cks).2).iv).length = 32 := gamma_hmac_length i S g _ _
  have hwire : TermSymKemOK i S g T (trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
      (DY.SymEnc.symEnc (trMsgKeys pqSalt (kdfCk st.cks).2).cipherKey (trMsgKeys pqSalt (kdfCk st.cks).2).iv m)
      (DY.Spqr.spqrSend st.spqr coins).2.2) :=
    termSymKemOK_trWireMsg (termSymKemOK_dhPk hst.2.2.2.1)
      (termSymKemOK_symEnc (gamma_hmac_length i S g _ _) (by omega) hkeys.1 hkeys.2.2 hm) hspqr.2.2
  exact TSymKem.bind (TSymKem.logMessageKeyAndStore me _ .sender _ _ _ _ _
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hck.1, hst.2.2.2.2.2.1, hspqr.1, hst.2.2.2.2.2.2.2⟩)
    fun _ _ => TSymKem.sendMessage (termSymKemOK_concat hwire
      (termSymKemOK_trunc8 (termSymKemOK_hmac hkeys.2.1 (termSymKemOK_concat hst.1 (termSymKemOK_concat hst.2.1 hwire)))))

private theorem TSymKem.messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) :=
  TSymKem.bind (TSymKem.getLocalState me stateIdx) fun _ _ =>
    TSymKem.bind (TSymKem.genRand 32) fun _ _ => TSymKem.failure

private theorem TSymKem.messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st₀ hst₀ =>
    TSymKem.bind (TSymKem.receiveSignalMsg msgIdx) fun msg hmsg =>
    TSymKem.bind (TSymKem.ensureReceiverChain hst₀ hmsg.2.2.1) fun ⟨st, c, _⟩ ⟨hst, hc⟩ => ?_
  dsimp only; split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termSymKemOK_consumeMessageKey hc hcm; split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termSymKemOK_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      refine TSymKem.bind (TSymKem.sendMessage hkey) fun _ _ =>
        TSymKem.bind (TSymKem.receiveMessage pqIdx) fun pqSalt _ =>
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m hm => ?_
      have hrest : TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
          (do DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo me) msg.ratchetKey
                c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
              DY.ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (st.sessionInfo me)
                .receiver seed pqSalt msg.counter c.rIdx stateIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) :=
        TSymKem.bind (TSymKem.logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2) fun _ _ =>
        TSymKem.bind (TSymKem.logEvent (ev := TREvent.Received me st.peer msg.ratchetKey msg.counter m) hm) fun _ _ =>
        TSymKem.logMessageKeyAndStore me _ .receiver _ _ _ _ _ (stateSymKem_setRecvChain hst hc' hspqr')
      split
      · exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => hrest
      · exact hrest
    · exact TSymKem.failure
  · exact TSymKem.failure

private theorem TSymKem.messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst =>
    TSymKem.bind (TSymKem.receiveSignalMsg msgIdx) fun msg hmsg =>
    TSymKem.bind (TSymKem.getEntry_of (E := TREntry) skippedKeyEventIdx fun _ _ h => h.2.2.1 _) fun _ _ => ?_
  split
  · refine TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.bind (TSymKem.guardTrace _) fun _ _ => ?_
    split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termSymKemOK_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      exact TSymKem.bind (TSymKem.sendMessage hkey) fun _ _ =>
        TSymKem.bind (TSymKem.receiveMessage pqIdx) fun _ _ =>
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m hm =>
        TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
        TSymKem.bind (TSymKem.logEvent (ev := TREvent.Received me st.peer _ _ m) hm) fun _ _ =>
        TSymKem.logMessageKeyAndStore me _ .receiver _ _ _ _ _
          ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', hst.2.2.2.2.2.2.2⟩
    · exact TSymKem.failure
  · exact TSymKem.failure

private theorem termSymKemOK_pqxdhIkm {dh1 dh2 dh3 : DY.Bytes} {dh4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : TermSymKemOK i S g T dh1) (h2 : TermSymKemOK i S g T dh2) (h3 : TermSymKemOK i S g T dh3)
    (h4 : ∀ x, dh4 = some x → TermSymKemOK i S g T x) (hss : TermSymKemOK i S g T ss) :
    TermSymKemOK i S g T (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm
  refine termSymKemOK_concat (termSymKemOK_lit _) (termSymKemOK_concat h1 (termSymKemOK_concat h2 (termSymKemOK_concat h3 ?_)))
  cases dh4 with
  | none => exact hss
  | some d => exact termSymKemOK_concat (h4 d rfl) hss

private def AliceHandshakeSymKem (o : AliceHandshakeOut) : Prop :=
  TermSymKemOK i S g T o.ikA ∧ TermSymKemOK i S g T o.ikB ∧ TermSymKemOK i S g T o.spk ∧
  TermSymKemOK i S g T o.pqpk ∧ (∀ opk, o.opk = some opk → TermSymKemOK i S g T opk) ∧
  TermSymKemOK i S g T o.ek ∧ TermSymKemOK i S g T o.ct ∧
  TermSymKemOK i S g T o.keys.rk ∧ TermSymKemOK i S g T o.keys.ck ∧ TermSymKemOK i S g T o.keys.pqr

private theorem TSymKemAt.aliceStart (tr₀ : ExecTrace)
    (a b : Participant) (idStateIdx regIdxB : Nat) (h : BundleHandles)
    (hpq_ok : ∀ spk spkSig pqpk pqpkSig : DY.Bytes,
      tr₀.getMessageSentAt h.spk = some spk → tr₀.getMessageSentAt h.spkSig = some spkSig →
      tr₀.getMessageSentAt h.pqpk = some pqpk → tr₀.getMessageSentAt h.pqpkSig = some pqpkSig →
      (∀ idx, h.opk = some idx → ∃ o, tr₀.getMessageSentAt idx = some o) →
      (gamma i S g pqpk).length = 1568) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr₀ (fun _ => True)
      (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.aliceStart_eq_inline]
  have hhs : TSymKemAt (i := i) (S := S) (g := g) (T := T) tr₀
      (AliceHandshakeSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
    unfold DY.Libsignal.PQXDH.aliceHandshake
    refine TSymKemAt.bind_read (getKey_snd a idStateIdx .identity tr₀) (TSymKem.getKey a idStateIdx .identity tr₀)
      fun ikA ⟨hikA, _⟩ =>
      TSymKemAt.bind_read (lookupIdentity_snd b regIdxB tr₀) (TSymKem.lookupIdentity b regIdxB tr₀) fun ⟨ikB, _⟩ hkv =>
      TSymKemAt.bind_read (receiveMessage_snd h.spk tr₀) (TSymKemAt.receiveMessage tr₀ h.spk) fun spk ⟨hspk, hspk_at⟩ =>
      TSymKemAt.bind_read (receiveMessage_snd h.spkSig tr₀) (TSymKemAt.receiveMessage tr₀ h.spkSig) fun spkSig ⟨_, hspkSig_at⟩ =>
      TSymKemAt.bind_read (receiveMessage_snd h.pqpk tr₀) (TSymKemAt.receiveMessage tr₀ h.pqpk) fun pqpk ⟨hpqpk, hpqpk_at⟩ =>
      TSymKemAt.bind_read (receiveMessage_snd h.pqpkSig tr₀) (TSymKemAt.receiveMessage tr₀ h.pqpkSig) fun pqpkSig ⟨_, hpqpkSig_at⟩ =>
      TSymKemAt.bind_read (guardP_snd _ tr₀) (TSymKem.guardP _ tr₀) fun _ _ =>
      TSymKemAt.bind_read (guardP_snd _ tr₀) (TSymKem.guardP _ tr₀) fun _ _ => ?_
    have hag : ∀ {x y : DY.Bytes}, TermSymKemOK i S g T x → TermSymKemOK i S g T y →
        TermSymKemOK i S g T (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x) y) :=
      fun hx hy => termSymKemOK_dh (memoOK_x25519Key hx) hy
    cases hopk_eq : h.opk <;> dsimp only
    · refine TSymKemAt.bind_read (by rw [Traceful.run_pure]) (TSymKem.pure (Q := fun o => o = none) rfl tr₀) fun opk ho => ?_
      subst ho
      have hpq_len := hpq_ok spk spkSig pqpk pqpkSig hspk_at hspkSig_at hpqpk_at hpqpkSig_at (fun _ hc => by rw [hopk_eq] at hc; cases hc)
      exact (TSymKem.bind (TSymKem.genRand 32) fun ek hek =>
        TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.bind (TSymKem.guardP _) fun _ _ =>
        TSymKem.bind (TSymKem.genRand 32) fun entropy hent => by
          obtain ⟨hct, hss⟩ := termSymKemOK_kemEncap hpq_len hpqpk hent
          have hkdf : let keys := (aliceAgreement ikA ek ikB spk pqpk none entropy).2
              TermSymKemOK i S g T keys.rk ∧ TermSymKemOK i S g T keys.ck ∧ TermSymKemOK i S g T keys.pqr :=
            termSymKemOK_hkdf123 (termSymKemOK_hmac (termSymKemOK_lit _)
              (termSymKemOK_pqxdhIkm (hag hspk hikA) (hag hkv.1 hek) (hag hspk hek) (fun _ hd => by cases hd) hss))
              (termSymKemOK_lit _)
          exact TSymKem.pure ⟨termSymKemOK_dhPk hikA, hkv.1, hspk, hpqpk, (fun _ hc => by cases hc),
            termSymKemOK_dhPk hek, hct, hkdf.1, hkdf.2.1, hkdf.2.2⟩) tr₀
    · next opkIdx =>
      refine TSymKemAt.bind_read (receiveMessage_snd opkIdx tr₀) (TSymKemAt.receiveMessage tr₀ opkIdx) fun o ⟨ho, ho_at⟩ =>
        TSymKemAt.bind_read (by rw [Traceful.run_pure]) (TSymKem.pure (Q := fun x => x = some o) rfl tr₀) fun opk hEq => ?_
      subst hEq
      have hpq_len := hpq_ok spk spkSig pqpk pqpkSig hspk_at hspkSig_at hpqpk_at hpqpkSig_at
        (fun _ hc => by rw [hopk_eq] at hc; cases Option.some.inj hc; exact ⟨o, ho_at⟩)
      exact (TSymKem.bind (TSymKem.genRand 32) fun ek hek =>
        TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.bind (TSymKem.guardP _) fun _ _ =>
        TSymKem.bind (TSymKem.genRand 32) fun entropy hent => by
          obtain ⟨hct, hss⟩ := termSymKemOK_kemEncap hpq_len hpqpk hent
          have hkdf : let keys := (aliceAgreement ikA ek ikB spk pqpk (some o) entropy).2
              TermSymKemOK i S g T keys.rk ∧ TermSymKemOK i S g T keys.ck ∧ TermSymKemOK i S g T keys.pqr :=
            termSymKemOK_hkdf123 (termSymKemOK_hmac (termSymKemOK_lit _)
              (termSymKemOK_pqxdhIkm (hag hspk hikA) (hag hkv.1 hek) (hag hspk hek)
                (fun d hd => by simp only [Option.map_some, Option.some.injEq] at hd; subst hd; exact hag ho hek) hss))
              (termSymKemOK_lit _)
          exact TSymKem.pure ⟨termSymKemOK_dhPk hikA, hkv.1, hspk, hpqpk, (fun _ hc => Option.some.inj hc ▸ ho),
            termSymKemOK_dhPk hek, hct, hkdf.1, hkdf.2.1, hkdf.2.2⟩) tr₀
  refine TSymKemAt.bind hhs fun o ho =>
    TSymKem.bind (TSymKem.genRand 32) fun dhsA hdhsA =>
    TSymKem.bind (TSymKem.sendMessage ho.2.2.2.2.2.1) fun _ _ =>
    TSymKem.bind (TSymKem.sendMessage ho.2.2.2.2.2.2.1) fun _ _ =>
    TSymKem.bind TSymKem.traceLength fun _ _ =>
    TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ =>
    TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
    TSymKem.bind (TSymKem.logCEvent _) fun _ _ => ?_
  rcases ho with ⟨hikA, hikB, hspk, _, _, _, _, hrk, hck, hpqr⟩
  have hc := termSymKemOK_createChain hrk hspk hdhsA
  exact TSymKem.storeLocalState a
    ⟨termSymKemOK_concat (termSymKemOK_lit _) hikA, termSymKemOK_concat (termSymKemOK_lit _) hikB,
     hc.1, hdhsA, hc.2, termSymKemOK_concat (termSymKemOK_dhPk hdhsA) hrk,
     memoOK_spqrInit hpqr (termSymKemOK_lit _), fun c hmem => by rcases List.mem_singleton.mp hmem with rfl; exact ⟨hspk, hck⟩⟩

private def BobHandshakeSymKem (o : BobHandshakeOut) : Prop :=
  TermSymKemOK i S g T o.ikA ∧ TermSymKemOK i S g T o.ikB ∧ TermSymKemOK i S g T o.spkSk ∧
  TermSymKemOK i S g T o.keys.rk ∧ TermSymKemOK i S g T o.keys.ck ∧
  TermSymKemOK i S g T o.keys.pqr ∧ TermSymKemOK i S g T o.ek

private theorem TSymKem.bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.bobStart_eq_inline]
  have hbh : TSymKem (i := i) (S := S) (g := g) (T := T)
      (BobHandshakeSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA mh.ek mh.ct) := by
    unfold DY.Libsignal.PQXDH.bobHandshake
    refine TSymKem.bind (TSymKem.getKey b kh.ik .identity) fun ikB ⟨hikB, _⟩ =>
      TSymKem.bind (TSymKem.getKey b kh.spk .signedPrekey) fun spkSk ⟨hspkSk, _⟩ =>
      TSymKem.bind (TSymKem.getKey b kh.pqspk .pqPrekey) fun pqsk ⟨hpqsk, hpq_fn⟩ => ?_
    cases kh.opk <;> dsimp only
    · refine TSymKem.bind (TSymKem.pure (Q := fun o => o = none) rfl) fun opkSk hEq => ?_
      subst hEq
      refine TSymKem.bind (TSymKem.lookupIdentity a regIdxA) fun ⟨ikA, _⟩ hkv =>
        TSymKem.bind (TSymKem.receiveMessage mh.ek) fun ek hek =>
        TSymKem.bind (TSymKem.receiveMessage mh.ct) fun ct hct =>
        TSymKem.bind (TSymKem.guardP _) fun _ _ => by
          split
          · next keys hba =>
            have hkdf : TermSymKemOK i S g T keys.rk ∧ TermSymKemOK i S g T keys.ck ∧ TermSymKemOK i S g T keys.pqr := by
              unfold bobAgreement at hba; simp only [Pure.pure, Option.some.injEq] at hba; subst hba
              have hag : ∀ {x y : DY.Bytes}, TermSymKemOK i S g T x → TermSymKemOK i S g T y →
                  TermSymKemOK i S g T (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x) y) :=
                fun hx hy => termSymKemOK_dh (memoOK_x25519Key hx) hy
              have hss : TermSymKemOK i S g T ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD (DY.PQKem.kemRejKey pqsk ct)) := by
                rcases hdec : DY.PQKem.kemDecap pqsk ct with _ | ss
                · exact termSymKemOK_kemRejKey hpqsk hct
                · exact termSymKemOK_kemDecap (hpq_fn rfl) hdec hct
              exact termSymKemOK_hkdf123 (termSymKemOK_hmac (termSymKemOK_lit _)
                (termSymKemOK_pqxdhIkm (hag hkv.1 hspkSk) (hag hek hikB) (hag hek hspkSk) (fun _ hd => by cases hd) hss))
                (termSymKemOK_lit _)
            exact TSymKem.pure ⟨hkv.1, termSymKemOK_dhPk hikB, hspkSk, hkdf.1, hkdf.2.1, hkdf.2.2, hek⟩
          · exact TSymKem.failure
    · refine TSymKem.bind (TSymKem.getKey b _ .oneTimePrekey) fun o ⟨ho, _⟩ =>
        TSymKem.bind (TSymKem.pure (Q := fun x => x = some o) rfl) fun opkSk hEq => ?_
      subst hEq
      refine TSymKem.bind (TSymKem.lookupIdentity a regIdxA) fun ⟨ikA, _⟩ hkv =>
        TSymKem.bind (TSymKem.receiveMessage mh.ek) fun ek hek =>
        TSymKem.bind (TSymKem.receiveMessage mh.ct) fun ct hct =>
        TSymKem.bind (TSymKem.guardP _) fun _ _ => by
          split
          · next keys hba =>
            have hkdf : TermSymKemOK i S g T keys.rk ∧ TermSymKemOK i S g T keys.ck ∧ TermSymKemOK i S g T keys.pqr := by
              unfold bobAgreement at hba; simp only [Pure.pure, Option.some.injEq] at hba; subst hba
              have hag : ∀ {x y : DY.Bytes}, TermSymKemOK i S g T x → TermSymKemOK i S g T y →
                  TermSymKemOK i S g T (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key x) y) :=
                fun hx hy => termSymKemOK_dh (memoOK_x25519Key hx) hy
              have hss : TermSymKemOK i S g T ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD (DY.PQKem.kemRejKey pqsk ct)) := by
                rcases hdec : DY.PQKem.kemDecap pqsk ct with _ | ss
                · exact termSymKemOK_kemRejKey hpqsk hct
                · exact termSymKemOK_kemDecap (hpq_fn rfl) hdec hct
              exact termSymKemOK_hkdf123 (termSymKemOK_hmac (termSymKemOK_lit _)
                (termSymKemOK_pqxdhIkm (hag hkv.1 hspkSk) (hag hek hikB) (hag hek hspkSk)
                  (fun d hd => by simp only [Option.map_some, Option.some.injEq] at hd; subst hd; exact hag hek ho) hss))
                (termSymKemOK_lit _)
            exact TSymKem.pure ⟨hkv.1, termSymKemOK_dhPk hikB, hspkSk, hkdf.1, hkdf.2.1, hkdf.2.2, hek⟩
          · exact TSymKem.failure
  refine TSymKem.bind hbh fun o ho => TSymKem.bind (TSymKem.receiveSignalMsg mh.msg) fun msg hmsg => ?_
  rcases ho with ⟨hikA, hikB, hspkSk, hrk, hck, hpqr, hek⟩
  have hst0 : StateSymKem (i := i) (S := S) (g := g) (T := T)
      { peer := a, myIk := serializedIk o.ikB, peerIk := serializedIk o.ikA, rk := o.keys.rk,
        dhs := o.spkSk, cks := o.keys.ck, ns := 0, pn := 0,
        sid := DY.Concat.concat (DY.X25519.normalizeX25519Key msg.ratchetKey) o.keys.rk,
        initiator := false, rIdx := 0, recv := [], spqr := DY.Spqr.spqrInit o.keys.pqr spqrB2A } :=
    ⟨termSymKemOK_concat (termSymKemOK_lit _) hikB, termSymKemOK_concat (termSymKemOK_lit _) hikA, hrk, hspkSk, hck,
     termSymKemOK_concat (memoOK_x25519Key hmsg.2.2.1) hrk, memoOK_spqrInit hpqr (termSymKemOK_lit _), fun _ hm => nomatch hm⟩
  refine TSymKem.bind (TSymKem.ensureReceiverChain hst0 hmsg.2.2.1) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
  dsimp only; split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termSymKemOK_consumeMessageKey hc hcm; split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termSymKemOK_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      refine TSymKem.bind (TSymKem.sendMessage hkey) fun _ _ =>
        TSymKem.bind (TSymKem.receiveMessage pqIdx) fun pqSalt _ =>
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m hm => ?_
      have htail : ∀ doneIdx, TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
          (do if ratcheted then
                DY.ProtocolEvent.logEvent (TREvent.DHRatchet b st.peer msg.ratchetKey (DY.DiffieHellman.dhPk st.dhs))
                DY.ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
              DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
              let skipped := msg.counter.toNat - c.index.toNat
              let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
              DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
              DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun doneIdx => by
        have hfin : ∀ _ : Bool, TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
            (do DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
                let skipped := msg.counter.toNat - c.index.toNat
                let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
                DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
                DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
                DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx
                  { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun _ =>
          TSymKem.bind (TSymKem.logCEvent _) fun _ _ => TSymKem.bind TSymKem.traceLength fun _ _ =>
          TSymKem.bind (TSymKem.logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2) fun _ _ =>
          TSymKem.bind (TSymKem.logEvent (ev := TREvent.Received b st.peer msg.ratchetKey msg.counter m) hm) fun _ _ =>
          TSymKem.logMessageKeyAndStore b _ .receiver _ _ _ _ _ (stateSymKem_setRecvChain hst hc' hspqr')
        split
        · exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => hfin true
        · exact hfin false
      have hek_ev : PQEventSymKem (i := i) (S := S) (g := g) (T := T)
          (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) := hek
      cases o.opk <;> dsimp only
      · exact TSymKem.bind TSymKem.traceLength fun doneIdx _ => TSymKem.bind (TSymKem.logPQEvent hek_ev) fun _ _ => htail doneIdx
      · exact TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ => TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ =>
          TSymKem.bind TSymKem.traceLength fun doneIdx _ => TSymKem.bind (TSymKem.logPQEvent hek_ev) fun _ _ => htail doneIdx
    · exact TSymKem.failure
  · exact TSymKem.failure

/-! ## Environment / Compromise Operations -/

private theorem TSymKem.exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeKey me stateIdx k) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst => ?_
  cases k with
  | rk => exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.sendMessage hst.2.2.1
  | dhs => exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.sendMessage hst.2.2.2.1
  | cks => exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.sendMessage hst.2.2.2.2.1
  | ckr _ =>
    dsimp only; split
    · next c hf => exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
        TSymKem.sendMessage (hst.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)).2
    · exact TSymKem.failure

private theorem TSymKem.exposeSpqr (me : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx) :=
  TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst =>
    TSymKem.bind (TSymKem.logEvent (ev := TREvent.ExposedSpqr (st.sessionInfo me) st.spqr _) hst.2.2.2.2.2.2.1)
      fun _ _ => TSymKem.sendMessage hst.2.2.2.2.2.2.1

private theorem TSymKem.exposeSkipped (skippedKeyEventIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeSkipped skippedKeyEventIdx) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine TSymKem.bind (TSymKem.getEntry_of (E := TREntry) skippedKeyEventIdx fun _ _ h => h.2.2.1 _) fun e he => ?_
  split
  · next s pk n seed rIdx src heq =>
    rw [heq] at he; have he' : TermSymKemOK i S g T seed ∧ TermSymKemOK i S g T pk := he
    exact TSymKem.bind (TSymKem.guardTrace _) fun _ _ =>
      TSymKem.bind (TSymKem.logEvent (ev := TREvent.ExposedMK s seed n rIdx) he'.1) fun _ _ => TSymKem.sendMessage he'.1
  · exact TSymKem.failure

private theorem TSymKem.invertDH (pkIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.PQXDH.invertDH pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
    TSymKem.bind (TSymKem.receiveMessage pkIdx) fun pk hpk => ?_
  rcases hdh : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with _ | sk
  · exact TSymKem.failure
  · refine TSymKem.sendMessage ?_
    have hk := memoOK_x25519Key hpk; unfold extractDhSecretKey at hdh; split at hdh <;> try cases hdh
    next hx =>
      have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key pk)
      change (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = some { sk := sk } at hx
      rw [hx] at hpv; change TermSymKemOK i S g T (DY.X25519.normalizeX25519Key pk) at hk
      rw [← hpv] at hk; exact memoOK_dhPk_elim hk

private theorem TSymKem.invertKEM (pkIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  refine TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
    TSymKem.bind (TSymKem.receiveMessage pkIdx) fun pk hpk =>
    TSymKem.bind (Q₁ := TermSymKemOK i S g T) (fun _ _ htr => by
      erw [DY.Traceful.run_mk]; refine ⟨htr, fun sk hsk => ?_⟩
      unfold DY.PQKem.invertKemPublicKey at hsk; split at hsk <;> try cases hsk
      next hx =>
        have hpv := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
        change pk.view? DY.PQKem.Pk.SubF = some { sk := sk } at hx
        rw [hx] at hpv; rw [← hpv] at hpk; exact memoOK_kemPk_elim hpk) fun _ hsk => TSymKem.sendMessage hsk

/-! ## Setup Trace and Explained-Run Preservation -/

private theorem traceEntriesSymKem_setupTrace {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) (hcompat : GhostAndSemMatchSetup i r S g) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (setupTrace r) := by
  have hpq1568 : (gamma i S g (DY.PQKem.kemPk (randTerm 16 64))).length = 1568 := by
    rw [← Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupPublic_6 hwf.1]
    change (gamma i S g r.pqpkPubTerm).length = 1568; rw [hcompat.2.1 r.pqpkPubTerm (by simp)]; exact hwf.2.2.2.2.1
  have hr := termSymKemOK_rand i S g T
  have h1 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (Symbolic.Swarm.CREF.TR.setupTr1 r.alice) :=
    traceEntriesSymKem_append_pqst r.alice ⟨hr 0 32, fun h => by cases h⟩
      (traceEntriesSymKem_append_net (memoOK_vk (hr 0 32))
        (traceEntriesSymKem_append_net (termSymKemOK_dhPk (hr 0 32))
          (traceEntriesSymKem_append_pqev ⟨termSymKemOK_dhPk (hr 0 32), memoOK_vk (hr 0 32)⟩
            (traceEntriesSymKem_append_rnd 32 traceEntriesSymKem_nil))))
  have h2 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (Symbolic.Swarm.CREF.TR.setupTr2 r.alice r.bob) :=
    traceEntriesSymKem_append_pqst r.bob ⟨hr 5 32, fun h => by cases h⟩
      (traceEntriesSymKem_append_net (memoOK_vk (hr 5 32))
        (traceEntriesSymKem_append_net (termSymKemOK_dhPk (hr 5 32))
          (traceEntriesSymKem_append_pqev ⟨termSymKemOK_dhPk (hr 5 32), memoOK_vk (hr 5 32)⟩
            (traceEntriesSymKem_append_rnd 32 h1))))
  have h3 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (Symbolic.Swarm.CREF.TR.setupTr3 r.alice r.bob) :=
    traceEntriesSymKem_append_net
      (memoOK_sign (hr 5 32) (hr 11 64) (termSymKemOK_concat (termSymKemOK_lit _) (termSymKemOK_dhPk (hr 10 32))))
      (traceEntriesSymKem_append_net (termSymKemOK_dhPk (hr 10 32))
        (traceEntriesSymKem_append_pqst r.bob ⟨hr 10 32, fun h => by cases h⟩
          (traceEntriesSymKem_append_pqev trivial (traceEntriesSymKem_append_rnd 64 (traceEntriesSymKem_append_rnd 32 h2)))))
  have h4 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (Symbolic.Swarm.CREF.TR.setupTr4 r.alice r.bob) :=
    traceEntriesSymKem_append_net
      (memoOK_sign (hr 5 32) (hr 17 64) (termSymKemOK_concat (termSymKemOK_lit _) (memoOK_kemPk (hr 16 64))))
      (traceEntriesSymKem_append_net (memoOK_kemPk (hr 16 64))
        (traceEntriesSymKem_append_pqst r.bob ⟨hr 16 64, fun _ => hpq1568⟩
          (traceEntriesSymKem_append_pqev trivial (traceEntriesSymKem_append_rnd 64 (traceEntriesSymKem_append_rnd 64 h3)))))
  rw [Symbolic.Swarm.CREF.TR.setupTrace_eq r hwf.1]; cases r.withOpk
  · exact h4
  · exact traceEntriesSymKem_append_net (termSymKemOK_dhPk (hr 22 32))
      (traceEntriesSymKem_append_pqst r.bob ⟨hr 22 32, fun h => by cases h⟩
        (traceEntriesSymKem_append_pqev trivial (traceEntriesSymKem_append_rnd 32 h4)))

private theorem stepsWF_append :
    ∀ (s₁ s₂ : List Step) (tr : ExecTrace), StepsWF (s₁ ++ s₂) tr → StepsWF s₁ tr ∧ StepsWF s₂ (runSteps s₁ tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: s₁, s₂, _, ⟨hp, hl, hrest⟩ => let ⟨hw₁, hw₂⟩ := stepsWF_append s₁ s₂ _ hrest; ⟨⟨hp, hl, hw₁⟩, hw₂⟩

private theorem runSteps_append :
    ∀ (s₁ s₂ : List Step) (tr : ExecTrace), runSteps (s₁ ++ s₂) tr = runSteps s₂ (runSteps s₁ tr)
  | [], _, _ => rfl
  | _ :: s₁, s₂, _ => runSteps_append s₁ s₂ _

private theorem step_symKem_of {c : DY.ReachabilityConfig} [DY.ReachabilityConfig.HasStep c reachability]
    {s : Step} {x : c.Input} {tr₀ : ExecTrace} {α : Type} {f : Traceful α} {Q : α → Prop}
    (hstep : s.toInput = stepIn c x) (hfeq : ((c.step x).2.run tr₀).2.val = (f.run tr₀).2.val)
    (h : TSymKemAt (i := i) (S := S) (g := g) (T := T) tr₀ Q f)
    (hle : s.next tr₀ ≤ T) (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr₀) := by
  have hnext : s.next tr₀ = (f.run tr₀).2.val := by
    unfold Step.next; rw [hstep, stepIn_next]; exact hfeq
  rw [hnext] at hle ⊢; exact (h hle htr).1

private theorem traceEntriesSymKem_invisible :
    ∀ (pre : List Step) (tr : ExecTrace),
      (∀ x ∈ pre, x.cls = .invisible) → StepsWF pre tr → runSteps pre tr ≤ T →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (runSteps pre tr)
  | [], _, _, _, _, htr => htr
  | s :: pre, tr, hinv, ⟨hpre, _, hwf⟩, hle, htr => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s List.mem_cons_self)
    have hle_s : (Step.network msg).next tr ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le pre _) hle
    have hle₀ : tr ≤ T := DY.Trace.le_trans _ _ _ ((reachability.step (Step.network msg).toInput).2.run tr).2.property hle_s
    have hm := traceEntriesSymKem_knows hle₀ htr (Eq.mp (network_preCond msg tr) hpre)
    exact traceEntriesSymKem_invisible pre _ (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hwf hle
      (step_symKem_of (c := Network.reachability) (x := msg) rfl rfl (TSymKem.sendMessage hm tr) hle_s htr)

private theorem pqpk_length_of_bundleSignedKeysMatch {b : HwBytes} {spk spkSig pqpk pqpkSig : DY.Bytes}
    (h : DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch i S g b spk spkSig pqpk pqpkSig) :
    (gamma i S g pqpk).length = 1568 := by
  obtain ⟨hlen_b, _, _, hkpk, _⟩ := h
  have hlen_eq := congrArg List.length hkpk
  unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub slice kyberKey at hlen_eq
  rw [List.length_take, List.length_drop, hlen_b] at hlen_eq
  dsimp only [DY.Libsignal.PQXDH.Refinement.preKeyBundleByteLength] at hlen_eq
  simp only [List.length_cons] at hlen_eq; omega

private theorem traceEntriesSymKem_partyStep {r : ProtocolSetup} {tr₀ : ExecTrace}
    {s : Step} {ev : RunEvent} {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches i r S g tr₀ s ev v initIds) (hle : s.next tr₀ ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr₀) := by
  obtain ⟨hcls, _, _, _, hok, _, hv_eq, inp, _, _, hv_cons, hbme, _, _, _, _⟩ := hrm
  cases s with
  | aliceStart a b idStateIdx regIdxB h =>
    refine step_symKem_of (c := DY.Libsignal.Composed.aliceStart.reachability) (x := (a, b, idStateIdx, regIdxB, h))
      rfl rfl (TSymKemAt.aliceStart tr₀ a b idStateIdx regIdxB h fun spk spkSig pqpk pqpkSig hspk hspkSig hpqpk hpqpkSig hopk => ?_) hle htr
    have hinp_eq : inp = ⟨.recv, received tr₀ ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList), .bundle, none⟩ := by
      unfold stepView at hv_eq; rw [hok] at hv_eq; simp only [↓reduceIte, aliceVis, List.cons_append] at hv_eq
      exact List.head_eq_of_cons_eq (hv_cons.symm.trans hv_eq)
    rw [hinp_eq] at hbme; have hlayout := hbme.2; dsimp only at hlayout
    cases hopk_opt : h.opk with
    | none =>
      simp only [hopk_opt, Option.toList, List.append_nil, received, List.filterMap_cons, List.filterMap_nil,
        hspk, hspkSig, hpqpk, hpqpkSig] at hlayout; exact pqpk_length_of_bundleSignedKeysMatch hlayout.1
    | some idx =>
      obtain ⟨o, ho⟩ := hopk idx hopk_opt
      simp only [hopk_opt, Option.toList, received, List.cons_append, List.nil_append, List.filterMap_cons,
        List.filterMap_nil, hspk, hspkSig, hpqpk, hpqpkSig, ho] at hlayout; exact pqpk_length_of_bundleSignedKeysMatch hlayout.1
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
    exact step_symKem_of (c := DY.Libsignal.Composed.bobStart.reachability) rfl rfl (TSymKem.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx tr₀) hle htr
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    exact step_symKem_of (c := DY.Libsignal.TripleRatchet.messageEncrypt.reachability) rfl rfl (TSymKem.messageEncrypt me stateIdx coinsLen pqIdx tr₀) hle htr
  | messageEncryptAbort me stateIdx =>
    exact step_symKem_of (c := DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability) rfl rfl (TSymKem.messageEncryptAbort me stateIdx tr₀) hle htr
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    exact step_symKem_of (c := DY.Libsignal.TripleRatchet.messageDecrypt.reachability) rfl rfl (TSymKem.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx tr₀) hle htr
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    exact step_symKem_of (c := DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability) rfl rfl (TSymKem.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx tr₀) hle htr
  | _ => cases hcls

private theorem traceEntriesSymKem_envStep {r : ProtocolSetup} {tr₀ : ExecTrace}
    {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hem : EnvMatches i r S g tr₀ s ev v) (hle : s.next tr₀ ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr₀) := by
  cases ev with
  | registerCorrupt _ _ => exact False.elim hem
  | breakDH =>
    rcases hem with ⟨rfl, _⟩
    exact step_symKem_of (c := DY.Libsignal.PQXDH.breakDH.reachability) (x := ()) (f := DY.Libsignal.PQXDH.breakDH) rfl rfl
      (by unfold DY.Libsignal.PQXDH.breakDH; refine TSymKem.logPQEvent ?_ tr₀; trivial) hle htr
  | breakKEM =>
    rcases hem with ⟨rfl, _⟩
    exact step_symKem_of (c := DY.Libsignal.PQXDH.breakKEM.reachability) (x := ()) (f := DY.Libsignal.PQXDH.breakKEM) rfl rfl
      (by unfold DY.Libsignal.PQXDH.breakKEM; refine TSymKem.logPQEvent ?_ tr₀; trivial) hle htr
  | invertDH _ _ =>
    obtain ⟨idx, rfl, _⟩ := hem
    exact step_symKem_of (c := DY.Libsignal.PQXDH.invertDH.reachability) (x := idx) rfl rfl (TSymKem.invertDH idx tr₀) hle htr
  | invertKEM _ _ =>
    obtain ⟨idx, rfl, _⟩ := hem
    exact step_symKem_of (c := DY.Libsignal.PQXDH.invertKEM.reachability) (x := idx) rfl rfl (TSymKem.invertKEM idx tr₀) hle htr
  | leak _ _ =>
    have hleak := hem.2.1
    cases s with
    | exposeKey me stIdx k =>
      exact step_symKem_of (c := DY.Libsignal.TripleRatchet.exposeKey.reachability) (x := (me, stIdx, k)) rfl rfl (TSymKem.exposeKey me stIdx k tr₀) hle htr
    | exposeSpqr me stIdx =>
      exact step_symKem_of (c := DY.Libsignal.TripleRatchet.exposeSpqr.reachability) (x := (me, stIdx)) rfl rfl (TSymKem.exposeSpqr me stIdx tr₀) hle htr
    | exposeSkipped skIdx =>
      exact step_symKem_of (c := DY.Libsignal.TripleRatchet.exposeSkipped.reachability) (x := skIdx) rfl rfl (TSymKem.exposeSkipped skIdx tr₀) hle htr
    | compromiseIK p stIdx =>
      exact step_symKem_of (c := DY.Libsignal.PQXDH.compromiseIK.reachability) (x := (p, stIdx)) (f := DY.Libsignal.PQXDH.compromiseIK p stIdx) rfl rfl
        (by unfold DY.Libsignal.PQXDH.compromiseIK; exact (TSymKem.bind (TSymKem.getKey p stIdx .identity) fun _ ⟨hk, _⟩ => TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hk) tr₀) hle htr
    | compromiseSPK b stIdx =>
      exact step_symKem_of (c := DY.Libsignal.PQXDH.compromiseSPK.reachability) (x := (b, stIdx)) (f := DY.Libsignal.PQXDH.compromiseSPK b stIdx) rfl rfl
        (by unfold DY.Libsignal.PQXDH.compromiseSPK; exact (TSymKem.bind (TSymKem.getKey b stIdx .signedPrekey) fun _ ⟨hk, _⟩ => TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hk) tr₀) hle htr
    | compromisePQSPK b stIdx =>
      exact step_symKem_of (c := DY.Libsignal.PQXDH.compromisePQSPK.reachability) (x := (b, stIdx)) (f := DY.Libsignal.PQXDH.compromisePQSPK b stIdx) rfl rfl
        (by unfold DY.Libsignal.PQXDH.compromisePQSPK; exact (TSymKem.bind (TSymKem.getKey b stIdx .pqPrekey) fun _ ⟨hk, _⟩ => TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hk) tr₀) hle htr
    | compromiseOPK b stIdx =>
      exact step_symKem_of (c := DY.Libsignal.PQXDH.compromiseOPK.reachability) (x := (b, stIdx)) (f := DY.Libsignal.PQXDH.compromiseOPK b stIdx) rfl rfl
        (by unfold DY.Libsignal.PQXDH.compromiseOPK; exact (TSymKem.bind (TSymKem.getKey b stIdx .oneTimePrekey) fun _ ⟨hk, _⟩ =>
          TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ => TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hk) tr₀) hle htr
    | _ => cases hleak

private theorem traceEntriesSymKem_matchesEvents {r : ProtocolSetup}
    {initIds : Option BundlePreKeyIds} {tr₀ : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hMe : MatchesEventsAt i r S g initIds tr₀ ss evs vis) (hwf_ss : StepsWF ss tr₀) (hle : runSteps ss tr₀ ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (runSteps ss tr₀) := by
  induction hMe with
  | nil hinv => exact traceEntriesSymKem_invisible _ _ hinv hwf_ss hle htr
  | @run0 _ tr pre tail _ _ _ hinv _ _ ih =>
    rw [runSteps_append] at hle ⊢; obtain ⟨hw_pre, hw_tail⟩ := stepsWF_append pre tail tr hwf_ss
    exact ih hw_tail hle (traceEntriesSymKem_invisible pre tr hinv hw_pre (DY.Trace.le_trans _ _ _ (runSteps_le tail _) hle) htr)
  | @run1 _ tr pre s tail _ _ _ _ hinv hrm _ ih =>
    rw [runSteps_append] at hle ⊢; obtain ⟨hw_pre, ⟨_, _, hw_tail⟩⟩ := stepsWF_append pre (s :: tail) tr hwf_ss
    dsimp only [runSteps] at hle ⊢
    have hle_s := DY.Trace.le_trans _ _ _ (runSteps_le tail _) hle
    have hle_pre := DY.Trace.le_trans _ _ _ ((reachability.step s.toInput).2.run (runSteps pre tr)).2.property hle_s
    exact ih hw_tail hle (traceEntriesSymKem_partyStep hrm hle_s (traceEntriesSymKem_invisible pre tr hinv hw_pre hle_pre htr))
  | @env _ tr pre s tail _ _ _ _ hinv hem _ ih =>
    rw [runSteps_append] at hle ⊢; obtain ⟨hw_pre, ⟨_, _, hw_tail⟩⟩ := stepsWF_append pre (s :: tail) tr hwf_ss
    dsimp only [runSteps] at hle ⊢
    have hle_s := DY.Trace.le_trans _ _ _ (runSteps_le tail _) hle
    have hle_pre := DY.Trace.le_trans _ _ _ ((reachability.step s.toInput).2.run (runSteps pre tr)).2.property hle_s
    exact ih hw_tail hle (traceEntriesSymKem_envStep hem hle_s (traceEntriesSymKem_invisible pre tr hinv hw_pre hle_pre htr))

end Algebra

private theorem stepView_pt_isRand (s : Step) (tr₀ : ExecTrace) (wrapped : Bool) {v : VisEntry}
    (hv : v ∈ stepView s tr₀ wrapped) (hk : v.kind = .pt) {t : DY.Bytes} (ht : t ∈ v.terms) :
    ∃ ts sz, t = randTerm ts sz := by
  have henc : ∀ {v' : VisEntry}, v' ∈ encDraws (newRandoms tr₀ (s.next tr₀)) → v'.kind = .pt → t ∈ v'.terms →
      ∃ ts sz, t = randTerm ts sz := by
    intro v' hv' hk' ht'
    cases hnr : newRandoms tr₀ (s.next tr₀) with
    | nil => rw [hnr] at hv'; cases hv'
    | cons r0 rest =>
      rcases r0 with ⟨m0, n0⟩; rw [hnr] at hv'
      rcases List.mem_cons.mp hv' with rfl | hrest
      · rcases List.mem_singleton.mp ht' with rfl
        have hmem0 : (t, n0) ∈ newRandoms tr₀ (s.next tr₀) := by rw [hnr]; exact List.mem_cons_self
        unfold newRandoms at hmem0; obtain ⟨ts, _, hm⟩ := List.mem_filterMap.mp hmem0
        rcases hat : ((s.next tr₀).at? ts : Option DY.Random.ExecEntryT) with _ | e <;> rw [hat] at hm
        · cases hm
        · cases Option.some.inj hm; exact ⟨ts, e.length, rfl⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrest; cases hk'
  unfold stepView at hv
  rcases List.mem_append.mp hv with hv_if | hexp
  · have hv_own : v ∈ (match s with
        | .aliceStart _ _ _ _ h => aliceVis tr₀ (s.next tr₀) h
        | .bobStart b _ kh _ mh _ _ => bobVis tr₀ (s.next tr₀) mh (bobOpkPk b kh tr₀)
        | .messageEncrypt _ stateIdx .. => encDraws (newRandoms tr₀ (s.next tr₀)) ++ encSendEntry tr₀ (s.next tr₀) stateIdx wrapped
        | .messageEncryptAbort .. => encDraws (newRandoms tr₀ (s.next tr₀))
        | .messageDecrypt _ stateIdx msgIdx .. | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          decVis tr₀ (s.next tr₀) stateIdx msgIdx wrapped
        | _ => []) := by split at hv_if <;> first | exact hv_if | exact (List.mem_filter.mp hv_if).1
    cases s with
    | messageEncrypt _ _ _ _ =>
      rcases List.mem_append.mp hv_own with hd | hs
      · exact henc hd hk ht
      · exact absurd (hk.symm.trans (encSendEntry_kind hs)) (by decide)
    | messageEncryptAbort _ _ => exact henc hv_own hk ht
    | aliceStart _ _ _ _ _ =>
      rcases List.mem_cons.mp hv_own with rfl | hd
      · cases hk
      · cases hxs : (newRandoms tr₀ _).map Prod.fst with
        | nil => rw [hxs] at hd; cases hd
        | cons _ rest =>
          rw [hxs] at hd; cases rest with
          | nil => rcases List.mem_singleton.mp hd with rfl; cases hk
          | cons _ _ =>
            rcases List.mem_cons.mp hd with rfl | htail
            · cases hk
            · rcases List.mem_append.mp htail with h1 | h2 <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp ‹_›; cases hk)
    | bobStart _ _ _ _ _ _ _ =>
      rcases List.mem_cons.mp hv_own with rfl | hb
      · cases hk
      · rcases List.mem_append.mp hb with hrng | hacc
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; cases hk
        · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr₀ _ with _ | _ <;> rw [hp] at hacc
          · cases hacc
          · rcases List.mem_singleton.mp hacc with rfl; cases hk
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      unfold decVis at hv_own
      rcases List.mem_append.mp hv_own with hv12 | hacc
      · rcases List.mem_append.mp hv12 with hrecv | hrng
        · rcases hm : tr₀.getMessageSentAt _ with _ | _ <;> rw [hm] at hrecv
          · cases hrecv
          · rcases List.mem_singleton.mp hrecv with rfl; cases hk
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; cases hk
      · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr₀ _ with _ | _ <;> rw [hp] at hacc
        · cases hacc
        · rcases List.mem_singleton.mp hacc with rfl; cases hk
    | _ => cases hv_own
  · exact absurd (hk.symm.trans (exposures_kind hexp)) (by decide)

private theorem matchesEvents_pt_isRand {i : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr₀ : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hMe : MatchesEventsAt i r S g initIds tr₀ ss evs vis) {v : VisEntry}
    (hv : v ∈ vis) (hk : v.kind = .pt) {t : DY.Bytes} (ht : t ∈ v.terms) :
    ∃ ts sz, t = randTerm ts sz := by
  induction hMe with
  | nil _ => cases hv
  | run0 _ _ _ ih => exact ih hv
  | @run1 _ tr pre s _ ev _ _ _ _ hrm _ ih =>
    rcases List.mem_append.mp hv with hv1 | hvs
    · rw [hrm.2.2.2.2.2.2.1] at hv1; exact stepView_pt_isRand s (runSteps pre tr) (runWrapped ev) hv1 hk ht
    · exact ih hvs
  | @env _ tr pre s _ ev _ _ _ _ hem _ ih =>
    rcases List.mem_append.mp hv with hv1 | hvs
    · cases ev with
      | registerCorrupt _ _ => exact False.elim hem
      | breakDH | breakKEM => rw [hem.2] at hv1; cases hv1
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem; rw [hv_eq] at hv1; unfold invertEntry at hv1
        rcases hls : DY.Libsignal.Composed.Refinement.lastSent (runSteps pre tr) (s.next (runSteps pre tr)) with _ | _ <;> rw [hls] at hv1
        · cases hv1
        · rcases List.mem_singleton.mp hv1 with rfl; cases hk
      | leak _ _ => rw [hem.2.2.2.1] at hv1; exact stepView_pt_isRand s (runSteps pre tr) false hv1 hk ht
    · exact ih hvs

public theorem prefixTerms_symKemOK
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent}
    (hwf : ProtocolSetupWF r) (hex : Explains i r S g ss vis evs₁)
    {t : DY.Bytes} (ht : t ∈ prefixTerms r (runTrace r ss) vis) :
    TermSymKemOK i S g (runTrace r ss) t := by
  have htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := runTrace r ss) (runTrace r ss) :=
    traceEntriesSymKem_matchesEvents hex.2.2.2 hex.2.2.1.2.2.1 (DY.Trace.le_refl _)
      (traceEntriesSymKem_setupTrace hwf hex.1)
  unfold prefixTerms principalTerms at ht
  rcases List.mem_append.mp ht with hprin | hpt
  · rcases List.mem_append.mp hprin with h12 | hsec
    · rcases List.mem_append.mp h12 with hsend | hst
      · obtain ⟨v, hv_filt, ht_v⟩ := List.mem_flatMap.mp hsend
        obtain ⟨hv_vis, hv_kind⟩ := List.mem_filter.mp hv_filt
        have hhw : HwAttackerKnows r vis t := by
          unfold HwAttackerKnows; rw [DY.Fixpoint.mkLeastFixpoint_eq_1]
          exact fun _ hstep => hstep t (Or.inr (Or.inr ⟨v, hv_vis, ht_v, by rw [beq_iff_eq.mp hv_kind]; trivial⟩))
        exact traceEntriesSymKem_knows (DY.Trace.le_refl _) htr (hwAttackerKnows_implies_attackerKnows_of_explains' hex hhw)
      · obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
        unfold storedStates DY.ExecTrace.getLocalStateAt at hls
        obtain ⟨idx, _, hidx⟩ := List.mem_filterMap.mp hls
        rcases hat : ((runTrace r ss).at? idx : Option StEntry) with _ | e <;> rw [hat] at hidx
        · cases hidx
        · cases Option.some.inj hidx; exact termSymKemOK_serialize_tr e.st ((at?_entry htr hat).2.1.2.1 e (at?_entry htr hat).2.2)
    · unfold storedSecrets DY.ExecTrace.getLocalStateAt at hsec; simp only [Option.map_map] at hsec
      obtain ⟨idx, _, hidx⟩ := List.mem_filterMap.mp hsec
      rcases hat : ((runTrace r ss).at? idx : Option PQStEntry) with _ | e <;> rw [hat] at hidx
      · cases hidx
      · cases Option.some.inj hidx; exact termSymKemOK_serialize_pq e.st ((at?_entry htr hat).2.1.2.2.2.1 e (at?_entry htr hat).2.2).1
  · unfold plaintextTerms at hpt
    obtain ⟨v, hv_filt, ht_v⟩ := List.mem_flatMap.mp hpt; obtain ⟨hv_vis, hv_kind⟩ := List.mem_filter.mp hv_filt
    obtain ⟨ts, sz, rfl⟩ := matchesEvents_pt_isRand hex.2.2.2 hv_vis (beq_iff_eq.mp hv_kind) ht_v
    exact termSymKemOK_rand i S g (runTrace r ss) ts sz

/-! ## Shared Real-Primitive `.send` Plaintext Non-Collision -/

section SendNoCollision

open DY.Libsignal.Refinement (aesCbcEncryptSymbol ExternCryptoLawsHold)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Composed.Refinement
  (MemoCollisionOn ptEntryAt setupRandomsAt gDhPk gDh gKdf0 gSym0 gKemEncap gKemSS
   concretizeDhPk concretizeDh concretizeKdf concretizeSym concretizeKemEncap concretizeKemSS)
open DY.Libsignal.Composed.Refinement.Cli
  (NextEventCollides PrefixExplainingGhosts RealPrimsMatch)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dhPk ms_pack_dh ms_pack_sym ms_pack_trunc ms_pack_kemEncap ms_pack_kemSS)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (le_length_aesCbcEncrypt)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt prefixTerms_termRandAt)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (RandAt pack_of_view_eq_some memo_entry_inv gamma'_randTerm_32 gamma_randTerm_of_ne_zero)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8
  (Trunc8RowOK prefixTerms_trunc8OK)

/-- Decidable length condition ruling out all non-random `assumedInjective` terms and 32/64-byte
setup/RNG randoms under real primitives. -/
public abbrev GoodSendLenAny (n : Nat) : Prop :=
  0 < n ∧ n ≠ 32 ∧ n ≠ 64 ∧ n ≠ 1568 ∧ (n < 16 ∨ n % 16 ≠ 0) ∧ (n < 8 ∨ 8 < n)

@[expose] public def hasInfix (needle : HwBytes) : HwBytes → Bool
  | [] => needle.isEmpty
  | x :: xs => needle.isPrefixOf (x :: xs) || hasInfix needle xs

@[expose] public def sendInputsValid (tr : List CliEvent) : Bool :=
  tr.all fun e =>
    match e with
    | .env _ => true
    | .run ev =>
      match ev.cmd with
      | .send _ =>
        decide (GoodSendLenAny ev.input.length) &&
        tr.all fun e2 =>
          match e2 with
          | .env _ => true
          | .run rEv => !(hasInfix ev.input rEv.coins)
      | _ => true

private theorem isPrefixOf_of_isPrefix :
    ∀ {a b : HwBytes}, a <+: b → a.isPrefixOf b = true
  | [], _, _ => rfl
  | _ :: _, _, ⟨t, rfl⟩ => by
    simp only [List.cons_append, List.isPrefixOf, beq_self_eq_true, Bool.true_and]
    exact isPrefixOf_of_isPrefix ⟨t, rfl⟩

private theorem hasInfix_append_left {a : HwBytes} :
    ∀ (s : HwBytes) {b : HwBytes}, hasInfix a b = true → hasInfix a (s ++ b) = true
  | [], _, h => h
  | _ :: xs, _, h => by
    simp only [List.cons_append, hasInfix, Bool.or_eq_true]
    exact Or.inr (hasInfix_append_left xs h)

private theorem hasInfix_of_isPrefix {a b : HwBytes} (h : a <+: b) : hasInfix a b = true := by
  cases b with
  | nil =>
    obtain ⟨_, ht⟩ := h
    cases (List.append_eq_nil_iff.mp ht).1
    rfl
  | cons _ _ =>
    simp only [hasInfix, Bool.or_eq_true]
    exact Or.inl (isPrefixOf_of_isPrefix h)

private theorem hasInfix_of_isInfix {a c : HwBytes} (h : a <:+: c) : hasInfix a c = true := by
  obtain ⟨s, t, rfl⟩ := h
  rw [List.append_assoc]
  exact hasInfix_append_left s (hasInfix_of_isPrefix ⟨t, rfl⟩)

private theorem setupRandomsAt_size_32_or_64 {r : ProtocolSetup} {p : Nat × Nat}
    (hne : r.alice ≠ r.bob) (hp : p ∈ setupRandomsAt r) : p.2 = 32 ∨ p.2 = 64 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hne] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk
      rcases hopk with rfl
      exact Or.inl rfl
    · cases hopk

private theorem length_flatMap_cbc_block :
    ∀ (cs : List CryptoGames.CBC.Block),
      (cs.flatMap CryptoGames.CBC.blockToBytesLE).length = 16 * cs.length
  | [] => rfl
  | c :: cs => by
    have h16 : (CryptoGames.CBC.blockToBytesLE c).length = 16 := by
      simp [CryptoGames.CBC.blockToBytesLE]
    simp only [List.flatMap_cons, List.length_append, h16,
      length_flatMap_cbc_block cs, List.length_cons]
    omega

private theorem aesCbcEncrypt_length_mod16
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (p : List (BitVec 8)) :
    (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv p).length % 16 = 0 := by
  let vp : List.Vector (BitVec 8) p.length := ⟨p, rfl⟩
  change ((CryptoGames.CBC.cbcEncrypt (E k) iv
    (CryptoGames.CBC.pkcs7Blocks vp)).toList.flatMap
    CryptoGames.CBC.blockToBytesLE).length % 16 = 0
  rw [length_flatMap_cbc_block]
  omega

private theorem nonRandom_assumedInjective_real_any
    {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {T : ExecTrace} {u sh : DY.Bytes} {v : HwBytes}
    (hlaws : ExternCryptoLawsHold i) (hReal : RealPrimsMatch i)
    (hinj : assumedInjective u = true) (hnot_known : ¬ u.AttackerKnows T)
    (htrunc8 : Trunc8RowOK T (u, sh, gamma i S g u))
    (hrow : SymKemRowOK i S g T (u, sh, v))
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma i S g x.entropy).length = 32)
    (hlen : GoodSendLenAny (gamma i S g u).length) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  obtain ⟨hpos, hne32, _, hne1568, hcbc, htr8⟩ := hlen
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dhPk i S g x]; exact hlaws.x25519_public_key_length _
    exact absurd hg hne32
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dh i S g x]; exact hlaws.x25519_agreement_length _ _
    exact absurd hg hne32
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kdf i S g x]
      exact length_hmacWith_32 (sha256CompressFunction i) _ _
    exact absurd hg hne32
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    rcases hrow.1 x rfl with hak | ⟨hk32, hiv16_le⟩
    · exact absurd hak hnot_known
    · have hiv16 : ((gamma i S g x.iv).take 16).length = 16 := by rw [List.length_take]; omega
      have henc := hReal.2.1 (gamma i S g x.msg) (gamma i S g x.key)
        ((gamma i S g x.iv).take 16) hk32 hiv16
      have hge16 : 16 ≤ (gamma i S g x.pack).length := by
        unfold gamma; rw [ms_pack_sym i S g x]; dsimp only [gSym0, concretizeSym, node]
        change 16 ≤ ((i aesCbcEncryptSymbol
          [gamma i S g x.msg, gamma i S g x.key, (gamma i S g x.iv).take 16]).getD []).length
        rw [henc, Option.getD_some]; exact le_length_aesCbcEncrypt _ _ _ _
      have hmod0 : (gamma i S g x.pack).length % 16 = 0 := by
        unfold gamma; rw [ms_pack_sym i S g x]; dsimp only [gSym0, concretizeSym, node]
        change ((i aesCbcEncryptSymbol
          [gamma i S g x.msg, gamma i S g x.key, (gamma i S g x.iv).take 16]).getD []).length % 16 = 0
        rw [henc, Option.getD_some]; exact aesCbcEncrypt_length_mod16 _ _ _ _
      rcases hcbc with hlt16 | hne0
      · omega
      · exact absurd hmod0 hne0
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    rcases htr8 with hlt8 | hgt8
    · rcases htrunc8 x rfl with hak | hge8
      · exact absurd hak hnot_known
      · dsimp only at hge8; omega
    · have hle8 : (gamma i S g x.pack).length ≤ 8 := by
        have htake : gamma i S g x.pack = (gamma i S g x.input).take 8 := by
          unfold gamma; rw [ms_pack_trunc i S g x]; rfl
        rw [htake]; exact List.length_take_le 8 _
      omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    rcases hrow.2.1 x rfl with hak | hpk1568
    · exact absurd hak hnot_known
    · unfold gamma at hpos hne1568
      rw [ms_pack_kemEncap i S g x] at hpos hne1568
      dsimp only [gKemEncap, concretizeKemEncap] at hpos hne1568
      split at hpos
      · rename_i h32
        let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' i S g x.pk).bytes, hpk1568⟩
        let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' i S g x.entropy).bytes, h32⟩
        have henc := hReal.2.2.2.2.2.1 pkV eV
        change i kyberEncapsSymbol
          [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes] = some _ at henc
        simp only [h32, ↓reduceIte, node, henc, Option.getD_some,
          List.length_take, List.length_append, List.Vector.toList_length] at hne1568
        exact absurd (by decide) hne1568
      · dsimp only [opaqueNode] at hpos; cases hpos
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    rcases hrow.2.2 x rfl with hak | hpk1568
    · exact absurd hak hnot_known
    · have he32 : (gamma' i S g x.entropy).bytes.length = 32 := hss32 x rfl
      let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' i S g x.pk).bytes, hpk1568⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' i S g x.entropy).bytes, he32⟩
      have henc := hReal.2.2.2.2.2.1 pkV eV
      change i kyberEncapsSymbol
        [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes] = some _ at henc
      have hg : (gamma i S g x.pack).length = 32 := by
        unfold gamma; rw [ms_pack_kemSS i S g x]; dsimp only [gKemSS, concretizeKemSS]
        simp only [he32, ↓reduceIte, node, henc, Option.getD_some,
          Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt.realCliHooks_encaps_drop_length]
      exact absurd hg hne32

/-- Generic real-primitive `.send` non-collision theorem for any witness trace satisfying
`sendInputsValid tr = true`. -/
public theorem not_nextEventCollides_send_real_of
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    {trFull evs₁ evs₂ : List CliEvent} {ev : RunEvent}
    (hwf : ProtocolSetupWF r) (hlaws : ExternCryptoLawsHold i) (hReal : RealPrimsMatch i)
    (hvalid : sendInputsValid trFull = true)
    (hsplit : trFull = evs₁ ++ .run ev :: evs₂)
    (hex : Explains i r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides i r S g ss vis evs₁ ev := by
  obtain ⟨peer, hcmd⟩ := hsend
  have hev_mem : CliEvent.run ev ∈ trFull := by
    rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
  have hv := List.all_eq_true.mp hvalid (.run ev) hev_mem
  dsimp only at hv; rw [hcmd] at hv; dsimp only at hv; rw [Bool.and_eq_true] at hv
  have hlen_good : GoodSendLenAny ev.input.length := of_decide_eq_true hv.1
  have hno_infix : ∀ rEv, .run rEv ∈ evs₁ → ¬ (ev.input <:+: rEv.coins) := by
    intro rEv hrEv hinf
    have hrEv_mem : CliEvent.run rEv ∈ trFull := by
      rw [hsplit]; exact List.mem_append_left _ hrEv
    have hc := List.all_eq_true.mp hv.2 (.run rEv) hrEv_mem
    dsimp only at hc; rw [hasInfix_of_isInfix hinf] at hc; cases hc
  unfold NextEventCollides; rw [hcmd]
  rintro ⟨heme, hghosts⟩
  let tr := runTrace r ss
  have hgpt : gamma i S g (randTerm tr.length 32) = ev.input := by
    unfold BytesMatchEntry ptEntryAt at heme; dsimp only [List.map] at heme
    exact List.head_eq_of_cons_eq heme.2
  have hmcol := hghosts g ⟨rfl, vis, hex⟩
  unfold MemoCollisionOn ptEntryAt at hmcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmcol
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hsh_ne, _, hx₁_pts_imp, _, hbytes_eq⟩ := hmcol
  have ⟨hmemo_pt, hgam_pt_σ⟩ := gamma'_randTerm_32 i S g tr.length
  rw [hmemo_pt] at hx₁_new; rcases List.mem_singleton.mp hx₁_new with rfl
  obtain ⟨hx₂_not_pts, hx₂_inj, hx₂_not_known⟩ :=
    hx₁_pts_imp (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hb_sigma : g.σ tr.length 32 = ev.input := hgam_pt_σ.symm.trans hgpt
  have hx₂_bytes : x₂.2.2 = ev.input := hbytes_eq.symm.trans hb_sigma
  have hx₂_in_pre :
      x₂ ∈ (prefixTerms r tr vis).flatMap (fun t => (gamma' i S g t).memo) := by
    rcases List.mem_append.mp hx₂_terms with hpre | hnew
    · exact hpre
    · rw [hmemo_pt] at hnew; rcases List.mem_singleton.mp hnew with rfl
      exact absurd rfl hsh_ne
  obtain ⟨t₀, ht₀, hx₂_memo⟩ := List.mem_flatMap.mp hx₂_in_pre
  rcases x₂ with ⟨u, sh, v⟩
  dsimp only at hx₂_not_pts hx₂_inj hx₂_not_known hx₂_bytes
  cases hx₂_bytes
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv i S g t₀ u sh ev.input hx₂_memo
  have htrunc_row : Trunc8RowOK tr (u, sh, gamma i S g u) := by
    rw [← hgam_u]; exact prefixTerms_trunc8OK hex ht₀ (u, sh, ev.input) hx₂_memo
  have hrow := prefixTerms_symKemOK hwf hex ht₀ (u, sh, ev.input) hx₂_memo
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_real_any hlaws hReal hx₂_inj hx₂_not_known
      htrunc_row hrow hss32 (hgam_u ▸ hlen_good)
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero i S g rnd hsz_ne
  have hb_eq_σ : ev.input = g.σ rnd.timestamp rnd.size := by rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hrnd : RandAt tr rnd.timestamp rnd.size :=
    prefixTerms_termRandAt hex ht₀ u sh ev.input rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r).length
  · have hrnd_s := randAt_of_le_of_lt (runSteps_le ss _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hwf.1 hrnd_s
    have hlen_eq : ev.input.length = rnd.size := by
      rw [hb_eq_σ, hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem,
          hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem]
    rcases setupRandomsAt_size_32_or_64 hwf.1 hsetup_mem with h32 | h64
    · exact hlen_good.2.1 (hlen_eq.trans h32)
    · exact hlen_good.2.2.1 (hlen_eq.trans h64)
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen_eq : ev.input.length = 32 := by
        rw [hb_eq_σ, hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term, hsz32]
      exact hlen_good.2.1 hlen_eq
    · unfold BytesMatchEntry at hbme; rw [hv_lay, hv_terms] at hbme; dsimp only [List.map] at hbme
      have hp_eq : gamma i S g (randTerm rnd.timestamp rnd.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      exact hno_infix rEv hrEv_mem ((by rw [hgam_u, hu_eq_rand, hp_eq] : ev.input = p) ▸ hp_infix)

end SendNoCollision

end Symbolic.BugInjection.Proofs.Common.PtSymKemShared
