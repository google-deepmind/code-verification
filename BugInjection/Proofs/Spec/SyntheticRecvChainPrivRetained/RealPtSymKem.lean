/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.HwKnows
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import Comparse.Basic
import DY.Comparse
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
# `SymKemRowOK` Invariant on `.send` Prefixes of `rcprTrace` (`RealPtSymKem.lean`)

Proves `prefixTerms_symKemOK`: at every `.send` split `rcprTrace = evs₁ ++ .run evSend :: evs₂`
(`k = 1` and `k = 3`), every memo row `(u, sh, v) ∈ (gamma' interp S g t).memo` of any
`t ∈ prefixTerms r (runTrace r ss) vis` satisfies:
- if `u` packs `DY.SymEnc.Enc.SubF`, either `u.AttackerKnows tr` or `key` is `32` bytes and `iv` is
  `≥ 16` bytes;
- if `u` packs `DY.PQKem.Encap.SubF` or `DY.PQKem.SharedSecret.SubF`, either `u.AttackerKnows tr`
  or `pk` is `1568` bytes.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealPtSymKem

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH
  (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles
   HandshakeKeys AliceHandshakeOut BobHandshakeOut zeroSalt pqxdhLabel
   serializedIk agree pqxdhIkm pqxdhKdf aliceAgreement bobAgreement)
open DY.Libsignal.TripleRatchet
  (SessionInfo KeyDir RecvChain TRState TREvent TRSignalMsg parseTrSignalMsg
   lit hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 kdfRk createChain kdfCk chainKeyAt
   trMsgKeys computeMac trHonestWireMsg findRecvChain setRecvChain recvChainFor
   consumeMessageKey spqrB2A)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds Move
   gamma gamma' node opaqueNode concretizeRandom concretizeKemPk gAll gRandom gKemPk
   randTerm rngEntry kyberCoinEntries setupTrace setupPublic runSteps runTrace
   stepView received storedStates storedSecrets principalTerms plaintextTerms prefixTerms
   assumedInjective HwAttackerKnows StepsWF OutputsMatch RunMatches MatchesEventsAt Explains
   runWrapped)
open DY.Libsignal.Composed.Refinement.Cli.UA
  (hwAttackerKnows_implies_attackerKnows_of_explains')
open Symbolic.BugInjection.Proofs.Common443.Census443Memo
  (MemoOK memoOK_lit memoOK_concat memoOK_dhPk memoOK_dhPk_elim memoOK_dh_pack
   memoOK_kdfExtract memoOK_symEnc memoOK_trunc8 memoOK_x25519Key memoOK_kemPk
   memoOK_spqrInit memoOK_spqrInit_elim memoOK_spqrChainKey
   memoOK_spqrSendState memoOK_spqrSendKey_pack memoOK_spqrSendMsg
   memoOK_spqrRecvState_pack memoOK_trWire)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_random ms_pack_kdf)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (bytes_rec_gAll memoOK_concat_elim memoOK_symEnc_elim
   memoOK_kemEncap_fst memoOK_kemEncap_fst_elim memoOK_kemEncap_snd memoOK_kemRejKey
   memoOK_vk memoOK_sign memoOK_spqrRecvKey_pack memoOK_trWire_elim memoOK_of_attackerKnows)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceVis_iniAliceStartTr getMessageSentAt_of_netMsgAt)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (StEntry TREntry PQStEntry PQEvEntry CEvEntry)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (kemDecap_eq_some_iff)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps (exposures_kind encSendEntry_kind)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikB pqskB t1 t2 t3 t4 t3_length)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (ev ev0_cmd_and_exit ev0_bundle_slices ev1_party_cmd ev2_party_cmd append_len at?_mono t1_t2_t3_t4_eq
   step_le_next runSteps_append runSteps_le
   preCond_of_stepIn stepsWF_append_right step_invisible_eq_network
   PeeledCall PeeledValidG peel_evsRangeG r_names_of_realFit setupTrace_eq_t4_real
   evsRange evsRange_self evsRange_lt rcprTrace_take_eq_evsRange nextBundleIds_non_init)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprTrace CliSetupMatchesRealPinned)

attribute [local irreducible] ev

/-! ## 1. `SymKemRowOK` and Term-Algebra Closure -/

def SymKemRowOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ s : DY.SymEnc.Enc.SubF DY.Bytes, x.1 = s.pack →
    x.1.AttackerKnows T ∨
      ((gamma i S g s.key).length = 32 ∧ 16 ≤ (gamma i S g s.iv).length)) ∧
  (∀ c : DY.PQKem.Encap.SubF DY.Bytes, x.1 = c.pack →
    x.1.AttackerKnows T ∨ (gamma i S g c.pk).length = 1568) ∧
  (∀ c : DY.PQKem.SharedSecret.SubF DY.Bytes, x.1 = c.pack →
    x.1.AttackerKnows T ∨ (gamma i S g c.pk).length = 1568)

def TermSymKemOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (b : DY.Bytes) : Prop :=
  MemoOK i S g (SymKemRowOK i S g T) b

section Algebra
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}

private theorem noSymKemRoot {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (y : F DY.Bytes)
    (hp1 : DY.ALaCarte.SubFunctorTC.proj (f := DY.SymEnc.Enc.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) y) = none := by rfl)
    (hp2 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.Encap.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) y) = none := by rfl)
    (hp3 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.SharedSecret.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) y) = none := by rfl) :
    ∀ x : DY.Bytes × DY.Bytes × HwBytes, x.1 = DY.BytesView.pack y → SymKemRowOK i S g T x :=
  fun _ hx =>
    ⟨fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht) hp1),
     fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht) hp2),
     fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht) hp3)⟩

private theorem termSymKemOK_rand (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (ts sz : Nat) :
    TermSymKemOK i S g T (randTerm ts sz) := by
  intro x hx
  unfold randTerm at hx
  rw [ms_pack_random i S g ⟨ts, sz⟩] at hx
  dsimp only [gRandom, concretizeRandom] at hx
  split_ifs at hx
  · cases hx
  · simp only [node, List.flatMap_nil, List.mem_singleton] at hx
    subst hx
    have hno := noSymKemRoot (i := i) (S := S) (g := g) (T := T)
      ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes)
    exact hno _ rfl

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

private theorem termSymKemOK_dh_pack {pk sk : DY.Bytes}
    (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
  memoOK_dh_pack (noSymKemRoot ({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes)) hpk hsk

private theorem termSymKemOK_dh {pk sk : DY.Bytes}
    (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (DY.DiffieHellman.dh pk sk) := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq
    rw [heq] at hv; simp only at hv; subst hv
    split
    · exact termSymKemOK_dh_pack hpk hsk
    · exact termSymKemOK_dh_pack (termSymKemOK_dhPk hsk) (memoOK_dhPk_elim hpk)
  · exact termSymKemOK_dh_pack hpk hsk

private theorem termSymKemOK_kdfExtract {s ikm : DY.Bytes}
    (hs : TermSymKemOK i S g T s) (hikm : TermSymKemOK i S g T ikm) :
    TermSymKemOK i S g T (DY.KdfExtract.kdfExtract s ikm) :=
  memoOK_kdfExtract
    (noSymKemRoot ({ salt := s, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)) hs hikm

private theorem termSymKemOK_symEnc {k iv m : DY.Bytes}
    (hk_len : (gamma i S g k).length = 32)
    (hiv_len : 16 ≤ (gamma i S g iv).length)
    (hk : TermSymKemOK i S g T k) (hiv : TermSymKemOK i S g T iv) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (DY.SymEnc.symEnc k iv m) := by
  refine memoOK_symEnc (fun x hx => ⟨?_, ?_, ?_⟩) hk hiv hm
  · intro s hs
    have heq := DY.BytesView.pack_inj.mp
      ((hx.symm.trans hs) : (({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack) = s.pack)
    cases heq
    exact Or.inr ⟨hk_len, hiv_len⟩
  · intro c hc
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
      ((hx.symm.trans hc) : (({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack) = c.pack))
  · intro c hc
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
      ((hx.symm.trans hc) : (({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack) = c.pack))

private theorem termSymKemOK_symDec {k iv ct m : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : TermSymKemOK i S g T ct) :
    TermSymKemOK i S g T m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
  split at hdec <;> try cases hdec
  next key' iv' msg hx =>
    split_ifs at hdec
    cases hdec
    have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    change ct.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := m } at hx
    rw [hx] at hpv
    rw [← hpv] at hct
    exact memoOK_symEnc_elim (e := ⟨key', iv', m⟩) hct

private theorem termSymKemOK_kemEncap {pk e : DY.Bytes}
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : TermSymKemOK i S g T pk) (he : TermSymKemOK i S g T e) :
    TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).1 ∧
      TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).2 := by
  refine ⟨memoOK_kemEncap_fst (fun x hx => ⟨?_, ?_, ?_⟩) hpk he,
          memoOK_kemEncap_snd (fun x hx => ⟨?_, ?_, ?_⟩) hpk he⟩
  · intro s hs
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
      ((hx.symm.trans hs) : (({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack) = s.pack))
  · intro c hc
    have heq := DY.BytesView.pack_inj.mp
      ((hx.symm.trans hc) : (({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack) = c.pack)
    cases heq; exact Or.inr hpk_len
  · intro c hc
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
      ((hx.symm.trans hc) : (({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack) = c.pack))
  · intro s hs
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
      ((hx.symm.trans hs) : (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack) = s.pack))
  · intro c hc
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
      ((hx.symm.trans hc) : (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack) = c.pack))
  · intro c hc
    have heq := DY.BytesView.pack_inj.mp
      ((hx.symm.trans hc) : (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack) = c.pack)
    cases heq; exact Or.inr hpk_len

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
  memoOK_kemRejKey
    (noSymKemRoot ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes)) hsk hct

private theorem termSymKemOK_trWireMsg {v : UInt8} {rk : DY.Bytes} {c pc : UInt32}
    {ct pq : DY.Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : TermSymKemOK i S g T rk) (hct : TermSymKemOK i S g T ct)
    (hpq : TermSymKemOK i S g T pq) :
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
    have hst' := hst
    rw [hx] at hpv; rw [← hpv] at hst'
    obtain ⟨ha, hp⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
    exact memoOK_spqrChainKey ha hp (termSymKemOK_lit _)
  · exact memoOK_spqrSendKey_pack hst hc

private theorem termSymKemOK_spqrRecv {st msg st' key : DY.Bytes} {idx : UInt32}
    (hst : TermSymKemOK i S g T st) (hmsg : TermSymKemOK i S g T msg)
    (hrecv : DY.Spqr.spqrRecv st msg idx = some (st', key)) :
    TermSymKemOK i S g T st' ∧ TermSymKemOK i S g T key := by
  unfold DY.Spqr.spqrRecv at hrecv
  split at hrecv
  · cases hrecv
  · have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hrecv
      injection hrecv with hrecv'; injection hrecv' with hst_eq hkey; subst hst_eq hkey
      exact ⟨memoOK_spqrRecvState_pack hst hmsg, memoOK_spqrRecvKey_pack hst hmsg⟩
    | some x =>
      rw [hv] at hrecv hp
      rcases x with ⟨authKey, params⟩
      dsimp only at hrecv hp
      have hst' := hst; rw [← hp] at hst'
      obtain ⟨hk, _⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
      cases hd : DY.Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some dir =>
        rw [hd] at hrecv
        injection hrecv with hrecv'; injection hrecv' with hst_eq hkey; subst hst_eq hkey
        refine ⟨memoOK_spqrRecvState_pack hst hmsg, ?_⟩
        split
        · exact termSymKemOK_lit _
        · exact memoOK_spqrChainKey hk (termSymKemOK_lit _) (termSymKemOK_lit _)

private theorem termSymKemOK_hmac {k m : DY.Bytes}
    (hk : TermSymKemOK i S g T k) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (hmac k m) :=
  termSymKemOK_kdfExtract hk hm

private theorem gamma_hmac_len32 (k m : DY.Bytes) :
    (gamma i S g (hmac k m)).length = 32 := by
  change (gamma i S g (({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack)).length = 32
  unfold gamma
  rw [ms_pack_kdf i S g ⟨k, m⟩]
  exact length_hmacWith_32 (sha256CompressFunction i) _ _

private theorem termSymKemOK_hkdfBlock1 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock1 prk info) :=
  termSymKemOK_hmac hp (termSymKemOK_concat hi (termSymKemOK_lit _))

private theorem termSymKemOK_hkdfBlock2 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock2 prk info) :=
  termSymKemOK_hmac hp
    (termSymKemOK_concat (termSymKemOK_hkdfBlock1 hp hi) (termSymKemOK_concat hi (termSymKemOK_lit _)))

private theorem termSymKemOK_hkdfBlock3 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock3 prk info) :=
  termSymKemOK_hmac hp
    (termSymKemOK_concat (termSymKemOK_hkdfBlock2 hp hi) (termSymKemOK_concat hi (termSymKemOK_lit _)))

private theorem termSymKemOK_kdfRk {rk dhOut : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (hdh : TermSymKemOK i S g T dhOut) :
    TermSymKemOK i S g T (kdfRk rk dhOut).1 ∧ TermSymKemOK i S g T (kdfRk rk dhOut).2 :=
  ⟨termSymKemOK_hkdfBlock1 (termSymKemOK_hmac hrk hdh) (termSymKemOK_lit _),
   termSymKemOK_hkdfBlock2 (termSymKemOK_hmac hrk hdh) (termSymKemOK_lit _)⟩

private theorem termSymKemOK_createChain {rk pk sk : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (createChain rk pk sk).1 ∧ TermSymKemOK i S g T (createChain rk pk sk).2 :=
  termSymKemOK_kdfRk hrk (termSymKemOK_dh (memoOK_x25519Key hpk) hsk)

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
      TermSymKemOK i S g T (trMsgKeys pqSalt seed).iv ∧
      (gamma i S g (trMsgKeys pqSalt seed).cipherKey).length = 32 ∧
      16 ≤ (gamma i S g (trMsgKeys pqSalt seed).iv).length := by
  have hp : TermSymKemOK i S g T (hmac pqSalt seed) := termSymKemOK_hmac hpq hs
  have hi : TermSymKemOK i S g T (lit "WhisperMessageKeys") :=
    termSymKemOK_lit ("WhisperMessageKeys".toUTF8)
  have hck32 : (gamma i S g (trMsgKeys pqSalt seed).cipherKey).length = 32 :=
    gamma_hmac_len32 _ _
  have hiv32 : (gamma i S g (trMsgKeys pqSalt seed).iv).length = 32 :=
    gamma_hmac_len32 _ _
  exact ⟨termSymKemOK_hkdfBlock1 hp hi, termSymKemOK_hkdfBlock2 hp hi,
    termSymKemOK_hkdfBlock3 hp hi, hck32, by omega⟩

private theorem termSymKemOK_computeMac {mk sik rik w : DY.Bytes}
    (hmk : TermSymKemOK i S g T mk) (hsik : TermSymKemOK i S g T sik)
    (hrik : TermSymKemOK i S g T rik) (hw : TermSymKemOK i S g T w) :
    TermSymKemOK i S g T (computeMac mk sik rik w) :=
  memoOK_trunc8
    (noSymKemRoot ({ input := hmac mk (DY.Concat.concat sik (DY.Concat.concat rik w)) } :
      DY.Trunc.Trunc8.SubF DY.Bytes))
    (termSymKemOK_hmac hmk (termSymKemOK_concat hsik (termSymKemOK_concat hrik hw)))

private theorem termSymKemOK_trHonestWireMsg {rk ct pq : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (c pc : UInt32)
    (hct : TermSymKemOK i S g T ct) (hpq : TermSymKemOK i S g T pq) :
    TermSymKemOK i S g T (trHonestWireMsg rk c pc ct pq) :=
  termSymKemOK_trWireMsg hrk hct hpq

private local instance termSymKemOK_compat :
    Comparse.BytesCompatiblePred (TermSymKemOK i S g T) where
  pred_empty := by
    simp only [Comparse.BytesLike.empty]; exact termSymKemOK_lit _
  pred_concat := by
    simp only [Comparse.BytesLike.concat]; intro _ _ h1 h2; exact termSymKemOK_concat h1 h2
  pred_split := by
    intro buf j hbuf
    simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf
      exact memoOK_concat_elim hbuf
  pred_fromByteArray := by
    intro b; simp only [Comparse.BytesLike.fromByteArray]; exact termSymKemOK_lit b

private def StateSymKem (st : TRState) : Prop :=
  TermSymKemOK i S g T st.myIk ∧ TermSymKemOK i S g T st.peerIk ∧ TermSymKemOK i S g T st.rk ∧
  TermSymKemOK i S g T st.dhs ∧ TermSymKemOK i S g T st.cks ∧ TermSymKemOK i S g T st.sid ∧
  TermSymKemOK i S g T st.spqr ∧
  ∀ c ∈ st.recv, TermSymKemOK i S g T c.ratchetKey ∧ TermSymKemOK i S g T c.chainKey

private theorem termSymKemOK_serialize_tr (ls : PersistentLocalState.LocalState TRState)
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) :
    TermSymKemOK i S g T (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1,
      ← Comparse.ExtensibleMessageFormat.wf_eq _ (TermSymKemOK i S g T) ls]
  obtain ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩ := hst
  simp [Comparse.ParseableSerializeable.mf, Comparse.ParseableSerializeableNE.mf]
  exact ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩

private theorem termSymKemOK_serialize_pq (ls : PersistentLocalState.LocalState PQXDHState)
    (hsk : TermSymKemOK i S g T ls.state.sk) :
    TermSymKemOK i S g T (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1,
      ← Comparse.ExtensibleMessageFormat.wf_eq _ (TermSymKemOK i S g T) ls]
  simp [Comparse.ParseableSerializeable.mf]
  exact hsk

private def PQKeySymKem (kst : PQXDHState) : Prop :=
  TermSymKemOK i S g T kst.sk ∧
    (kst.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk kst.sk)).length = 1568)

private def PQEventSymKem : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => TermSymKemOK i S g T ikPk ∧ TermSymKemOK i S g T vk
  | _ => True

/-! ## 2. Trace-Entry Invariant & `TSymKem` Hoare Monad -/

private def EntrySymKem (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TermSymKemOK i S g T e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e → StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e → PQKeySymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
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
    {b : DY.Bytes} (hkn : b.AttackerKnows tr) :
    TermSymKemOK i S g T b :=
  memoOK_of_attackerKnows
    (fun x hak => ⟨fun _ _ => Or.inl (DY.Bytes.AttackerKnows_le x.1 _ _ hle hak),
                   fun _ _ => Or.inl (DY.Bytes.AttackerKnows_le x.1 _ _ hle hak),
                   fun _ _ => Or.inl (DY.Bytes.AttackerKnows_le x.1 _ _ hle hak)⟩)
    (fun x hni =>
      ⟨(fun s hs => by
        have hinj : assumedInjective s.pack = true := by unfold assumedInjective; simp [DY.BytesView.view_pack]
        rw [← hs, hni] at hinj; cases hinj),
       (fun c hc => by
        have hinj : assumedInjective c.pack = true := by unfold assumedInjective; simp [DY.BytesView.view_pack]
        rw [← hc, hni] at hinj; cases hinj),
       (fun c hc => by
        have hinj : assumedInjective c.pack = true := by unfold assumedInjective; simp [DY.BytesView.view_pack]
        rw [← hc, hni] at hinj; cases hinj)⟩)
    htr.1 hkn

private theorem traceEntriesSymKem_append {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → TermSymKemOK i S g T b)
    (hent : EntrySymKem (i := i) (S := S) (g := g) (T := T) (TraceEntryHas.inj e))
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append e) := by
  refine ⟨hbase, fun j hj => ?_⟩
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]
    exact htr.2 j hlt
  · have heq : j = tr.length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj
      omega
    subst heq
    simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2,
      DY.Trace.nil_length_not_lt, DY.Trace.length_eq_1,
      DY.Trace.length_eq_2] using hent

private theorem traceEntriesSymKem_at?_net {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : Network.ExecEntryT} (h : (tr.at? j : Option Network.ExecEntryT) = some e) :
    TermSymKemOK i S g T e.msg := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).1 e h
  · cases h

private theorem traceEntriesSymKem_at?_st {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : StEntry} (h : (tr.at? j : Option StEntry) = some e) :
    StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.1 e h
  · cases h

private theorem traceEntriesSymKem_at?_pqst {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : PQStEntry} (h : (tr.at? j : Option PQStEntry) = some e) :
    PQKeySymKem (i := i) (S := S) (g := g) (T := T) e.st.state := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.2.1 e h
  · cases h

private theorem traceEntriesSymKem_at?_pqev {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : PQEvEntry} (h : (tr.at? j : Option PQEvEntry) = some e) :
    PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.2.2 e h
  · cases h

private theorem run_bind_fstS {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 = match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).1 | none => none := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private theorem run_bind_sndS {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val = match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private def TSymKem {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, (x.run tr).2.val ≤ T → TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (x.run tr).2.val ∧
    ∀ a, (x.run tr).1 = some a → Q a

private theorem TSymKem.pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (Pure.pure a) := by
  intro tr _ htr; rw [Traceful.run_pure]; exact ⟨htr, fun _ hb => Option.some.inj hb ▸ ha⟩

private theorem TSymKem.failure {α : Type} {Q : α → Prop} :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (Alternative.failure : Traceful α) := by
  intro tr _ htr; rw [Traceful.run_failure]; exact ⟨htr, fun _ hb => by cases hb⟩

private theorem TSymKem.bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TSymKem (i := i) (S := S) (g := g) (T := T) Q₁ x)
    (hf : ∀ a, Q₁ a → TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (f a)) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (x >>= f) := by
  intro tr hle htr; rw [run_bind_sndS] at hle ⊢; rw [run_bind_fstS]; revert hle
  cases h1 : (x.run tr).1 with
  | none => intro hle; exact ⟨(hx tr hle htr).1, fun _ hb => by cases hb⟩
  | some a =>
    intro hle
    have h1' := hx tr (DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hle) htr
    exact hf a (h1'.2 a h1) (x.run tr).2.val hle h1'.1

private theorem TSymKem.guardP (p : Prop) {_ : Decidable p} :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (@_root_.guard Traceful _ p _) := by
  unfold _root_.guard; split
  · exact TSymKem.pure trivial
  · exact TSymKem.failure

private theorem TSymKem.guardTrace (p : ExecTrace → Bool) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.TripleRatchet.guardTrace p) := by
  intro tr _ htr; unfold DY.Libsignal.TripleRatchet.guardTrace; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.requireTracePredicate (p : ExecTrace → Bool) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.Libsignal.PQXDH.guardTrace p) := by
  intro tr _ htr; unfold DY.Libsignal.PQXDH.guardTrace; simp only [Traceful.run_mk]; split <;> exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.traceLength :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.TripleRatchet.traceLength := by
  intro tr _ htr; unfold DY.Libsignal.TripleRatchet.traceLength; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.getEntry_any {E : Type} [ExecTraceTypes.Has E] (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ : E => True) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.getEntry_net (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun e : Network.ExecEntryT => TermSymKemOK i S g T e.msg) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_net htr he⟩

private theorem TSymKem.getEntry_st (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun e : StEntry => StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_st htr he⟩

private theorem TSymKem.getEntry_pqst (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun e : PQStEntry => PQKeySymKem (i := i) (S := S) (g := g) (T := T) e.st.state) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_pqst htr he⟩

private theorem TSymKem.getEntry_pqev (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun e : PQEvEntry => PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_pqev htr he⟩

private theorem TSymKem.receiveMessage (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (Network.receiveMessage j) := by
  rw [DY.Network.receiveMessage_eq_1]
  exact TSymKem.bind (TSymKem.getEntry_net j) fun _ he => TSymKem.pure he

private theorem TSymKem.getLocalState (p : Participant) (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (StateSymKem (i := i) (S := S) (g := g) (T := T)) (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TSymKem.bind (TSymKem.bind (TSymKem.getEntry_st j) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState TRState => StateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst

private theorem TSymKem.getPQLocalState (p : Participant) (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (PQKeySymKem (i := i) (S := S) (g := g) (T := T)) (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TSymKem.bind (TSymKem.bind (TSymKem.getEntry_pqst j) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState PQXDHState => PQKeySymKem (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst

private theorem TSymKem.getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun sk : DY.Bytes => TermSymKemOK i S g T sk ∧
        (kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk sk)).length = 1568))
      (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  refine TSymKem.bind (TSymKem.getPQLocalState p stateIdx) fun s hst => ?_
  by_cases hk : s.kind = kind
  · subst hk
    exact TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst
  · simp only [_root_.guard, hk, ↓reduceIte]
    exact TSymKem.bind TSymKem.failure fun _ h => False.elim h

private theorem TSymKem.lookupIdentity (p : Participant) (regIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun kv : DY.Bytes × DY.Bytes => TermSymKemOK i S g T kv.1 ∧ TermSymKemOK i S g T kv.2)
      (DY.Libsignal.PQXDH.lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine TSymKem.bind (TSymKem.getEntry_pqev regIdx) fun e he => ?_
  cases hev : e.ev with
  | IdentityRegistered p' _ _ _ => rw [hev] at he; exact TSymKem.bind (TSymKem.guardP (p' = p)) fun _ _ => TSymKem.pure he
  | _ => exact TSymKem.failure

private theorem proj_injS {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

private theorem traceEntriesSymKem_append_rnd {tr : ExecTrace} (n : Nat)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (DY.Random.ExecEntryT.mk n)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (DY.Random.ExecEntryT.mk n) : ExecTrace.Entry) b).trans
      (DY.Random.baseAttackerKnowledge_attackerKnows tr (DY.Random.ExecEntryT.mk n) b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_net {tr : ExecTrace} {msg : DY.Bytes}
    (hm : TermSymKemOK i S g T msg)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (Network.ExecEntryT.mk msg)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun e h => by rw [proj_injS] at h; injection h with h; subst h; exact hm),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (Network.ExecEntryT.mk msg) : ExecTrace.Entry) b).trans
      (DY.Network.baseAttackerKnowledge_attackerKnows tr (Network.ExecEntryT.mk msg) b)
    exact (Eq.mp h1 h0) ▸ hm
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_trSt {tr : ExecTrace} (p : Participant) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨⟨p, st⟩⟩ : StEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h),
     (fun e h => by rw [proj_injS] at h; injection h with h; subst h; exact hst),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : StEntry)
    have h1 := (((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal TRState) tr e.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.State.baseAttackerKnowledge.internal TRState) tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState TRState) tr ⟨⟨p, st⟩⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_pqSt {tr : ExecTrace} (p : Participant) {st : PQXDHState}
    (hst : PQKeySymKem (i := i) (S := S) (g := g) (T := T) st)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨⟨p, st⟩⟩ : PQStEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_injS] at h; injection h with h; subst h; exact hst),
     (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : PQStEntry)
    have h1 := (((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal PQXDHState) tr e.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.State.baseAttackerKnowledge.internal PQXDHState) tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState PQXDHState) tr ⟨⟨p, st⟩⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_trEv {tr : ExecTrace} (ev : TREvent)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨ev⟩ : TREntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_pqEv {tr : ExecTrace} {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨ev⟩ : PQEvEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_injS] at h; injection h with h; subst h; exact hev)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (⟨ev⟩ : PQEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows PQXDHEvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_cEv {tr : ExecTrace} (ev : ComposedEvent)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨ev⟩ : CEvEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr (TraceEntryHas.inj (⟨ev⟩ : CEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows ComposedEvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem TSymKem.genRand (n : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (DY.Random.genRand n) := by
  intro tr _ htr
  rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_rnd n htr, fun _ ha => Option.some.inj ha ▸ termSymKemOK_rand i S g T tr.length n⟩

private theorem TSymKem.sendMessage {msg : DY.Bytes} (hm : TermSymKemOK i S g T msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (Network.sendMessage msg) := by
  intro tr _ htr
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesSymKem_append_net hm htr, fun _ _ => trivial⟩

private theorem TSymKem.storeLocalState (p : Participant) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (PersistentLocalState.storeLocalState p st) := by
  intro tr _ htr
  rw [DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesSymKem_append_trSt p hst htr, fun _ _ => trivial⟩

private theorem TSymKem.logEvent (ev : TREvent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_trEv ev htr, fun _ _ => trivial⟩

private theorem TSymKem.logPQEvent {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_pqEv hev htr, fun _ _ => trivial⟩

private theorem TSymKem.logCEvent (ev : ComposedEvent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_cEv ev htr, fun _ _ => trivial⟩

/-! ## 3. Setup Trace `t4` and Triple-Ratchet / Handshake Transitions -/

private theorem traceEntriesSymKem_t4
    (hpq1568 : (gamma i S g (DY.PQKem.kemPk pqskB)).length = 1568) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t4 := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := t1_t2_t3_t4_eq
  have h1 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t1 := by
    rw [ht1]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd]
    rw [DY.Trace.length_eq_1]
    have hsk := termSymKemOK_rand i S g T 0 32
    refine traceEntriesSymKem_append_pqSt "alice" ⟨hsk, by rintro ⟨⟩⟩ ?_
    refine traceEntriesSymKem_append_net (memoOK_vk hsk) ?_
    refine traceEntriesSymKem_append_net (termSymKemOK_dhPk hsk) ?_
    refine traceEntriesSymKem_append_pqEv (ev := .IdentityRegistered "alice" _ _ true)
      ⟨termSymKemOK_dhPk hsk, memoOK_vk hsk⟩ ?_
    exact traceEntriesSymKem_append_rnd 32 traceEntriesSymKem_nil
  have h2 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t2 := by
    rw [ht2]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
    have hsk := termSymKemOK_rand i S g T t1.length 32
    refine traceEntriesSymKem_append_pqSt "bob" ⟨hsk, by rintro ⟨⟩⟩ ?_
    refine traceEntriesSymKem_append_net (memoOK_vk hsk) ?_
    refine traceEntriesSymKem_append_net (termSymKemOK_dhPk hsk) ?_
    refine traceEntriesSymKem_append_pqEv (ev := .IdentityRegistered "bob" _ _ true)
      ⟨termSymKemOK_dhPk hsk, memoOK_vk hsk⟩ ?_
    exact traceEntriesSymKem_append_rnd 32 h1
  have hikB : TermSymKemOK i S g T ikB := termSymKemOK_rand i S g T 5 32
  have h3 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t3 := by
    rw [ht3]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr]
    have hspk := termSymKemOK_rand i S g T t2.length 32
    have hnonce := termSymKemOK_rand i S g T (t2.length + 1) 64
    refine traceEntriesSymKem_append_net
      (memoOK_sign hikB hnonce (termSymKemOK_concat (termSymKemOK_lit _) (termSymKemOK_dhPk hspk))) ?_
    refine traceEntriesSymKem_append_net (termSymKemOK_dhPk hspk) ?_
    refine traceEntriesSymKem_append_pqSt "bob" ⟨hspk, by rintro ⟨⟩⟩ ?_
    refine traceEntriesSymKem_append_pqEv (ev := .SignedPrekeyPublished "bob" _) trivial ?_
    exact traceEntriesSymKem_append_rnd 64 (traceEntriesSymKem_append_rnd 32 h2)
  rw [ht4]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr]
  have hpqsk : TermSymKemOK i S g T (Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd t3.length 64) :=
    termSymKemOK_rand i S g T t3.length 64
  have hnonce := termSymKemOK_rand i S g T (t3.length + 1) 64
  have hpq1568' : (gamma i S g (DY.PQKem.kemPk (Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd t3.length 64))).length = 1568 := by
    rw [t3_length]; exact hpq1568
  refine traceEntriesSymKem_append_net
    (memoOK_sign hikB hnonce (termSymKemOK_concat (termSymKemOK_lit _) (memoOK_kemPk hpqsk))) ?_
  refine traceEntriesSymKem_append_net (memoOK_kemPk hpqsk) ?_
  refine traceEntriesSymKem_append_pqSt "bob" ⟨hpqsk, fun _ => hpq1568'⟩ ?_
  refine traceEntriesSymKem_append_pqEv (ev := .PQPrekeyPublished "bob" _) trivial ?_
  exact traceEntriesSymKem_append_rnd 64 (traceEntriesSymKem_append_rnd 64 h3)

private def TRSignalMsgSymKem (msg : TRSignalMsg) : Prop :=
  TermSymKemOK i S g T msg.wire ∧ TermSymKemOK i S g T msg.mac ∧
  TermSymKemOK i S g T msg.ratchetKey ∧ TermSymKemOK i S g T msg.ciphertext ∧
  TermSymKemOK i S g T msg.pqRatchet

private theorem termSymKemOK_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : TermSymKemOK i S g T t) (hp : parseTrSignalMsg t = some msg) :
    TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T) msg := by
  unfold parseTrSignalMsg at hp
  simp only [bind, Option.bind] at hp
  split at hp <;> try cases hp
  next p hsp =>
    rcases p with ⟨wire, mac⟩
    rw [← DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp] at ht
    obtain ⟨hw, hm⟩ := memoOK_concat_elim ht
    dsimp only at hp
    split at hp <;> try cases hp
    next x hx =>
      have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
      change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hx
      rw [hx] at hpv
      have hwf := hw; rw [← hpv] at hwf
      have h3 := memoOK_trWire_elim (w := x) hwf
      exact ⟨hw, hm, h3.1, h3.2.1, h3.2.2⟩

private theorem TSymKem.receiveSignalMsg (msgIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine TSymKem.bind (TSymKem.receiveMessage msgIdx) fun t ht => ?_
  split
  · next msg hp =>
    exact TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.pure (termSymKemOK_parseTrSignalMsg ht hp)
  · exact TSymKem.failure

private def ChainSymKem (c : RecvChain) : Prop :=
  TermSymKemOK i S g T c.ratchetKey ∧ TermSymKemOK i S g T c.chainKey

private theorem termSymKemOK_findRecvChain {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (hf : findRecvChain st.recv pk = some c) :
    ChainSymKem (i := i) (S := S) (g := g) (T := T) c :=
  hst.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)

private theorem termSymKemOK_recvChainFor {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) (hpk : TermSymKemOK i S g T pk)
    (hr : recvChainFor st.toDRState pk = some (c, b)) :
    ChainSymKem (i := i) (S := S) (g := g) (T := T) c := by
  unfold recvChainFor at hr; split at hr
  · next c' hf =>
    injection hr with hr; injection hr with hc _; subst hc
    exact termSymKemOK_findRecvChain hst hf
  · split at hr
    · cases hr
    · injection hr with hr; injection hr with hc _; subst hc
      exact ⟨hpk, (termSymKemOK_createChain hst.2.2.1 hpk hst.2.2.2.1).2⟩

private theorem TSymKem.dhRatchetStep {st : TRState} {pk : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) (hpk : TermSymKemOK i S g T pk) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun p : TRState × RecvChain =>
        StateSymKem (i := i) (S := S) (g := g) (T := T) p.1 ∧
        ChainSymKem (i := i) (S := S) (g := g) (T := T) p.2)
      (DY.Libsignal.TripleRatchet.dhRatchetStep st pk) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  refine TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.bind (TSymKem.genRand 32) fun dhs hdhs => ?_
  have hc1 := termSymKemOK_createChain hst.2.2.1 hpk hst.2.2.2.1
  have hc2 := termSymKemOK_createChain hc1.1 hpk hdhs
  have hc_new : ChainSymKem (i := i) (S := S) (g := g) (T := T)
      { ratchetKey := pk, chainKey := (createChain st.rk pk st.dhs).2, index := 0, rIdx := st.rIdx + 2 } :=
    ⟨hpk, hc1.2⟩
  refine TSymKem.pure ⟨⟨hst.1, hst.2.1, hc2.1, hdhs, hc2.2, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1,
    fun c' hc' => ?_⟩, hc_new⟩
  rcases List.mem_append.mp (List.mem_of_mem_drop hc') with hmem | hmem
  · exact hst.2.2.2.2.2.2.2 c' hmem
  · rcases List.mem_singleton.mp hmem with rfl; exact hc_new

private theorem TSymKem.ensureReceiverChain {st : TRState} {pk : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) (hpk : TermSymKemOK i S g T pk) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun p : TRState × RecvChain × Bool =>
        StateSymKem (i := i) (S := S) (g := g) (T := T) p.1 ∧
        ChainSymKem (i := i) (S := S) (g := g) (T := T) p.2.1)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]; split
  · next c hr => exact TSymKem.pure ⟨hst, termSymKemOK_recvChainFor hst hpk hr⟩
  · exact TSymKem.bind (TSymKem.dhRatchetStep hst hpk) fun ⟨_, _⟩ h => TSymKem.pure h
  · exact TSymKem.failure

private theorem termSymKemOK_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : ChainSymKem (i := i) (S := S) (g := g) (T := T) c)
    (hcm : consumeMessageKey c counter = some (seed, c')) :
    TermSymKemOK i S g T seed ∧ ChainSymKem (i := i) (S := S) (g := g) (T := T) c' := by
  unfold consumeMessageKey at hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  have hck := termSymKemOK_kdfCk (termSymKemOK_chainKeyAt (counter.toNat - c.index.toNat) hc.2)
  exact ⟨hck.2, hc.1, hck.1⟩

private theorem stateSymKem_setRecvChain {st : TRState} {c' : RecvChain} {spqr' : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (hc' : ChainSymKem (i := i) (S := S) (g := g) (T := T) c')
    (hspqr' : TermSymKemOK i S g T spqr') :
    StateSymKem (i := i) (S := S) (g := g) (T := T)
      { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', fun c hc => ?_⟩
  unfold setRecvChain at hc
  obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc
  split at heq <;> subst heq
  · exact hc'
  · exact hst.2.2.2.2.2.2.2 c₀ hc₀

private theorem TSymKem.verifyMacAndDecrypt {st : TRState} {msg : TRSignalMsg} {pqSalt seed : DY.Bytes}
    (hmsg : TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T) msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  refine TSymKem.bind (TSymKem.guardP _) fun _ _ tr _ htr => by
    erw [Traceful.run_mk]
    exact ⟨htr, fun _ hm => termSymKemOK_symDec hm hmsg.2.2.2.1⟩

private theorem TSymKem.logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat),
      TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0 => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; exact TSymKem.pure trivial
  | ck, n, k + 1 => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact TSymKem.bind (TSymKem.logEvent _) fun _ _ =>
      TSymKem.logSkippedKeys s pk rIdx src (kdfCk ck).1 (n + 1) k

private theorem TSymKem.logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  TSymKem.bind (TSymKem.logEvent _) fun _ _ => TSymKem.storeLocalState me hst

private theorem TSymKem.messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst =>
    TSymKem.bind (TSymKem.guardP _) fun _ _ =>
    TSymKem.bind (TSymKem.genRand 32) fun m hm =>
    TSymKem.bind (TSymKem.genRand coinsLen) fun coins hcoins => ?_
  have hspqr := termSymKemOK_spqrSend hst.2.2.2.2.2.2.1 hcoins
  refine TSymKem.bind (TSymKem.sendMessage hspqr.2.1) fun _ _ =>
    TSymKem.bind (TSymKem.receiveMessage pqIdx) fun pqSalt hpqSalt =>
    TSymKem.bind (TSymKem.logEvent _) fun _ _ => ?_
  have hck := termSymKemOK_kdfCk hst.2.2.2.2.1
  obtain ⟨hk_c, hk_m, hk_iv, hlen_c, hlen_iv⟩ := termSymKemOK_trMsgKeys hpqSalt hck.2
  have hwire := termSymKemOK_trHonestWireMsg (termSymKemOK_dhPk hst.2.2.2.1) st.ns st.pn
    (termSymKemOK_symEnc hlen_c hlen_iv hk_c hk_iv hm) hspqr.2.2
  exact TSymKem.bind (TSymKem.logMessageKeyAndStore me _ .sender _ _ _ _ _
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hck.1, hst.2.2.2.2.2.1, hspqr.1, hst.2.2.2.2.2.2.2⟩)
    fun _ _ => TSymKem.sendMessage
      (termSymKemOK_concat hwire (termSymKemOK_computeMac hk_m hst.1 hst.2.1 hwire))

private theorem TSymKem.messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) :=
  TSymKem.bind (TSymKem.getLocalState me stateIdx) fun _ _ =>
    TSymKem.bind (TSymKem.genRand 32) fun _ _ => TSymKem.failure

private theorem TSymKem.messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) :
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
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m _ => ?_
      have hrest : TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
          (do DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
              DY.ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx stateIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) :=
        TSymKem.bind (TSymKem.logSkippedKeys _ _ _ _ _ _ _) fun _ _ =>
          TSymKem.bind (TSymKem.logEvent _) fun _ _ =>
          TSymKem.logMessageKeyAndStore me _ .receiver _ _ _ _ _ (stateSymKem_setRecvChain hst hc' hspqr')
      split
      · exact TSymKem.bind (TSymKem.logEvent _) fun _ _ => TSymKem.bind (TSymKem.logEvent _) fun _ _ => hrest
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
    TSymKem.bind (TSymKem.getEntry_any (E := TREntry) skippedKeyEventIdx) fun _ _ => ?_
  split
  · refine TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.bind (TSymKem.guardTrace _) fun _ _ => ?_
    split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termSymKemOK_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      exact TSymKem.bind (TSymKem.sendMessage hkey) fun _ _ =>
        TSymKem.bind (TSymKem.receiveMessage pqIdx) fun _ _ =>
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun _ _ =>
        TSymKem.bind (TSymKem.logEvent _) fun _ _ =>
        TSymKem.bind (TSymKem.logEvent _) fun _ _ =>
        TSymKem.logMessageKeyAndStore me _ .receiver _ _ _ _ _
          ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', hst.2.2.2.2.2.2.2⟩
    · exact TSymKem.failure
  · exact TSymKem.failure

private theorem termSymKemOK_serializedIk {pk : DY.Bytes} (hpk : TermSymKemOK i S g T pk) :
    TermSymKemOK i S g T (serializedIk pk) :=
  termSymKemOK_concat (termSymKemOK_lit _) hpk

private theorem termSymKemOK_agree {pk sk : DY.Bytes}
    (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (agree pk sk) :=
  termSymKemOK_dh (memoOK_x25519Key hpk) hsk

private theorem termSymKemOK_pqxdhIkm {dh1 dh2 dh3 : DY.Bytes} {dh4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : TermSymKemOK i S g T dh1) (h2 : TermSymKemOK i S g T dh2) (h3 : TermSymKemOK i S g T dh3)
    (h4 : ∀ x, dh4 = some x → TermSymKemOK i S g T x) (hss : TermSymKemOK i S g T ss) :
    TermSymKemOK i S g T (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm
  refine termSymKemOK_concat (termSymKemOK_lit _)
    (termSymKemOK_concat h1 (termSymKemOK_concat h2 (termSymKemOK_concat h3 ?_)))
  cases dh4 with
  | none => exact hss
  | some d => exact termSymKemOK_concat (h4 d rfl) hss

private theorem termSymKemOK_pqxdhKdf {ikm : DY.Bytes} (hikm : TermSymKemOK i S g T ikm) :
    TermSymKemOK i S g T (pqxdhKdf ikm).rk ∧
      TermSymKemOK i S g T (pqxdhKdf ikm).ck ∧
      TermSymKemOK i S g T (pqxdhKdf ikm).pqr := by
  have hprk : TermSymKemOK i S g T (hmac zeroSalt ikm) := termSymKemOK_hmac (termSymKemOK_lit _) hikm
  have hinfo : TermSymKemOK i S g T pqxdhLabel := termSymKemOK_lit _
  exact ⟨termSymKemOK_hkdfBlock1 hprk hinfo, termSymKemOK_hkdfBlock2 hprk hinfo, termSymKemOK_hkdfBlock3 hprk hinfo⟩

private theorem termSymKemOK_aliceAgreement {ikA ek ikBPk spk pqpk : DY.Bytes}
    {opk : Option DY.Bytes} {entropy : DY.Bytes}
    (hpq1568 : (gamma i S g pqpk).length = 1568)
    (hikA : TermSymKemOK i S g T ikA) (hek : TermSymKemOK i S g T ek)
    (hikB : TermSymKemOK i S g T ikBPk) (hspk : TermSymKemOK i S g T spk)
    (hpqpk : TermSymKemOK i S g T pqpk)
    (hopk : ∀ o, opk = some o → TermSymKemOK i S g T o)
    (hent : TermSymKemOK i S g T entropy) :
    TermSymKemOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).1 ∧
      TermSymKemOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.rk ∧
      TermSymKemOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.ck ∧
      TermSymKemOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.pqr := by
  unfold aliceAgreement
  obtain ⟨hct, hss⟩ := termSymKemOK_kemEncap hpq1568 hpqpk hent
  have hikm : TermSymKemOK i S g T
      (pqxdhIkm (agree spk ikA) (agree ikBPk ek) (agree spk ek) (opk.map (agree · ek))
        (DY.PQKem.kemEncap pqpk entropy).2) := by
    refine termSymKemOK_pqxdhIkm
      (termSymKemOK_agree hspk hikA) (termSymKemOK_agree hikB hek) (termSymKemOK_agree hspk hek) ?_ hss
    intro d hd; cases opk with
    | none => cases hd
    | some o =>
      simp only [Option.map_some, Option.some.injEq] at hd; subst hd
      exact termSymKemOK_agree (hopk o rfl) hek
  obtain ⟨hrk, hck, hpqr⟩ := termSymKemOK_pqxdhKdf hikm
  exact ⟨hct, hrk, hck, hpqr⟩

private theorem termSymKemOK_bobAgreement {ikB spkSk pqsk : DY.Bytes}
    {opkSk : Option DY.Bytes} {ikAPk ek ct : DY.Bytes} {keys : HandshakeKeys}
    (hpq1568 : (gamma i S g (DY.PQKem.kemPk pqsk)).length = 1568)
    (hikB : TermSymKemOK i S g T ikB) (hspkSk : TermSymKemOK i S g T spkSk)
    (hpqsk : TermSymKemOK i S g T pqsk)
    (hopkSk : ∀ o, opkSk = some o → TermSymKemOK i S g T o)
    (hikA : TermSymKemOK i S g T ikAPk) (hek : TermSymKemOK i S g T ek)
    (hct : TermSymKemOK i S g T ct)
    (hba : bobAgreement ikB spkSk pqsk opkSk ikAPk ek ct = some keys) :
    TermSymKemOK i S g T keys.rk ∧ TermSymKemOK i S g T keys.ck ∧ TermSymKemOK i S g T keys.pqr := by
  unfold bobAgreement at hba
  simp only [Pure.pure, Option.some.injEq] at hba
  subst hba
  have hss : TermSymKemOK i S g T
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD
        (DY.PQKem.kemRejKey pqsk ct)) := by
    rcases hdec : DY.PQKem.kemDecap pqsk ct with _ | ss
    · exact termSymKemOK_kemRejKey hpqsk hct
    · exact termSymKemOK_kemDecap hpq1568 hdec hct
  have hdh4 : ∀ x, (opkSk.map fun o => agree ek o) = some x → TermSymKemOK i S g T x := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact termSymKemOK_agree hek (hopkSk o ho)
  exact termSymKemOK_pqxdhKdf
    (termSymKemOK_pqxdhIkm (termSymKemOK_agree hikA hspkSk) (termSymKemOK_agree hek hikB)
      (termSymKemOK_agree hek hspkSk) hdh4 hss)

private def BobHandshakeSymKem (o : BobHandshakeOut) : Prop :=
  TermSymKemOK i S g T o.ikA ∧ TermSymKemOK i S g T o.ikB ∧ TermSymKemOK i S g T o.spkSk ∧
  TermSymKemOK i S g T o.keys.rk ∧ TermSymKemOK i S g T o.keys.ck ∧
  TermSymKemOK i S g T o.keys.pqr ∧ TermSymKemOK i S g T o.ek

private theorem TSymKem.bobHandshake (b a : Participant) (h : BobKeyHandles)
    (regIdxA ekIdx ctIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (BobHandshakeSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.bobHandshake b a h regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  apply TSymKem.bind (TSymKem.getKey b h.ik .identity); intro ikB hikB
  apply TSymKem.bind (TSymKem.getKey b h.spk .signedPrekey); intro spkSk hspkSk
  apply TSymKem.bind (TSymKem.getKey b h.pqspk .pqPrekey); intro pqsk hpqsk
  cases h.opk <;> dsimp only
  · apply TSymKem.bind (TSymKem.pure (Q := fun opkSk : Option DY.Bytes =>
        ∀ o, opkSk = some o → TermSymKemOK i S g T o) (fun _ hc => by cases hc)); intro _ hopk
    apply TSymKem.bind (TSymKem.lookupIdentity a regIdxA); intro p hkv
    rcases p with ⟨_, _⟩; dsimp only
    apply TSymKem.bind (TSymKem.receiveMessage ekIdx); intro ek hek
    apply TSymKem.bind (TSymKem.receiveMessage ctIdx); intro ct hct
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    split
    · next keys hba =>
      obtain ⟨hrk, hck, hpqr⟩ :=
        termSymKemOK_bobAgreement (hpqsk.2 rfl) hikB.1 hspkSk.1 hpqsk.1 hopk hkv.1 hek hct hba
      exact TSymKem.pure ⟨hkv.1, termSymKemOK_dhPk hikB.1, hspkSk.1, hrk, hck, hpqr, hek⟩
    · exact TSymKem.failure
  · apply TSymKem.bind (TSymKem.getKey b _ .oneTimePrekey); intro o ho
    apply TSymKem.bind (TSymKem.pure (Q := fun opkSk : Option DY.Bytes =>
        ∀ o', opkSk = some o' → TermSymKemOK i S g T o') (fun _ hc => Option.some.inj hc ▸ ho.1)); intro _ hopk
    apply TSymKem.bind (TSymKem.lookupIdentity a regIdxA); intro p hkv
    rcases p with ⟨_, _⟩; dsimp only
    apply TSymKem.bind (TSymKem.receiveMessage ekIdx); intro ek hek
    apply TSymKem.bind (TSymKem.receiveMessage ctIdx); intro ct hct
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    split
    · next keys hba =>
      obtain ⟨hrk, hck, hpqr⟩ :=
        termSymKemOK_bobAgreement (hpqsk.2 rfl) hikB.1 hspkSk.1 hpqsk.1 hopk hkv.1 hek hct hba
      exact TSymKem.pure ⟨hkv.1, termSymKemOK_dhPk hikB.1, hspkSk.1, hrk, hck, hpqr, hek⟩
    · exact TSymKem.failure

private theorem TSymKem.bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.bobStart_eq_inline]
  refine TSymKem.bind (TSymKem.bobHandshake b a kh regIdxA mh.ek mh.ct) fun o ho =>
    TSymKem.bind (TSymKem.receiveSignalMsg mh.msg) fun msg hmsg => ?_
  rcases ho with ⟨hikA, hikB, hspkSk, hrk, hck, hpqr, _⟩
  have hst0 : StateSymKem (i := i) (S := S) (g := g) (T := T)
      { peer := a, myIk := serializedIk o.ikB, peerIk := serializedIk o.ikA,
        rk := o.keys.rk, dhs := o.spkSk, cks := o.keys.ck,
        ns := 0, pn := 0, sid := DY.Concat.concat (DY.X25519.normalizeX25519Key msg.ratchetKey) o.keys.rk,
        initiator := false, rIdx := 0, recv := [], spqr := DY.Spqr.spqrInit o.keys.pqr spqrB2A } :=
    ⟨termSymKemOK_serializedIk hikB, termSymKemOK_serializedIk hikA, hrk, hspkSk, hck,
     termSymKemOK_concat (memoOK_x25519Key hmsg.2.2.1) hrk,
     memoOK_spqrInit hpqr (termSymKemOK_lit _), fun _ hmem => nomatch hmem⟩
  refine TSymKem.bind (TSymKem.ensureReceiverChain hst0 hmsg.2.2.1) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
  dsimp only; split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termSymKemOK_consumeMessageKey hc hcm; split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termSymKemOK_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      refine TSymKem.bind (TSymKem.sendMessage hkey) fun _ _ =>
        TSymKem.bind (TSymKem.receiveMessage pqIdx) fun pqSalt _ =>
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m _ => ?_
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
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) := by
        intro doneIdx
        have hfin : ∀ _ : Bool, TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
            (do DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
                let skipped := msg.counter.toNat - c.index.toNat
                let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
                DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
                DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
                DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx
                  { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun _ =>
          TSymKem.bind (TSymKem.logCEvent _) fun _ _ =>
          TSymKem.bind TSymKem.traceLength fun _ _ =>
          TSymKem.bind (TSymKem.logSkippedKeys _ _ _ _ _ _ _) fun _ _ =>
          TSymKem.bind (TSymKem.logEvent _) fun _ _ =>
          TSymKem.logMessageKeyAndStore b _ .receiver _ _ _ _ _ (stateSymKem_setRecvChain hst hc' hspqr')
        split
        · exact TSymKem.bind (TSymKem.logEvent _) fun _ _ => TSymKem.bind (TSymKem.logEvent _) fun _ _ => hfin true
        · exact hfin false
      have hek_ev : PQEventSymKem (i := i) (S := S) (g := g) (T := T)
          (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) := trivial
      cases o.opk <;> dsimp only
      · exact TSymKem.bind TSymKem.traceLength fun doneIdx _ =>
          TSymKem.bind (TSymKem.logPQEvent hek_ev) fun _ _ => htail doneIdx
      · exact TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
          TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ =>
          TSymKem.bind TSymKem.traceLength fun doneIdx _ =>
          TSymKem.bind (TSymKem.logPQEvent hek_ev) fun _ _ => htail doneIdx
    · exact TSymKem.failure
  · exact TSymKem.failure

private theorem traceEntriesSymKem_aliceStartTrOfOut
    (tr₀ : ExecTrace) (a b : Participant)
    {ikA ikBPk spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hpq1568 : (gamma i S g pqpk).length = 1568)
    (hikA : TermSymKemOK i S g T ikA)
    (hikB : TermSymKemOK i S g T ikBPk)
    (hspk : TermSymKemOK i S g T spk)
    (hpqpk : TermSymKemOK i S g T pqpk)
    (hopk : ∀ u, opk = some u → TermSymKemOK i S g T u)
    (htr₀ : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (Symbolic.Swarm.CREF.aliceStartTrOfOut tr₀ a b
        (Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr₀ ikA ikBPk spk pqpk opk)) := by
  have hek : TermSymKemOK i S g T (Symbolic.Swarm.COMPOSED.CompTrace.mkRand tr₀.length 32) :=
    termSymKemOK_rand i S g T tr₀.length 32
  have hent : TermSymKemOK i S g T (Symbolic.Swarm.COMPOSED.CompTrace.mkRand (tr₀.length + 1) 32) :=
    termSymKemOK_rand i S g T (tr₀.length + 1) 32
  have hdhsA : TermSymKemOK i S g T (randTerm (tr₀.length + 2) 32) :=
    termSymKemOK_rand i S g T (tr₀.length + 2) 32
  obtain ⟨hct, hrk, hck, hpqr⟩ :=
    termSymKemOK_aliceAgreement hpq1568 hikA hek hikB hspk hpqpk hopk hent
  obtain ⟨hrkA, hcksA⟩ := termSymKemOK_createChain hrk hspk hdhsA
  have hstA : StateSymKem (i := i) (S := S) (g := g) (T := T)
      (Symbolic.Swarm.CREF.aliceStartState tr₀ b
        (Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr₀ ikA ikBPk spk pqpk opk)) := by
    refine ⟨termSymKemOK_serializedIk (termSymKemOK_dhPk hikA),
      termSymKemOK_serializedIk hikB, hrkA, hdhsA, hcksA,
      termSymKemOK_concat (termSymKemOK_dhPk hdhsA) hrk,
      memoOK_spqrInit hpqr (termSymKemOK_lit _), ?_⟩
    intro c hc
    rcases List.mem_singleton.mp hc with rfl
    exact ⟨hspk, hck⟩
  unfold Symbolic.Swarm.CREF.aliceStartTrOfOut
  dsimp only
  refine traceEntriesSymKem_append_trSt a hstA ?_
  refine traceEntriesSymKem_append_cEv _ ?_
  refine traceEntriesSymKem_append_trEv _ ?_
  refine traceEntriesSymKem_append_pqEv (ev := .AliceDone a b _ _ _ _ _ _ _ _) trivial ?_
  refine traceEntriesSymKem_append_net hct ?_
  refine traceEntriesSymKem_append_net (termSymKemOK_dhPk hek) ?_
  exact traceEntriesSymKem_append_rnd 32
    (traceEntriesSymKem_append_rnd 32 (traceEntriesSymKem_append_rnd 32 htr₀))

private theorem stepsWF_of_append : ∀ {a b : List Step} {tr : ExecTrace},
    StepsWF (a ++ b) tr → StepsWF a tr
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, h.2.1, stepsWF_of_append h.2.2⟩

private theorem traceEntriesSymKem_runSteps_network
    (pre : List Step) : ∀ {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      StepsWF pre tr →
      runSteps pre tr ≤ T →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (runSteps pre tr) := by
  induction pre with
  | nil => intro _ _ _ _ htr; exact htr
  | cons x xs ih =>
    intro tr hnet hwf hle htr
    obtain ⟨msg, rfl⟩ := hnet x List.mem_cons_self
    obtain ⟨hpre, _, hwf_xs⟩ := hwf
    have hkn : msg.AttackerKnows tr := preCond_of_stepIn DY.Network.reachability msg tr hpre
    have hle_tr : tr ≤ T :=
      DY.Trace.le_trans _ _ _
        (DY.Trace.le_trans _ _ _ (step_le_next _ tr) (runSteps_le xs _)) hle
    have hm : TermSymKemOK i S g T msg := traceEntriesSymKem_knows hle_tr htr hkn
    have htr1 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
        ((Step.network msg).next tr) := by
      rw [next_network]; exact traceEntriesSymKem_append_net hm htr
    exact ih (fun y hy => hnet y (List.mem_cons_of_mem _ hy)) hwf_xs hle htr1

private theorem traceEntriesSymKem_call0
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {tr₀ : ExecTrace} {s : Step} {v : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (i, W) r)
    (hrm : RunMatches i r S g tr₀ s (ev 0) v none)
    (htr₀ : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr₀) := by
  have hnames := r_names_of_realFit hfit
  obtain ⟨hparty_ev0, hcmd_ev0, hexit_ev0, _⟩ := ev0_cmd_and_exit
  obtain ⟨_, hparty, hfits, hpeer, hok, _, hvis_eq,
    inp, drs, outs, hv_split, hbm_in, _, hout, _, _⟩ := hrm
  rw [hparty_ev0] at hparty
  rw [hcmd_ev0] at hfits
  cases hs : s with
  | aliceStart a b idS regB bh =>
    rw [hs] at hparty hpeer hok hvis_eq
    rcases Option.some.inj hparty.symm with rfl
    have hb_eq : b = "bob" := by simpa [Step.MatchesSetupPeer, hnames.2] using hpeer
    subst hb_eq
    have hnext_mv : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ =
        (Move.aliceStart "alice" "bob" idS regB bh 35).next tr₀ := by
      rw [Symbolic.Swarm.CREF.b5_aliceStart_next]
      dsimp only [Step.next, Step.toInput]
      erw [Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next]
    obtain ⟨o0_ok, ho0_ok⟩ := Symbolic.Proofs.Swarm.UA.XlateSteps.aliceStart_ok_trOfOut hok
    have hlen_o0 : (Symbolic.Swarm.CREF.aliceStartTrOfOut tr₀ "alice" "bob" o0_ok).length =
        tr₀.length + 9 :=
      Symbolic.Swarm.CREF.length_iniAliceStartTr tr₀ "alice" "bob" o0_ok
    rcases Symbolic.Swarm.CREF.aliceStart_next_cases "alice" "bob" idS regB bh 35 tr₀ with
      h0 | h1 | ⟨ik_a, ik_b, vk_b, spk, spkSig, pqpk, pqpkSig, opk, honest,
        hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, h3⟩
    · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
    · have := (append_len tr₀ (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).symm.trans
        ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
    · have hout_nil : outs = [] := by
        unfold OutputsMatch at hout
        rw [hexit_ev0, hcmd_ev0] at hout
        exact hout
      rw [hout_nil, List.append_nil] at hv_split
      let o_gen := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr₀ ik_a ik_b spk pqpk opk
      have htr'_ofOut : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ =
          Symbolic.Swarm.CREF.aliceStartTrOfOut tr₀ "alice" "bob" o_gen :=
        hnext_mv.trans h3
      have hvis_full : v =
          { kind := .recv,
            terms := received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
            layout := .bundle, anchor := none } ::
          rngEntry (randTerm tr₀.length 32) ::
          (kyberCoinEntries (randTerm (tr₀.length + 1) 32) ++
            [{ rngEntry (randTerm (tr₀.length + 2) 32) with anchor := some (tr₀.length + 5) }]) := by
        rw [hvis_eq]; unfold stepView
        simp only [hok, ↓reduceIte, htr'_ofOut]
        rw [Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut, List.append_nil]
        exact aliceVis_iniAliceStartTr tr₀ "alice" "bob" o_gen bh
      have hinp_drs := hv_split.symm.trans hvis_full
      injection hinp_drs with hinp_eq _
      obtain ⟨_, hbun_b4, _, _, _, hbun_pq, _, _⟩ := ev0_bundle_slices
      have hopk_none : bh.opk = none ∧ opk = none := by
        rcases hopk with ⟨h1, h2⟩ | ⟨idx, u, h1, _, hu⟩
        · exact ⟨h1, h2⟩
        · exfalso
          have hrec : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
              [spk, spkSig, pqpk, pqpkSig, u] := by
            rw [h1]
            change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig, idx] = _
            simp only [received, List.filterMap_cons, List.filterMap_nil,
              getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
              getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig,
              getMessageSentAt_of_netMsgAt hu]
          rw [hinp_eq] at hbm_in
          have hplm := hbm_in.2
          dsimp only at hplm
          rw [hrec] at hplm
          dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
            DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte] at hplm
          rw [hbun_b4] at hplm
          cases hplm.2.1
      rcases hopk_none with ⟨hbh_opk, hopk_eq⟩
      subst hopk_eq
      have hrec4 : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
          [spk, spkSig, pqpk, pqpkSig] := by
        rw [hbh_opk]
        change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] = _
        simp only [received, List.filterMap_cons, List.filterMap_nil,
          getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
          getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig]
      rw [hinp_eq] at hbm_in
      have hplm := hbm_in.2
      dsimp only at hplm
      rw [hrec4] at hplm
      obtain ⟨⟨_, _, _, hpq_sl, _⟩, _⟩ := hplm
      have hpq_val : gamma i S g pqpk = rcprSetup.kyberPk :=
        (List.cons.inj (hpq_sl.symm.trans hbun_pq)).2
      have hpq1568 : (gamma i S g pqpk).length = 1568 := by
        rw [hpq_val, Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.rcprKyberPk_eq]
        exact Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk_length
      have hregB_at : (tr₀.at? regB : Option PQEvEntry) =
          some ⟨.IdentityRegistered "bob" ik_b vk_b honest⟩ := by
        rwa [DY.Trace.EventLoggedAt_eq_1] at hregB
      have hikA_ok : TermSymKemOK i S g T ik_a :=
        (traceEntriesSymKem_at?_pqst htr₀ hstA).1
      have hikB_ok : TermSymKemOK i S g T ik_b :=
        (traceEntriesSymKem_at?_pqev htr₀ hregB_at).1
      have hspk_ok : TermSymKemOK i S g T spk :=
        traceEntriesSymKem_at?_net htr₀ hspk
      have hpq_ok : TermSymKemOK i S g T pqpk :=
        traceEntriesSymKem_at?_net htr₀ hpq
      rw [htr'_ofOut]
      exact traceEntriesSymKem_aliceStartTrOfOut tr₀ "alice" "bob" hpq1568
        hikA_ok hikB_ok hspk_ok hpq_ok (fun _ hc => by cases hc) htr₀
  | _ => rw [hs] at hfits; cases hfits

private theorem traceEntriesSymKem_step_send_recv
    {tr : ExecTrace} {s : Step} {cmd : CryptoVerification.SignalSession.Cmd}
    (hcmd : (∃ peer, cmd = .send peer) ∨ (∃ peer, cmd = .recv peer))
    (hfits : s.FitsCmd cmd)
    (hle : s.next tr ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr) := by
  cases s with
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
    have hnext : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr =
        ((DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val :=
      Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
        DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr
    rw [hnext] at hle ⊢
    exact (TSymKem.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx tr hle htr).1
  | messageEncrypt me stateIdx cl pqIdx =>
    have hnext : (Step.messageEncrypt me stateIdx cl pqIdx).next tr =
        ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pqIdx).run tr).2.val :=
      Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
        DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, cl, pqIdx) tr
    rw [hnext] at hle ⊢
    exact (TSymKem.messageEncrypt me stateIdx cl pqIdx tr hle htr).1
  | messageEncryptAbort me stateIdx =>
    have hnext : (Step.messageEncryptAbort me stateIdx).next tr =
        ((DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx).run tr).2.val :=
      Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
        DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr
    rw [hnext] at hle ⊢
    exact (TSymKem.messageEncryptAbort me stateIdx tr hle htr).1
  | messageDecrypt me stateIdx mIdx pqIdx spqrMsgIdx =>
    have hnext : (Step.messageDecrypt me stateIdx mIdx pqIdx spqrMsgIdx).next tr =
        ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx mIdx pqIdx spqrMsgIdx).run tr).2.val :=
      Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
        DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, mIdx, pqIdx, spqrMsgIdx) tr
    rw [hnext] at hle ⊢
    exact (TSymKem.messageDecrypt me stateIdx mIdx pqIdx spqrMsgIdx tr hle htr).1
  | messageDecryptSkipped me stateIdx mIdx skIdx pqIdx spqrMsgIdx =>
    have hnext : (Step.messageDecryptSkipped me stateIdx mIdx skIdx pqIdx spqrMsgIdx).next tr =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx mIdx skIdx pqIdx spqrMsgIdx).run tr).2.val :=
      Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
        DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        (me, stateIdx, mIdx, skIdx, pqIdx, spqrMsgIdx) tr
    rw [hnext] at hle ⊢
    exact (TSymKem.messageDecryptSkipped me stateIdx mIdx skIdx pqIdx spqrMsgIdx tr hle htr).1
  | _ =>
    rcases hcmd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hfits

end Algebra

private theorem rcpr_send_split_cases
    {evs₁ : List CliEvent} {evSend : RunEvent} {evs₂ : List CliEvent}
    (hsplit : rcprTrace = evs₁ ++ .run evSend :: evs₂)
    (hsend : ∃ peer, evSend.cmd = .send peer) :
    evs₁ = rcprTrace.take 1 ∨ evs₁ = rcprTrace.take 3 := by
  obtain ⟨peer, hcmd⟩ := hsend
  have hlen_tot : rcprTrace.length = 8 := rfl
  have hlen : evs₁.length < 8 := by
    have h := congrArg List.length hsplit
    rw [hlen_tot, List.length_append, List.length_cons] at h
    omega
  have hget : rcprTrace[evs₁.length]? = some (.run evSend) := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have htake : evs₁ = rcprTrace.take evs₁.length := by
    rw [hsplit, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  match hidx : evs₁.length with
  | 0 =>
    rw [hidx] at hget
    injection hget with h1; injection h1 with h2; subst h2
    dsimp only at hcmd; cases hcmd
  | 1 =>
    rw [hidx] at htake; exact Or.inl htake
  | 2 =>
    rw [hidx] at hget
    injection hget with h1; injection h1 with h2; subst h2
    dsimp only at hcmd; cases hcmd
  | 3 =>
    rw [hidx] at htake; exact Or.inr htake
  | 4 =>
    rw [hidx] at hget
    injection hget with h1; injection h1 with h2; subst h2
    dsimp only at hcmd; cases hcmd
  | 5 =>
    rw [hidx] at hget; cases hget
  | 6 =>
    rw [hidx] at hget; cases hget
  | 7 =>
    rw [hidx] at hget
    injection hget with h1; injection h1 with h2; subst h2
    dsimp only [DefsI0.rcprStopEv] at hcmd; cases hcmd
  | n + 8 => omega

private theorem isRand_of_mem_newRandoms {tr₀ tr₁ : ExecTrace} {m : DY.Bytes} {n : Nat}
    (h : (m, n) ∈ DY.Libsignal.Composed.Refinement.newRandoms tr₀ tr₁) :
    ∃ ts, m = randTerm ts n := by
  unfold DY.Libsignal.Composed.Refinement.newRandoms at h
  obtain ⟨ts, _, hm⟩ := List.mem_filterMap.mp h
  rcases hat : (tr₁.at? ts : Option DY.Random.ExecEntryT) with _ | ⟨sz⟩
  · rw [hat] at hm; cases hm
  · rw [hat] at hm
    injection hm with hp
    injection hp with hm_eq hn_eq
    subst hm_eq hn_eq
    exact ⟨ts, rfl⟩

private theorem aliceDraws_kind (done : Option Nat) (xs : List DY.Bytes) {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.aliceDraws done xs) : v.kind = .rng := by
  cases xs with
  | nil => cases hv
  | cons _ rest =>
    cases rest with
    | nil => rcases List.mem_singleton.mp hv with rfl; rfl
    | cons _ _ =>
      rcases List.mem_cons.mp hv with rfl | htail
      · rfl
      · rcases List.mem_append.mp htail with hkyb | hdhs
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkyb; rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdhs; rfl

private theorem encDraws_pt_isRand {tr₀ tr₁ : ExecTrace} {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.encDraws
      (DY.Libsignal.Composed.Refinement.newRandoms tr₀ tr₁))
    (hk : v.kind = .pt) {t : DY.Bytes}
    (ht : t ∈ v.terms) : ∃ ts sz, t = randTerm ts sz := by
  cases hnr : DY.Libsignal.Composed.Refinement.newRandoms tr₀ tr₁ with
  | nil => rw [hnr] at hv; cases hv
  | cons r0 rest =>
    rcases r0 with ⟨m0, n0⟩
    rw [hnr] at hv
    rcases List.mem_cons.mp hv with rfl | hrest
    · rcases List.mem_singleton.mp ht with rfl
      have hmem0 : (t, n0) ∈ DY.Libsignal.Composed.Refinement.newRandoms tr₀ tr₁ := by
        rw [hnr]; exact List.mem_cons_self
      obtain ⟨ts, heq⟩ := isRand_of_mem_newRandoms hmem0
      exact ⟨ts, n0, heq⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrest
      cases hk

private theorem stepView_pt_isRand (s : Step) (tr₀ : ExecTrace) (wrapped : Bool) {v : VisEntry}
    (hv : v ∈ stepView s tr₀ wrapped) (hk : v.kind = .pt) {t : DY.Bytes} (ht : t ∈ v.terms) :
    ∃ ts sz, t = randTerm ts sz := by
  unfold stepView at hv
  rcases List.mem_append.mp hv with hv_if | hexp
  · have hv_own : v ∈ (match s with
        | .aliceStart _ _ _ _ h => DY.Libsignal.Composed.Refinement.aliceVis tr₀ (s.next tr₀) h
        | .bobStart b _ kh _ mh _ _ =>
          DY.Libsignal.Composed.Refinement.bobVis tr₀ (s.next tr₀) mh
            (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr₀)
        | .messageEncrypt _ stateIdx .. =>
          DY.Libsignal.Composed.Refinement.encDraws
            (DY.Libsignal.Composed.Refinement.newRandoms tr₀ (s.next tr₀)) ++
          DY.Libsignal.Composed.Refinement.encSendEntry tr₀ (s.next tr₀) stateIdx wrapped
        | .messageEncryptAbort .. =>
          DY.Libsignal.Composed.Refinement.encDraws
            (DY.Libsignal.Composed.Refinement.newRandoms tr₀ (s.next tr₀))
        | .messageDecrypt _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr₀ (s.next tr₀) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          DY.Libsignal.Composed.Refinement.decVis tr₀ (s.next tr₀) stateIdx msgIdx wrapped
        | _ => []) := by
      split at hv_if
      · exact hv_if
      · exact (List.mem_filter.mp hv_if).1
    cases s with
    | messageEncrypt _ _ _ _ =>
      rcases List.mem_append.mp hv_own with hd | hs
      · exact encDraws_pt_isRand hd hk ht
      · exact absurd (hk.symm.trans (encSendEntry_kind hs)) (by decide)
    | messageEncryptAbort _ _ => exact encDraws_pt_isRand hv_own hk ht
    | aliceStart _ _ _ _ _ =>
      rcases List.mem_cons.mp hv_own with rfl | hd
      · cases hk
      · rw [aliceDraws_kind _ _ hd] at hk; cases hk
    | bobStart _ _ _ _ _ _ _ =>
      rcases List.mem_cons.mp hv_own with rfl | hb
      · cases hk
      · rcases List.mem_append.mp hb with hrng | hacc
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; cases hk
        · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr₀ _ with _ | _
          · rw [hp] at hacc; cases hacc
          · rw [hp] at hacc; rcases List.mem_singleton.mp hacc with rfl; cases hk
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      unfold DY.Libsignal.Composed.Refinement.decVis at hv_own
      rcases List.mem_append.mp hv_own with hv12 | hacc
      · rcases List.mem_append.mp hv12 with hrecv | hrng
        · rcases hm : tr₀.getMessageSentAt _ with _ | _
          · rw [hm] at hrecv; cases hrecv
          · rw [hm] at hrecv; rcases List.mem_singleton.mp hrecv with rfl; cases hk
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; cases hk
      · rcases hp : DY.Libsignal.Composed.Refinement.receivedPlaintext tr₀ _ with _ | _
        · rw [hp] at hacc; cases hacc
        · rw [hp] at hacc; rcases List.mem_singleton.mp hacc with rfl; cases hk
    | _ => cases hv_own
  · exact absurd (hk.symm.trans (exposures_kind hexp)) (by decide)

private theorem invertEntry_not_pt {s : Step} {tr : ExecTrace}
    {lay : DY.Libsignal.Composed.Refinement.VisByteLayout} {v : VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.invertEntry s tr lay) : v.kind ≠ .pt := by
  unfold DY.Libsignal.Composed.Refinement.invertEntry at hv
  rcases hls : DY.Libsignal.Composed.Refinement.lastSent tr (s.next tr) with _ | _
  · rw [hls] at hv; cases hv
  · rw [hls] at hv
    rcases List.mem_singleton.mp hv with rfl
    intro h; cases h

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
    · rw [hrm.2.2.2.2.2.2.1] at hv1
      exact stepView_pt_isRand s (runSteps pre tr) (runWrapped ev) hv1 hk ht
    · exact ih hvs
  | @env _ tr pre s _ ev _ _ _ _ hem _ ih =>
    rcases List.mem_append.mp hv with hv1 | hvs
    · cases ev with
      | registerCorrupt _ _ => exact False.elim hem
      | breakDH | breakKEM => rw [hem.2] at hv1; cases hv1
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem
        rw [hv_eq] at hv1
        exact absurd hk (invertEntry_not_pt hv1)
      | leak _ _ =>
        rw [hem.2.2.2.1] at hv1
        exact stepView_pt_isRand s (runSteps pre tr) false hv1 hk ht
    · exact ih hvs

private theorem traceEntriesSymKem_of_send_prefix
    {i : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEvent} {evSend : RunEvent} {evs₂ : List CliEvent}
    (hfit : CliSetupMatchesRealPinned rcprSetup (i, W) r)
    (hsplit : rcprTrace = evs₁ ++ .run evSend :: evs₂)
    (hsend : ∃ peer, evSend.cmd = .send peer)
    (hex : Explains i r S g ss vis evs₁) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := runTrace r ss) (runTrace r ss) := by
  let T := runTrace r ss
  have hnames := r_names_of_realFit hfit
  have hNe : r.alice ≠ r.bob := by rw [hnames.1, hnames.2]; decide
  have h6 : gamma i S g (setupPublic r 6) = rcprSetup.kyberPk := by
    have h6' := hex.1.2.1 r.pqpkPubTerm (by simp)
    dsimp only [ProtocolSetup.pqpkPubTerm] at h6'
    exact h6'.trans hfit.1.1.2.2.2.2.2.2.2.2.2.2.1
  rw [Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe] at h6
  have hpq1568 : (gamma i S g (DY.PQKem.kemPk pqskB)).length = 1568 := by
    change (gamma i S g (DY.PQKem.kemPk (randTerm 16 64))).length = 1568
    rw [h6, Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.rcprKyberPk_eq]
    exact Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk_length
  have htr_setup : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (setupTrace r) :=
    setupTrace_eq_t4_real hfit ▸ traceEntriesSymKem_t4 hpq1568
  have hwf_all : StepsWF ss (setupTrace r) := hex.2.2.1.2.2.1
  rcases rcpr_send_split_cases hsplit hsend with htake1 | htake3
  · rw [htake1, rcprTrace_take_eq_evsRange (by decide)] at hex
    obtain ⟨cs, hlen, hpv⟩ := peel_evsRangeG 1 0 (by decide) hwf_all hex.2.2.2 (fun _ h => h)
    rcases cs with _ | ⟨c0, _ | _⟩ <;> try (simp at hlen)
    cases hpv with
    | @cons _ _ _ _ _ tail hnet0 _ _ hrm0 _ hpv1 =>
      cases hpv1 with
      | nil hnet_tail =>
        have hT_eq : runSteps tail (c0.s.next (runSteps c0.pre (setupTrace r))) = T := by
          dsimp only [T, runTrace]
          rw [runSteps_append]; rfl
        have hwf0 : StepsWF c0.pre (setupTrace r) := stepsWF_of_append hwf_all
        have hwf_after0 : StepsWF (c0.s :: tail) (runSteps c0.pre (setupTrace r)) :=
          stepsWF_append_right c0.pre hwf_all
        have hle_tr1 : c0.s.next (runSteps c0.pre (setupTrace r)) ≤ T := by
          rw [← hT_eq]; exact runSteps_le tail _
        have hle_tr0 : runSteps c0.pre (setupTrace r) ≤ T :=
          DY.Trace.le_trans _ _ _ (step_le_next c0.s _) hle_tr1
        have htr0 := traceEntriesSymKem_runSteps_network c0.pre hnet0 hwf0 hle_tr0 htr_setup
        have htr1 := traceEntriesSymKem_call0 (T := T) hfit hrm0 htr0
        have htr_fin := traceEntriesSymKem_runSteps_network tail hnet_tail hwf_after0.2.2
          (hT_eq ▸ DY.Trace.le_refl T) htr1
        rwa [hT_eq] at htr_fin
  · rw [htake3, rcprTrace_take_eq_evsRange (by decide)] at hex
    obtain ⟨cs, hlen, hpv⟩ := peel_evsRangeG 3 0 (by decide) hwf_all hex.2.2.2 (fun _ h => h)
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> try (simp at hlen)
    cases hpv with
    | cons hnet0 _ _ hrm0 _ hpv1 =>
      cases hpv1 with
      | cons hnet1 _ _ hrm1 _ hpv2 =>
        cases hpv2 with
        | @cons _ _ _ _ _ tail hnet2 _ _ hrm2 _ hpv3 =>
          cases hpv3 with
          | nil hnet_tail =>
            set s0 := setupTrace r
            set tr0 := runSteps c0.pre s0
            set s1 := c0.s.next tr0
            set tr1 := runSteps c1.pre s1
            set s2 := c1.s.next tr1
            set tr2 := runSteps c2.pre s2
            set s3 := c2.s.next tr2
            have hT_eq : runSteps tail s3 = T := by
              dsimp only [T, runTrace, s3, tr2, s2, tr1, s1, tr0, s0]
              simp only [runSteps_append, runSteps]
            have hwf_c0 : StepsWF c0.pre s0 := stepsWF_of_append hwf_all
            have hwf_r0 := (stepsWF_append_right c0.pre hwf_all).2.2
            have hwf_c1 : StepsWF c1.pre s1 := stepsWF_of_append hwf_r0
            have hwf_r1 := (stepsWF_append_right c1.pre hwf_r0).2.2
            have hwf_c2 : StepsWF c2.pre s2 := stepsWF_of_append hwf_r1
            have hwf_tail := (stepsWF_append_right c2.pre hwf_r1).2.2
            have hle_s3 : s3 ≤ T := by rw [← hT_eq]; exact runSteps_le tail s3
            have hle_tr2 : tr2 ≤ T := DY.Trace.le_trans _ _ _ (step_le_next c2.s tr2) hle_s3
            have hle_s2 : s2 ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le c2.pre s2) hle_tr2
            have hle_tr1 : tr1 ≤ T := DY.Trace.le_trans _ _ _ (step_le_next c1.s tr1) hle_s2
            have hle_s1 : s1 ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le c1.pre s1) hle_tr1
            have hle_tr0 : tr0 ≤ T := DY.Trace.le_trans _ _ _ (step_le_next c0.s tr0) hle_s1
            have htr0 := traceEntriesSymKem_runSteps_network c0.pre hnet0 hwf_c0 hle_tr0 htr_setup
            have hs1 := traceEntriesSymKem_call0 (T := T) hfit hrm0 htr0
            have htr1 := traceEntriesSymKem_runSteps_network c1.pre hnet1 hwf_c1 hle_tr1 hs1
            have hs2 := traceEntriesSymKem_step_send_recv
              (Or.inl ⟨_, ev1_party_cmd.2⟩) hrm1.2.2.1 hle_s2 htr1
            have htr2 := traceEntriesSymKem_runSteps_network c2.pre hnet2 hwf_c2 hle_tr2 hs2
            have hs3 := traceEntriesSymKem_step_send_recv
              (Or.inr ⟨_, ev2_party_cmd.2⟩) hrm2.2.2.1 hle_s3 htr2
            have htr_fin := traceEntriesSymKem_runSteps_network tail hnet_tail hwf_tail
              (hT_eq ▸ DY.Trace.le_refl T) hs3
            rwa [hT_eq] at htr_fin

theorem prefixTerms_symKemOK
    {i : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEvent} {evSend : RunEvent} {evs₂ : List CliEvent}
    (hfit : CliSetupMatchesRealPinned rcprSetup (i, W) r)
    (hsplit : rcprTrace = evs₁ ++ .run evSend :: evs₂)
    (hsend : ∃ peer, evSend.cmd = .send peer)
    (hex : Explains i r S g ss vis evs₁)
    {t : DY.Bytes} (ht : t ∈ prefixTerms r (runTrace r ss) vis) :
    TermSymKemOK i S g (runTrace r ss) t := by
  have htr := traceEntriesSymKem_of_send_prefix hfit hsplit hsend hex
  unfold prefixTerms principalTerms at ht
  rcases List.mem_append.mp ht with hprin | hpt
  · rcases List.mem_append.mp hprin with h12 | hsec
    · rcases List.mem_append.mp h12 with hsend_v | hst
      · obtain ⟨v, hv_filt, ht_v⟩ := List.mem_flatMap.mp hsend_v
        obtain ⟨hv_vis, hv_kind⟩ := List.mem_filter.mp hv_filt
        have hk : v.kind = .send := beq_iff_eq.mp hv_kind
        have hhw : HwAttackerKnows r vis t := by
          unfold HwAttackerKnows
          rw [DY.Fixpoint.mkLeastFixpoint_eq_1]
          exact fun _ hstep => hstep t (Or.inr (Or.inr ⟨v, hv_vis, ht_v, by rw [hk]; trivial⟩))
        exact traceEntriesSymKem_knows (DY.Trace.le_refl _) htr
          (hwAttackerKnows_implies_attackerKnows_of_explains' hex hhw)
      · obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
        unfold storedStates DY.ExecTrace.getLocalStateAt at hls
        obtain ⟨idx, _, hidx⟩ := List.mem_filterMap.mp hls
        rcases hat : ((runTrace r ss).at? idx : Option StEntry) with _ | e
        · rw [hat] at hidx; cases hidx
        · rw [hat] at hidx; injection hidx with he; subst he
          exact termSymKemOK_serialize_tr e.st (traceEntriesSymKem_at?_st htr hat)
    · unfold storedSecrets DY.ExecTrace.getLocalStateAt at hsec
      simp only [Option.map_map] at hsec
      obtain ⟨idx, _, hidx⟩ := List.mem_filterMap.mp hsec
      rcases hat : ((runTrace r ss).at? idx : Option PQStEntry) with _ | e
      · rw [hat] at hidx; cases hidx
      · rw [hat] at hidx; injection hidx with he; subst he
        exact termSymKemOK_serialize_pq e.st (traceEntriesSymKem_at?_pqst htr hat).1
  · unfold plaintextTerms at hpt
    obtain ⟨v, hv_filt, ht_v⟩ := List.mem_flatMap.mp hpt
    obtain ⟨hv_vis, hv_kind⟩ := List.mem_filter.mp hv_filt
    have hk : v.kind = .pt := beq_iff_eq.mp hv_kind
    obtain ⟨ts, sz, rfl⟩ := matchesEvents_pt_isRand hex.2.2.2 hv_vis hk ht_v
    exact termSymKemOK_rand i S g (runTrace r ss) ts sz

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealPtSymKem
