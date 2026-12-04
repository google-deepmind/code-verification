/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
public import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import BugInjection.Proofs.Spec.Common443.CompMemoInjGtDraws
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

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.PtSymKem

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
def SymKemRowOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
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

def TermSymKemOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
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

theorem termSymKemOK_rand (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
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
    exact noSymKemRoot ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes)
      rfl rfl rfl _ rfl

theorem termSymKemOK_lit (bs : ByteArray) :
    TermSymKemOK i S g T (DY.Literal.literalToBytes bs) :=
  memoOK_lit (noSymKemRoot ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes))

theorem termSymKemOK_concat {a c : DY.Bytes}
    (ha : TermSymKemOK i S g T a) (hc : TermSymKemOK i S g T c) :
    TermSymKemOK i S g T (DY.Concat.concat a c) :=
  memoOK_concat (noSymKemRoot ({ lhs := a, rhs := c } : DY.Concat.Concat.SubF DY.Bytes)) ha hc

theorem termSymKemOK_dhPk {sk : DY.Bytes} (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (DY.DiffieHellman.dhPk sk) :=
  memoOK_dhPk (noSymKemRoot ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)) hsk

private theorem termSymKemOK_dh_pack {pk sk : DY.Bytes}
    (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
  memoOK_dh_pack (noSymKemRoot ({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes)) hpk hsk

theorem termSymKemOK_dh {pk sk : DY.Bytes}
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

theorem termSymKemOK_kdfExtract {s ikm : DY.Bytes}
    (hs : TermSymKemOK i S g T s) (hikm : TermSymKemOK i S g T ikm) :
    TermSymKemOK i S g T (DY.KdfExtract.kdfExtract s ikm) :=
  memoOK_kdfExtract
    (noSymKemRoot ({ salt := s, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)) hs hikm

theorem termSymKemOK_symEnc {k iv m : DY.Bytes}
    (hk_len : (gamma i S g k).length = 32) (hiv_len : 16 ≤ (gamma i S g iv).length)
    (hk : TermSymKemOK i S g T k) (hiv : TermSymKemOK i S g T iv) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (DY.SymEnc.symEnc k iv m) := by
  refine memoOK_symEnc (fun x hx => ⟨?_, ?_, ?_⟩) hk hiv hm
  · intro e he
    change x.1 = ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack at hx
    have hv := congrArg (fun u : DY.Bytes => u.view? DY.SymEnc.Enc.SubF) (hx.symm.trans he)
    rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    injection hv with he_eq
    subst he_eq
    exact Or.inr ⟨hk_len, hiv_len⟩
  · intro c hc
    change x.1 = ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack at hx
    exact False.elim
      (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl)
  · intro c hc
    change x.1 = ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack at hx
    exact False.elim
      (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl)

theorem termSymKemOK_symDec {k iv ct m : DY.Bytes}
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

theorem termSymKemOK_kemEncap {pk e : DY.Bytes}
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : TermSymKemOK i S g T pk) (he : TermSymKemOK i S g T e) :
    TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).1 ∧
      TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).2 := by
  refine ⟨memoOK_kemEncap_fst (fun x hx => ⟨?_, ?_, ?_⟩) hpk he,
          memoOK_kemEncap_snd (fun x hx => ⟨?_, ?_, ?_⟩) hpk he⟩
  · intro e' he'
    change x.1 = ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack at hx
    exact False.elim
      (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans he') rfl)
  · intro c hc
    change x.1 = ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack at hx
    have hv := congrArg (fun u : DY.Bytes => u.view? DY.PQKem.Encap.SubF) (hx.symm.trans hc)
    rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    injection hv with hc_eq
    subst hc_eq
    exact Or.inr hpk_len
  · intro c hc
    change x.1 = ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack at hx
    exact False.elim
      (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl)
  · intro e' he'
    change x.1 = ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack at hx
    exact False.elim
      (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans he') rfl)
  · intro c hc
    change x.1 = ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack at hx
    exact False.elim
      (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans hc) rfl)
  · intro c hc
    change x.1 = ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack at hx
    have hv :=
      congrArg (fun u : DY.Bytes => u.view? DY.PQKem.SharedSecret.SubF) (hx.symm.trans hc)
    rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    injection hv with hc_eq
    subst hc_eq
    exact Or.inr hpk_len

theorem termSymKemOK_kemDecap {sk ct ss : DY.Bytes}
    (hpk_len : (gamma i S g (DY.PQKem.kemPk sk)).length = 1568)
    (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : TermSymKemOK i S g T ct) :
    TermSymKemOK i S g T ss := by
  obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec
  obtain ⟨hpk, he⟩ := memoOK_kemEncap_fst_elim (c := ⟨DY.PQKem.kemPk sk, e⟩) hct
  exact (termSymKemOK_kemEncap hpk_len hpk he).2

theorem termSymKemOK_kemRejKey {sk ct : DY.Bytes}
    (hsk : TermSymKemOK i S g T sk) (hct : TermSymKemOK i S g T ct) :
    TermSymKemOK i S g T (DY.PQKem.kemRejKey sk ct) :=
  memoOK_kemRejKey
    (noSymKemRoot ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes)) hsk hct

theorem memoOK_kemPk_elim {sk : DY.Bytes}
    (h : TermSymKemOK i S g T (DY.PQKem.kemPk sk)) :
    TermSymKemOK i S g T sk := by
  intro x hx
  apply h x
  unfold gamma' at hx ⊢
  rw [show DY.PQKem.kemPk sk = ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (gKemPk S) (gAll i S g)]
  simp only [gKemPk, concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, bytes_rec_gAll]
  exact hx

theorem termSymKemOK_trWireMsg {v : UInt8} {rk : DY.Bytes} {c pc : UInt32}
    {ct pq : DY.Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : TermSymKemOK i S g T rk) (hct : TermSymKemOK i S g T ct)
    (hpq : TermSymKemOK i S g T pq) :
    TermSymKemOK i S g T (DY.TrWire.trWireMsg v rk c pc ct pq ev) :=
  memoOK_trWire (w := ⟨v, rk, c, pc, ct, pq, ev⟩)
    (noSymKemRoot (⟨v, rk, c, pc, ct, pq, ev⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes)) hrk hct hpq

theorem termSymKemOK_spqrSend {st coins : DY.Bytes}
    (hst : TermSymKemOK i S g T st) (hc : TermSymKemOK i S g T coins) :
    TermSymKemOK i S g T (DY.Spqr.spqrSend st coins).1 ∧
      TermSymKemOK i S g T (DY.Spqr.spqrSend st coins).2.1 ∧
      TermSymKemOK i S g T (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨memoOK_spqrSendState hst hc, ?_, memoOK_spqrSendMsg hst hc⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend
  dsimp only
  split
  · next authKey params hx =>
    have hst' := hst
    rw [hx] at hpv
    rw [← hpv] at hst'
    obtain ⟨ha, hp⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
    exact memoOK_spqrChainKey ha hp (termSymKemOK_lit _)
  · exact memoOK_spqrSendKey_pack hst hc

theorem termSymKemOK_spqrRecv {st msg st' key : DY.Bytes} {idx : UInt32}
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
      injection hrecv with hrecv'
      injection hrecv' with hst_eq hkey
      subst hst_eq hkey
      exact ⟨memoOK_spqrRecvState_pack hst hmsg, memoOK_spqrRecvKey_pack hst hmsg⟩
    | some x =>
      rw [hv] at hrecv hp
      rcases x with ⟨authKey, params⟩
      dsimp only at hrecv hp
      have hst' := hst
      rw [← hp] at hst'
      obtain ⟨hk, _⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
      cases hd : DY.Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some _ =>
        rw [hd] at hrecv
        injection hrecv with hrecv'
        injection hrecv' with hst_eq hkey
        subst hst_eq hkey
        refine ⟨memoOK_spqrRecvState_pack hst hmsg, ?_⟩
        split
        · exact termSymKemOK_lit _
        · exact memoOK_spqrChainKey hk (termSymKemOK_lit _) (termSymKemOK_lit _)

theorem termSymKemOK_hmac {k m : DY.Bytes}
    (hk : TermSymKemOK i S g T k) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (hmac k m) :=
  termSymKemOK_kdfExtract hk hm

private theorem gamma_hmac_length (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k m : DY.Bytes) :
    (gamma i S g (hmac k m)).length = 32 := by
  change (gamma i S g
    (({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack)).length = 32
  unfold gamma
  rw [ms_pack_kdf i S g ⟨k, m⟩]
  exact length_hmacWith_32 (sha256CompressFunction i) _ _

theorem termSymKemOK_hkdfBlock1 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock1 prk info) :=
  termSymKemOK_hmac hp (termSymKemOK_concat hi (termSymKemOK_lit _))

theorem termSymKemOK_hkdfBlock2 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock2 prk info) :=
  termSymKemOK_hmac hp
    (termSymKemOK_concat (termSymKemOK_hkdfBlock1 hp hi)
      (termSymKemOK_concat hi (termSymKemOK_lit _)))

theorem termSymKemOK_hkdfBlock3 {prk info : DY.Bytes}
    (hp : TermSymKemOK i S g T prk) (hi : TermSymKemOK i S g T info) :
    TermSymKemOK i S g T (hkdfBlock3 prk info) :=
  termSymKemOK_hmac hp
    (termSymKemOK_concat (termSymKemOK_hkdfBlock2 hp hi)
      (termSymKemOK_concat hi (termSymKemOK_lit _)))

theorem termSymKemOK_kdfRk {rk dhOut : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (hdh : TermSymKemOK i S g T dhOut) :
    TermSymKemOK i S g T (kdfRk rk dhOut).1 ∧ TermSymKemOK i S g T (kdfRk rk dhOut).2 :=
  ⟨termSymKemOK_hkdfBlock1 (termSymKemOK_hmac hrk hdh) (termSymKemOK_lit _),
   termSymKemOK_hkdfBlock2 (termSymKemOK_hmac hrk hdh) (termSymKemOK_lit _)⟩

theorem termSymKemOK_createChain {rk pk sk : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (hpk : TermSymKemOK i S g T pk)
    (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (createChain rk pk sk).1 ∧
      TermSymKemOK i S g T (createChain rk pk sk).2 :=
  termSymKemOK_kdfRk hrk (termSymKemOK_dh (memoOK_x25519Key hpk) hsk)

theorem termSymKemOK_kdfCk {ck : DY.Bytes} (hck : TermSymKemOK i S g T ck) :
    TermSymKemOK i S g T (kdfCk ck).1 ∧ TermSymKemOK i S g T (kdfCk ck).2 :=
  ⟨termSymKemOK_hmac hck (termSymKemOK_lit _), termSymKemOK_hmac hck (termSymKemOK_lit _)⟩

theorem termSymKemOK_chainKeyAt :
    ∀ {ck : DY.Bytes} (n : Nat), TermSymKemOK i S g T ck → TermSymKemOK i S g T (chainKeyAt ck n)
  | _, 0, hck => hck
  | _, n + 1, hck => termSymKemOK_chainKeyAt n (termSymKemOK_kdfCk hck).1

theorem termSymKemOK_trMsgKeys {pqSalt seed : DY.Bytes}
    (hpq : TermSymKemOK i S g T pqSalt) (hs : TermSymKemOK i S g T seed) :
    TermSymKemOK i S g T (trMsgKeys pqSalt seed).cipherKey ∧
      TermSymKemOK i S g T (trMsgKeys pqSalt seed).macKey ∧
      TermSymKemOK i S g T (trMsgKeys pqSalt seed).iv := by
  have hp : TermSymKemOK i S g T (hmac pqSalt seed) := termSymKemOK_hmac hpq hs
  have hi : TermSymKemOK i S g T (lit "WhisperMessageKeys") :=
    termSymKemOK_lit ("WhisperMessageKeys".toUTF8)
  exact ⟨termSymKemOK_hkdfBlock1 hp hi,
         termSymKemOK_hkdfBlock2 hp hi,
         termSymKemOK_hkdfBlock3 hp hi⟩

private theorem trMsgKeys_lengths (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pqSalt seed : DY.Bytes) :
    (gamma i S g (trMsgKeys pqSalt seed).cipherKey).length = 32 ∧
      16 ≤ (gamma i S g (trMsgKeys pqSalt seed).iv).length := by
  have h1 : (gamma i S g (trMsgKeys pqSalt seed).cipherKey).length = 32 :=
    gamma_hmac_length i S g _ _
  have h3 : (gamma i S g (trMsgKeys pqSalt seed).iv).length = 32 :=
    gamma_hmac_length i S g _ _
  exact ⟨h1, by omega⟩

theorem termSymKemOK_trunc8 {a : DY.Bytes}
    (ha : TermSymKemOK i S g T a) :
    TermSymKemOK i S g T (DY.Trunc.trunc8 a) := by
  intro x hx
  unfold gamma' at hx
  rw [show DY.Trunc.trunc8 a = ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq gTrunc0 (gAll i S g)] at hx
  simp only [gTrunc0, concretizeTrunc, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, bytes_rec_gAll] at hx
  rcases hx with rfl | hchild
  · exact noSymKemRoot ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes) rfl rfl rfl _ rfl
  · exact ha x hchild

theorem termSymKemOK_computeMac {mk sik rik w : DY.Bytes}
    (hmk : TermSymKemOK i S g T mk) (hsik : TermSymKemOK i S g T sik)
    (hrik : TermSymKemOK i S g T rik) (hw : TermSymKemOK i S g T w) :
    TermSymKemOK i S g T (computeMac mk sik rik w) :=
  termSymKemOK_trunc8 (termSymKemOK_hmac hmk (termSymKemOK_concat hsik (termSymKemOK_concat hrik hw)))

theorem termSymKemOK_trHonestWireMsg {rk ct pq : DY.Bytes}
    (hrk : TermSymKemOK i S g T rk) (c pc : UInt32)
    (hct : TermSymKemOK i S g T ct) (hpq : TermSymKemOK i S g T pq) :
    TermSymKemOK i S g T (trHonestWireMsg rk c pc ct pq) :=
  termSymKemOK_trWireMsg hrk hct hpq

local instance termSymKemOK_compat :
    Comparse.BytesCompatiblePred (TermSymKemOK i S g T) where
  pred_empty := by
    simp only [Comparse.BytesLike.empty]
    exact termSymKemOK_lit _
  pred_concat := by
    simp only [Comparse.BytesLike.concat]
    intro _ _ h1 h2
    exact termSymKemOK_concat h1 h2
  pred_split := by
    intro buf j hbuf
    simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf
      exact memoOK_concat_elim hbuf
  pred_fromByteArray := by
    intro b
    simp only [Comparse.BytesLike.fromByteArray]
    exact termSymKemOK_lit b

def StateSymKem (st : TRState) : Prop :=
  TermSymKemOK i S g T st.myIk ∧ TermSymKemOK i S g T st.peerIk ∧ TermSymKemOK i S g T st.rk ∧
  TermSymKemOK i S g T st.dhs ∧ TermSymKemOK i S g T st.cks ∧ TermSymKemOK i S g T st.sid ∧
  TermSymKemOK i S g T st.spqr ∧
  ∀ c ∈ st.recv, TermSymKemOK i S g T c.ratchetKey ∧ TermSymKemOK i S g T c.chainKey

theorem termSymKemOK_serialize_tr (ls : PersistentLocalState.LocalState TRState)
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) :
    TermSymKemOK i S g T (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1,
      ← Comparse.ExtensibleMessageFormat.wf_eq _ (TermSymKemOK i S g T) ls]
  obtain ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩ := hst
  simp [Comparse.ParseableSerializeable.mf, Comparse.ParseableSerializeableNE.mf]
  exact ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩

theorem termSymKemOK_serialize_pq (ls : PersistentLocalState.LocalState PQXDHState)
    (hsk : TermSymKemOK i S g T ls.state.sk) :
    TermSymKemOK i S g T (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1,
      ← Comparse.ExtensibleMessageFormat.wf_eq _ (TermSymKemOK i S g T) ls]
  simp [Comparse.ParseableSerializeable.mf]
  exact hsk

def EventSymKem : TREvent → Prop
  | .SkippedKeyStored _ pk _ seed _ _ => TermSymKemOK i S g T seed ∧ TermSymKemOK i S g T pk
  | .ExposedMK _ seed _ _ => TermSymKemOK i S g T seed
  | .ExposedSpqr _ spqr _ => TermSymKemOK i S g T spqr
  | .Received _ _ _ _ m => TermSymKemOK i S g T m
  | _ => True

def PQStateSymKem (st : PQXDHState) : Prop :=
  TermSymKemOK i S g T st.sk ∧
    (st.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk st.sk)).length = 1568)

def PQEventSymKem : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => TermSymKemOK i S g T ikPk ∧ TermSymKemOK i S g T vk
  | .BobDone _ _ _ _ _ _ _ ek _ _ => TermSymKemOK i S g T ek
  | _ => True

/-! ## Trace-Entry Invariant and Monadic Preservation -/

def EntrySymKem (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TermSymKemOK i S g T e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e →
    StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : TREntry, TraceEntryHas.proj ent = some e →
    EventSymKem (i := i) (S := S) (g := g) (T := T) e.ev) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e →
    PQStateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : PQEvEntry, TraceEntryHas.proj ent = some e →
    PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev)

def TraceEntriesSymKem (tr : ExecTrace) : Prop :=
  (∀ b, tr.BaseAttackerKnows b → TermSymKemOK i S g T b) ∧
  (∀ j (hj : j < tr.length), EntrySymKem (i := i) (S := S) (g := g) (T := T) (tr.at j hj))

theorem traceEntriesSymKem_nil :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (DY.Trace.nil : ExecTrace) :=
  ⟨fun _ h => by rw [DY.Trace.BaseAttackerKnows_eq_1] at h; exact h.elim,
   fun _ hj => by simp [DY.Trace.length_eq_1] at hj⟩

theorem traceEntriesSymKem_knows {tr : ExecTrace} (hle : tr ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {b : DY.Bytes} (hkn : b.AttackerKnows tr) :
    TermSymKemOK i S g T b :=
  memoOK_of_attackerKnows
    (fun x hak =>
      let hakT := DY.Bytes.AttackerKnows_le x.1 _ _ hle hak
      ⟨fun _ _ => Or.inl hakT, fun _ _ => Or.inl hakT, fun _ _ => Or.inl hakT⟩)
    (fun x hni =>
      ⟨fun e he => (by
        have hinj : assumedInjective e.pack = true := by
          unfold assumedInjective; simp [DY.BytesView.view_pack]
        rw [← he, hni] at hinj; cases hinj),
       fun c hc => (by
        have hinj : assumedInjective c.pack = true := by
          unfold assumedInjective; simp [DY.BytesView.view_pack]
        rw [← hc, hni] at hinj; cases hinj),
       fun c hc => (by
        have hinj : assumedInjective c.pack = true := by
          unfold assumedInjective; simp [DY.BytesView.view_pack]
        rw [← hc, hni] at hinj; cases hinj)⟩)
    htr.1 hkn

private theorem traceEntriesSymKem_append {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → TermSymKemOK i S g T b)
    (hent : EntrySymKem (i := i) (S := S) (g := g) (T := T) (TraceEntryHas.inj e))
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append e) := by
  refine ⟨hbase, fun j hj => ?_⟩
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]
    exact htr.2 j hlt
  · have heq : j = tr.length := by
      simp only [DY.Trace.append_eq_1,
        DY.Trace.length_eq_2] at hj
      omega
    subst heq
    simpa [DY.Trace.append_eq_1, DY.Trace.snoc,
      DY.Trace.at_eq_2,
      DY.Trace.nil_length_not_lt,
      DY.Trace.length_eq_1,
      DY.Trace.length_eq_2] using hent

private theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

private theorem traceEntriesSymKem_append_rnd {tr : ExecTrace} (n : Nat)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (DY.Random.ExecEntryT.mk n)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (DY.Random.ExecEntryT.mk n) : ExecTrace.Entry) b).trans
      (DY.Random.baseAttackerKnowledge_attackerKnows tr
        (DY.Random.ExecEntryT.mk n) b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_net {tr : ExecTrace} {msg : DY.Bytes}
    (hm : TermSymKemOK i S g T msg)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (Network.ExecEntryT.mk msg)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hm),
     (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (Network.ExecEntryT.mk msg) : ExecTrace.Entry) b).trans
      (DY.Network.baseAttackerKnowledge_attackerKnows tr
        (Network.ExecEntryT.mk msg) b)
    exact (Eq.mp h1 h0) ▸ hm
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_pqst {tr : ExecTrace} (p : Participant)
    {st : PQXDHState}
    (hst : PQStateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨⟨p, st⟩⟩ : PQStEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hst),
     (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : PQStEntry)
    have h1 := (((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal PQXDHState)
        tr e.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.State.baseAttackerKnowledge.internal PQXDHState)
        tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState PQXDHState) tr ⟨⟨p, st⟩⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_append_pqev {tr : ExecTrace} {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (tr.append (⟨ev⟩ : PQEvEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hev)⟩ htr
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : PQEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows PQXDHEvent tr
        ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesSymKem_at?_net {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : Network.ExecEntryT} (h : (tr.at? j : Option Network.ExecEntryT) = some e) :
    TermSymKemOK i S g T e.msg := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).1 e h
  · cases h

theorem traceEntriesSymKem_at?_st {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : StEntry} (h : (tr.at? j : Option StEntry) = some e) :
    StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.1 e h
  · cases h

private theorem traceEntriesSymKem_at?_tr {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : TREntry} (h : (tr.at? j : Option TREntry) = some e) :
    EventSymKem (i := i) (S := S) (g := g) (T := T) e.ev := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.2.1 e h
  · cases h

theorem traceEntriesSymKem_at?_pqst {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : PQStEntry} (h : (tr.at? j : Option PQStEntry) = some e) :
    PQStateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.2.2.1 e h
  · cases h

private theorem traceEntriesSymKem_at?_pqev {tr : ExecTrace}
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : PQEvEntry} (h : (tr.at? j : Option PQEvEntry) = some e) :
    PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact (htr.2 j hj).2.2.2.2 e h
  · cases h

private theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 =
      match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).1 | none => none := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val
      | none => (x.run tr).2.val := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

/-- Pointwise Hoare preservation of `TraceEntriesSymKem` from a specific trace `tr`. -/
def TSymKemAt (tr : ExecTrace) {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  (x.run tr).2.val ≤ T → TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (x.run tr).2.val ∧
    ∀ a, (x.run tr).1 = some a → Q a

/-- Uniform Hoare preservation of `TraceEntriesSymKem` across all input traces. -/
def TSymKem {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q x

private theorem TSymKemAt.bind_read {tr : ExecTrace} {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hsnd : (x.run tr).2.val = tr)
    (hx : TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₁ x)
    (hf : ∀ a, Q₁ a → TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₂ (f a)) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr Q₂ (x >>= f) := by
  intro hle htr; rw [run_bind_snd] at hle ⊢; rw [run_bind_fst]; revert hle
  cases h1 : (x.run tr).1 with
  | none => intro _; rw [hsnd]; exact ⟨htr, fun _ hb => by cases hb⟩
  | some a =>
    rw [hsnd]
    intro hle
    have h1' := hx (hsnd.symm ▸ DY.Trace.le_trans _ _ _ ((f a).run tr).2.property hle) htr
    exact hf a (h1'.2 a h1) hle htr

theorem TSymKem.pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (Pure.pure a) := by
  intro tr _ htr; rw [Traceful.run_pure]; exact ⟨htr, fun _ hb => Option.some.inj hb ▸ ha⟩

theorem TSymKem.failure {α : Type} {Q : α → Prop} :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q (Alternative.failure : Traceful α) := by
  intro tr _ htr; rw [Traceful.run_failure]; exact ⟨htr, fun _ hb => by cases hb⟩

theorem TSymKem.bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TSymKem (i := i) (S := S) (g := g) (T := T) Q₁ x)
    (hf : ∀ a, Q₁ a → TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (f a)) :
    TSymKem (i := i) (S := S) (g := g) (T := T) Q₂ (x >>= f) := by
  intro tr hle htr; rw [run_bind_snd] at hle ⊢; rw [run_bind_fst]; revert hle
  cases h1 : (x.run tr).1 with
  | none => intro hle; exact ⟨(hx tr hle htr).1, fun _ hb => by cases hb⟩
  | some a =>
    intro hle
    have h1' := hx tr (DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hle) htr
    exact hf a (h1'.2 a h1) (x.run tr).2.val hle h1'.1

theorem TSymKem.guardP (p : Prop) {_ : Decidable p} :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (@_root_.guard Traceful _ p _) := by
  unfold _root_.guard; split
  · exact TSymKem.pure trivial
  · exact TSymKem.failure

private theorem guardP_snd (p : Prop) {_ : Decidable p} (tr : ExecTrace) :
    ((@_root_.guard Traceful _ p _).run tr).2.val = tr := by
  unfold _root_.guard; split
  · rw [Traceful.run_pure]
  · rw [Traceful.run_failure]

theorem TSymKem.guardTrace (p : ExecTrace → Bool) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.guardTrace p) := by
  intro tr _ htr; unfold DY.Libsignal.TripleRatchet.guardTrace; erw [Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

theorem TSymKem.requireTracePredicate (p : ExecTrace → Bool) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.guardTrace p) := by
  intro tr _ htr; unfold DY.Libsignal.PQXDH.guardTrace; simp only [Traceful.run_mk]
  split <;> exact ⟨htr, fun _ _ => trivial⟩

theorem TSymKem.traceLength :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      DY.Libsignal.TripleRatchet.traceLength := by
  intro tr _ htr; unfold DY.Libsignal.TripleRatchet.traceLength; erw [Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.getEntry_net (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun e : Network.ExecEntryT => TermSymKemOK i S g T e.msg) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesSymKem_at?_net htr he⟩

private theorem TSymKem.getEntry_st (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun e : StEntry => StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state)
      (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesSymKem_at?_st htr he⟩

theorem TSymKem.getEntry_tr (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun e : TREntry => EventSymKem (i := i) (S := S) (g := g) (T := T) e.ev)
      (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesSymKem_at?_tr htr he⟩

private theorem TSymKem.getEntry_pqst (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun e : PQStEntry => PQStateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state)
      (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesSymKem_at?_pqst htr he⟩

private theorem TSymKem.getEntry_pqev (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun e : PQEvEntry => PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev)
      (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesSymKem_at?_pqev htr he⟩

theorem TSymKem.receiveMessage (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T)
      (Network.receiveMessage j) := by
  rw [DY.Network.receiveMessage_eq_1]
  exact TSymKem.bind (TSymKem.getEntry_net j) fun _ he => TSymKem.pure he

private theorem bind_snd_of_read {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} (hx : (x.run tr).2.val = tr) (hf : ∀ a, ((f a).run tr).2.val = tr) :
    ((x >>= f).run tr).2.val = tr := by
  rw [run_bind_snd]
  cases (x.run tr).1 with
  | none => exact hx
  | some a => rw [hx]; exact hf a

private theorem getEntry_snd (E : Type) [ExecTraceTypes.Has E] (j : Nat) (tr : ExecTrace) :
    (((DY.getEntry j : Traceful E).run tr).2.val) = tr := by
  rw [DY.getEntry_eq_1, Traceful.run_mk]

private theorem receiveMessage_snd (j : Nat) (tr : ExecTrace) :
    ((Network.receiveMessage j).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1]
  exact bind_snd_of_read (getEntry_snd Network.ExecEntryT j tr) fun _ => by rw [Traceful.run_pure]

private theorem TSymKemAt.receiveMessage (tr : ExecTrace) (j : Nat) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr
      (fun m => TermSymKemOK i S g T m ∧ tr.getMessageSentAt j = some m)
      (Network.receiveMessage j) := by
  intro _ htr
  rw [DY.Network.receiveMessage_eq_1,
      DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk]
  dsimp only
  rcases hat : (tr.at? j : Option Network.ExecEntryT) with _ | ⟨msg⟩
  · exact ⟨htr, fun _ h => by cases h⟩
  · dsimp only
    rw [Traceful.run_pure]
    refine ⟨htr, fun a ha => ?_⟩
    injection ha with ha; subst ha
    refine ⟨traceEntriesSymKem_at?_net htr hat, ?_⟩
    rw [DY.Trace.getMessageSentAt_eq_1, hat]

theorem TSymKem.getLocalState (p : Participant) (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (StateSymKem (i := i) (S := S) (g := g) (T := T))
      (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1,
      DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TSymKem.bind (TSymKem.bind (TSymKem.getEntry_st j) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState TRState =>
      StateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst

private theorem TSymKem.getPQLocalState (p : Participant) (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (PQStateSymKem (i := i) (S := S) (g := g) (T := T))
      (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1,
      DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TSymKem.bind (TSymKem.bind (TSymKem.getEntry_pqst j) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState PQXDHState =>
      PQStateSymKem (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst

theorem TSymKem.getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun sk => TermSymKemOK i S g T sk ∧
        (kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk sk)).length = 1568))
      (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  refine TSymKem.bind (TSymKem.getPQLocalState p stateIdx) fun s hst => ?_
  unfold _root_.guard
  split
  · next hkind =>
    exact TSymKem.bind (TSymKem.pure (Q := fun _ => True) trivial) fun _ _ =>
      TSymKem.pure ⟨hst.1, fun hk => hst.2 (hkind.trans hk)⟩
  · exact TSymKem.bind (TSymKem.failure (Q := fun _ => False)) fun _ h => False.elim h

private theorem getKey_snd (p : Participant) (stateIdx : Nat) (kind : KeyKind) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.getKey p stateIdx kind).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [DY.PersistentLocalState.getLocalState_eq_1,
      DY.PersistentGlobalState.getGlobalState_eq_1]
  refine bind_snd_of_read ?_ fun _ => bind_snd_of_read (guardP_snd _ tr) fun _ => by
    rw [Traceful.run_pure]
  refine bind_snd_of_read ?_ fun _ => bind_snd_of_read (guardP_snd _ tr) fun _ => by
    rw [Traceful.run_pure]
  exact bind_snd_of_read (getEntry_snd PQStEntry stateIdx tr) fun _ => by rw [Traceful.run_pure]

theorem TSymKem.lookupIdentity (p : Participant) (regIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun kv : DY.Bytes × DY.Bytes => TermSymKemOK i S g T kv.1 ∧ TermSymKemOK i S g T kv.2)
      (DY.Libsignal.PQXDH.lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine TSymKem.bind (TSymKem.getEntry_pqev regIdx) fun e he => ?_
  cases hev : e.ev with
  | IdentityRegistered p' _ _ _ =>
    rw [hev] at he
    exact TSymKem.bind (TSymKem.guardP (p' = p)) fun _ _ => TSymKem.pure he
  | _ => exact TSymKem.failure

private theorem lookupIdentity_snd (p : Participant) (regIdx : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.lookupIdentity p regIdx).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine bind_snd_of_read (getEntry_snd PQEvEntry regIdx tr) fun e => ?_
  cases e.ev with
  | IdentityRegistered p' _ _ _ =>
    exact bind_snd_of_read (guardP_snd (p' = p) tr) fun _ => by rw [Traceful.run_pure]
  | _ => rw [Traceful.run_failure]

theorem TSymKem.genRand (n : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (DY.Random.genRand n) := by
  intro tr _ htr
  rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  refine ⟨traceEntriesSymKem_append_rnd n htr, ?_⟩
  intro a ha; injection ha with ha; subst ha
  exact termSymKemOK_rand i S g T tr.length n

theorem TSymKem.sendMessage {msg : DY.Bytes} (hm : TermSymKemOK i S g T msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (Network.sendMessage msg) := by
  intro tr _ htr
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
      Traceful.run_mk]
  exact ⟨traceEntriesSymKem_append_net hm htr, fun _ _ => trivial⟩

theorem TSymKem.storeLocalState (p : Participant) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (PersistentLocalState.storeLocalState p st) := by
  intro tr _ htr
  rw [DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, Traceful.run_mk]
  refine ⟨traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hst),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr,
    fun _ _ => trivial⟩
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, st⟩⟩ : StEntry)
    have h1 := (((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal TRState)
        tr e.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.State.baseAttackerKnowledge.internal TRState)
        tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState TRState) tr ⟨⟨p, st⟩⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

theorem TSymKem.logEvent {ev : TREvent}
    (hev : EventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  refine ⟨traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hev),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr,
    fun _ _ => trivial⟩
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

theorem TSymKem.logPQEvent {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesSymKem_append_pqev hev htr, fun _ _ => trivial⟩

theorem TSymKem.logCEvent (ev : ComposedEvent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  refine ⟨traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr,
    fun _ _ => trivial⟩
  rw [DY.Trace.append_eq_1,
      DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : CEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows ComposedEvent tr
        ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

/-! ## Triple-Ratchet & PQXDH Operations -/

def TRSignalMsgSymKem (msg : TRSignalMsg) : Prop :=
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
      have hwf := hw
      rw [← hpv] at hwf
      have h3 := memoOK_trWire_elim (w := x) hwf
      exact ⟨hw, hm, h3.1, h3.2.1, h3.2.2⟩

theorem TSymKem.receiveSignalMsg (msgIdx : Nat) :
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

def ChainSymKem (c : RecvChain) : Prop :=
  TermSymKemOK i S g T c.ratchetKey ∧ TermSymKemOK i S g T c.chainKey

private theorem termSymKemOK_findRecvChain {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (hf : findRecvChain st.recv pk = some c) :
    ChainSymKem (i := i) (S := S) (g := g) (T := T) c :=
  hst.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)

private theorem termSymKemOK_recvChainFor {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    {b : Bool}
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
  refine TSymKem.bind (TSymKem.guardP _) fun _ _ =>
    TSymKem.bind (TSymKem.genRand 32) fun dhs hdhs => ?_
  have hc1 := termSymKemOK_createChain hst.2.2.1 hpk hst.2.2.2.1
  have hc2 := termSymKemOK_createChain hc1.1 hpk hdhs
  have hc_new : ChainSymKem (i := i) (S := S) (g := g) (T := T)
      { ratchetKey := pk, chainKey := (createChain st.rk pk st.dhs).2,
        index := 0, rIdx := st.rIdx + 2 } :=
    ⟨hpk, hc1.2⟩
  refine TSymKem.pure ⟨⟨hst.1, hst.2.1, hc2.1, hdhs, hc2.2,
    hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, fun c' hc' => ?_⟩, hc_new⟩
  rcases List.mem_append.mp (List.mem_of_mem_drop hc') with hmem | hmem
  · exact hst.2.2.2.2.2.2.2 c' hmem
  · rcases List.mem_singleton.mp hmem with rfl; exact hc_new

theorem TSymKem.ensureReceiverChain {st : TRState} {pk : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) (hpk : TermSymKemOK i S g T pk) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun p : TRState × RecvChain × Bool =>
        StateSymKem (i := i) (S := S) (g := g) (T := T) p.1 ∧
        ChainSymKem (i := i) (S := S) (g := g) (T := T) p.2.1)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only
    [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · next c hr => exact TSymKem.pure ⟨hst, termSymKemOK_recvChainFor hst hpk hr⟩
  · exact TSymKem.bind (TSymKem.dhRatchetStep hst hpk) fun ⟨_, _⟩ h => TSymKem.pure h
  · exact TSymKem.failure

theorem termSymKemOK_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : ChainSymKem (i := i) (S := S) (g := g) (T := T) c)
    (hcm : consumeMessageKey c counter = some (seed, c')) :
    TermSymKemOK i S g T seed ∧ ChainSymKem (i := i) (S := S) (g := g) (T := T) c' := by
  unfold consumeMessageKey at hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  have hck := termSymKemOK_kdfCk (termSymKemOK_chainKeyAt (counter.toNat - c.index.toNat) hc.2)
  exact ⟨hck.2, hc.1, hck.1⟩

theorem stateSymKem_setRecvChain {st : TRState} {c' : RecvChain} {spqr' : DY.Bytes}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st)
    (hc' : ChainSymKem (i := i) (S := S) (g := g) (T := T) c')
    (hspqr' : TermSymKemOK i S g T spqr') :
    StateSymKem (i := i) (S := S) (g := g) (T := T)
      { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1,
    hspqr', fun c hc => ?_⟩
  unfold setRecvChain at hc
  obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc
  split at heq <;> subst heq
  · exact hc'
  · exact hst.2.2.2.2.2.2.2 c₀ hc₀

theorem TSymKem.verifyMacAndDecrypt {st : TRState} {msg : TRSignalMsg} {pqSalt seed : DY.Bytes}
    (hmsg : TRSignalMsgSymKem (i := i) (S := S) (g := g) (T := T) msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  refine TSymKem.bind (TSymKem.guardP _) fun _ _ tr _ htr => by
    erw [Traceful.run_mk]
    exact ⟨htr, fun _ hm => termSymKemOK_symDec hm hmsg.2.2.2.1⟩

theorem TSymKem.logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (hpk : TermSymKemOK i S g T pk) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat), TermSymKemOK i S g T ck →
      TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; exact TSymKem.pure trivial
  | ck, n, k + 1, hck => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    have hkdf := termSymKemOK_kdfCk hck
    exact TSymKem.bind (TSymKem.logEvent ⟨hkdf.2, hpk⟩) fun _ _ =>
      TSymKem.logSkippedKeys s pk rIdx src hpk (kdfCk ck).1 (n + 1) k hkdf.1

theorem TSymKem.logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) {st : TRState}
    (hst : StateSymKem (i := i) (S := S) (g := g) (T := T) st) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.storeLocalState me hst

theorem TSymKem.messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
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
    TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => ?_
  have hck := termSymKemOK_kdfCk hst.2.2.2.2.1
  have hkeys := termSymKemOK_trMsgKeys hpqSalt hck.2
  have ⟨hk_len, hiv_len⟩ := trMsgKeys_lengths i S g pqSalt (kdfCk st.cks).2
  have hwire := termSymKemOK_trHonestWireMsg (termSymKemOK_dhPk hst.2.2.2.1) st.ns st.pn
    (termSymKemOK_symEnc hk_len hiv_len hkeys.1 hkeys.2.2 hm) hspqr.2.2
  exact TSymKem.bind (TSymKem.logMessageKeyAndStore me _ .sender _ _ _ _ _
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hck.1, hst.2.2.2.2.2.1, hspqr.1, hst.2.2.2.2.2.2.2⟩)
    fun _ _ => TSymKem.sendMessage
      (termSymKemOK_concat hwire (termSymKemOK_computeMac hkeys.2.1 hst.1 hst.2.1 hwire))

theorem TSymKem.messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) :=
  TSymKem.bind (TSymKem.getLocalState me stateIdx) fun _ _ =>
    TSymKem.bind (TSymKem.genRand 32) fun _ _ => TSymKem.failure

theorem TSymKem.messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat)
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
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m hm => ?_
      have hrest : TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
          (do DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo me) msg.ratchetKey
                c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
              DY.ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (st.sessionInfo me)
                .receiver seed pqSalt msg.counter c.rIdx stateIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) :=
        TSymKem.bind (TSymKem.logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2) fun _ _ =>
          TSymKem.bind
            (TSymKem.logEvent (ev := TREvent.Received me st.peer msg.ratchetKey msg.counter m) hm)
            fun _ _ =>
          TSymKem.logMessageKeyAndStore me _ .receiver _ _ _ _ _
            (stateSymKem_setRecvChain hst hc' hspqr')
      split
      · exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
          TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => hrest
      · exact hrest
    · exact TSymKem.failure
  · exact TSymKem.failure

theorem TSymKem.messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageDecryptSkipped
        me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst =>
    TSymKem.bind (TSymKem.receiveSignalMsg msgIdx) fun msg hmsg =>
    TSymKem.bind (TSymKem.getEntry_tr skippedKeyEventIdx) fun _ _ => ?_
  split
  · refine TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.bind (TSymKem.guardTrace _) fun _ _ => ?_
    split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termSymKemOK_spqrRecv hst.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      exact TSymKem.bind (TSymKem.sendMessage hkey) fun _ _ =>
        TSymKem.bind (TSymKem.receiveMessage pqIdx) fun _ _ =>
        TSymKem.bind (TSymKem.verifyMacAndDecrypt hmsg) fun m hm =>
        TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
        TSymKem.bind (TSymKem.logEvent (ev := TREvent.Received me st.peer _ _ m) hm) fun _ _ =>
        TSymKem.logMessageKeyAndStore me _ .receiver _ _ _ _ _
          ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
           hst.2.2.2.2.2.1, hspqr', hst.2.2.2.2.2.2.2⟩
    · exact TSymKem.failure
  · exact TSymKem.failure

private theorem termSymKemOK_serializedIk {pk : DY.Bytes} (hpk : TermSymKemOK i S g T pk) :
    TermSymKemOK i S g T (serializedIk pk) :=
  termSymKemOK_concat (termSymKemOK_lit _) hpk

private theorem termSymKemOK_agree {pk sk : DY.Bytes}
    (hpk : TermSymKemOK i S g T pk) (hsk : TermSymKemOK i S g T sk) :
    TermSymKemOK i S g T (agree pk sk) :=
  termSymKemOK_dh (memoOK_x25519Key hpk) hsk

private theorem termSymKemOK_pqxdhIkm {dh1 dh2 dh3 : DY.Bytes} {dh4 : Option DY.Bytes}
    {ss : DY.Bytes}
    (h1 : TermSymKemOK i S g T dh1) (h2 : TermSymKemOK i S g T dh2)
    (h3 : TermSymKemOK i S g T dh3)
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
  have hprk : TermSymKemOK i S g T (hmac zeroSalt ikm) :=
    termSymKemOK_hmac (termSymKemOK_lit _) hikm
  have hinfo : TermSymKemOK i S g T pqxdhLabel := termSymKemOK_lit _
  exact ⟨termSymKemOK_hkdfBlock1 hprk hinfo,
         termSymKemOK_hkdfBlock2 hprk hinfo,
         termSymKemOK_hkdfBlock3 hprk hinfo⟩

private theorem termSymKemOK_aliceAgreement {ikA ek ikBPk spk pqpk : DY.Bytes}
    {opk : Option DY.Bytes} {entropy : DY.Bytes}
    (hpq_len : (gamma i S g pqpk).length = 1568)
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
  obtain ⟨hct, hss⟩ := termSymKemOK_kemEncap hpq_len hpqpk hent
  have hikm : TermSymKemOK i S g T
      (pqxdhIkm (agree spk ikA) (agree ikBPk ek) (agree spk ek) (opk.map (agree · ek))
        (DY.PQKem.kemEncap pqpk entropy).2) := by
    refine termSymKemOK_pqxdhIkm
      (termSymKemOK_agree hspk hikA) (termSymKemOK_agree hikB hek)
      (termSymKemOK_agree hspk hek) ?_ hss
    intro d hd; cases opk with
    | none => cases hd
    | some o =>
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      exact termSymKemOK_agree (hopk o rfl) hek
  obtain ⟨hrk, hck, hpqr⟩ := termSymKemOK_pqxdhKdf hikm
  exact ⟨hct, hrk, hck, hpqr⟩

private theorem termSymKemOK_bobAgreement {ikB spkSk pqsk : DY.Bytes}
    {opkSk : Option DY.Bytes} {ikAPk ek ct : DY.Bytes} {keys : HandshakeKeys}
    (hpq_len : (gamma i S g (DY.PQKem.kemPk pqsk)).length = 1568)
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
    · exact termSymKemOK_kemDecap hpq_len hdec hct
  have hdh4 : ∀ x, (opkSk.map fun o => agree ek o) = some x → TermSymKemOK i S g T x := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact termSymKemOK_agree hek (hopkSk o ho)
  exact termSymKemOK_pqxdhKdf
    (termSymKemOK_pqxdhIkm (termSymKemOK_agree hikA hspkSk) (termSymKemOK_agree hek hikB)
      (termSymKemOK_agree hek hspkSk) hdh4 hss)

private def AliceHandshakeSymKem (o : AliceHandshakeOut) : Prop :=
  TermSymKemOK i S g T o.ikA ∧ TermSymKemOK i S g T o.ikB ∧ TermSymKemOK i S g T o.spk ∧
  TermSymKemOK i S g T o.pqpk ∧ (∀ opk, o.opk = some opk → TermSymKemOK i S g T opk) ∧
  TermSymKemOK i S g T o.ek ∧ TermSymKemOK i S g T o.ct ∧
  TermSymKemOK i S g T o.keys.rk ∧ TermSymKemOK i S g T o.keys.ck ∧ TermSymKemOK i S g T o.keys.pqr

private theorem TSymKemAt.aliceHandshake (tr₀ : ExecTrace)
    (a b : Participant) (idStateIdx regIdxB : Nat) (h : BundleHandles)
    (hpq_ok : ∀ spk spkSig pqpk pqpkSig : DY.Bytes,
      tr₀.getMessageSentAt h.spk = some spk →
      tr₀.getMessageSentAt h.spkSig = some spkSig →
      tr₀.getMessageSentAt h.pqpk = some pqpk →
      tr₀.getMessageSentAt h.pqpkSig = some pqpkSig →
      (∀ idx, h.opk = some idx → ∃ o, tr₀.getMessageSentAt idx = some o) →
      (gamma i S g pqpk).length = 1568) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr₀
      (AliceHandshakeSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  apply TSymKemAt.bind_read (getKey_snd a idStateIdx .identity tr₀)
    (TSymKem.getKey a idStateIdx .identity tr₀)
  intro ikA ⟨hikA, _⟩
  apply TSymKemAt.bind_read (lookupIdentity_snd b regIdxB tr₀)
    (TSymKem.lookupIdentity b regIdxB tr₀)
  intro p hkv; rcases p with ⟨ikB, _⟩; dsimp only
  apply TSymKemAt.bind_read (receiveMessage_snd h.spk tr₀)
    (TSymKemAt.receiveMessage tr₀ h.spk)
  intro spk ⟨hspk, hspk_at⟩
  apply TSymKemAt.bind_read (receiveMessage_snd h.spkSig tr₀)
    (TSymKemAt.receiveMessage tr₀ h.spkSig)
  intro spkSig ⟨_, hspkSig_at⟩
  apply TSymKemAt.bind_read (receiveMessage_snd h.pqpk tr₀)
    (TSymKemAt.receiveMessage tr₀ h.pqpk)
  intro pqpk ⟨hpqpk, hpqpk_at⟩
  apply TSymKemAt.bind_read (receiveMessage_snd h.pqpkSig tr₀)
    (TSymKemAt.receiveMessage tr₀ h.pqpkSig)
  intro pqpkSig ⟨_, hpqpkSig_at⟩
  apply TSymKemAt.bind_read (guardP_snd _ tr₀) (TSymKem.guardP _ tr₀); intro _ _
  apply TSymKemAt.bind_read (guardP_snd _ tr₀) (TSymKem.guardP _ tr₀); intro _ _
  cases hopk_eq : h.opk <;> dsimp only
  · have hpq_len : (gamma i S g pqpk).length = 1568 :=
      hpq_ok spk spkSig pqpk pqpkSig hspk_at hspkSig_at hpqpk_at hpqpkSig_at
        (fun _ hc => by rw [hopk_eq] at hc; cases hc)
    exact (TSymKem.bind (TSymKem.pure (Q := fun opk : Option DY.Bytes =>
        ∀ o, opk = some o → TermSymKemOK i S g T o) (fun _ hc => by cases hc)) fun opk hopk =>
      TSymKem.bind (TSymKem.genRand 32) fun ek hek =>
      TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.bind (TSymKem.genRand 32) fun entropy hent => by
        obtain ⟨hct, hrk, hck, hpqr⟩ :=
          termSymKemOK_aliceAgreement hpq_len hikA hek hkv.1 hspk hpqpk hopk hent
        exact TSymKem.pure
          ⟨termSymKemOK_dhPk hikA, hkv.1, hspk, hpqpk, hopk,
           termSymKemOK_dhPk hek, hct, hrk, hck, hpqr⟩) tr₀
  · next opkIdx =>
    apply TSymKemAt.bind_read (receiveMessage_snd opkIdx tr₀)
      (TSymKemAt.receiveMessage tr₀ opkIdx)
    intro o ⟨ho, ho_at⟩
    have hpq_len : (gamma i S g pqpk).length = 1568 :=
      hpq_ok spk spkSig pqpk pqpkSig hspk_at hspkSig_at hpqpk_at hpqpkSig_at
        (fun _ hc => by rw [hopk_eq] at hc; injection hc with hc'; subst hc'; exact ⟨o, ho_at⟩)
    exact (TSymKem.bind (TSymKem.pure (Q := fun opk : Option DY.Bytes =>
        ∀ o', opk = some o' → TermSymKemOK i S g T o')
        (fun _ hc => Option.some.inj hc ▸ ho)) fun opk hopk =>
      TSymKem.bind (TSymKem.genRand 32) fun ek hek =>
      TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.bind (TSymKem.guardP _) fun _ _ =>
      TSymKem.bind (TSymKem.genRand 32) fun entropy hent => by
        obtain ⟨hct, hrk, hck, hpqr⟩ :=
          termSymKemOK_aliceAgreement hpq_len hikA hek hkv.1 hspk hpqpk hopk hent
        exact TSymKem.pure
          ⟨termSymKemOK_dhPk hikA, hkv.1, hspk, hpqpk, hopk,
           termSymKemOK_dhPk hek, hct, hrk, hck, hpqr⟩) tr₀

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

private theorem TSymKemAt.aliceStart (tr₀ : ExecTrace)
    (a b : Participant) (idStateIdx regIdxB : Nat) (h : BundleHandles)
    (hpq_ok : ∀ spk spkSig pqpk pqpkSig : DY.Bytes,
      tr₀.getMessageSentAt h.spk = some spk →
      tr₀.getMessageSentAt h.spkSig = some spkSig →
      tr₀.getMessageSentAt h.pqpk = some pqpk →
      tr₀.getMessageSentAt h.pqpkSig = some pqpkSig →
      (∀ idx, h.opk = some idx → ∃ o, tr₀.getMessageSentAt idx = some o) →
      (gamma i S g pqpk).length = 1568) :
    TSymKemAt (i := i) (S := S) (g := g) (T := T) tr₀ (fun _ => True)
      (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine TSymKemAt.bind (TSymKemAt.aliceHandshake tr₀ a b idStateIdx regIdxB h hpq_ok) fun o ho =>
    TSymKem.bind (TSymKem.genRand 32) fun dhsA hdhsA =>
    TSymKem.bind (TSymKem.sendMessage ho.2.2.2.2.2.1) fun _ _ =>
    TSymKem.bind (TSymKem.sendMessage ho.2.2.2.2.2.2.1) fun _ _ =>
    TSymKem.bind TSymKem.traceLength fun _ _ =>
    TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ =>
    TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
    TSymKem.bind (TSymKem.logCEvent _) fun _ _ => ?_
  rcases ho with ⟨hikA, hikB, hspk, _, _, _, _, hrk, hck, hpqr⟩
  have hc := termSymKemOK_createChain hrk hspk hdhsA
  refine TSymKem.storeLocalState a
    ⟨termSymKemOK_serializedIk hikA, termSymKemOK_serializedIk hikB, hc.1, hdhsA, hc.2,
     termSymKemOK_concat (termSymKemOK_dhPk hdhsA) hrk,
     memoOK_spqrInit hpqr (termSymKemOK_lit _), fun c hmem => ?_⟩
  rcases List.mem_singleton.mp hmem with rfl
  exact ⟨hspk, hck⟩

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
  apply TSymKem.bind (TSymKem.getKey b h.ik .identity); intro ikB ⟨hikB, _⟩
  apply TSymKem.bind (TSymKem.getKey b h.spk .signedPrekey); intro spkSk ⟨hspkSk, _⟩
  apply TSymKem.bind (TSymKem.getKey b h.pqspk .pqPrekey); intro pqsk ⟨hpqsk, hpq_fn⟩
  have hpq_len := hpq_fn rfl
  cases h.opk <;> dsimp only
  · apply TSymKem.bind (TSymKem.pure (Q := fun opkSk : Option DY.Bytes =>
        ∀ o, opkSk = some o → TermSymKemOK i S g T o) (fun _ hc => by cases hc))
    intro _ hopk
    apply TSymKem.bind (TSymKem.lookupIdentity a regIdxA); intro p hkv
    rcases p with ⟨_, _⟩; dsimp only
    apply TSymKem.bind (TSymKem.receiveMessage ekIdx); intro ek hek
    apply TSymKem.bind (TSymKem.receiveMessage ctIdx); intro ct hct
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    split
    · next keys hba =>
      obtain ⟨hrk, hck, hpqr⟩ :=
        termSymKemOK_bobAgreement hpq_len hikB hspkSk hpqsk hopk hkv.1 hek hct hba
      exact TSymKem.pure ⟨hkv.1, termSymKemOK_dhPk hikB, hspkSk, hrk, hck, hpqr, hek⟩
    · exact TSymKem.failure
  · apply TSymKem.bind (TSymKem.getKey b _ .oneTimePrekey); intro o ⟨ho, _⟩
    apply TSymKem.bind (TSymKem.pure (Q := fun opkSk : Option DY.Bytes =>
        ∀ o', opkSk = some o' → TermSymKemOK i S g T o')
        (fun _ hc => Option.some.inj hc ▸ ho))
    intro _ hopk
    apply TSymKem.bind (TSymKem.lookupIdentity a regIdxA); intro p hkv
    rcases p with ⟨_, _⟩; dsimp only
    apply TSymKem.bind (TSymKem.receiveMessage ekIdx); intro ek hek
    apply TSymKem.bind (TSymKem.receiveMessage ctIdx); intro ct hct
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    split
    · next keys hba =>
      obtain ⟨hrk, hck, hpqr⟩ :=
        termSymKemOK_bobAgreement hpq_len hikB hspkSk hpqsk hopk hkv.1 hek hct hba
      exact TSymKem.pure ⟨hkv.1, termSymKemOK_dhPk hikB, hspkSk, hrk, hck, hpqr, hek⟩
    · exact TSymKem.failure

private theorem TSymKem.bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.bobStart_eq_inline]
  refine TSymKem.bind (TSymKem.bobHandshake b a kh regIdxA mh.ek mh.ct) fun o ho =>
    TSymKem.bind (TSymKem.receiveSignalMsg mh.msg) fun msg hmsg => ?_
  rcases ho with ⟨hikA, hikB, hspkSk, hrk, hck, hpqr, hek⟩
  have hst0 : StateSymKem (i := i) (S := S) (g := g) (T := T)
      { peer := a, myIk := serializedIk o.ikB, peerIk := serializedIk o.ikA,
        rk := o.keys.rk, dhs := o.spkSk, cks := o.keys.ck,
        ns := 0, pn := 0,
        sid := DY.Concat.concat (DY.X25519.normalizeX25519Key msg.ratchetKey) o.keys.rk,
        initiator := false, rIdx := 0, recv := [],
        spqr := DY.Spqr.spqrInit o.keys.pqr spqrB2A } :=
    ⟨termSymKemOK_serializedIk hikB, termSymKemOK_serializedIk hikA, hrk, hspkSk, hck,
     termSymKemOK_concat (memoOK_x25519Key hmsg.2.2.1) hrk,
     memoOK_spqrInit hpqr (termSymKemOK_lit _), fun _ hmem => nomatch hmem⟩
  refine TSymKem.bind (TSymKem.ensureReceiverChain hst0 hmsg.2.2.1)
    fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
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
                DY.ProtocolEvent.logEvent
                  (TREvent.DHRatchet b st.peer msg.ratchetKey (DY.DiffieHellman.dhPk st.dhs))
                DY.ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
              DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
              let skipped := msg.counter.toNat - c.index.toNat
              let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
              DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey
                c.rIdx childIdx c.chainKey c.index skipped
              DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b)
                .receiver seed pqSalt msg.counter c.rIdx childIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) := by
        intro doneIdx
        have hfin : ∀ _ : Bool, TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
            (do DY.ProtocolEvent.logEvent
                  (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
                let skipped := msg.counter.toNat - c.index.toNat
                let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
                DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey
                  c.rIdx childIdx c.chainKey c.index skipped
                DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
                DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b)
                  .receiver seed pqSalt msg.counter c.rIdx childIdx
                  { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun _ =>
          TSymKem.bind (TSymKem.logCEvent _) fun _ _ =>
          TSymKem.bind TSymKem.traceLength fun _ _ =>
          TSymKem.bind (TSymKem.logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2) fun _ _ =>
          TSymKem.bind
            (TSymKem.logEvent (ev := TREvent.Received b st.peer msg.ratchetKey msg.counter m) hm)
            fun _ _ =>
          TSymKem.logMessageKeyAndStore b _ .receiver _ _ _ _ _
            (stateSymKem_setRecvChain hst hc' hspqr')
        split
        · exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
            TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => hfin true
        · exact hfin false
      have hek_ev : PQEventSymKem (i := i) (S := S) (g := g) (T := T)
          (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) := hek
      cases o.opk <;> dsimp only
      · exact TSymKem.bind TSymKem.traceLength fun doneIdx _ =>
          TSymKem.bind (TSymKem.logPQEvent hek_ev) fun _ _ => htail doneIdx
      · exact TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
          TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ =>
          TSymKem.bind TSymKem.traceLength fun doneIdx _ =>
          TSymKem.bind (TSymKem.logPQEvent hek_ev) fun _ _ => htail doneIdx
    · exact TSymKem.failure
  · exact TSymKem.failure

/-! ## Environment / Compromise Operations -/

theorem TSymKem.exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeKey me stateIdx k) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst => ?_
  cases k with
  | rk => exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.sendMessage hst.2.2.1
  | dhs => exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.sendMessage hst.2.2.2.1
  | cks =>
    exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ => TSymKem.sendMessage hst.2.2.2.2.1
  | ckr _ =>
    dsimp only; split
    · next c hf =>
      exact TSymKem.bind (TSymKem.logEvent trivial) fun _ _ =>
        TSymKem.sendMessage (termSymKemOK_findRecvChain hst hf).2
    · exact TSymKem.failure

theorem TSymKem.exposeSpqr (me : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx) :=
  TSymKem.bind (TSymKem.getLocalState me stateIdx) fun st hst =>
    TSymKem.bind
      (TSymKem.logEvent (ev := TREvent.ExposedSpqr (st.sessionInfo me) st.spqr _) hst.2.2.2.2.2.2.1)
      fun _ _ => TSymKem.sendMessage hst.2.2.2.2.2.2.1

theorem TSymKem.exposeSkipped (skippedKeyEventIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeSkipped skippedKeyEventIdx) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine TSymKem.bind (TSymKem.getEntry_tr skippedKeyEventIdx) fun e he => ?_
  split
  · next s pk n seed rIdx src heq =>
    rw [heq] at he
    have he' : TermSymKemOK i S g T seed ∧ TermSymKemOK i S g T pk := he
    exact TSymKem.bind (TSymKem.guardTrace _) fun _ _ =>
      TSymKem.bind (TSymKem.logEvent (ev := TREvent.ExposedMK s seed n rIdx) he'.1)
        fun _ _ => TSymKem.sendMessage he'.1
  · exact TSymKem.failure

private theorem termSymKemOK_of_dhSkOf {pk sk : DY.Bytes}
    (h : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) = some sk)
    (hpk : TermSymKemOK i S g T pk) :
    TermSymKemOK i S g T sk := by
  have hk := memoOK_x25519Key hpk
  unfold extractDhSecretKey at h
  split at h <;> try cases h
  next hx =>
    have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key pk)
    change (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF =
      some { sk := sk } at hx
    rw [hx] at hpv
    change TermSymKemOK i S g T (DY.X25519.normalizeX25519Key pk) at hk
    rw [← hpv] at hk
    exact memoOK_dhPk_elim hk

private theorem termSymKemOK_of_kemPkInvert {pk sk : DY.Bytes}
    (h : (DY.PQKem.invertKemPublicKey pk : Option DY.Bytes) = some sk)
    (hpk : TermSymKemOK i S g T pk) :
    TermSymKemOK i S g T sk := by
  unfold DY.PQKem.invertKemPublicKey at h
  split at h <;> try cases h
  next hx =>
    have hpv := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
    change pk.view? DY.PQKem.Pk.SubF = some { sk := sk } at hx
    rw [hx] at hpv
    rw [← hpv] at hpk
    exact memoOK_kemPk_elim hpk

private theorem TSymKem.compromiseIK (p : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromiseIK p stateIdx) :=
  TSymKem.bind (TSymKem.getKey p stateIdx .identity) fun _ ⟨hik, _⟩ =>
    TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hik

private theorem TSymKem.compromiseSPK (b : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromiseSPK b stateIdx) :=
  TSymKem.bind (TSymKem.getKey b stateIdx .signedPrekey) fun _ ⟨hspk, _⟩ =>
    TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hspk

private theorem TSymKem.compromisePQSPK (b : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromisePQSPK b stateIdx) :=
  TSymKem.bind (TSymKem.getKey b stateIdx .pqPrekey) fun _ ⟨hpqsk, _⟩ =>
    TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hpqsk

private theorem TSymKem.compromiseOPK (b : Participant) (stateIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromiseOPK b stateIdx) :=
  TSymKem.bind (TSymKem.getKey b stateIdx .oneTimePrekey) fun _ ⟨hopk, _⟩ =>
    TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
    TSymKem.bind (TSymKem.logPQEvent trivial) fun _ _ => TSymKem.sendMessage hopk

private theorem TSymKem.breakDH :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.PQXDH.breakDH :=
  TSymKem.logPQEvent trivial

private theorem TSymKem.breakKEM :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.PQXDH.breakKEM :=
  TSymKem.logPQEvent trivial

private theorem TSymKem.invertDH (pkIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.invertDH pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
    TSymKem.bind (TSymKem.receiveMessage pkIdx) fun pk hpk => ?_
  rcases hdh : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with _ | sk
  · exact TSymKem.failure
  · exact TSymKem.sendMessage (termSymKemOK_of_dhSkOf hdh hpk)

private theorem TSymKem.invertKEM (pkIdx : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  refine TSymKem.bind (TSymKem.requireTracePredicate _) fun _ _ =>
    TSymKem.bind (TSymKem.receiveMessage pkIdx) fun pk hpk =>
    TSymKem.bind (Q₁ := TermSymKemOK i S g T) (fun _ _ htr => by
      erw [DY.Traceful.run_mk]
      exact ⟨htr, fun _ hsk => termSymKemOK_of_kemPkInvert hsk hpk⟩) fun _ hsk =>
    TSymKem.sendMessage hsk

/-! ## Setup Trace and Explained-Run Preservation -/

private theorem traceEntriesSymKem_setupTrace {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) (hcompat : GhostAndSemMatchSetup i r S g) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (setupTrace r) := by
  have hpq1568 : (gamma i S g (DY.PQKem.kemPk (randTerm 16 64))).length = 1568 := by
    rw [← Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupPublic_6 hwf.1]
    change (gamma i S g r.pqpkPubTerm).length = 1568
    rw [hcompat.2.1 r.pqpkPubTerm (by simp)]
    exact hwf.2.2.2.2.1
  have hr0 := termSymKemOK_rand i S g T 0 32
  have hr5 := termSymKemOK_rand i S g T 5 32
  have hr10 := termSymKemOK_rand i S g T 10 32
  have hr11 := termSymKemOK_rand i S g T 11 64
  have hr16 := termSymKemOK_rand i S g T 16 64
  have hr17 := termSymKemOK_rand i S g T 17 64
  have hr22 := termSymKemOK_rand i S g T 22 32
  have h1 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (Symbolic.Swarm.CREF.TR.setupTr1 r.alice) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr1
    exact traceEntriesSymKem_append_pqst r.alice ⟨hr0, fun h => by cases h⟩
      (traceEntriesSymKem_append_net (memoOK_vk hr0)
        (traceEntriesSymKem_append_net (termSymKemOK_dhPk hr0)
          (traceEntriesSymKem_append_pqev ⟨termSymKemOK_dhPk hr0, memoOK_vk hr0⟩
            (traceEntriesSymKem_append_rnd 32 traceEntriesSymKem_nil))))
  have h2 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (Symbolic.Swarm.CREF.TR.setupTr2 r.alice r.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr2
    exact traceEntriesSymKem_append_pqst r.bob ⟨hr5, fun h => by cases h⟩
      (traceEntriesSymKem_append_net (memoOK_vk hr5)
        (traceEntriesSymKem_append_net (termSymKemOK_dhPk hr5)
          (traceEntriesSymKem_append_pqev ⟨termSymKemOK_dhPk hr5, memoOK_vk hr5⟩
            (traceEntriesSymKem_append_rnd 32 h1))))
  have h3 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (Symbolic.Swarm.CREF.TR.setupTr3 r.alice r.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr3 DY.Libsignal.PQXDH.encodeEC
    exact traceEntriesSymKem_append_net
      (memoOK_sign hr5 hr11 (termSymKemOK_concat (termSymKemOK_lit _) (termSymKemOK_dhPk hr10)))
      (traceEntriesSymKem_append_net (termSymKemOK_dhPk hr10)
        (traceEntriesSymKem_append_pqst r.bob ⟨hr10, fun h => by cases h⟩
          (traceEntriesSymKem_append_pqev trivial
            (traceEntriesSymKem_append_rnd 64 (traceEntriesSymKem_append_rnd 32 h2)))))
  have h4 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
      (Symbolic.Swarm.CREF.TR.setupTr4 r.alice r.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr4 DY.Libsignal.PQXDH.encodeKEM
    exact traceEntriesSymKem_append_net
      (memoOK_sign hr5 hr17 (termSymKemOK_concat (termSymKemOK_lit _) (memoOK_kemPk hr16)))
      (traceEntriesSymKem_append_net (memoOK_kemPk hr16)
        (traceEntriesSymKem_append_pqst r.bob ⟨hr16, fun _ => hpq1568⟩
          (traceEntriesSymKem_append_pqev trivial
            (traceEntriesSymKem_append_rnd 64 (traceEntriesSymKem_append_rnd 64 h3)))))
  rw [Symbolic.Swarm.CREF.TR.setupTrace_eq r hwf.1]
  cases r.withOpk
  · exact h4
  · unfold Symbolic.Swarm.CREF.TR.setupTr5
    exact traceEntriesSymKem_append_net (termSymKemOK_dhPk hr22)
      (traceEntriesSymKem_append_pqst r.bob ⟨hr22, fun h => by cases h⟩
        (traceEntriesSymKem_append_pqev trivial
          (traceEntriesSymKem_append_rnd 32 h4)))

private theorem stepsWF_append :
    ∀ (s₁ s₂ : List Step) (tr : ExecTrace),
      StepsWF (s₁ ++ s₂) tr → StepsWF s₁ tr ∧ StepsWF s₂ (runSteps s₁ tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: s₁, s₂, _, ⟨hp, hl, hrest⟩ =>
    let ⟨hw₁, hw₂⟩ := stepsWF_append s₁ s₂ _ hrest
    ⟨⟨hp, hl, hw₁⟩, hw₂⟩

private theorem runSteps_append :
    ∀ (s₁ s₂ : List Step) (tr : ExecTrace),
      runSteps (s₁ ++ s₂) tr = runSteps s₂ (runSteps s₁ tr)
  | [], _, _ => rfl
  | _ :: s₁, s₂, _ => runSteps_append s₁ s₂ _

private theorem traceEntriesSymKem_invisible :
    ∀ (pre : List Step) (tr : ExecTrace),
      (∀ x ∈ pre, x.cls = .invisible) →
      StepsWF pre tr →
      runSteps pre tr ≤ T →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (runSteps pre tr)
  | [], _, _, _, _, htr => htr
  | s :: pre, tr, hinv, ⟨hpre, _, hwf⟩, hle, htr => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s List.mem_cons_self)
    have hle_s : (Step.network msg).next tr ≤ T :=
      DY.Trace.le_trans _ _ _ (runSteps_le pre _) hle
    have hle₀ : tr ≤ T :=
      DY.Trace.le_trans _ _ _ ((reachability.step (Step.network msg).toInput).2.run tr).2.property
        hle_s
    have hkn : msg.AttackerKnows tr := Eq.mp (network_preCond msg tr) hpre
    have hm : TermSymKemOK i S g T msg := traceEntriesSymKem_knows hle₀ htr hkn
    have hnext : (Step.network msg).next tr =
        ((Network.sendMessage msg).run tr).2.val := by
      dsimp only [Step.next, Step.toInput]
      exact stepIn_next Network.reachability msg tr
    have htr' : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
        ((Step.network msg).next tr) := by
      rw [hnext] at hle_s ⊢
      exact (TSymKem.sendMessage hm tr hle_s htr).1
    exact traceEntriesSymKem_invisible pre ((Step.network msg).next tr)
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hwf hle htr'

private theorem pqpk_length_of_bundleSignedKeysMatch {b : HwBytes}
    {spk spkSig pqpk pqpkSig : DY.Bytes}
    (h : DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch i S g b spk spkSig pqpk pqpkSig) :
    (gamma i S g pqpk).length = 1568 := by
  obtain ⟨hlen_b, _, _, hkpk, _⟩ := h
  have h1813 : b.length = 1813 := hlen_b
  have hlen_eq := congrArg List.length hkpk
  unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub slice kyberKey at hlen_eq
  rw [List.length_take, List.length_drop, h1813] at hlen_eq
  simp only [List.length_cons] at hlen_eq
  omega

private theorem traceEntriesSymKem_partyStep {r : ProtocolSetup} {tr₀ : ExecTrace}
    {s : Step} {ev : RunEvent} {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches i r S g tr₀ s ev v initIds)
    (hle : s.next tr₀ ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr₀) := by
  obtain ⟨hcls, _, _, _, hok, _, hv_eq, inp, drs, outs, hv_cons, hbme, _, _, _, _⟩ := hrm
  cases s with
  | aliceStart a b idStateIdx regIdxB h =>
    have hnext : (Step.aliceStart a b idStateIdx regIdxB h).next tr₀ =
        ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.Composed.aliceStart.reachability
        (a, b, idStateIdx, regIdxB, h) tr₀
    rw [hnext] at hle ⊢
    refine (TSymKemAt.aliceStart tr₀ a b idStateIdx regIdxB h (fun spk spkSig pqpk pqpkSig
        hspk hspkSig hpqpk hpqpkSig hopk => ?_) hle htr).1
    have hinp_eq :
        inp = ⟨.recv, received tr₀ ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList),
               .bundle, none⟩ := by
      unfold stepView at hv_eq
      rw [hok] at hv_eq
      simp only [↓reduceIte, aliceVis, List.cons_append] at hv_eq
      exact List.head_eq_of_cons_eq (hv_cons.symm.trans hv_eq)
    rw [hinp_eq] at hbme
    have hlayout := hbme.2
    dsimp only at hlayout
    cases hopk_opt : h.opk with
    | none =>
      simp only [hopk_opt, Option.toList, List.append_nil, received, List.filterMap_cons,
        List.filterMap_nil, hspk, hspkSig, hpqpk, hpqpkSig] at hlayout
      exact pqpk_length_of_bundleSignedKeysMatch hlayout.1
    | some idx =>
      obtain ⟨o, ho⟩ := hopk idx hopk_opt
      simp only [hopk_opt, Option.toList, received, List.cons_append, List.nil_append,
        List.filterMap_cons, List.filterMap_nil, hspk, hspkSig, hpqpk, hpqpkSig, ho] at hlayout
      exact pqpk_length_of_bundleSignedKeysMatch hlayout.1
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
    have hnext : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr₀ =
        ((DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.Composed.bobStart.reachability
        (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx tr₀ hle htr).1
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    have hnext : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr₀ =
        ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        (me, stateIdx, coinsLen, pqIdx) tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.messageEncrypt me stateIdx coinsLen pqIdx tr₀ hle htr).1
  | messageEncryptAbort me stateIdx =>
    have hnext : (Step.messageEncryptAbort me stateIdx).next tr₀ =
        ((DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability
        (me, stateIdx) tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.messageEncryptAbort me stateIdx tr₀ hle htr).1
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    have hnext : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr₀ =
        ((DY.Libsignal.TripleRatchet.messageDecrypt
          me stateIdx msgIdx pqIdx spqrMsgIdx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability
        (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx tr₀ hle htr).1
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    have hnext : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr₀ =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped
          me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx tr₀ hle htr).1
  | _ => cases hcls

private theorem traceEntriesSymKem_envStep {r : ProtocolSetup} {tr₀ : ExecTrace}
    {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hem : EnvMatches i r S g tr₀ s ev v)
    (hle : s.next tr₀ ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (s.next tr₀) := by
  cases ev with
  | registerCorrupt _ _ => exact False.elim hem
  | breakDH =>
    rcases hem with ⟨rfl, _⟩
    have hnext : Step.breakDH.next tr₀ = (DY.Libsignal.PQXDH.breakDH.run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.breakDH tr₀ hle htr).1
  | breakKEM =>
    rcases hem with ⟨rfl, _⟩
    have hnext : Step.breakKEM.next tr₀ = (DY.Libsignal.PQXDH.breakKEM.run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.breakKEM tr₀ hle htr).1
  | invertDH _ _ =>
    obtain ⟨idx, rfl, _, _, _, _⟩ := hem
    have hnext : (Step.invertDH idx).next tr₀ =
        ((DY.Libsignal.PQXDH.invertDH idx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.PQXDH.invertDH.reachability idx tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.invertDH idx tr₀ hle htr).1
  | invertKEM _ _ =>
    obtain ⟨idx, rfl, _, _, _, _⟩ := hem
    have hnext : (Step.invertKEM idx).next tr₀ =
        ((DY.Libsignal.PQXDH.invertKEM idx).run tr₀).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability idx tr₀
    rw [hnext] at hle ⊢
    exact (TSymKem.invertKEM idx tr₀ hle htr).1
  | leak _ _ =>
    have hleak := hem.2.1
    cases s with
    | exposeKey me stIdx k =>
      have hnext : (Step.exposeKey me stIdx k).next tr₀ =
          ((DY.Libsignal.TripleRatchet.exposeKey me stIdx k).run tr₀).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stIdx, k) tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.exposeKey me stIdx k tr₀ hle htr).1
    | exposeSpqr me stIdx =>
      have hnext : (Step.exposeSpqr me stIdx).next tr₀ =
          ((DY.Libsignal.TripleRatchet.exposeSpqr me stIdx).run tr₀).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stIdx) tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.exposeSpqr me stIdx tr₀ hle htr).1
    | exposeSkipped skIdx =>
      have hnext : (Step.exposeSkipped skIdx).next tr₀ =
          ((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr₀).2.val := by
        dsimp only [Step.next, Step.toInput]
        exact stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.exposeSkipped skIdx tr₀ hle htr).1
    | compromiseIK p stIdx =>
      have hnext : (Step.compromiseIK p stIdx).next tr₀ =
          ((DY.Libsignal.PQXDH.compromiseIK p stIdx).run tr₀).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability (p, stIdx) tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.compromiseIK p stIdx tr₀ hle htr).1
    | compromiseSPK b stIdx =>
      have hnext : (Step.compromiseSPK b stIdx).next tr₀ =
          ((DY.Libsignal.PQXDH.compromiseSPK b stIdx).run tr₀).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability (b, stIdx) tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.compromiseSPK b stIdx tr₀ hle htr).1
    | compromisePQSPK b stIdx =>
      have hnext : (Step.compromisePQSPK b stIdx).next tr₀ =
          ((DY.Libsignal.PQXDH.compromisePQSPK b stIdx).run tr₀).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, stIdx) tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.compromisePQSPK b stIdx tr₀ hle htr).1
    | compromiseOPK b stIdx =>
      have hnext : (Step.compromiseOPK b stIdx).next tr₀ =
          ((DY.Libsignal.PQXDH.compromiseOPK b stIdx).run tr₀).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability (b, stIdx) tr₀
      rw [hnext] at hle ⊢
      exact (TSymKem.compromiseOPK b stIdx tr₀ hle htr).1
    | _ => cases hleak

private theorem traceEntriesSymKem_matchesEvents {r : ProtocolSetup}
    {initIds : Option BundlePreKeyIds} {tr₀ : ExecTrace}
    {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hMe : MatchesEventsAt i r S g initIds tr₀ ss evs vis)
    (hwf_ss : StepsWF ss tr₀)
    (hle : runSteps ss tr₀ ≤ T)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (runSteps ss tr₀) := by
  induction hMe with
  | nil hinv =>
    exact traceEntriesSymKem_invisible _ _ hinv hwf_ss hle htr
  | @run0 _ tr pre tail _ _ _ hinv _ _ ih =>
    rw [runSteps_append] at hle ⊢
    obtain ⟨hw_pre, hw_tail⟩ := stepsWF_append pre tail tr hwf_ss
    have hle_pre : runSteps pre tr ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le tail _) hle
    exact ih hw_tail hle (traceEntriesSymKem_invisible pre tr hinv hw_pre hle_pre htr)
  | @run1 _ tr pre s tail _ _ _ _ hinv hrm _ ih =>
    rw [runSteps_append] at hle ⊢
    obtain ⟨hw_pre, ⟨_, _, hw_tail⟩⟩ := stepsWF_append pre (s :: tail) tr hwf_ss
    dsimp only [runSteps] at hle ⊢
    have hle_s : s.next (runSteps pre tr) ≤ T :=
      DY.Trace.le_trans _ _ _ (runSteps_le tail _) hle
    have hle_pre : runSteps pre tr ≤ T :=
      DY.Trace.le_trans _ _ _
        ((reachability.step s.toInput).2.run (runSteps pre tr)).2.property hle_s
    have htr_pre := traceEntriesSymKem_invisible pre tr hinv hw_pre hle_pre htr
    have htr_s := traceEntriesSymKem_partyStep hrm hle_s htr_pre
    exact ih hw_tail hle htr_s
  | @env _ tr pre s tail _ _ _ _ hinv hem _ ih =>
    rw [runSteps_append] at hle ⊢
    obtain ⟨hw_pre, ⟨_, _, hw_tail⟩⟩ := stepsWF_append pre (s :: tail) tr hwf_ss
    dsimp only [runSteps] at hle ⊢
    have hle_s : s.next (runSteps pre tr) ≤ T :=
      DY.Trace.le_trans _ _ _ (runSteps_le tail _) hle
    have hle_pre : runSteps pre tr ≤ T :=
      DY.Trace.le_trans _ _ _
        ((reachability.step s.toInput).2.run (runSteps pre tr)).2.property hle_s
    have htr_pre := traceEntriesSymKem_invisible pre tr hinv hw_pre hle_pre htr
    have htr_s := traceEntriesSymKem_envStep hem hle_s htr_pre
    exact ih hw_tail hle htr_s

end Algebra

private theorem isRand_of_mem_newRandoms {tr₀ tr₁ : ExecTrace} {m : DY.Bytes} {n : Nat}
    (h : (m, n) ∈ newRandoms tr₀ tr₁) :
    ∃ ts, m = randTerm ts n := by
  unfold newRandoms at h
  obtain ⟨ts, _, hm⟩ := List.mem_filterMap.mp h
  rcases hat : (tr₁.at? ts : Option DY.Random.ExecEntryT) with _ | ⟨sz⟩
  · rw [hat] at hm; cases hm
  · rw [hat] at hm
    injection hm with hp
    injection hp with hm_eq hn_eq
    subst hm_eq hn_eq
    exact ⟨ts, rfl⟩

private theorem aliceDraws_kind (done : Option Nat) (xs : List DY.Bytes) {v : VisEntry}
    (hv : v ∈ aliceDraws done xs) : v.kind = .rng := by
  cases xs with
  | nil => cases hv
  | cons ek rest =>
    cases rest with
    | nil => rcases List.mem_singleton.mp hv with rfl; rfl
    | cons ent rest2 =>
      rcases List.mem_cons.mp hv with rfl | htail
      · rfl
      · rcases List.mem_append.mp htail with hkyb | hdhs
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkyb; rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdhs; rfl

private theorem encDraws_pt_isRand {tr₀ tr₁ : ExecTrace} {v : VisEntry}
    (hv : v ∈ encDraws (newRandoms tr₀ tr₁)) (hk : v.kind = .pt) {t : DY.Bytes}
    (ht : t ∈ v.terms) : ∃ ts sz, t = randTerm ts sz := by
  cases hnr : newRandoms tr₀ tr₁ with
  | nil => rw [hnr] at hv; cases hv
  | cons r0 rest =>
    rcases r0 with ⟨m0, n0⟩
    rw [hnr] at hv
    rcases List.mem_cons.mp hv with rfl | hrest
    · rcases List.mem_singleton.mp ht with rfl
      have hmem0 : (t, n0) ∈ newRandoms tr₀ tr₁ := by rw [hnr]; exact List.mem_cons_self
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
        | .aliceStart _ _ _ _ h => aliceVis tr₀ (s.next tr₀) h
        | .bobStart b _ kh _ mh _ _ => bobVis tr₀ (s.next tr₀) mh (bobOpkPk b kh tr₀)
        | .messageEncrypt _ stateIdx .. =>
          encDraws (newRandoms tr₀ (s.next tr₀)) ++ encSendEntry tr₀ (s.next tr₀) stateIdx wrapped
        | .messageEncryptAbort .. => encDraws (newRandoms tr₀ (s.next tr₀))
        | .messageDecrypt _ stateIdx msgIdx .. => decVis tr₀ (s.next tr₀) stateIdx msgIdx wrapped
        | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          decVis tr₀ (s.next tr₀) stateIdx msgIdx wrapped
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
      unfold decVis at hv_own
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
    (hv : v ∈ invertEntry s tr lay) : v.kind ≠ .pt := by
  unfold invertEntry at hv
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

theorem prefixTerms_symKemOK
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent}
    (hwf : ProtocolSetupWF r)
    (hex : Explains i r S g ss vis evs₁)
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

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.PtSymKem
