/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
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
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Misc.Fixpoint
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.UA.HwKnows
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
import BugInjection.Proofs.Spec.Common443.CompRPreMemo38KdfCensus

/-!
# Real-Primitive Memo-Row Length Invariant on Explained Prefix Terms

Proves `prefixTerms_realRowOK`: on any prefix trace `ss` explained via `Explains i r S g ss vis evs₁`
under `ProtocolSetupWF r`, every memo row `(u, sh, v)` in `prefixTerms r (runTrace r ss) vis`
satisfies `RealRowOK`:
- every `DY.SymEnc.Enc` node is either attacker-known on `runTrace r ss` or has a 32-byte key and
  an IV of at least 16 bytes;
- every `DY.PQKem.Encap` and `DY.PQKem.SharedSecret` node is either attacker-known on
  `runTrace r ss` or encapsulates to a 1568-byte public key.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK

open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Refinement (sha256CompressFunction slice)
open DY.Libsignal.PQXDH.Refinement.BundleBlob (kpkPub)
open DY.Libsignal.TripleRatchet
  (SessionInfo KeyDir KeyComponent RecvChain TRState TREvent TRSignalMsg parseTrSignalMsg
   lit hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 kdfRk createChain kdfCk chainKeyAt spqrB2A
   trMsgKeys computeMac trHonestWireMsg findRecvChain setRecvChain recvChainFor consumeMessageKey)
open DY.Libsignal.PQXDH
  (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles
   HandshakeKeys AliceHandshakeOut BobHandshakeOut zeroSalt pqxdhLabel
   encodeEC encodeKEM serializedIk agree pqxdhIkm pqxdhKdf aliceAgreement bobAgreement
   extractDhSecretKey)
open DY.Libsignal.Composed (ComposedEvent reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   kyberKey
   BundleSignedKeysMatch PreKeyBundleLayoutMatches BytesMatchEntry
   EnvMatches RunMatches MatchesEventsAt Explains HwAttackerKnows
   StepsWF inputKind runWrapped aliceVis stepView received invertEntry
   setupTrace setupPublic runSteps runTrace randTerm
   storedStates storedSecrets principalTerms plaintextTerms prefixTerms
   concretizeRandom gAll gRandom gKemPk gamma' gamma assumedInjective)
open DY.Libsignal.Composed.Refinement.Cli.UA
  (hwAttackerKnows_implies_attackerKnows_of_explains')
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (kemDecap_eq_some_iff)
open Symbolic.Proofs.Swarm.UA.XlateSteps
  (stepIn_next runSteps_reachable invisible_eq_network)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase
  (StEntry TREntry PQStEntry PQEvEntry CEvEntry)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (step_le_next runSteps_le runSteps_append)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_kdf)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (MemoOK memoOK_lit memoOK_concat memoOK_concat_elim memoOK_dhPk memoOK_dhPk_elim
   memoOK_dh_pack memoOK_kdfExtract memoOK_symEnc memoOK_symEnc_elim memoOK_trunc8
   memoOK_x25519Key memoOK_kemPk memoOK_kemEncap_fst memoOK_kemEncap_fst_elim
   memoOK_kemEncap_snd memoOK_kemRejKey memoOK_vk memoOK_sign
   memoOK_spqrInit memoOK_spqrInit_elim memoOK_spqrChainKey
   memoOK_spqrSendState memoOK_spqrSendKey_pack memoOK_spqrSendMsg
   memoOK_spqrRecvState_pack memoOK_spqrRecvKey_pack
   memoOK_trWire memoOK_trWire_elim memoOK_of_attackerKnows)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemo38KdfCensus
  (TRStateMemoOK memoOK_serialize_local_tr memoOK_storedSecrets_of_reachable)
open Symbolic.Swarm.CREF
  (b1_RndE b1_EvE b1_NetE b1_StE b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4 b1_setupTr5
   b1_setupTrace_eq b1_setupPublic_6)

/-- Memo-row input-length invariant for `SymEnc`, `PQKem.Encap`, and `PQKem.SharedSecret`. -/
@[expose] def RealRowOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ e : DY.SymEnc.Enc.SubF DY.Bytes, x.1 = e.pack →
    x.1.AttackerKnows T ∨
      ((gamma i S g e.key).length = 32 ∧ 16 ≤ (gamma i S g e.iv).length)) ∧
  (∀ c : DY.PQKem.Encap.SubF DY.Bytes, x.1 = c.pack →
    x.1.AttackerKnows T ∨ (gamma i S g c.pk).length = 1568) ∧
  (∀ s : DY.PQKem.SharedSecret.SubF DY.Bytes, x.1 = s.pack →
    x.1.AttackerKnows T ∨ (gamma i S g s.pk).length = 1568)

/-- Every memo row of `gamma' i S g b` satisfies `RealRowOK i S g T`. -/
@[expose] def TermRealOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (b : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' i S g b).memo, RealRowOK i S g T x

section Algebra

variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}

private theorem guard_def (p : Prop) [Decidable p] :
    («guard» p : Traceful Unit) = if p then pure () else failure := rfl

private theorem realRowOK_of_known {tr : ExecTrace} (hle : tr ≤ T)
    {x : DY.Bytes × DY.Bytes × HwBytes} (hk : x.1.AttackerKnows tr) :
    RealRowOK i S g T x := by
  have hkT : x.1.AttackerKnows T := DY.Bytes.AttackerKnows_le _ _ _ hle hk
  exact ⟨fun _ _ => Or.inl hkT, fun _ _ => Or.inl hkT, fun _ _ => Or.inl hkT⟩

private theorem pack_ne_of_view_none {F : Type → Type}
    [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {b : DY.Bytes} (hnone : b.view? F = none) (y : F DY.Bytes) :
    b ≠ DY.BytesView.pack y := by
  rintro rfl
  rw [DY.BytesView.view_pack y] at hnone
  cases hnone

private theorem pack_inj {F : Type → Type}
    [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {x y : F DY.Bytes} (h : DY.BytesView.pack x = DY.BytesView.pack y) : x = y := by
  have hv := congrArg (fun b : DY.Bytes => b.view? F) h
  rw [DY.BytesView.view_pack x, DY.BytesView.view_pack y] at hv
  exact Option.some.inj hv

private theorem realRowOK_of_view_none {b : DY.Bytes}
    (hsym : b.view? DY.SymEnc.Enc.SubF = none)
    (henc : b.view? DY.PQKem.Encap.SubF = none)
    (hss : b.view? DY.PQKem.SharedSecret.SubF = none) :
    ∀ x : DY.Bytes × DY.Bytes × HwBytes, x.1 = b → RealRowOK i S g T x := by
  intro x hx
  subst hx
  exact ⟨fun e he => absurd he (pack_ne_of_view_none hsym e),
    fun c hc => absurd hc (pack_ne_of_view_none henc c),
    fun s hs => absurd hs (pack_ne_of_view_none hss s)⟩

private theorem realRowOK_of_not_assumedInjective
    {x : DY.Bytes × DY.Bytes × HwBytes} (hni : assumedInjective x.1 = false) :
    RealRowOK i S g T x := by
  unfold assumedInjective at hni
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hni
  exact realRowOK_of_view_none hni.1.1.1.2 hni.1.2 hni.2 x rfl

private theorem termRealOK_lit (bs : ByteArray) :
    TermRealOK i S g T (DY.Literal.literalToBytes bs) :=
  memoOK_lit (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _))

private theorem termRealOK_rand (ts sz : Nat) :
    TermRealOK i S g T (randTerm ts sz) := by
  intro x hx
  unfold gamma' randTerm at hx
  rw [DY.Bytes.rec_eq (gRandom g) (gAll i S g)] at hx
  dsimp only [gRandom, concretizeRandom] at hx
  split_ifs at hx
  · cases hx
  · rcases List.mem_singleton.mp hx with rfl
    exact realRowOK_of_view_none
      (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) _ rfl

private theorem termRealOK_concat {a c : DY.Bytes}
    (ha : TermRealOK i S g T a) (hc : TermRealOK i S g T c) :
    TermRealOK i S g T (DY.Concat.concat a c) :=
  memoOK_concat (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) ha hc

private theorem termRealOK_dhPk {sk : DY.Bytes} (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (DY.DiffieHellman.dhPk sk) :=
  memoOK_dhPk (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) hsk

private theorem termRealOK_dh_pack {pk sk : DY.Bytes}
    (hpk : TermRealOK i S g T pk) (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
  memoOK_dh_pack (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) hpk hsk

private theorem termRealOK_dh {pk sk : DY.Bytes}
    (hpk : TermRealOK i S g T pk) (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (DY.DiffieHellman.dh pk sk) := by
  have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  dsimp [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · next sk2 hx =>
    rw [hx] at hpv
    rw [← hpv] at hpk
    have hsk2 : TermRealOK i S g T sk2 := memoOK_dhPk_elim hpk
    split
    · exact termRealOK_dh_pack (termRealOK_dhPk hsk2) hsk
    · exact termRealOK_dh_pack (termRealOK_dhPk hsk) hsk2
  · exact termRealOK_dh_pack hpk hsk

private theorem termRealOK_x25519Key {pk : DY.Bytes} (h : TermRealOK i S g T pk) :
    TermRealOK i S g T (DY.X25519.normalizeX25519Key pk) :=
  memoOK_x25519Key h

private theorem termRealOK_kdfExtract {s ikm : DY.Bytes}
    (hs : TermRealOK i S g T s) (hikm : TermRealOK i S g T ikm) :
    TermRealOK i S g T (DY.KdfExtract.kdfExtract s ikm) :=
  memoOK_kdfExtract (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) hs hikm

private theorem termRealOK_symEnc {k iv m : DY.Bytes}
    (hk_len : (gamma i S g k).length = 32)
    (hiv_len : 16 ≤ (gamma i S g iv).length)
    (hk : TermRealOK i S g T k) (hiv : TermRealOK i S g T iv) (hm : TermRealOK i S g T m) :
    TermRealOK i S g T (DY.SymEnc.symEnc k iv m) := by
  refine memoOK_symEnc (fun x hx => ?_) hk hiv hm
  refine ⟨fun e he => ?_, fun c hc => ?_, fun s hs => ?_⟩
  · have heq : ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes) = e :=
      pack_inj (hx.symm.trans he)
    cases heq
    exact Or.inr ⟨hk_len, hiv_len⟩
  · exact absurd (hx.symm.trans hc)
      (pack_ne_of_view_none (DY.BytesView.view?_pack_eq_none _ _) c)
  · exact absurd (hx.symm.trans hs)
      (pack_ne_of_view_none (DY.BytesView.view?_pack_eq_none _ _) s)

private theorem termRealOK_symDec {k iv ct m : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : TermRealOK i S g T ct) :
    TermRealOK i S g T m := by
  rw [DY.SymEnc.symDec_eq_some k iv ct m hdec] at hct
  exact memoOK_symEnc_elim (e := ⟨k, iv, m⟩) hct

private theorem termRealOK_trunc8 {a : DY.Bytes} (ha : TermRealOK i S g T a) :
    TermRealOK i S g T (DY.Trunc.trunc8 a) :=
  memoOK_trunc8 (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) ha

private theorem termRealOK_kemPk {sk : DY.Bytes} (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (DY.PQKem.kemPk sk) :=
  memoOK_kemPk hsk

private theorem termRealOK_kemPk_elim {sk : DY.Bytes}
    (h : TermRealOK i S g T (DY.PQKem.kemPk sk)) :
    TermRealOK i S g T sk := by
  intro x hx
  apply h x
  unfold gamma' at hx ⊢
  rw [show DY.PQKem.kemPk sk = ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (gKemPk S) (gAll i S g)]
  simpa [gKemPk,
    DY.Libsignal.Composed.Refinement.concretizeKemPk,
    DY.Libsignal.Composed.Refinement.opaqueNode, gamma'] using hx

private theorem termRealOK_kemEncap {pk e : DY.Bytes}
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : TermRealOK i S g T pk) (he : TermRealOK i S g T e) :
    TermRealOK i S g T (DY.PQKem.kemEncap pk e).1 ∧
      TermRealOK i S g T (DY.PQKem.kemEncap pk e).2 := by
  refine ⟨memoOK_kemEncap_fst (fun x hx => ?_) hpk he,
    memoOK_kemEncap_snd (fun x hx => ?_) hpk he⟩
  · refine ⟨fun e' he' => ?_, fun c hc => ?_, fun s hs => ?_⟩
    · exact absurd (hx.symm.trans he')
        (pack_ne_of_view_none (DY.BytesView.view?_pack_eq_none _ _) e')
    · have heq : ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes) = c :=
        pack_inj (hx.symm.trans hc)
      cases heq
      exact Or.inr hpk_len
    · exact absurd (hx.symm.trans hs)
        (pack_ne_of_view_none (DY.BytesView.view?_pack_eq_none _ _) s)
  · refine ⟨fun e' he' => ?_, fun c hc => ?_, fun s hs => ?_⟩
    · exact absurd (hx.symm.trans he')
        (pack_ne_of_view_none (DY.BytesView.view?_pack_eq_none _ _) e')
    · exact absurd (hx.symm.trans hc)
        (pack_ne_of_view_none (DY.BytesView.view?_pack_eq_none _ _) c)
    · have heq : ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes) = s :=
        pack_inj (hx.symm.trans hs)
      cases heq
      exact Or.inr hpk_len

private theorem termRealOK_kemDecap {sk ct ss : DY.Bytes}
    (hdec : DY.PQKem.kemDecap sk ct = some ss)
    (hpk_len : (gamma i S g (DY.PQKem.kemPk sk)).length = 1568)
    (hct : TermRealOK i S g T ct) :
    TermRealOK i S g T ss := by
  obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec
  obtain ⟨hpk, he⟩ := memoOK_kemEncap_fst_elim (c := ⟨DY.PQKem.kemPk sk, e⟩) hct
  exact (termRealOK_kemEncap hpk_len hpk he).2

private theorem termRealOK_kemRej {sk ct : DY.Bytes}
    (hsk : TermRealOK i S g T sk) (hct : TermRealOK i S g T ct) :
    TermRealOK i S g T (DY.PQKem.kemRejKey sk ct) :=
  memoOK_kemRejKey (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) hsk hct

private theorem termRealOK_vk {sk : DY.Bytes} (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (DY.Signature.vk sk) :=
  memoOK_vk hsk

private theorem termRealOK_sign {sk n m : DY.Bytes}
    (hsk : TermRealOK i S g T sk) (hn : TermRealOK i S g T n) (hm : TermRealOK i S g T m) :
    TermRealOK i S g T (DY.Signature.sign sk n m) :=
  memoOK_sign hsk hn hm

private theorem termRealOK_trWireMsg {v : UInt8} {rk : DY.Bytes} {c pc : UInt32}
    {ct pq : DY.Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : TermRealOK i S g T rk) (hct : TermRealOK i S g T ct) (hpq : TermRealOK i S g T pq) :
    TermRealOK i S g T (DY.TrWire.trWireMsg v rk c pc ct pq ev) :=
  memoOK_trWire (w := ⟨v, rk, c, pc, ct, pq, ev⟩) (realRowOK_of_view_none
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)
    (DY.BytesView.view?_pack_eq_none _ _)) hrk hct hpq

private theorem termRealOK_spqrInit {a p : DY.Bytes}
    (ha : TermRealOK i S g T a) (hp : TermRealOK i S g T p) :
    TermRealOK i S g T (DY.Spqr.spqrInit a p) :=
  memoOK_spqrInit ha hp

private theorem termRealOK_spqrSend {st coins : DY.Bytes}
    (hst : TermRealOK i S g T st) (hc : TermRealOK i S g T coins) :
    TermRealOK i S g T (DY.Spqr.spqrSend st coins).1 ∧
      TermRealOK i S g T (DY.Spqr.spqrSend st coins).2.1 ∧
      TermRealOK i S g T (DY.Spqr.spqrSend st coins).2.2 := by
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
    exact memoOK_spqrChainKey ha hp (termRealOK_lit _)
  · exact memoOK_spqrSendKey_pack hst hc

private theorem termRealOK_spqrRecv {st msg st' key : DY.Bytes} {idx : UInt32}
    (hst : TermRealOK i S g T st) (hmsg : TermRealOK i S g T msg)
    (hrecv : DY.Spqr.spqrRecv st msg idx = some (st', key)) :
    TermRealOK i S g T st' ∧ TermRealOK i S g T key := by
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrRecv at hrecv
  split at hrecv
  · cases hrecv
  · dsimp only at hrecv
    split at hrecv
    · next authKey params hx =>
      have hst' := hst
      rw [hx] at hpv
      rw [← hpv] at hst'
      obtain ⟨ha, _⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
      split at hrecv
      · next dir _ =>
        injection hrecv with hrecv
        injection hrecv with hst_eq hkey
        subst hst_eq hkey
        refine ⟨memoOK_spqrRecvState_pack hst hmsg, ?_⟩
        split
        · exact termRealOK_lit _
        · exact memoOK_spqrChainKey ha (termRealOK_lit _) (termRealOK_lit _)
      · cases hrecv
    · injection hrecv with hrecv
      injection hrecv with hst_eq hkey
      subst hst_eq hkey
      exact ⟨memoOK_spqrRecvState_pack hst hmsg, memoOK_spqrRecvKey_pack hst hmsg⟩

private theorem gamma_hmac_length (k m : DY.Bytes) :
    (gamma i S g (hmac k m)).length = 32 := by
  unfold gamma hmac
  dsimp only [DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
  rw [ms_pack_kdf i S g ⟨k, m⟩]
  exact length_hmacWith_32 (sha256CompressFunction i) _ _

private theorem termRealOK_hmac {k m : DY.Bytes}
    (hk : TermRealOK i S g T k) (hm : TermRealOK i S g T m) :
    TermRealOK i S g T (hmac k m) :=
  termRealOK_kdfExtract hk hm

private theorem termRealOK_hkdfBlock1 {prk info : DY.Bytes}
    (hp : TermRealOK i S g T prk) (hi : TermRealOK i S g T info) :
    TermRealOK i S g T (hkdfBlock1 prk info) :=
  termRealOK_hmac hp (termRealOK_concat hi (termRealOK_lit _))

private theorem termRealOK_hkdfBlock2 {prk info : DY.Bytes}
    (hp : TermRealOK i S g T prk) (hi : TermRealOK i S g T info) :
    TermRealOK i S g T (hkdfBlock2 prk info) :=
  termRealOK_hmac hp (termRealOK_concat (termRealOK_hkdfBlock1 hp hi)
    (termRealOK_concat hi (termRealOK_lit _)))

private theorem termRealOK_hkdfBlock3 {prk info : DY.Bytes}
    (hp : TermRealOK i S g T prk) (hi : TermRealOK i S g T info) :
    TermRealOK i S g T (hkdfBlock3 prk info) :=
  termRealOK_hmac hp (termRealOK_concat (termRealOK_hkdfBlock2 hp hi)
    (termRealOK_concat hi (termRealOK_lit _)))

private theorem termRealOK_kdfRk {rk dhOut : DY.Bytes}
    (hrk : TermRealOK i S g T rk) (hdh : TermRealOK i S g T dhOut) :
    TermRealOK i S g T (kdfRk rk dhOut).1 ∧ TermRealOK i S g T (kdfRk rk dhOut).2 :=
  ⟨termRealOK_hkdfBlock1 (termRealOK_hmac hrk hdh) (termRealOK_lit _),
   termRealOK_hkdfBlock2 (termRealOK_hmac hrk hdh) (termRealOK_lit _)⟩

private theorem termRealOK_createChain {rk pk sk : DY.Bytes}
    (hrk : TermRealOK i S g T rk) (hpk : TermRealOK i S g T pk) (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (createChain rk pk sk).1 ∧ TermRealOK i S g T (createChain rk pk sk).2 :=
  termRealOK_kdfRk hrk (termRealOK_dh (termRealOK_x25519Key hpk) hsk)

private theorem termRealOK_kdfCk {ck : DY.Bytes} (hck : TermRealOK i S g T ck) :
    TermRealOK i S g T (kdfCk ck).1 ∧ TermRealOK i S g T (kdfCk ck).2 :=
  ⟨termRealOK_hmac hck (termRealOK_lit _), termRealOK_hmac hck (termRealOK_lit _)⟩

private theorem termRealOK_chainKeyAt :
    ∀ {ck : DY.Bytes} (n : Nat), TermRealOK i S g T ck → TermRealOK i S g T (chainKeyAt ck n)
  | _, 0, hck => hck
  | _, n + 1, hck => termRealOK_chainKeyAt n (termRealOK_kdfCk hck).1

private theorem termRealOK_trMsgKeys {pqSalt seed : DY.Bytes}
    (hpq : TermRealOK i S g T pqSalt) (hs : TermRealOK i S g T seed) :
    TermRealOK i S g T (trMsgKeys pqSalt seed).cipherKey ∧
      TermRealOK i S g T (trMsgKeys pqSalt seed).macKey ∧
      TermRealOK i S g T (trMsgKeys pqSalt seed).iv := by
  have hp : TermRealOK i S g T (hmac pqSalt seed) := termRealOK_hmac hpq hs
  have hi : TermRealOK i S g T (lit "WhisperMessageKeys") := termRealOK_lit _
  exact ⟨termRealOK_hkdfBlock1 hp hi, termRealOK_hkdfBlock2 hp hi, termRealOK_hkdfBlock3 hp hi⟩

private theorem trMsgKeys_cipherKey_iv_lengths (pqSalt seed : DY.Bytes) :
    (gamma i S g (trMsgKeys pqSalt seed).cipherKey).length = 32 ∧
      16 ≤ (gamma i S g (trMsgKeys pqSalt seed).iv).length := by
  have hc : (gamma i S g (trMsgKeys pqSalt seed).cipherKey).length = 32 :=
    gamma_hmac_length _ _
  have hiv : (gamma i S g (trMsgKeys pqSalt seed).iv).length = 32 :=
    gamma_hmac_length _ _
  exact ⟨hc, by omega⟩

private theorem termRealOK_computeMac {mk sik rik w : DY.Bytes}
    (hmk : TermRealOK i S g T mk) (hsik : TermRealOK i S g T sik)
    (hrik : TermRealOK i S g T rik) (hw : TermRealOK i S g T w) :
    TermRealOK i S g T (computeMac mk sik rik w) :=
  termRealOK_trunc8 (termRealOK_hmac hmk (termRealOK_concat hsik (termRealOK_concat hrik hw)))

private theorem termRealOK_trHonestWireMsg {rk ct pq : DY.Bytes}
    (hrk : TermRealOK i S g T rk) (c pc : UInt32)
    (hct : TermRealOK i S g T ct) (hpq : TermRealOK i S g T pq) :
    TermRealOK i S g T (trHonestWireMsg rk c pc ct pq) :=
  termRealOK_trWireMsg hrk hct hpq

private abbrev StateRealOK (st : TRState) : Prop :=
  TRStateMemoOK i S g (RealRowOK i S g T) st

private def PQStateRealOK (st : PQXDHState) : Prop :=
  TermRealOK i S g T st.sk ∧
    (st.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk st.sk)).length = 1568)

private def EventRealOK : TREvent → Prop
  | .SkippedKeyStored _ pk _ seed _ _ => TermRealOK i S g T seed ∧ TermRealOK i S g T pk
  | .ExposedMK _ seed _ _ => TermRealOK i S g T seed
  | .ExposedSpqr _ spqr _ => TermRealOK i S g T spqr
  | .Received _ _ _ _ m => TermRealOK i S g T m
  | _ => True

private def PQEventRealOK : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => TermRealOK i S g T ikPk ∧ TermRealOK i S g T vk
  | .BobDone _ _ _ _ _ _ _ ek _ _ => TermRealOK i S g T ek
  | _ => True

private def EntryRealOK (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TermRealOK i S g T e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e →
    StateRealOK (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : TREntry, TraceEntryHas.proj ent = some e →
    EventRealOK (i := i) (S := S) (g := g) (T := T) e.ev) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e →
    PQStateRealOK (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : PQEvEntry, TraceEntryHas.proj ent = some e →
    PQEventRealOK (i := i) (S := S) (g := g) (T := T) e.ev)

private def TraceEntriesRealOK (tr : ExecTrace) : Prop :=
  (∀ b, tr.BaseAttackerKnows b → TermRealOK i S g T b) ∧
  (∀ j (hj : j < tr.length), EntryRealOK (i := i) (S := S) (g := g) (T := T) (tr.at j hj))

private theorem traceEntriesRealOK_nil :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (DY.Trace.nil : ExecTrace) :=
  ⟨fun _ h => by rw [DY.Trace.BaseAttackerKnows_eq_1] at h; exact h.elim,
   fun _ hj => by simp [DY.Trace.length_eq_1] at hj⟩

private theorem traceEntriesRealOK_knows {tr : ExecTrace} (hle : tr ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr)
    {b : DY.Bytes} (hkn : b.AttackerKnows tr) :
    TermRealOK i S g T b :=
  memoOK_of_attackerKnows
    (fun _ hx => realRowOK_of_known hle hx)
    (fun _ hx => realRowOK_of_not_assumedInjective hx)
    htr.1 hkn

private theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

private theorem traceEntriesRealOK_append {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → TermRealOK i S g T b)
    (hent : EntryRealOK (i := i) (S := S) (g := g) (T := T) (TraceEntryHas.inj e))
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append e) := by
  refine ⟨hbase, fun j hj => ?_⟩
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]
    exact htr.2 j hlt
  · have heq : j = tr.length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj
      omega
    subst heq
    simpa [DY.Trace.append_eq_1, DY.Trace.snoc,
      DY.Trace.at_eq_2, DY.Trace.nil_length_not_lt,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hent

private theorem traceEntriesRealOK_append_rnd {tr : ExecTrace} (n : Nat)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (DY.Random.ExecEntryT.mk n)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (DY.Random.ExecEntryT.mk n) : ExecTrace.Entry) b).trans
      (DY.Random.baseAttackerKnowledge_attackerKnows tr (DY.Random.ExecEntryT.mk n) b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesRealOK_append_net {tr : ExecTrace} {msg : DY.Bytes}
    (hm : TermRealOK i S g T msg)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (Network.ExecEntryT.mk msg)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hm),
     (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (Network.ExecEntryT.mk msg) : ExecTrace.Entry) b).trans
      (DY.Network.baseAttackerKnowledge_attackerKnows tr (Network.ExecEntryT.mk msg) b)
    exact (Eq.mp h1 h0) ▸ hm
  · exact htr.1 b hb'

private theorem traceEntriesRealOK_append_st {tr : ExecTrace} (p : Participant) {st : TRState}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (⟨⟨p, st⟩⟩ : StEntry)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hst),
     (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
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

private theorem traceEntriesRealOK_append_pqst {tr : ExecTrace} (p : Participant) {st : PQXDHState}
    (hst : PQStateRealOK (i := i) (S := S) (g := g) (T := T) st)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (⟨⟨p, st⟩⟩ : PQStEntry)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hst),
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

private theorem traceEntriesRealOK_append_trev {tr : ExecTrace} {ev : TREvent}
    (hev : EventRealOK (i := i) (S := S) (g := g) (T := T) ev)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (⟨ev⟩ : TREntry)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hev),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesRealOK_append_pqev {tr : ExecTrace} {ev : PQXDHEvent}
    (hev : PQEventRealOK (i := i) (S := S) (g := g) (T := T) ev)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (⟨ev⟩ : PQEvEntry)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hev)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : PQEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows PQXDHEvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesRealOK_append_cev {tr : ExecTrace} (ev : ComposedEvent)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (tr.append (⟨ev⟩ : CEvEntry)) := by
  refine traceEntriesRealOK_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : CEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows ComposedEvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem traceEntriesRealOK_setupTrace {r : ProtocolSetup}
    (hNe : r.alice ≠ r.bob)
    (hpqpk_len : (gamma i S g r.pqpkPubTerm).length = 1568) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (setupTrace r) := by
  have hpq16 : (gamma i S g (DY.PQKem.kemPk (randTerm 16 64))).length = 1568 := by
    have h6 : setupPublic r 6 = DY.PQKem.kemPk (randTerm 16 64) := b1_setupPublic_6 r hNe
    have hpq_eq : DY.PQKem.kemPk (randTerm 16 64) = r.pqpkPubTerm := h6.symm
    rw [hpq_eq]
    exact hpqpk_len
  have h1 : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (b1_setupTr1 r.alice) := by
    unfold b1_setupTr1 b1_RndE b1_EvE b1_NetE b1_StE
    exact traceEntriesRealOK_append_pqst r.alice ⟨termRealOK_rand 0 32, fun hk => by cases hk⟩
      (traceEntriesRealOK_append_net (termRealOK_vk (termRealOK_rand 0 32))
      (traceEntriesRealOK_append_net (termRealOK_dhPk (termRealOK_rand 0 32))
      (traceEntriesRealOK_append_pqev ⟨termRealOK_dhPk (termRealOK_rand 0 32),
        termRealOK_vk (termRealOK_rand 0 32)⟩
      (traceEntriesRealOK_append_rnd 32 traceEntriesRealOK_nil))))
  have h2 : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T)
      (b1_setupTr2 r.alice r.bob) := by
    unfold b1_setupTr2 b1_RndE b1_EvE b1_NetE b1_StE
    exact traceEntriesRealOK_append_pqst r.bob ⟨termRealOK_rand 5 32, fun hk => by cases hk⟩
      (traceEntriesRealOK_append_net (termRealOK_vk (termRealOK_rand 5 32))
      (traceEntriesRealOK_append_net (termRealOK_dhPk (termRealOK_rand 5 32))
      (traceEntriesRealOK_append_pqev ⟨termRealOK_dhPk (termRealOK_rand 5 32),
        termRealOK_vk (termRealOK_rand 5 32)⟩
      (traceEntriesRealOK_append_rnd 32 h1))))
  have h3 : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T)
      (b1_setupTr3 r.alice r.bob) := by
    unfold b1_setupTr3 b1_RndE b1_EvE b1_NetE b1_StE encodeEC
    exact traceEntriesRealOK_append_net
        (termRealOK_sign (termRealOK_rand 5 32) (termRealOK_rand 11 64)
          (termRealOK_concat (termRealOK_lit _) (termRealOK_dhPk (termRealOK_rand 10 32))))
      (traceEntriesRealOK_append_net (termRealOK_dhPk (termRealOK_rand 10 32))
      (traceEntriesRealOK_append_pqst r.bob ⟨termRealOK_rand 10 32, fun hk => by cases hk⟩
      (traceEntriesRealOK_append_pqev trivial
      (traceEntriesRealOK_append_rnd 64 (traceEntriesRealOK_append_rnd 32 h2)))))
  have h4 : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T)
      (b1_setupTr4 r.alice r.bob) := by
    unfold b1_setupTr4 b1_RndE b1_EvE b1_NetE b1_StE encodeKEM
    exact traceEntriesRealOK_append_net
        (termRealOK_sign (termRealOK_rand 5 32) (termRealOK_rand 17 64)
          (termRealOK_concat (termRealOK_lit _) (termRealOK_kemPk (termRealOK_rand 16 64))))
      (traceEntriesRealOK_append_net (termRealOK_kemPk (termRealOK_rand 16 64))
      (traceEntriesRealOK_append_pqst r.bob ⟨termRealOK_rand 16 64, fun _ => hpq16⟩
      (traceEntriesRealOK_append_pqev trivial
      (traceEntriesRealOK_append_rnd 64 (traceEntriesRealOK_append_rnd 64 h3)))))
  rw [b1_setupTrace_eq r hNe]
  cases r.withOpk
  · exact h4
  · unfold b1_setupTr5 b1_RndE b1_EvE b1_NetE b1_StE
    exact traceEntriesRealOK_append_net (termRealOK_dhPk (termRealOK_rand 22 32))
      (traceEntriesRealOK_append_pqst r.bob ⟨termRealOK_rand 22 32, fun hk => by cases hk⟩
      (traceEntriesRealOK_append_pqev trivial
      (traceEntriesRealOK_append_rnd 32 h4)))

private theorem traceEntriesRealOK_at?_net {tr : ExecTrace}
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : Network.ExecEntryT} (h : (tr.at? j : Option Network.ExecEntryT) = some e) :
    TermRealOK i S g T e.msg := by
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr.2 j hj).1 e h
  · cases h

private theorem traceEntriesRealOK_at?_st {tr : ExecTrace}
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : StEntry} (h : (tr.at? j : Option StEntry) = some e) :
    StateRealOK (i := i) (S := S) (g := g) (T := T) e.st.state := by
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr.2 j hj).2.1 e h
  · cases h

private theorem traceEntriesRealOK_at?_tr {tr : ExecTrace}
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : TREntry} (h : (tr.at? j : Option TREntry) = some e) :
    EventRealOK (i := i) (S := S) (g := g) (T := T) e.ev := by
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr.2 j hj).2.2.1 e h
  · cases h

private theorem traceEntriesRealOK_at?_pqst {tr : ExecTrace}
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : PQStEntry} (h : (tr.at? j : Option PQStEntry) = some e) :
    PQStateRealOK (i := i) (S := S) (g := g) (T := T) e.st.state := by
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr.2 j hj).2.2.2.1 e h
  · cases h

private theorem traceEntriesRealOK_at?_pqev {tr : ExecTrace}
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr)
    {j : Nat} {e : PQEvEntry} (h : (tr.at? j : Option PQEvEntry) = some e) :
    PQEventRealOK (i := i) (S := S) (g := g) (T := T) e.ev := by
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact (htr.2 j hj).2.2.2.2 e h
  · cases h

private theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).1
      | none => none := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val
      | none => (x.run tr).2.val := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private def TReal {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, (x.run tr).2.val ≤ T →
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr →
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (x.run tr).2.val ∧
    ∀ a, (x.run tr).1 = some a → Q a

private theorem TReal.pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TReal (i := i) (S := S) (g := g) (T := T) Q (Pure.pure a) := by
  intro tr _ htr
  rw [Traceful.run_pure]
  exact ⟨htr, fun _ hb => Option.some.inj hb ▸ ha⟩

private theorem TReal.failure {α : Type} {Q : α → Prop} :
    TReal (i := i) (S := S) (g := g) (T := T) Q (Alternative.failure : Traceful α) := by
  intro tr _ htr
  rw [Traceful.run_failure]
  exact ⟨htr, fun _ hb => by cases hb⟩

private theorem TReal.bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TReal (i := i) (S := S) (g := g) (T := T) Q₁ x)
    (hf : ∀ a, Q₁ a → TReal (i := i) (S := S) (g := g) (T := T) Q₂ (f a)) :
    TReal (i := i) (S := S) (g := g) (T := T) Q₂ (x >>= f) := by
  intro tr hle htr
  rw [run_bind_snd] at hle ⊢
  rw [run_bind_fst]
  revert hle
  cases h1 : (x.run tr).1 with
  | none =>
    intro hle
    exact ⟨(hx tr hle htr).1, fun _ hb => by cases hb⟩
  | some a =>
    intro hle
    have h1' := hx tr (DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hle) htr
    exact hf a (h1'.2 a h1) (x.run tr).2.val hle h1'.1

private theorem TReal.bind_ro {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β} {tr₀ : ExecTrace}
    (hro : (x.run tr₀).2.val = tr₀)
    (hx : TReal (i := i) (S := S) (g := g) (T := T) Q₁ x)
    (hf : ∀ a, Q₁ a → (x.run tr₀).1 = some a →
      ((f a).run tr₀).2.val ≤ T →
      TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀ →
      TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) ((f a).run tr₀).2.val ∧
        ∀ b, ((f a).run tr₀).1 = some b → Q₂ b)
    (hle : ((x >>= f).run tr₀).2.val ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) ((x >>= f).run tr₀).2.val ∧
      ∀ b, ((x >>= f).run tr₀).1 = some b → Q₂ b := by
  rw [run_bind_snd] at hle ⊢
  rw [run_bind_fst]
  rw [hro] at hle ⊢
  revert hle
  cases h1 : (x.run tr₀).1 with
  | none =>
    intro _
    exact ⟨htr, fun _ hb => by cases hb⟩
  | some a =>
    dsimp only
    intro hle
    have hle₀ : (x.run tr₀).2.val ≤ T := by
      rw [hro]
      exact DY.Trace.le_trans _ _ _ ((f a).run tr₀).2.property hle
    have hx' := hx tr₀ hle₀ htr
    exact hf a (hx'.2 a h1) h1 hle htr

private theorem traceEntriesRealOK_bind_at {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β} {tr₀ : ExecTrace}
    (hx : (x.run tr₀).2.val ≤ T → TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀ →
      TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (x.run tr₀).2.val ∧
        ∀ a, (x.run tr₀).1 = some a → Q₁ a)
    (hf : ∀ a, Q₁ a → TReal (i := i) (S := S) (g := g) (T := T) Q₂ (f a))
    (hle : ((x >>= f).run tr₀).2.val ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) ((x >>= f).run tr₀).2.val := by
  rw [run_bind_snd] at hle ⊢
  revert hle
  cases h1 : (x.run tr₀).1 with
  | none =>
    intro hle
    exact (hx hle htr).1
  | some a =>
    intro hle
    have h1' := hx (DY.Trace.le_trans _ _ _ ((f a).run (x.run tr₀).2.val).2.property hle) htr
    exact (hf a (h1'.2 a h1) (x.run tr₀).2.val hle h1'.1).1

private theorem TReal.guardP (p : Prop) [Decidable p] :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => p) («guard» p : Traceful Unit) := by
  rw [guard_def]
  split
  · next hp => exact TReal.pure hp
  · exact TReal.failure

private theorem TReal.guardTrace (p : ExecTrace → Bool) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.guardTrace p) := by
  intro tr _ htr
  unfold DY.Libsignal.TripleRatchet.guardTrace
  erw [Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem TReal.requireTracePredicate (p : ExecTrace → Bool) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.guardTrace p) := by
  intro tr _ htr
  unfold DY.Libsignal.PQXDH.guardTrace
  simp only [Traceful.run_mk]
  split <;> exact ⟨htr, fun _ _ => trivial⟩

private theorem TReal.traceLength :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      DY.Libsignal.TripleRatchet.traceLength := by
  intro tr _ htr
  unfold DY.Libsignal.TripleRatchet.traceLength
  erw [Traceful.run_mk]
  exact ⟨htr, fun _ _ => trivial⟩

private theorem TReal.getEntry_net (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun e : Network.ExecEntryT => TermRealOK i S g T e.msg) (DY.getEntry j) := by
  intro tr _ htr
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesRealOK_at?_net htr he⟩

private theorem TReal.getEntry_st (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun e : StEntry => StateRealOK (i := i) (S := S) (g := g) (T := T) e.st.state)
      (DY.getEntry j) := by
  intro tr _ htr
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesRealOK_at?_st htr he⟩

private theorem TReal.getEntry_tr (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun e : TREntry => EventRealOK (i := i) (S := S) (g := g) (T := T) e.ev)
      (DY.getEntry j) := by
  intro tr _ htr
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesRealOK_at?_tr htr he⟩

private theorem TReal.getEntry_pqst (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun e : PQStEntry => PQStateRealOK (i := i) (S := S) (g := g) (T := T) e.st.state)
      (DY.getEntry j) := by
  intro tr _ htr
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesRealOK_at?_pqst htr he⟩

private theorem TReal.getEntry_pqev (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun e : PQEvEntry => PQEventRealOK (i := i) (S := S) (g := g) (T := T) e.ev)
      (DY.getEntry j) := by
  intro tr _ htr
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨htr, fun _ he => traceEntriesRealOK_at?_pqev htr he⟩

private theorem TReal.receiveMessage (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (TermRealOK i S g T) (Network.receiveMessage j) := by
  rw [DY.Network.receiveMessage_eq_1]
  exact TReal.bind (TReal.getEntry_net j) fun _ he => TReal.pure he

private theorem receiveMessage_run_fst (j : Nat) (tr : ExecTrace) :
    ((Network.receiveMessage j).run tr).1 = tr.getMessageSentAt j := by
  rw [DY.Network.receiveMessage_eq_1, run_bind_fst,
    DY.getEntry_eq_1, Traceful.run_mk,
    DY.Trace.getMessageSentAt_eq_1]
  rcases (tr.at? j : Option Network.ExecEntryT) with _ | e
  · rfl
  · simp [Traceful.run_pure]

private theorem receiveMessage_run_snd (j : Nat) (tr : ExecTrace) :
    ((Network.receiveMessage j).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, run_bind_snd,
    DY.getEntry_eq_1, Traceful.run_mk]
  rcases (tr.at? j : Option Network.ExecEntryT) with _ | e
  · rfl
  · simp [Traceful.run_pure]

private theorem bind_ro_snd {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace}
    (hx : (x.run tr).2.val = tr) (hf : ∀ a, ((f a).run tr).2.val = tr) :
    ((x >>= f).run tr).2.val = tr := by
  rw [run_bind_snd, hx]
  cases (x.run tr).1 with
  | none => rfl
  | some a => exact hf a

private theorem pure_run_snd {α : Type} (a : α) (tr : ExecTrace) :
    ((Pure.pure a : Traceful α).run tr).2.val = tr := by
  rw [Traceful.run_pure]

private theorem failure_run_snd {α : Type} (tr : ExecTrace) :
    ((Alternative.failure : Traceful α).run tr).2.val = tr := by
  rw [Traceful.run_failure]

private theorem getEntry_run_snd {E : Type} [ExecTraceTypes.Has E] (j : Nat) (tr : ExecTrace) :
    ((DY.getEntry j : Traceful E).run tr).2.val = tr := by
  rw [DY.getEntry_eq_1, Traceful.run_mk]

private theorem guardP_run_snd (p : Prop) [Decidable p] (tr : ExecTrace) :
    ((«guard» p : Traceful Unit).run tr).2.val = tr := by
  rw [guard_def]
  split <;> simp [Traceful.run_pure, Traceful.run_failure]

private theorem getLocalState_pq_run_snd (p : Participant) (j : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState p j : Traceful PQXDHState).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1]
  exact bind_ro_snd (bind_ro_snd (getEntry_run_snd j tr) fun _ => pure_run_snd _ tr) fun _ =>
    bind_ro_snd (guardP_run_snd _ tr) fun _ => pure_run_snd _ tr

private theorem getKey_run_snd (p : Participant) (stateIdx : Nat) (kind : KeyKind)
    (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.getKey p stateIdx kind).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey
  exact bind_ro_snd (getLocalState_pq_run_snd p stateIdx tr) fun _ =>
    bind_ro_snd (guardP_run_snd _ tr) fun _ => pure_run_snd _ tr

private theorem lookupIdentity_run_snd (p : Participant) (regIdx : Nat) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.lookupIdentity p regIdx).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine bind_ro_snd (getEntry_run_snd regIdx tr) fun e => ?_
  cases e.ev <;> first
    | exact failure_run_snd tr
    | exact bind_ro_snd (guardP_run_snd _ tr) fun _ => pure_run_snd _ tr

private theorem TReal.getLocalState (p : Participant) (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (StateRealOK (i := i) (S := S) (g := g) (T := T))
      (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TReal.bind
    (TReal.bind (TReal.getEntry_st j) fun _ he =>
      TReal.pure (Q := fun ls : PersistentLocalState.LocalState TRState =>
        StateRealOK (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TReal.bind (TReal.guardP _) fun _ _ => TReal.pure hst

private theorem TReal.getPQLocalState (p : Participant) (j : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (PQStateRealOK (i := i) (S := S) (g := g) (T := T))
      (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TReal.bind
    (TReal.bind (TReal.getEntry_pqst j) fun _ he =>
      TReal.pure (Q := fun ls : PersistentLocalState.LocalState PQXDHState =>
        PQStateRealOK (i := i) (S := S) (g := g) (T := T) ls.state) he)
    fun _ hst => TReal.bind (TReal.guardP _) fun _ _ => TReal.pure hst

private theorem TReal.getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TReal (i := i) (S := S) (g := g) (T := T) (TermRealOK i S g T)
      (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  TReal.bind (TReal.getPQLocalState p stateIdx) fun _ hst =>
    TReal.bind (TReal.guardP _) fun _ _ => TReal.pure hst.1

private theorem TReal.getPQPrekey (p : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun sk : DY.Bytes =>
        TermRealOK i S g T sk ∧ (gamma i S g (DY.PQKem.kemPk sk)).length = 1568)
      (DY.Libsignal.PQXDH.getKey p stateIdx .pqPrekey) :=
  TReal.bind (TReal.getPQLocalState p stateIdx) fun _ hst =>
    TReal.bind (TReal.guardP _) fun _ hk => TReal.pure ⟨hst.1, hst.2 hk⟩

private theorem TReal.lookupIdentity (p : Participant) (regIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun kv : DY.Bytes × DY.Bytes => TermRealOK i S g T kv.1 ∧ TermRealOK i S g T kv.2)
      (DY.Libsignal.PQXDH.lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine TReal.bind (TReal.getEntry_pqev regIdx) fun e he => ?_
  cases hev : e.ev with
  | IdentityRegistered p' _ _ _ =>
    rw [hev] at he
    exact TReal.bind (TReal.guardP (p' = p)) fun _ _ => TReal.pure he
  | _ => exact TReal.failure

private theorem TReal.genRand (n : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (TermRealOK i S g T) (DY.Random.genRand n) := by
  intro tr _ htr
  rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨traceEntriesRealOK_append_rnd n htr,
    fun _ ha => Option.some.inj ha ▸ termRealOK_rand tr.length n⟩

private theorem TReal.sendMessage {msg : DY.Bytes} (hm : TermRealOK i S g T msg) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True) (Network.sendMessage msg) := by
  intro tr _ htr
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    Traceful.run_mk]
  exact ⟨traceEntriesRealOK_append_net hm htr, fun _ _ => trivial⟩

private theorem TReal.storeLocalState (p : Participant) {st : TRState}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (PersistentLocalState.storeLocalState p st) := by
  intro tr _ htr
  rw [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesRealOK_append_st p hst htr, fun _ _ => trivial⟩

private theorem TReal.logEvent {ev : TREvent}
    (hev : EventRealOK (i := i) (S := S) (g := g) (T := T) ev) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨traceEntriesRealOK_append_trev hev htr, fun _ _ => trivial⟩

private theorem TReal.logPQEvent {ev : PQXDHEvent}
    (hev : PQEventRealOK (i := i) (S := S) (g := g) (T := T) ev) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨traceEntriesRealOK_append_pqev hev htr, fun _ _ => trivial⟩

private theorem TReal.logCEvent (ev : ComposedEvent) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨traceEntriesRealOK_append_cev ev htr, fun _ _ => trivial⟩

private def TRSignalMsgRealOK (msg : TRSignalMsg) : Prop :=
  TermRealOK i S g T msg.wire ∧ TermRealOK i S g T msg.mac ∧
    TermRealOK i S g T msg.ratchetKey ∧ TermRealOK i S g T msg.ciphertext ∧
    TermRealOK i S g T msg.pqRatchet

private theorem termRealOK_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : TermRealOK i S g T t) (hp : parseTrSignalMsg t = some msg) :
    TRSignalMsgRealOK (i := i) (S := S) (g := g) (T := T) msg := by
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

private theorem TReal.receiveSignalMsg (msgIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (TRSignalMsgRealOK (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine TReal.bind (TReal.receiveMessage msgIdx) fun t ht => ?_
  split
  · next msg hp =>
    exact TReal.bind (TReal.guardP _) fun _ _ => TReal.pure (termRealOK_parseTrSignalMsg ht hp)
  · exact TReal.failure

private def ChainRealOK (c : RecvChain) : Prop :=
  TermRealOK i S g T c.ratchetKey ∧ TermRealOK i S g T c.chainKey

private theorem termRealOK_findRecvChain {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st)
    (hf : findRecvChain st.recv pk = some c) :
    ChainRealOK (i := i) (S := S) (g := g) (T := T) c :=
  hst.recv c (List.mem_of_find?_eq_some hf)

private theorem termRealOK_recvChainFor {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st) (hpk : TermRealOK i S g T pk)
    (hr : recvChainFor st.toDRState pk = some (c, b)) :
    ChainRealOK (i := i) (S := S) (g := g) (T := T) c := by
  unfold recvChainFor at hr
  split at hr
  · next c' hf =>
    injection hr with hr
    injection hr with hc _
    subst hc
    exact termRealOK_findRecvChain hst hf
  · split at hr
    · cases hr
    · injection hr with hr
      injection hr with hc _
      subst hc
      exact ⟨hpk, (termRealOK_createChain hst.rk hpk hst.dhs).2⟩

private theorem TReal.dhRatchetStep {st : TRState} {pk : DY.Bytes}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st) (hpk : TermRealOK i S g T pk) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun p : TRState × RecvChain =>
        StateRealOK (i := i) (S := S) (g := g) (T := T) p.1 ∧
          ChainRealOK (i := i) (S := S) (g := g) (T := T) p.2)
      (DY.Libsignal.TripleRatchet.dhRatchetStep st pk) := by
  simp -zeta -beta -eta -proj -iota -failIfUnchanged only [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  refine TReal.bind (TReal.guardP _) fun _ _ => TReal.bind (TReal.genRand 32) fun dhs hdhs => ?_
  have hc1 := termRealOK_createChain hst.rk hpk hst.dhs
  have hc2 := termRealOK_createChain hc1.1 hpk hdhs
  have hc_new : ChainRealOK (i := i) (S := S) (g := g) (T := T)
      { ratchetKey := pk, chainKey := (createChain st.rk pk st.dhs).2,
        index := 0, rIdx := st.rIdx + 2 } :=
    ⟨hpk, hc1.2⟩
  refine TReal.pure ⟨⟨hst.myIk, hst.peerIk, hc2.1, hdhs, hc2.2, hst.sid, hst.spqr,
      fun c' hc' => ?_⟩, hc_new⟩
  rcases List.mem_append.mp (List.mem_of_mem_drop hc') with hmem | hmem
  · exact hst.recv c' hmem
  · rcases List.mem_singleton.mp hmem with rfl
    exact hc_new

private theorem TReal.ensureReceiverChain {st : TRState} {pk : DY.Bytes}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st) (hpk : TermRealOK i S g T pk) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (fun p : TRState × RecvChain × Bool =>
        StateRealOK (i := i) (S := S) (g := g) (T := T) p.1 ∧
          ChainRealOK (i := i) (S := S) (g := g) (T := T) p.2.1)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  simp -zeta -beta -eta -proj -iota -failIfUnchanged only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · next c hr => exact TReal.pure ⟨hst, termRealOK_recvChainFor hst hpk hr⟩
  · exact TReal.bind (TReal.dhRatchetStep hst hpk) fun ⟨_, _⟩ h => TReal.pure h
  · exact TReal.failure

private theorem termRealOK_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : ChainRealOK (i := i) (S := S) (g := g) (T := T) c)
    (hcm : consumeMessageKey c counter = some (seed, c')) :
    TermRealOK i S g T seed ∧ ChainRealOK (i := i) (S := S) (g := g) (T := T) c' := by
  unfold consumeMessageKey at hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  have hck := termRealOK_kdfCk (termRealOK_chainKeyAt (counter.toNat - c.index.toNat) hc.2)
  exact ⟨hck.2, hc.1, hck.1⟩

private theorem stateRealOK_setRecvChain {st : TRState} {c' : RecvChain} {spqr' : DY.Bytes}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st)
    (hc' : ChainRealOK (i := i) (S := S) (g := g) (T := T) c')
    (hspqr' : TermRealOK i S g T spqr') :
    StateRealOK (i := i) (S := S) (g := g) (T := T)
      { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  refine ⟨hst.myIk, hst.peerIk, hst.rk, hst.dhs, hst.cks, hst.sid, hspqr', fun c hc => ?_⟩
  unfold setRecvChain at hc
  obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc
  split at heq <;> subst heq
  · exact hc'
  · exact hst.recv c₀ hc₀

private theorem TReal.verifyMacAndDecrypt {st : TRState} {msg : TRSignalMsg} {pqSalt seed : DY.Bytes}
    (hmsg : TRSignalMsgRealOK (i := i) (S := S) (g := g) (T := T) msg) :
    TReal (i := i) (S := S) (g := g) (T := T) (TermRealOK i S g T)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  refine TReal.bind (TReal.guardP _) fun _ _ tr _ htr => by
    erw [Traceful.run_mk]
    exact ⟨htr, fun _ hm => termRealOK_symDec hm hmsg.2.2.2.1⟩

private theorem TReal.logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (hpk : TermRealOK i S g T pk) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat), TermRealOK i S g T ck →
      TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact TReal.pure trivial
  | ck, n, k + 1, hck => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    have hkdf := termRealOK_kdfCk hck
    exact TReal.bind (TReal.logEvent ⟨hkdf.2, hpk⟩) fun _ _ =>
      TReal.logSkippedKeys s pk rIdx src hpk (kdfCk ck).1 (n + 1) k hkdf.1

private theorem TReal.logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) {st : TRState}
    (hst : StateRealOK (i := i) (S := S) (g := g) (T := T) st) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  TReal.bind (TReal.logEvent trivial) fun _ _ => TReal.storeLocalState me hst

private theorem TReal.messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine TReal.bind (TReal.getLocalState me stateIdx) fun st hst =>
    TReal.bind (TReal.guardP _) fun _ _ =>
    TReal.bind (TReal.genRand 32) fun m hm =>
    TReal.bind (TReal.genRand coinsLen) fun coins hcoins => ?_
  have hspqr := termRealOK_spqrSend hst.spqr hcoins
  refine TReal.bind (TReal.sendMessage hspqr.2.1) fun _ _ =>
    TReal.bind (TReal.receiveMessage pqIdx) fun pqSalt hpqSalt => ?_
  have hck := termRealOK_kdfCk hst.cks
  have hkeys := termRealOK_trMsgKeys hpqSalt hck.2
  obtain ⟨hk_len, hiv_len⟩ := trMsgKeys_cipherKey_iv_lengths (i := i) (S := S) (g := g) pqSalt (kdfCk st.cks).2
  have hwire := termRealOK_trHonestWireMsg (termRealOK_dhPk hst.dhs) st.ns st.pn
    (termRealOK_symEnc hk_len hiv_len hkeys.1 hkeys.2.2 hm) hspqr.2.2
  refine TReal.bind (TReal.logEvent trivial) fun _ _ =>
    TReal.bind (TReal.logMessageKeyAndStore me _ .sender _ _ _ _ _
      ⟨hst.myIk, hst.peerIk, hst.rk, hst.dhs, hck.1, hst.sid, hspqr.1, hst.recv⟩)
      fun _ _ =>
        TReal.sendMessage (termRealOK_concat hwire
          (termRealOK_computeMac hkeys.2.1 hst.myIk hst.peerIk hwire))

private theorem TReal.messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) :=
  TReal.bind (TReal.getLocalState me stateIdx) fun _ _ =>
    TReal.bind (TReal.genRand 32) fun _ _ => TReal.failure

private theorem TReal.messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := by
  simp -zeta -beta -eta -proj -iota -failIfUnchanged only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine TReal.bind (TReal.getLocalState me stateIdx) fun st₀ hst₀ =>
    TReal.bind (TReal.receiveSignalMsg msgIdx) fun msg hmsg =>
    TReal.bind (TReal.ensureReceiverChain hst₀ hmsg.2.2.1) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
  dsimp only
  split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termRealOK_consumeMessageKey hc hcm
    split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termRealOK_spqrRecv hst.spqr hmsg.2.2.2.2 hspqr
      refine TReal.bind (TReal.sendMessage hkey) fun _ _ =>
        TReal.bind (TReal.receiveMessage pqIdx) fun pqSalt _ =>
        TReal.bind (TReal.verifyMacAndDecrypt hmsg) fun m hm => ?_
      have hrest : TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
          (do DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx
                stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
              DY.ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (st.sessionInfo me) .receiver
                seed pqSalt msg.counter c.rIdx stateIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) :=
        TReal.bind (TReal.logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2) fun _ _ =>
          TReal.bind (TReal.logEvent hm) fun _ _ =>
          TReal.logMessageKeyAndStore me _ .receiver _ _ _ _ _
            (stateRealOK_setRecvChain hst hc' hspqr')
      split
      · exact TReal.bind (TReal.logEvent trivial) fun _ _ =>
          TReal.bind (TReal.logEvent trivial) fun _ _ => hrest
      · exact hrest
    · exact TReal.failure
  · exact TReal.failure

private theorem TReal.messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx
        pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine TReal.bind (TReal.getLocalState me stateIdx) fun st hst =>
    TReal.bind (TReal.receiveSignalMsg msgIdx) fun msg hmsg =>
    TReal.bind (TReal.getEntry_tr skippedKeyEventIdx) fun _ _ => ?_
  split
  · refine TReal.bind (TReal.guardP _) fun _ _ =>
      TReal.bind (TReal.guardTrace _) fun _ _ => ?_
    split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termRealOK_spqrRecv hst.spqr hmsg.2.2.2.2 hspqr
      exact TReal.bind (TReal.sendMessage hkey) fun _ _ =>
        TReal.bind (TReal.receiveMessage pqIdx) fun _ _ =>
        TReal.bind (TReal.verifyMacAndDecrypt hmsg) fun m hm =>
        TReal.bind (TReal.logEvent trivial) fun _ _ =>
        TReal.bind (TReal.logEvent hm) fun _ _ =>
        TReal.logMessageKeyAndStore me _ .receiver _ _ _ _ _
          ⟨hst.myIk, hst.peerIk, hst.rk, hst.dhs, hst.cks, hst.sid, hspqr', hst.recv⟩
    · exact TReal.failure
  · exact TReal.failure

private theorem termRealOK_serializedIk {pk : DY.Bytes} (hpk : TermRealOK i S g T pk) :
    TermRealOK i S g T (serializedIk pk) :=
  termRealOK_concat (termRealOK_lit _) hpk

private theorem termRealOK_agree {pk sk : DY.Bytes}
    (hpk : TermRealOK i S g T pk) (hsk : TermRealOK i S g T sk) :
    TermRealOK i S g T (agree pk sk) :=
  termRealOK_dh (termRealOK_x25519Key hpk) hsk

private theorem termRealOK_pqxdhIkm {dh1 dh2 dh3 : DY.Bytes} {dh4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : TermRealOK i S g T dh1) (h2 : TermRealOK i S g T dh2) (h3 : TermRealOK i S g T dh3)
    (h4 : ∀ x, dh4 = some x → TermRealOK i S g T x) (hss : TermRealOK i S g T ss) :
    TermRealOK i S g T (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm
  refine termRealOK_concat (termRealOK_lit _)
    (termRealOK_concat h1 (termRealOK_concat h2 (termRealOK_concat h3 ?_)))
  cases dh4 with
  | none => exact hss
  | some d => exact termRealOK_concat (h4 d rfl) hss

private theorem termRealOK_pqxdhKdf {ikm : DY.Bytes} (hikm : TermRealOK i S g T ikm) :
    TermRealOK i S g T (pqxdhKdf ikm).rk ∧
      TermRealOK i S g T (pqxdhKdf ikm).ck ∧
      TermRealOK i S g T (pqxdhKdf ikm).pqr := by
  have hprk : TermRealOK i S g T (hmac zeroSalt ikm) :=
    termRealOK_hmac (termRealOK_lit _) hikm
  have hinfo : TermRealOK i S g T pqxdhLabel := termRealOK_lit _
  exact ⟨termRealOK_hkdfBlock1 hprk hinfo,
    termRealOK_hkdfBlock2 hprk hinfo,
    termRealOK_hkdfBlock3 hprk hinfo⟩

private theorem termRealOK_aliceAgreement {ikA ek ikBPk spk pqpk : DY.Bytes}
    {opk : Option DY.Bytes} {entropy : DY.Bytes}
    (hpqpk_len : (gamma i S g pqpk).length = 1568)
    (hikA : TermRealOK i S g T ikA) (hek : TermRealOK i S g T ek)
    (hikB : TermRealOK i S g T ikBPk) (hspk : TermRealOK i S g T spk)
    (hpqpk : TermRealOK i S g T pqpk)
    (hopk : ∀ o, opk = some o → TermRealOK i S g T o)
    (hent : TermRealOK i S g T entropy) :
    TermRealOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).1 ∧
      TermRealOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.rk ∧
      TermRealOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.ck ∧
      TermRealOK i S g T (aliceAgreement ikA ek ikBPk spk pqpk opk entropy).2.pqr := by
  unfold aliceAgreement
  obtain ⟨hct, hss⟩ := termRealOK_kemEncap hpqpk_len hpqpk hent
  have hikm : TermRealOK i S g T
      (pqxdhIkm (agree spk ikA) (agree ikBPk ek) (agree spk ek)
        (opk.map (agree · ek)) (DY.PQKem.kemEncap pqpk entropy).2) := by
    refine termRealOK_pqxdhIkm (termRealOK_agree hspk hikA) (termRealOK_agree hikB hek)
      (termRealOK_agree hspk hek) ?_ hss
    intro d hd
    cases opk with
    | none => cases hd
    | some o =>
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      exact termRealOK_agree (hopk o rfl) hek
  obtain ⟨hrk, hck, hpqr⟩ := termRealOK_pqxdhKdf hikm
  exact ⟨hct, hrk, hck, hpqr⟩

private theorem termRealOK_bobAgreement {ikB spkSk pqsk : DY.Bytes}
    {opkSk : Option DY.Bytes} {ikAPk ek ct : DY.Bytes} {keys : HandshakeKeys}
    (hpqpk_len : (gamma i S g (DY.PQKem.kemPk pqsk)).length = 1568)
    (hikB : TermRealOK i S g T ikB) (hspkSk : TermRealOK i S g T spkSk)
    (hpqsk : TermRealOK i S g T pqsk)
    (hopkSk : ∀ o, opkSk = some o → TermRealOK i S g T o)
    (hikA : TermRealOK i S g T ikAPk) (hek : TermRealOK i S g T ek)
    (hct : TermRealOK i S g T ct)
    (hba : bobAgreement ikB spkSk pqsk opkSk ikAPk ek ct = some keys) :
    TermRealOK i S g T keys.rk ∧ TermRealOK i S g T keys.ck ∧ TermRealOK i S g T keys.pqr := by
  have hdh4 : ∀ x, (opkSk.map fun o => agree ek o) = some x → TermRealOK i S g T x := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact termRealOK_agree hek (hopkSk o ho)
  rcases hdec : DY.PQKem.kemDecap pqsk ct with _ | ss
  · simp only [bobAgreement, DY.Libsignal.PQXDH.errToOption, hdec, Option.getD_none,
      Option.pure_def, Option.some.injEq] at hba
    subst hba
    exact termRealOK_pqxdhKdf (termRealOK_pqxdhIkm (termRealOK_agree hikA hspkSk)
      (termRealOK_agree hek hikB) (termRealOK_agree hek hspkSk) hdh4 (termRealOK_kemRej hpqsk hct))
  · simp only [bobAgreement, DY.Libsignal.PQXDH.errToOption, hdec, Option.getD_some,
      Option.pure_def, Option.some.injEq] at hba
    subst hba
    exact termRealOK_pqxdhKdf (termRealOK_pqxdhIkm (termRealOK_agree hikA hspkSk)
      (termRealOK_agree hek hikB) (termRealOK_agree hek hspkSk) hdh4
      (termRealOK_kemDecap hdec hpqpk_len hct))

private def AliceHandshakeRealOK (o : AliceHandshakeOut) : Prop :=
  TermRealOK i S g T o.ikA ∧ TermRealOK i S g T o.ikB ∧ TermRealOK i S g T o.spk ∧
    TermRealOK i S g T o.pqpk ∧ (∀ opk, o.opk = some opk → TermRealOK i S g T opk) ∧
    TermRealOK i S g T o.ek ∧ TermRealOK i S g T o.ct ∧
    TermRealOK i S g T o.keys.rk ∧ TermRealOK i S g T o.keys.ck ∧ TermRealOK i S g T o.keys.pqr

private theorem pqpk_length_of_bundleSignedKeysMatch {b : HwBytes}
    {spk spkSig pqpk pqpkSig : DY.Bytes}
    (hbsm : BundleSignedKeysMatch i S g b spk spkSig pqpk pqpkSig) :
    (gamma i S g pqpk).length = 1568 := by
  have hblen : b.length = 1813 := hbsm.1
  have hkpk := congrArg List.length hbsm.2.2.2.1
  unfold kpkPub slice kyberKey at hkpk
  simp only [List.length_take, List.length_drop, List.length_cons, hblen] at hkpk
  omega

private theorem aliceHandshake_run_realOK {r : ProtocolSetup} {tr₀ : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    {ev : RunEvent} {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches i r S g tr₀ (.aliceStart a b idStateIdx regIdxB h) ev v initIds)
    (hle : ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h).run tr₀).2.val ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T)
        ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h).run tr₀).2.val ∧
      ∀ o, ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h).run tr₀).1 = some o →
        AliceHandshakeRealOK (i := i) (S := S) (g := g) (T := T) o := by
  have hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr₀ = true := hrm.2.2.2.2.1
  have hvis_eq : v = stepView (.aliceStart a b idStateIdx regIdxB h) tr₀ (runWrapped ev) :=
    hrm.2.2.2.2.2.2.1
  obtain ⟨inp, drs, outs, hv_cons, hbme, _⟩ := hrm.2.2.2.2.2.2.2
  have hinp_eq :
      inp = ⟨.recv, received tr₀ ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList),
        .bundle, none⟩ := by
    rw [hv_cons] at hvis_eq
    unfold stepView aliceVis at hvis_eq
    simp only [hok, ↓reduceIte, List.cons_append] at hvis_eq
    exact (List.cons.inj hvis_eq).1
  have hblm : PreKeyBundleLayoutMatches i S g ev.input
      (received tr₀ ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList)) := by
    rw [hinp_eq] at hbme
    exact hbme.2
  unfold DY.Libsignal.PQXDH.aliceHandshake at hle ⊢
  refine TReal.bind_ro (getKey_run_snd a idStateIdx .identity tr₀)
    (TReal.getKey a idStateIdx .identity) (fun ikA hikA _ hle htr => ?_) hle htr
  refine TReal.bind_ro (lookupIdentity_run_snd b regIdxB tr₀)
    (TReal.lookupIdentity b regIdxB) (fun kv hkv _ hle htr => ?_) hle htr
  rcases kv with ⟨ikB, _⟩
  dsimp only at hle ⊢
  refine TReal.bind_ro (receiveMessage_run_snd h.spk tr₀)
    (TReal.receiveMessage h.spk) (fun spk hspk hspk_at hle htr => ?_) hle htr
  refine TReal.bind_ro (receiveMessage_run_snd h.spkSig tr₀)
    (TReal.receiveMessage h.spkSig) (fun spkSig _ hspkSig_at hle htr => ?_) hle htr
  refine TReal.bind_ro (receiveMessage_run_snd h.pqpk tr₀)
    (TReal.receiveMessage h.pqpk) (fun pqpk hpqpk hpqpk_at hle htr => ?_) hle htr
  refine TReal.bind_ro (receiveMessage_run_snd h.pqpkSig tr₀)
    (TReal.receiveMessage h.pqpkSig) (fun pqpkSig _ hpqpkSig_at hle htr => ?_) hle htr
  refine TReal.bind_ro (guardP_run_snd _ tr₀) (TReal.guardP _) (fun _ _ _ hle htr => ?_) hle htr
  refine TReal.bind_ro (guardP_run_snd _ tr₀) (TReal.guardP _) (fun _ _ _ hle htr => ?_) hle htr
  rw [receiveMessage_run_fst] at hspk_at hspkSig_at hpqpk_at hpqpkSig_at
  cases hopk_h : h.opk with
  | none =>
    simp only [hopk_h] at hblm hle ⊢
    have hrec_eq : received tr₀ ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ Option.toList none) =
        [spk, spkSig, pqpk, pqpkSig] := by
      simp [received, hspk_at, hspkSig_at, hpqpk_at, hpqpkSig_at]
    rw [hrec_eq] at hblm
    have hpqpk_len : (gamma i S g pqpk).length = 1568 :=
      pqpk_length_of_bundleSignedKeysMatch hblm.1
    exact (TReal.bind
      (TReal.pure (Q := fun opk : Option DY.Bytes => ∀ o, opk = some o → TermRealOK i S g T o)
        (fun _ hc => by cases hc)) fun opk hopk =>
      TReal.bind (TReal.genRand 32) fun ek hek =>
      TReal.bind (TReal.guardP _) fun _ _ =>
      TReal.bind (TReal.guardP _) fun _ _ =>
      TReal.bind (TReal.genRand 32) fun entropy hent => by
        obtain ⟨hct, hrk, hck, hpqr⟩ :=
          termRealOK_aliceAgreement hpqpk_len hikA hek hkv.1 hspk hpqpk hopk hent
        exact TReal.pure ⟨termRealOK_dhPk hikA, hkv.1, hspk, hpqpk, hopk,
          termRealOK_dhPk hek, hct, hrk, hck, hpqr⟩) tr₀ hle htr
  | some opkIdx =>
    simp only [hopk_h] at hblm hle ⊢
    refine TReal.bind_ro (receiveMessage_run_snd opkIdx tr₀)
      (TReal.receiveMessage opkIdx) (fun o ho ho_at hle htr => ?_) hle htr
    rw [receiveMessage_run_fst] at ho_at
    have hrec_eq :
        received tr₀ ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ Option.toList (some opkIdx)) =
          [spk, spkSig, pqpk, pqpkSig, o] := by
      simp [received, hspk_at, hspkSig_at, hpqpk_at, hpqpkSig_at, ho_at]
    rw [hrec_eq] at hblm
    have hpqpk_len : (gamma i S g pqpk).length = 1568 :=
      pqpk_length_of_bundleSignedKeysMatch hblm.1
    exact (TReal.bind
      (TReal.pure (Q := fun opk : Option DY.Bytes => ∀ o', opk = some o' → TermRealOK i S g T o')
        (fun _ hc => Option.some.inj hc ▸ ho)) fun opk hopk =>
      TReal.bind (TReal.genRand 32) fun ek hek =>
      TReal.bind (TReal.guardP _) fun _ _ =>
      TReal.bind (TReal.guardP _) fun _ _ =>
      TReal.bind (TReal.genRand 32) fun entropy hent => by
        obtain ⟨hct, hrk, hck, hpqr⟩ :=
          termRealOK_aliceAgreement hpqpk_len hikA hek hkv.1 hspk hpqpk hopk hent
        exact TReal.pure ⟨termRealOK_dhPk hikA, hkv.1, hspk, hpqpk, hopk,
          termRealOK_dhPk hek, hct, hrk, hck, hpqr⟩) tr₀ hle htr

private theorem traceEntriesRealOK_aliceStart {r : ProtocolSetup} {tr₀ : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    {ev : RunEvent} {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches i r S g tr₀ (.aliceStart a b idStateIdx regIdxB h) ev v initIds)
    (hle : ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h).run tr₀).2.val ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T)
      ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h).run tr₀).2.val := by
  simp -zeta -beta -eta -proj -iota -failIfUnchanged only [DY.Libsignal.Composed.aliceStart_eq_inline] at hle ⊢
  refine traceEntriesRealOK_bind_at (Q₂ := fun _ => True)
    (aliceHandshake_run_realOK hrm) (fun o ho => ?_) hle htr
  refine TReal.bind (TReal.genRand 32) fun dhsA hdhsA =>
    TReal.bind (TReal.sendMessage ho.2.2.2.2.2.1) fun _ _ =>
    TReal.bind (TReal.sendMessage ho.2.2.2.2.2.2.1) fun _ _ =>
    TReal.bind TReal.traceLength fun _ _ =>
    TReal.bind (TReal.logPQEvent trivial) fun _ _ =>
    TReal.bind (TReal.logEvent trivial) fun _ _ =>
    TReal.bind (TReal.logCEvent _) fun _ _ => ?_
  rcases ho with ⟨hikA, hikB, hspk, _, _, _, _, hrk, hck, hpqr⟩
  have hc := termRealOK_createChain hrk hspk hdhsA
  refine TReal.storeLocalState a
    ⟨termRealOK_serializedIk hikA, termRealOK_serializedIk hikB, hc.1, hdhsA, hc.2,
     termRealOK_concat (termRealOK_dhPk hdhsA) hrk,
     termRealOK_spqrInit hpqr (termRealOK_lit _), fun c hmem => ?_⟩
  rcases List.mem_singleton.mp hmem with rfl
  exact ⟨hspk, hck⟩

private def BobHandshakeRealOK (o : BobHandshakeOut) : Prop :=
  TermRealOK i S g T o.ikA ∧ TermRealOK i S g T o.ikB ∧ TermRealOK i S g T o.spkSk ∧
    TermRealOK i S g T o.keys.rk ∧ TermRealOK i S g T o.keys.ck ∧
    TermRealOK i S g T o.keys.pqr ∧ TermRealOK i S g T o.ek

private theorem TReal.bobHandshake (b a : Participant) (h : BobKeyHandles)
    (regIdxA ekIdx ctIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T)
      (BobHandshakeRealOK (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.bobHandshake b a h regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  apply TReal.bind (TReal.getKey b h.ik .identity); intro ikB hikB
  apply TReal.bind (TReal.getKey b h.spk .signedPrekey); intro spkSk hspkSk
  apply TReal.bind (TReal.getPQPrekey b h.pqspk); intro pqsk ⟨hpqsk, hpqpk_len⟩
  cases h.opk <;> dsimp only
  · apply TReal.bind (TReal.pure (Q := fun opkSk : Option DY.Bytes =>
        ∀ o, opkSk = some o → TermRealOK i S g T o) (fun _ hc => by cases hc)); intro _ hopk
    apply TReal.bind (TReal.lookupIdentity a regIdxA); intro p hkv
    rcases p with ⟨_, _⟩; dsimp only
    apply TReal.bind (TReal.receiveMessage ekIdx); intro ek hek
    apply TReal.bind (TReal.receiveMessage ctIdx); intro ct hct
    apply TReal.bind (TReal.guardP _); intro _ _
    split
    · next keys hba =>
      obtain ⟨hrk, hck, hpqr⟩ :=
        termRealOK_bobAgreement hpqpk_len hikB hspkSk hpqsk hopk hkv.1 hek hct hba
      exact TReal.pure ⟨hkv.1, termRealOK_dhPk hikB, hspkSk, hrk, hck, hpqr, hek⟩
    · exact TReal.failure
  · apply TReal.bind (TReal.getKey b _ .oneTimePrekey); intro o ho
    apply TReal.bind (TReal.pure (Q := fun opkSk : Option DY.Bytes =>
        ∀ o', opkSk = some o' → TermRealOK i S g T o') (fun _ hc => Option.some.inj hc ▸ ho))
    intro _ hopk
    apply TReal.bind (TReal.lookupIdentity a regIdxA); intro p hkv
    rcases p with ⟨_, _⟩; dsimp only
    apply TReal.bind (TReal.receiveMessage ekIdx); intro ek hek
    apply TReal.bind (TReal.receiveMessage ctIdx); intro ct hct
    apply TReal.bind (TReal.guardP _); intro _ _
    split
    · next keys hba =>
      obtain ⟨hrk, hck, hpqr⟩ :=
        termRealOK_bobAgreement hpqpk_len hikB hspkSk hpqsk hopk hkv.1 hek hct hba
      exact TReal.pure ⟨hkv.1, termRealOK_dhPk hikB, hspkSk, hrk, hck, hpqr, hek⟩
    · exact TReal.failure

private theorem TReal.bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  simp -zeta -beta -eta -proj -iota -failIfUnchanged only [DY.Libsignal.Composed.bobStart_eq_inline]
  refine TReal.bind (TReal.bobHandshake b a kh regIdxA mh.ek mh.ct) fun o ho =>
    TReal.bind (TReal.receiveSignalMsg mh.msg) fun msg hmsg => ?_
  rcases ho with ⟨hikA, hikB, hspkSk, hrk, hck, hpqr, hek⟩
  have hst0 : StateRealOK (i := i) (S := S) (g := g) (T := T)
      { peer := a, myIk := serializedIk o.ikB, peerIk := serializedIk o.ikA,
        rk := o.keys.rk, dhs := o.spkSk, cks := o.keys.ck, ns := 0, pn := 0,
        sid := Concat.concat (DY.X25519.normalizeX25519Key msg.ratchetKey) o.keys.rk,
        initiator := false, rIdx := 0, recv := [],
        spqr := DY.Spqr.spqrInit o.keys.pqr spqrB2A } :=
    ⟨termRealOK_serializedIk hikB, termRealOK_serializedIk hikA, hrk, hspkSk, hck,
     termRealOK_concat (termRealOK_x25519Key hmsg.2.2.1) hrk,
     termRealOK_spqrInit hpqr (termRealOK_lit _), fun _ hmem => nomatch hmem⟩
  refine TReal.bind (TReal.ensureReceiverChain hst0 hmsg.2.2.1) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
  dsimp only
  split
  · next seed c' hcm =>
    obtain ⟨_, hc'⟩ := termRealOK_consumeMessageKey hc hcm
    split
    · next spqr' key hspqr =>
      obtain ⟨hspqr', hkey⟩ := termRealOK_spqrRecv hst.spqr hmsg.2.2.2.2 hspqr
      refine TReal.bind (TReal.sendMessage hkey) fun _ _ =>
        TReal.bind (TReal.receiveMessage pqIdx) fun pqSalt _ =>
        TReal.bind (TReal.verifyMacAndDecrypt hmsg) fun m hm => ?_
      have htail : ∀ doneIdx, TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
          (do if ratcheted then
                DY.ProtocolEvent.logEvent
                  (TREvent.DHRatchet b st.peer msg.ratchetKey (DY.DiffieHellman.dhPk st.dhs))
                DY.ProtocolEvent.logEvent
                  (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
              DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
              let skipped := msg.counter.toNat - c.index.toNat
              let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
              DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx
                childIdx c.chainKey c.index skipped
              DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
              DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver
                seed pqSalt msg.counter c.rIdx childIdx
                { st with recv := setRecvChain st.recv c', spqr := spqr' }) := by
        intro doneIdx
        have hfin : ∀ _ : Bool, TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
            (do DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
                let skipped := msg.counter.toNat - c.index.toNat
                let childIdx := (← DY.Libsignal.TripleRatchet.traceLength) + skipped + 2
                DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx
                  childIdx c.chainKey c.index skipped
                DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
                DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver
                  seed pqSalt msg.counter c.rIdx childIdx
                  { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun _ =>
          TReal.bind (TReal.logCEvent _) fun _ _ =>
          TReal.bind TReal.traceLength fun _ _ =>
          TReal.bind (TReal.logSkippedKeys _ _ _ _ hmsg.2.2.1 _ _ _ hc.2) fun _ _ =>
          TReal.bind (TReal.logEvent
            (ev := TREvent.Received b st.peer msg.ratchetKey msg.counter m) hm) fun _ _ =>
          TReal.logMessageKeyAndStore b _ .receiver _ _ _ _ _
            (stateRealOK_setRecvChain hst hc' hspqr')
        split
        · exact TReal.bind (TReal.logEvent trivial) fun _ _ =>
            TReal.bind (TReal.logEvent trivial) fun _ _ => hfin true
        · exact hfin false
      cases o.opk <;> dsimp only
      · exact TReal.bind TReal.traceLength fun doneIdx _ =>
          TReal.bind (TReal.logPQEvent hek) fun _ _ => htail doneIdx
      · exact TReal.bind (TReal.requireTracePredicate _) fun _ _ =>
          TReal.bind (TReal.logPQEvent trivial) fun _ _ =>
          TReal.bind TReal.traceLength fun doneIdx _ =>
          TReal.bind (TReal.logPQEvent hek) fun _ _ => htail doneIdx
    · exact TReal.failure
  · exact TReal.failure

private theorem termRealOK_of_dhSkOf {pk sk : DY.Bytes}
    (h : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) = some sk)
    (hpk : TermRealOK i S g T pk) :
    TermRealOK i S g T sk := by
  have hk := termRealOK_x25519Key hpk
  unfold DY.Libsignal.PQXDH.extractDhSecretKey at h
  split at h <;> try cases h
  next hx =>
  have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key pk)
  change (DY.X25519.normalizeX25519Key pk).view? DY.DiffieHellman.DhPk.SubF = some { sk := sk } at hx
  rw [hx] at hpv
  rw [← hpv] at hk
  exact memoOK_dhPk_elim hk

private theorem termRealOK_of_kemPkInvert {pk sk : DY.Bytes}
    (h : (DY.PQKem.invertKemPublicKey pk : Option DY.Bytes) = some sk)
    (hpk : TermRealOK i S g T pk) :
    TermRealOK i S g T sk := by
  unfold DY.PQKem.invertKemPublicKey at h
  split at h <;> try cases h
  next hx =>
  have hpv := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
  change pk.view? DY.PQKem.Pk.SubF = some { sk := sk } at hx
  rw [hx] at hpv
  rw [← hpv] at hpk
  exact termRealOK_kemPk_elim hpk

private theorem TReal.exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeKey me stateIdx k) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine TReal.bind (TReal.getLocalState me stateIdx) fun st hst => ?_
  cases k with
  | rk => exact TReal.bind (TReal.logEvent trivial) fun _ _ => TReal.sendMessage hst.rk
  | dhs => exact TReal.bind (TReal.logEvent trivial) fun _ _ => TReal.sendMessage hst.dhs
  | cks => exact TReal.bind (TReal.logEvent trivial) fun _ _ => TReal.sendMessage hst.cks
  | ckr _ =>
    dsimp only
    split
    · next c hf =>
      exact TReal.bind (TReal.logEvent trivial) fun _ _ =>
        TReal.sendMessage (termRealOK_findRecvChain hst hf).2
    · exact TReal.failure

private theorem TReal.exposeSpqr (me : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx) :=
  TReal.bind (TReal.getLocalState me stateIdx) fun _ hst =>
    TReal.bind (TReal.logEvent hst.spqr) fun _ _ => TReal.sendMessage hst.spqr

private theorem TReal.exposeSkipped (skippedKeyEventIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.TripleRatchet.exposeSkipped skippedKeyEventIdx) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine TReal.bind (TReal.getEntry_tr skippedKeyEventIdx) fun e he => ?_
  split
  · next s pk n seed rIdx src heq =>
    rw [heq] at he
    have he' : TermRealOK i S g T seed ∧ TermRealOK i S g T pk := he
    exact TReal.bind (TReal.guardTrace _) fun _ _ =>
      TReal.bind (TReal.logEvent he'.1) fun _ _ => TReal.sendMessage he'.1
  · exact TReal.failure

private theorem TReal.compromiseIK (p : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromiseIK p stateIdx) :=
  TReal.bind (TReal.getKey p stateIdx .identity) fun _ hik =>
    TReal.bind (TReal.logPQEvent trivial) fun _ _ => TReal.sendMessage hik

private theorem TReal.compromiseSPK (b : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromiseSPK b stateIdx) :=
  TReal.bind (TReal.getKey b stateIdx .signedPrekey) fun _ hspk =>
    TReal.bind (TReal.logPQEvent trivial) fun _ _ => TReal.sendMessage hspk

private theorem TReal.compromisePQSPK (b : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromisePQSPK b stateIdx) :=
  TReal.bind (TReal.getKey b stateIdx .pqPrekey) fun _ hpqsk =>
    TReal.bind (TReal.logPQEvent trivial) fun _ _ => TReal.sendMessage hpqsk

private theorem TReal.compromiseOPK (b : Participant) (stateIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.compromiseOPK b stateIdx) :=
  TReal.bind (TReal.getKey b stateIdx .oneTimePrekey) fun _ hopk =>
    TReal.bind (TReal.requireTracePredicate _) fun _ _ =>
    TReal.bind (TReal.logPQEvent trivial) fun _ _ => TReal.sendMessage hopk

private theorem TReal.breakDH :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.PQXDH.breakDH :=
  TReal.logPQEvent trivial

private theorem TReal.breakKEM :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.PQXDH.breakKEM :=
  TReal.logPQEvent trivial

private theorem TReal.invertDH (pkIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.invertDH pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine TReal.bind (TReal.requireTracePredicate _) fun _ _ =>
    TReal.bind (TReal.receiveMessage pkIdx) fun pk hpk => ?_
  rcases hdh : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with _ | sk
  · exact TReal.failure
  · exact TReal.sendMessage (termRealOK_of_dhSkOf hdh hpk)

private theorem TReal.invertKEM (pkIdx : Nat) :
    TReal (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.PQXDH.invertKEM pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  refine TReal.bind (TReal.requireTracePredicate _) fun _ _ =>
    TReal.bind (TReal.receiveMessage pkIdx) fun pk hpk =>
    TReal.bind (Q₁ := TermRealOK i S g T) (fun _ _ htr => by
      erw [DY.Traceful.run_mk]
      exact ⟨htr, fun _ hsk => termRealOK_of_kemPkInvert hsk hpk⟩) fun _ hsk =>
      TReal.sendMessage hsk

private theorem stepsWF_split_local :
    ∀ (pre ss : List Step) {tr : ExecTrace},
      StepsWF (pre ++ ss) tr → StepsWF pre tr ∧ StepsWF ss (runSteps pre tr)
  | [], _, _, hwf => ⟨trivial, hwf⟩
  | _ :: pre, ss, _, ⟨hp, hl, hwf⟩ =>
    let ⟨hpre, hss⟩ := stepsWF_split_local pre ss hwf
    ⟨⟨hp, hl, hpre⟩, hss⟩

private theorem traceEntriesRealOK_invisible :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      StepsWF pre tr →
      runSteps pre tr ≤ T →
      TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr →
      TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (runSteps pre tr)
  | [], _, _, _, _, htr => htr
  | x :: pre, tr, hinv, ⟨hpre, _, hwf⟩, hle, htr => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv x List.mem_cons_self)
    have hle_tr : tr ≤ T :=
      DY.Trace.le_trans _ _ _ (step_le_next (.network msg) tr)
        (DY.Trace.le_trans _ _ _ (runSteps_le pre _) hle)
    have hle_next : (Step.network msg).next tr ≤ T :=
      DY.Trace.le_trans _ _ _ (runSteps_le pre _) hle
    have hkn : msg.AttackerKnows tr := hpre
    have hm : TermRealOK i S g T msg := traceEntriesRealOK_knows hle_tr htr hkn
    have htr_next : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T)
        ((Step.network msg).next tr) := by
      unfold Step.next Step.toInput at hle_next ⊢
      dsimp only at hle_next ⊢
      rw [stepIn_next Network.reachability msg tr] at hle_next ⊢
      exact (TReal.sendMessage hm tr hle_next htr).1
    exact traceEntriesRealOK_invisible pre (fun y hy => hinv y (List.mem_cons_of_mem _ hy))
      hwf hle htr_next

private theorem traceEntriesRealOK_runMatches {r : ProtocolSetup} {tr : ExecTrace} {s : Step}
    {ev : RunEvent} {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches i r S g tr s ev v initIds)
    (hle : s.next tr ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (s.next tr) := by
  have hcls : s.cls = .party := hrm.1
  cases s with
  | aliceStart a b idStateIdx regIdxB h =>
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr]
      at hle ⊢
    exact traceEntriesRealOK_aliceStart hrm hle htr
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.Composed.bobStart.reachability
      (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr] at hle ⊢
    exact (TReal.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx tr hle htr).1
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr] at hle ⊢
    exact (TReal.messageEncrypt me stateIdx coinsLen pqIdx tr hle htr).1
  | messageEncryptAbort me stateIdx =>
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability
      (me, stateIdx) tr] at hle ⊢
    exact (TReal.messageEncryptAbort me stateIdx tr hle htr).1
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr] at hle ⊢
    exact (TReal.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx tr hle htr).1
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr] at hle ⊢
    exact (TReal.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx tr hle htr).1
  | _ => cases hcls

private theorem traceEntriesRealOK_envMatches {r : ProtocolSetup} {tr : ExecTrace} {s : Step}
    {ev : EnvEvent} {v : List VisEntry}
    (hem : EnvMatches i r S g tr s ev v)
    (hle : s.next tr ≤ T)
    (htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (s.next tr) := by
  cases ev with
  | registerCorrupt _ _ => exact False.elim hem
  | breakDH =>
    rcases hem with ⟨rfl, _⟩
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr] at hle ⊢
    exact (TReal.breakDH tr hle htr).1
  | breakKEM =>
    rcases hem with ⟨rfl, _⟩
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr] at hle ⊢
    exact (TReal.breakKEM tr hle htr).1
  | invertDH _ _ =>
    obtain ⟨idx, rfl, _⟩ := hem
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.PQXDH.invertDH.reachability idx tr] at hle ⊢
    exact (TReal.invertDH idx tr hle htr).1
  | invertKEM _ _ =>
    obtain ⟨idx, rfl, _⟩ := hem
    unfold Step.next Step.toInput at hle ⊢
    rw [stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability idx tr] at hle ⊢
    exact (TReal.invertKEM idx tr hle htr).1
  | leak _ _ =>
    have hleak : s.IsLeak := hem.2.1
    cases s with
    | exposeKey me stateIdx k =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr]
        at hle ⊢
      exact (TReal.exposeKey me stateIdx k tr hle htr).1
    | exposeSpqr me stateIdx =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr]
        at hle ⊢
      exact (TReal.exposeSpqr me stateIdx tr hle htr).1
    | exposeSkipped skIdx =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr] at hle ⊢
      exact (TReal.exposeSkipped skIdx tr hle htr).1
    | compromiseIK p stateIdx =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability (p, stateIdx) tr] at hle ⊢
      exact (TReal.compromiseIK p stateIdx tr hle htr).1
    | compromiseSPK b stateIdx =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability (b, stateIdx) tr] at hle ⊢
      exact (TReal.compromiseSPK b stateIdx tr hle htr).1
    | compromisePQSPK b stateIdx =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, stateIdx) tr] at hle ⊢
      exact (TReal.compromisePQSPK b stateIdx tr hle htr).1
    | compromiseOPK b stateIdx =>
      unfold Step.next Step.toInput at hle ⊢
      rw [stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability (b, stateIdx) tr] at hle ⊢
      exact (TReal.compromiseOPK b stateIdx tr hle htr).1
    | _ => cases hleak

private theorem traceEntriesRealOK_matchesEventsAt {r : ProtocolSetup} {initIds : Option BundlePreKeyIds}
    {tr₀ : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hMe : MatchesEventsAt i r S g initIds tr₀ ss evs vis)
    (hwf : StepsWF ss tr₀)
    (hle : runSteps ss tr₀ ≤ T)
    (htr₀ : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) tr₀) :
    TraceEntriesRealOK (i := i) (S := S) (g := g) (T := T) (runSteps ss tr₀) := by
  induction hMe with
  | nil hinv =>
    exact traceEntriesRealOK_invisible _ hinv hwf hle htr₀
  | @run0 _ tr pre ss' _ _ _ hinv _ _ ih =>
    rw [runSteps_append] at hle ⊢
    obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_split_local pre ss' hwf
    have hle_pre : runSteps pre tr ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle
    exact ih hwf_ss hle (traceEntriesRealOK_invisible pre hinv hwf_pre hle_pre htr₀)
  | @run1 _ tr pre s ss' _ _ _ _ hinv hrm _ ih =>
    rw [runSteps_append] at hle ⊢
    obtain ⟨hwf_pre, _, _, hwf_ss⟩ := stepsWF_split_local pre (s :: ss') hwf
    have hle_next : s.next (runSteps pre tr) ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle
    have hle_pre : runSteps pre tr ≤ T :=
      DY.Trace.le_trans _ _ _ (step_le_next s _) hle_next
    have htr_pre := traceEntriesRealOK_invisible pre hinv hwf_pre hle_pre htr₀
    exact ih hwf_ss hle (traceEntriesRealOK_runMatches hrm hle_next htr_pre)
  | @env _ tr pre s ss' _ _ _ _ hinv hem _ ih =>
    rw [runSteps_append] at hle ⊢
    obtain ⟨hwf_pre, _, _, hwf_ss⟩ := stepsWF_split_local pre (s :: ss') hwf
    have hle_next : s.next (runSteps pre tr) ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle
    have hle_pre : runSteps pre tr ≤ T :=
      DY.Trace.le_trans _ _ _ (step_le_next s _) hle_next
    have htr_pre := traceEntriesRealOK_invisible pre hinv hwf_pre hle_pre htr₀
    exact ih hwf_ss hle (traceEntriesRealOK_envMatches hem hle_next htr_pre)

end Algebra

private theorem isRand_of_mem_newRandoms {tr₀ tr₁ : ExecTrace} {m : DY.Bytes} {n : Nat}
    (h : (m, n) ∈ DY.Libsignal.Composed.Refinement.newRandoms tr₀ tr₁) :
    ∃ ts, m = randTerm ts n := by
  obtain ⟨ts, _, hm⟩ := List.mem_filterMap.mp h
  rcases hat : (tr₁.at? ts : Option DY.Random.ExecEntryT) with _ | ⟨sz⟩
  · rw [hat] at hm; cases hm
  · rw [hat] at hm
    injection hm with hp
    injection hp with hm_eq hn_eq
    subst hm_eq hn_eq
    exact ⟨ts, rfl⟩

private theorem aliceDraws_kind_local (done : Option Nat) (xs : List DY.Bytes) {v : VisEntry}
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
    (hk : v.kind = .pt) {t : DY.Bytes} (ht : t ∈ v.terms) :
    ∃ ts sz, t = randTerm ts sz := by
  cases hnr : DY.Libsignal.Composed.Refinement.newRandoms tr₀ tr₁ with
  | nil => rw [hnr] at hv; cases hv
  | cons r0 _ =>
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
        | .aliceStart _ _ _ _ h => aliceVis tr₀ (s.next tr₀) h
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
      · exact absurd (hk.symm.trans
          (Symbolic.Proofs.Swarm.UA.XlateSteps.encSendEntry_kind hs)) (by decide)
    | messageEncryptAbort _ _ => exact encDraws_pt_isRand hv_own hk ht
    | aliceStart _ _ _ _ _ =>
      rcases List.mem_cons.mp hv_own with rfl | hd
      · cases hk
      · rw [aliceDraws_kind_local _ _ hd] at hk; cases hk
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
  · exact absurd (hk.symm.trans
      (Symbolic.Proofs.Swarm.UA.XlateSteps.exposures_kind hexp)) (by decide)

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

theorem prefixTerms_realRowOK
    {i : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent}
    (hwf : ProtocolSetupWF r)
    (hex : Explains i r S g ss vis evs₁)
    {t : DY.Bytes} (ht : t ∈ prefixTerms r (runTrace r ss) vis) :
    TermRealOK i S g (runTrace r ss) t := by
  let tr := runTrace r ss
  have hreach : tr.Reachable reachability :=
    runSteps_reachable ss hex.2.2.1.2.1 hex.2.2.1.2.2.1
  have hpqpk_len : (gamma i S g r.pqpkPubTerm).length = 1568 := by
    rw [hex.1.2.1 r.pqpkPubTerm (by simp)]
    exact hwf.2.2.2.2.1
  have htr₀ : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := tr) (setupTrace r) :=
    traceEntriesRealOK_setupTrace hwf.1 hpqpk_len
  have htr : TraceEntriesRealOK (i := i) (S := S) (g := g) (T := tr) tr :=
    traceEntriesRealOK_matchesEventsAt hex.2.2.2 hex.2.2.1.2.2.1 (DY.Trace.le_refl tr) htr₀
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
        exact traceEntriesRealOK_knows (DY.Trace.le_refl tr) htr
          (hwAttackerKnows_implies_attackerKnows_of_explains' hex hhw)
      · obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
        unfold storedStates DY.ExecTrace.getLocalStateAt at hls
        obtain ⟨idx, _, hidx⟩ := List.mem_filterMap.mp hls
        rcases hat : (tr.at? idx : Option StEntry) with _ | e
        · rw [hat] at hidx; cases hidx
        · rw [hat] at hidx
          injection hidx with he
          subst he
          exact memoOK_serialize_local_tr termRealOK_lit termRealOK_concat
            (traceEntriesRealOK_at?_st htr hat)
    · exact memoOK_storedSecrets_of_reachable termRealOK_lit termRealOK_concat
        termRealOK_rand hreach t hsec
  · unfold plaintextTerms at hpt
    obtain ⟨v, hv_filt, ht_v⟩ := List.mem_flatMap.mp hpt
    obtain ⟨hv_vis, hv_kind⟩ := List.mem_filter.mp hv_filt
    have hk : v.kind = .pt := beq_iff_eq.mp hv_kind
    obtain ⟨ts, sz, rfl⟩ := matchesEvents_pt_isRand hex.2.2.2 hv_vis hk ht_v
    exact termRealOK_rand ts sz

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK
