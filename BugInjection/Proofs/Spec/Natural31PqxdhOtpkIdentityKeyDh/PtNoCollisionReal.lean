/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
import Comparse.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.Comparse
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Sign
import DY.Misc.Fixpoint
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefixA
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanTrace
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.UA.HwKnows
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Real-Primitive Plaintext Non-Collision on `.send` for `natural-31-pqxdh-otpk-identity-key-dh-cli`

Proves `not_nextEventCollides_send_n31_real` under `CliSetupMatchesRealPinned n31Setup`:
on the single `.send` event `n31Ev1` (`input = "m1"`, length `2 < 8`) after `[.run n31Ev0]`,
every prefix memo entry `u` satisfying `assumedInjective u = true` and `¬ u.AttackerKnows tr`
either has output length `≥ 8` (`SymKemRowOK` + `Trunc8RowOK`) or reduces to a `Random` draw whose
length is `≥ 32` or is an infix of `n31C0CoinsFast` (which does not contain `[0x6d, 0x31]`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.PtNoCollisionReal

open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction slice)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut BundleHandles KeyKind PQXDHEvent PQXDHState agree aliceAgreement
   pqxdhIkm pqxdhKdf serializedIk zeroSalt pqxdhLabel)
open DY.Libsignal.TripleRatchet
  (TRState TREvent createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfRk)
open DY.Libsignal.Composed (ComposedEvent)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry Explains Ghost GhostAndSemMatchSetup HwAttackerKnows
   MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF RunMatches RunRejected
   Step StepsWF VisEntry aliceDraws aliceVis assumedInjective concretizeDh concretizeDhPk
   concretizeKdf concretizeKemEncap concretizeKemSS concretizeRandom concretizeSym gDh gDhPk
   gKemEncap gKemSS gRandom gSym0 gamma gamma' kyberKey node opaqueNode plaintextTerms
   prefixTerms principalTerms ptEntryAt randTerm received runSteps runTrace runWrapped
   setupPublic setupRandomsAt setupSecret setupTrace stepView storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli
  (NextEventCollides PrefixExplainingGhosts RealPrimsMatch)
open DY.Libsignal.Composed.Refinement.Cli.UA
  (hwAttackerKnows_implies_attackerKnows_of_explains')
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo
  (MemoOK memoOK_concat memoOK_dhPk memoOK_dhPk_elim memoOK_dh_pack memoOK_kdfExtract
   memoOK_kemPk memoOK_lit memoOK_spqrInit memoOK_x25519Key)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (memoOK_concat_elim memoOK_kemEncap_fst memoOK_kemEncap_snd memoOK_of_attackerKnows
   memoOK_sign memoOK_vk)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dh ms_pack_dhPk ms_pack_kdf ms_pack_kemEncap ms_pack_kemSS ms_pack_random ms_pack_sym)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
  (n31C0CoinsFast n31C1PtFast n31Ev0 n31Ev1 n31Setup n31Trace n31Trace_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8
  (Trunc8RowOK prefixTerms_trunc8OK)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixA
  (runSteps_append step_invisible_eq_network step_le_next stepsWF_append_right)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (append_len at?_mono setupTrace_eq_t4Opk t4_entry_facts)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Swarm.UA.XlateSteps
  (exposures_kind network_preCond run_bind_pure_snd stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (CEvEntry PQEvEntry PQStEntry RandAt StEntry TREntry gamma'_randTerm_32
   gamma_randTerm_of_ne_zero memo_entry_inv pack_of_view_eq_some)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (prefixTerms_termRandAt randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
  (le_length_aesCbcEncrypt length_hmacWith_32)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (t1 t2 t3 t4 t4Opk t3_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (NetE RndE StP genOneTimePrekeyTr genPQPrekeyTr genSignedPrekeyTr registerIdentityTr rnd)

/-! ## 1. `SymKemRowOK` Invariant on Setup `t4Opk`, `Step.network`, and `Step.aliceStart` -/

private def SymKemRowOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ t : DY.SymEnc.Enc.SubF DY.Bytes,
    x.1 = t.pack → x.1.AttackerKnows T ∨
      ((gamma i S g t.key).length = 32 ∧ 16 ≤ (gamma i S g t.iv).length)) ∧
  (∀ t : DY.PQKem.Encap.SubF DY.Bytes,
    x.1 = t.pack → x.1.AttackerKnows T ∨ (gamma i S g t.pk).length = 1568) ∧
  (∀ t : DY.PQKem.SharedSecret.SubF DY.Bytes,
    x.1 = t.pack → x.1.AttackerKnows T ∨ (gamma i S g t.pk).length = 1568)

private def TermSymKemOK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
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
    ⟨fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht) h1),
     fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht) h2),
     fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht) h3)⟩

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
    exact ⟨fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none ht),
           fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none ht),
           fun _ ht => False.elim (DY.BytesView.pack_ne_pack_of_proj_none ht)⟩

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

private theorem termSymKemOK_kemEncap_of_len1568 {pk e : DY.Bytes}
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : TermSymKemOK i S g T pk) (he : TermSymKemOK i S g T e) :
    TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).1 ∧
      TermSymKemOK i S g T (DY.PQKem.kemEncap pk e).2 := by
  constructor
  · refine memoOK_kemEncap_fst (fun x hx => ⟨fun _ ht => ?_, fun t ht => Or.inr ?_, fun _ ht => ?_⟩)
      hpk he
    · exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht))
    · have hx' : x.1 = ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack := hx
      have h := DY.BytesView.pack_inj.mp (hx'.symm.trans ht)
      subst h; exact hpk_len
    · exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht))
  · refine memoOK_kemEncap_snd (fun x hx => ⟨fun _ ht => ?_, fun _ ht => ?_, fun t ht => Or.inr ?_⟩)
      hpk he
    · exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht))
    · exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none (hx.symm.trans ht))
    · have hx' : x.1 = ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack := hx
      have h := DY.BytesView.pack_inj.mp (hx'.symm.trans ht)
      subst h; exact hpk_len

private theorem termSymKemOK_hmac {k m : DY.Bytes}
    (hk : TermSymKemOK i S g T k) (hm : TermSymKemOK i S g T m) :
    TermSymKemOK i S g T (hmac k m) :=
  termSymKemOK_kdfExtract hk hm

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

local instance termSymKemOK_compat :
    Comparse.BytesCompatiblePred (TermSymKemOK i S g T) where
  pred_empty := by simp only [Comparse.BytesLike.empty]; exact termSymKemOK_lit _
  pred_concat := by simp only [Comparse.BytesLike.concat]; intro _ _ h1 h2; exact termSymKemOK_concat h1 h2
  pred_split := by
    intro buf j hbuf
    simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf
      exact memoOK_concat_elim hbuf
  pred_fromByteArray := by intro b; simp only [Comparse.BytesLike.fromByteArray]; exact termSymKemOK_lit b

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

private def EventSymKem : TREvent → Prop
  | .SkippedKeyStored _ pk _ seed _ _ => TermSymKemOK i S g T seed ∧ TermSymKemOK i S g T pk
  | .ExposedMK _ seed _ _ => TermSymKemOK i S g T seed
  | .ExposedSpqr _ spqr _ => TermSymKemOK i S g T spqr
  | .Received _ _ _ _ m => TermSymKemOK i S g T m
  | _ => True

private def PQEventSymKem : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => TermSymKemOK i S g T ikPk ∧ TermSymKemOK i S g T vk
  | .BobDone _ _ _ _ _ _ _ ek _ _ => TermSymKemOK i S g T ek
  | _ => True

private def EntrySymKem (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TermSymKemOK i S g T e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e → StateSymKem (i := i) (S := S) (g := g) (T := T) e.st.state) ∧
  (∀ e : TREntry, TraceEntryHas.proj ent = some e → EventSymKem (i := i) (S := S) (g := g) (T := T) e.ev) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e →
    TermSymKemOK i S g T e.st.state.sk ∧
    (e.st.state.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk e.st.state.sk)).length = 1568)) ∧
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
    (fun x hak =>
      let hakT := DY.Bytes.AttackerKnows_le x.1 _ _ hle hak
      ⟨fun _ _ => Or.inl hakT, fun _ _ => Or.inl hakT, fun _ _ => Or.inl hakT⟩)
    (fun x hni =>
      ⟨(fun t ht => by
        have hinj : DY.Libsignal.Composed.Refinement.assumedInjective t.pack = true := by
          unfold DY.Libsignal.Composed.Refinement.assumedInjective; simp [DY.BytesView.view_pack]
        rw [← ht, hni] at hinj; cases hinj),
       (fun t ht => by
        have hinj : DY.Libsignal.Composed.Refinement.assumedInjective t.pack = true := by
          unfold DY.Libsignal.Composed.Refinement.assumedInjective; simp [DY.BytesView.view_pack]
        rw [← ht, hni] at hinj; cases hinj),
       (fun t ht => by
        have hinj : DY.Libsignal.Composed.Refinement.assumedInjective t.pack = true := by
          unfold DY.Libsignal.Composed.Refinement.assumedInjective; simp [DY.BytesView.view_pack]
        rw [← ht, hni] at hinj; cases hinj)⟩)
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
    TermSymKemOK i S g T e.st.state.sk ∧
      (e.st.state.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk e.st.state.sk)).length = 1568) := by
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
    ((x >>= f).run tr).1 = match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).1 | none => none := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val = match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · rcases (f a).run tr1.val with ⟨_, _⟩; rfl

private theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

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
  intro tr hle htr; rw [run_bind_snd] at hle ⊢; rw [run_bind_fst]; revert hle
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

private theorem TSymKem.traceLength :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) DY.Libsignal.TripleRatchet.traceLength := by
  intro tr _ htr; unfold DY.Libsignal.TripleRatchet.traceLength; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TSymKem.getEntry_net (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun e : Network.ExecEntryT => TermSymKemOK i S g T e.msg) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_net htr he⟩

private theorem TSymKem.getEntry_pqst (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun e : PQStEntry => TermSymKemOK i S g T e.st.state.sk ∧
        (e.st.state.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk e.st.state.sk)).length = 1568))
      (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_pqst htr he⟩

private theorem TSymKem.getEntry_pqev (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun e : PQEvEntry => PQEventSymKem (i := i) (S := S) (g := g) (T := T) e.ev) (DY.getEntry j) := by
  intro tr _ htr; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => traceEntriesSymKem_at?_pqev htr he⟩

private theorem TSymKem.receiveMessage (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (Network.receiveMessage j) := by
  rw [DY.Network.receiveMessage_eq_1]
  exact TSymKem.bind (TSymKem.getEntry_net j) fun _ he => TSymKem.pure he

private theorem TSymKem.receiveMessage_len1568 (j : Nat)
    (hlen : ∀ (tr : ExecTrace) (e : Network.ExecEntryT), tr ≤ T →
      (tr.at? j : Option Network.ExecEntryT) = some e → (gamma i S g e.msg).length = 1568) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun m => TermSymKemOK i S g T m ∧ (gamma i S g m).length = 1568)
      (Network.receiveMessage j) := by
  intro tr hle htr
  rw [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1] at hle ⊢
  erw [Traceful.run_bind, Traceful.run_mk] at hle ⊢
  dsimp only at hle ⊢
  rcases hat : (tr.at? j : Option Network.ExecEntryT) with _ | e
  · simp only [hat] at hle ⊢
    exact ⟨htr, fun _ h => by cases h⟩
  · simp only [hat, Traceful.run_pure] at hle ⊢
    exact ⟨htr, fun _ h => Option.some.inj h ▸ ⟨traceEntriesSymKem_at?_net htr hat, hlen tr e hle hat⟩⟩

private theorem TSymKem.getPQLocalState (p : Participant) (j : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (fun s : PQXDHState => TermSymKemOK i S g T s.sk ∧
        (s.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk s.sk)).length = 1568))
      (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1,
      DY.PersistentGlobalState.getGlobalState_eq_1]
  exact TSymKem.bind (TSymKem.bind (TSymKem.getEntry_pqst j) fun _ he =>
    TSymKem.pure (Q := fun ls : PersistentLocalState.LocalState PQXDHState =>
      TermSymKemOK i S g T ls.state.sk ∧
        (ls.state.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk ls.state.sk)).length = 1568)) he)
    fun _ hst => TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst

private theorem TSymKem.getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T)
      (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  TSymKem.bind (TSymKem.getPQLocalState p stateIdx) fun _ hst =>
    TSymKem.bind (TSymKem.guardP _) fun _ _ => TSymKem.pure hst.1

private theorem TSymKem.lookupIdentity (p : Participant) (regIdx : Nat) :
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

private theorem append_rnd_symKem {tr : ExecTrace} (n : Nat)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (RndE n)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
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

private theorem append_net_symKem {tr : ExecTrace} {msg : DY.Bytes}
    (hm : TermSymKemOK i S g T msg)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (NetE msg)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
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

private theorem append_pqst_symKem {tr : ExecTrace} (p : Participant) (s : PQXDHState)
    (hsk : TermSymKemOK i S g T s.sk)
    (hlen : s.kind = .pqPrekey → (gamma i S g (DY.PQKem.kemPk s.sk)).length = 1568)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (StP p s)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact ⟨hsk, hlen⟩),
     (fun _ h => by cases h)⟩ htr
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · let e : ExecTrace.Entry := TraceEntryHas.inj (⟨⟨p, s⟩⟩ : PQStEntry)
    have h1 := (((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal PQXDHState) tr e.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows
        (PersistentLocalState.State.baseAttackerKnowledge.internal PQXDHState) tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState PQXDHState) tr ⟨⟨p, s⟩⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem append_pqev_symKem {tr : ExecTrace} {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev)
    (htr : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (tr.append (⟨ev⟩ : PQEvEntry)) := by
  refine traceEntriesSymKem_append (fun b hb => ?_)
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

private theorem TSymKem.genRand (n : Nat) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (TermSymKemOK i S g T) (Random.genRand n) := by
  intro tr _ htr
  rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  refine ⟨append_rnd_symKem n htr, ?_⟩
  intro a ha; injection ha with ha; subst ha; exact termSymKemOK_rand i S g T tr.length n

private theorem TSymKem.sendMessage {msg : DY.Bytes} (hm : TermSymKemOK i S g T msg) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (Network.sendMessage msg) := by
  intro tr _ htr
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
      Traceful.run_mk]
  exact ⟨append_net_symKem hm htr, fun _ _ => trivial⟩

private theorem TSymKem.storeLocalState (p : Participant) {st : TRState}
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

private theorem TSymKem.logEvent {ev : TREvent}
    (hev : EventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  refine ⟨traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
     (fun e h => by rw [proj_inj] at h; injection h with h; subst h; exact hev),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr,
    fun _ _ => trivial⟩
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

private theorem TSymKem.logPQEvent {ev : PQXDHEvent}
    (hev : PQEventSymKem (i := i) (S := S) (g := g) (T := T) ev) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨append_pqev_symKem hev htr, fun _ _ => trivial⟩

private theorem TSymKem.logCEvent (ev : ComposedEvent) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  intro tr _ htr
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  refine ⟨traceEntriesSymKem_append (fun b hb => ?_)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩ htr,
    fun _ _ => trivial⟩
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2] at hb
  rcases hb with h0 | hb'
  · have h1 := (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr
      (TraceEntryHas.inj (⟨ev⟩ : CEvEntry) : ExecTrace.Entry) b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows ComposedEvent tr ⟨ev⟩ b)
    exact False.elim (Eq.mp h1 h0)
  · exact htr.1 b hb'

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
  obtain ⟨hct, hss⟩ := termSymKemOK_kemEncap_of_len1568 hpq_len hpqpk hent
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

private def AliceHandshakeSymKem (o : AliceHandshakeOut) : Prop :=
  TermSymKemOK i S g T o.ikA ∧ TermSymKemOK i S g T o.ikB ∧ TermSymKemOK i S g T o.spk ∧
  TermSymKemOK i S g T o.pqpk ∧ (∀ opk, o.opk = some opk → TermSymKemOK i S g T opk) ∧
  TermSymKemOK i S g T o.ek ∧ TermSymKemOK i S g T o.ct ∧
  TermSymKemOK i S g T o.keys.rk ∧ TermSymKemOK i S g T o.keys.ck ∧ TermSymKemOK i S g T o.keys.pqr

private theorem TSymKem.aliceHandshake (a b : Participant) (idStateIdx regIdxB : Nat)
    (h : BundleHandles)
    (hpq_len : ∀ (tr : ExecTrace) (e : Network.ExecEntryT), tr ≤ T →
      (tr.at? h.pqpk : Option Network.ExecEntryT) = some e → (gamma i S g e.msg).length = 1568) :
    TSymKem (i := i) (S := S) (g := g) (T := T)
      (AliceHandshakeSymKem (i := i) (S := S) (g := g) (T := T))
      (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  apply TSymKem.bind (TSymKem.getKey a idStateIdx .identity); intro ikA hikA
  apply TSymKem.bind (TSymKem.lookupIdentity b regIdxB); intro p hkv
  rcases p with ⟨ikB, _⟩; dsimp only
  apply TSymKem.bind (TSymKem.receiveMessage h.spk); intro spk hspk
  apply TSymKem.bind (TSymKem.receiveMessage h.spkSig); intro _ _
  apply TSymKem.bind (TSymKem.receiveMessage_len1568 h.pqpk hpq_len); intro pqpk ⟨hpqpk, hlen1568⟩
  apply TSymKem.bind (TSymKem.receiveMessage h.pqpkSig); intro _ _
  apply TSymKem.bind (TSymKem.guardP _); intro _ _
  apply TSymKem.bind (TSymKem.guardP _); intro _ _
  cases h.opk <;> dsimp only
  · apply TSymKem.bind (TSymKem.pure (Q := fun opk : Option DY.Bytes =>
        ∀ o, opk = some o → TermSymKemOK i S g T o) (fun _ hc => by cases hc)); intro opk hopk
    apply TSymKem.bind (TSymKem.genRand 32); intro ek hek
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    apply TSymKem.bind (TSymKem.genRand 32); intro entropy hent
    obtain ⟨hct, hrk, hck, hpqr⟩ :=
      termSymKemOK_aliceAgreement hlen1568 hikA hek hkv.1 hspk hpqpk hopk hent
    exact TSymKem.pure ⟨termSymKemOK_dhPk hikA, hkv.1, hspk, hpqpk, hopk, termSymKemOK_dhPk hek, hct, hrk, hck, hpqr⟩
  · apply TSymKem.bind (TSymKem.receiveMessage _); intro o ho
    apply TSymKem.bind (TSymKem.pure (Q := fun opk : Option DY.Bytes =>
        ∀ o', opk = some o' → TermSymKemOK i S g T o') (fun _ hc => Option.some.inj hc ▸ ho)); intro opk hopk
    apply TSymKem.bind (TSymKem.genRand 32); intro ek hek
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    apply TSymKem.bind (TSymKem.guardP _); intro _ _
    apply TSymKem.bind (TSymKem.genRand 32); intro entropy hent
    obtain ⟨hct, hrk, hck, hpqr⟩ :=
      termSymKemOK_aliceAgreement hlen1568 hikA hek hkv.1 hspk hpqpk hopk hent
    exact TSymKem.pure ⟨termSymKemOK_dhPk hikA, hkv.1, hspk, hpqpk, hopk, termSymKemOK_dhPk hek, hct, hrk, hck, hpqr⟩

private theorem TSymKem.aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (h : BundleHandles)
    (hpq_len : ∀ (tr : ExecTrace) (e : Network.ExecEntryT), tr ≤ T →
      (tr.at? h.pqpk : Option Network.ExecEntryT) = some e → (gamma i S g e.msg).length = 1568) :
    TSymKem (i := i) (S := S) (g := g) (T := T) (fun _ => True)
      (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine TSymKem.bind (TSymKem.aliceHandshake a b idStateIdx regIdxB h hpq_len) fun o ho =>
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

end Algebra

private theorem traceEntriesSymKem_t4Opk {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
    (hwf : ProtocolSetupWF r)
    (hCompat : GhostAndSemMatchSetup i r S g) :
    TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t4Opk := by
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
  have hnil : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) DY.Trace.nil :=
    traceEntriesSymKem_nil
  have h1 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t1 := by
    rw [ht1]; dsimp only [registerIdentityTr]
    have hr := termSymKemOK_rand i S g T (DY.Trace.nil : ExecTrace).length 32
    exact append_pqst_symKem "alice" _ hr (by intro h; cases h)
      (append_net_symKem (memoOK_vk hr)
        (append_net_symKem (termSymKemOK_dhPk hr)
          (append_pqev_symKem ⟨termSymKemOK_dhPk hr, memoOK_vk hr⟩
            (append_rnd_symKem 32 hnil))))
  have h2 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t2 := by
    rw [ht2]; dsimp only [registerIdentityTr]
    have hr := termSymKemOK_rand i S g T t1.length 32
    exact append_pqst_symKem "bob" _ hr (by intro h; cases h)
      (append_net_symKem (memoOK_vk hr)
        (append_net_symKem (termSymKemOK_dhPk hr)
          (append_pqev_symKem ⟨termSymKemOK_dhPk hr, memoOK_vk hr⟩
            (append_rnd_symKem 32 h1))))
  have hikB : TermSymKemOK i S g T (rnd 5 32) := termSymKemOK_rand i S g T 5 32
  have h3 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t3 := by
    rw [ht3]; dsimp only [genSignedPrekeyTr]
    have hspk := termSymKemOK_rand i S g T t2.length 32
    have hnc := termSymKemOK_rand i S g T (t2.length + 1) 64
    exact append_net_symKem
      (memoOK_sign hikB hnc (termSymKemOK_concat (termSymKemOK_lit _) (termSymKemOK_dhPk hspk)))
      (append_net_symKem (termSymKemOK_dhPk hspk)
        (append_pqst_symKem "bob" _ hspk (by intro h; cases h)
          (append_pqev_symKem trivial
            (append_rnd_symKem 64 (append_rnd_symKem 32 h2)))))
  have h4 : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) t4 := by
    rw [ht4]; dsimp only [genPQPrekeyTr]
    have hpqsk := termSymKemOK_rand i S g T t3.length 64
    have hnc := termSymKemOK_rand i S g T (t3.length + 1) 64
    have hpq_len : (gamma i S g (DY.PQKem.kemPk (rnd t3.length 64))).length = 1568 := by
      have hterm : DY.PQKem.kemPk (rnd t3.length 64) = setupPublic r 6 := by
        rw [t3_length, Symbolic.Swarm.CREF.b1_setupPublic_6 r hwf.1]; rfl
      have hpq_term : setupPublic r 6 = r.pqpkPubTerm := rfl
      rw [hterm, hpq_term, hCompat.2.1 r.pqpkPubTerm (by simp [ProtocolSetup.pqpkPubTerm])]
      exact hwf.2.2.2.2.1
    exact append_net_symKem
      (memoOK_sign hikB hnc (termSymKemOK_concat (termSymKemOK_lit _) (memoOK_kemPk hpqsk)))
      (append_net_symKem (memoOK_kemPk hpqsk)
        (append_pqst_symKem "bob" _ hpqsk (fun _ => hpq_len)
          (append_pqev_symKem trivial
            (append_rnd_symKem 64 (append_rnd_symKem 64 h3)))))
  dsimp only [t4Opk, genOneTimePrekeyTr]
  have hopk := termSymKemOK_rand i S g T t4.length 32
  exact append_net_symKem (termSymKemOK_dhPk hopk)
    (append_pqst_symKem "bob" _ hopk (by intro h; cases h)
      (append_pqev_symKem trivial (append_rnd_symKem 32 h4)))

private theorem aliceStart_pqpk_len1568 {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₀ T : ExecTrace} {a b : Participant} {idS regB : Nat} {bh : BundleHandles}
    {ev : RunEvent} {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hle₀ : tr₀ ≤ T)
    (hrm : RunMatches i r S g tr₀ (.aliceStart a b idS regB bh) ev v initIds) :
    ∀ (tr : ExecTrace) (e : Network.ExecEntryT), tr ≤ T →
      (tr.at? bh.pqpk : Option Network.ExecEntryT) = some e →
      (gamma i S g e.msg).length = 1568 := by
  obtain ⟨_, _, _, _, hok, _, hvis_eq, inp, drs, outs, hv_split, hbm_in, _, _, _, _⟩ := hrm
  have hnext_mv : (Step.aliceStart a b idS regB bh).next tr₀ =
      (DY.Libsignal.Composed.Refinement.Move.aliceStart a b idS regB bh 35).next tr₀ := by
    dsimp only [DY.Libsignal.Composed.Refinement.Move.next,
      DY.Libsignal.Composed.Refinement.Move.act, Step.next, Step.toInput]
    erw [stepIn_next]; exact (run_bind_pure_snd _ tr₀).symm
  obtain ⟨o0_ok, ho0_ok⟩ := Symbolic.Proofs.Swarm.UA.XlateSteps.aliceStart_ok_trOfOut hok
  have hlen_o0 : (Symbolic.Swarm.CREF.aliceStartTrOfOut tr₀ a b o0_ok).length = tr₀.length + 9 :=
    Symbolic.Swarm.CREF.length_aliceStartTrOfOut tr₀ a b o0_ok
  rcases Symbolic.Swarm.CREF.aliceStart_next_cases a b idS regB bh 35 tr₀ with
    h0 | h1 | ⟨ik_a, ik_b, vk_b, spk, spkSig, pqpk, pqpkSig, opk, honest,
      _, _, hspk, hspkSig, hpq, hpqSig, hopk, h3⟩
  · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
  · have := (append_len tr₀ (RndE 32)).symm.trans
      ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
  · let o_gen := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr₀ ik_a ik_b spk pqpk opk
    have htr'_ofOut : (Step.aliceStart a b idS regB bh).next tr₀ =
        Symbolic.Swarm.CREF.aliceStartTrOfOut tr₀ a b o_gen := hnext_mv.trans h3
    have hvis_full : v =
        { kind := .recv,
          terms := received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
          layout := .bundle, anchor := none } ::
        DY.Libsignal.Composed.Refinement.rngEntry (randTerm tr₀.length 32) ::
        (DY.Libsignal.Composed.Refinement.kyberCoinEntries (randTerm (tr₀.length + 1) 32) ++
          [{ DY.Libsignal.Composed.Refinement.rngEntry (randTerm (tr₀.length + 2) 32) with
             anchor := some (tr₀.length + 5) }]) := by
      rw [hvis_eq]; unfold stepView
      simp only [hok, ↓reduceIte, htr'_ofOut]
      rw [Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut, List.append_nil]
      exact Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.aliceVis_iniAliceStartTr
        tr₀ a b o_gen bh
    have hinp_eq : inp =
        { kind := .recv,
          terms := received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
          layout := .bundle, anchor := none } := by
      rcases outs with _ | ⟨_, _⟩
      · rw [List.append_nil] at hv_split
        exact List.head_eq_of_cons_eq (hv_split.symm.trans hvis_full)
      · rw [← List.cons_append] at hv_split
        exact List.head_eq_of_cons_eq (hv_split.symm.trans hvis_full)
    have hbundle : DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch
        i S g ev.input spk spkSig pqpk pqpkSig := by
      rw [hinp_eq] at hbm_in
      have hplm := hbm_in.2; dsimp only at hplm
      rcases hopk with ⟨hnone, _⟩ | ⟨opkIdx, u, hsome, _, hu⟩
      · have hrec4 : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
            [spk, spkSig, pqpk, pqpkSig] := by
          rw [hnone]
          change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] = _
          simp only [received, List.filterMap_cons, List.filterMap_nil,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspk,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspkSig,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpq,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpqSig]
        rw [hrec4] at hplm; exact hplm.1
      · have hrec5 : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
            [spk, spkSig, pqpk, pqpkSig, u] := by
          rw [hsome]
          change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig, opkIdx] = _
          simp only [received, List.filterMap_cons, List.filterMap_nil,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspk,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspkSig,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpq,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpqSig,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hu]
        rw [hrec5] at hplm; exact hplm.1
    have hpq_len1568 : (gamma i S g pqpk).length = 1568 := by
      obtain ⟨hb_len, _, _, hkpk, _⟩ := hbundle
      have hkpk_len : (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub ev.input).length = 1569 := by
        unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub slice
        have hbl : ev.input.length = 1813 := hb_len
        rw [List.length_take, List.length_drop, hbl]; decide
      have hlen_eq := (congrArg List.length hkpk).symm.trans hkpk_len
      simp only [kyberKey, List.length_cons] at hlen_eq
      omega
    intro tr e hle hat
    have hatT1 : (T.at? bh.pqpk : Option Network.ExecEntryT) = some ⟨pqpk⟩ :=
      at?_mono hle₀ hpq
    have hatT2 : (T.at? bh.pqpk : Option Network.ExecEntryT) = some e :=
      at?_mono hle hat
    rw [hatT1] at hatT2
    injection hatT2 with he_eq
    have hmsg_eq : e.msg = pqpk := congrArg Network.ExecEntryT.msg he_eq.symm
    rw [hmsg_eq]; exact hpq_len1568

private theorem traceEntriesSymKem_runSteps_invisible {i : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace} :
    ∀ (pre : List Step) {rest : List Step} {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      StepsWF (pre ++ rest) tr →
      runSteps pre tr ≤ T →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) tr →
      TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T) (runSteps pre tr)
  | [], _, _, _, _, _, htr => htr
  | s :: pre, rest, tr, hinv, hwf, hle, htr => by
    obtain ⟨msg, rfl⟩ := step_invisible_eq_network (hinv s List.mem_cons_self)
    obtain ⟨hpre, _, hwf'⟩ := hwf
    have hle_next : (Step.network msg).next tr ≤ T :=
      DY.Trace.le_trans _ _ _ (runSteps_le pre _) hle
    have hle₀ : tr ≤ T :=
      DY.Trace.le_trans _ _ _ (step_le_next (.network msg) tr) hle_next
    have hkn : msg.AttackerKnows tr :=
      (network_preCond msg tr) ▸ hpre
    have hnext : TraceEntriesSymKem (i := i) (S := S) (g := g) (T := T)
        ((Step.network msg).next tr) := by
      dsimp only [Step.next, Step.toInput]
      erw [stepIn_next]
      exact (TSymKem.sendMessage (traceEntriesSymKem_knows hle₀ htr hkn) tr hle_next htr).1
    exact traceEntriesSymKem_runSteps_invisible pre
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hwf' hle hnext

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

private theorem aliceStart_stepView_no_pt (a b : Participant) (idS regB : Nat) (bh : BundleHandles)
    (tr₀ : ExecTrace) (wrapped : Bool) {v : VisEntry}
    (hv : v ∈ stepView (.aliceStart a b idS regB bh) tr₀ wrapped) (hk : v.kind = .pt) : False := by
  unfold stepView at hv
  rcases List.mem_append.mp hv with hv_if | hexp
  · have hv_own : v ∈ aliceVis tr₀ ((Step.aliceStart a b idS regB bh).next tr₀) bh := by
      split at hv_if
      · exact hv_if
      · exact (List.mem_filter.mp hv_if).1
    rcases List.mem_cons.mp hv_own with rfl | hd
    · cases hk
    · rw [aliceDraws_kind _ _ hd] at hk; cases hk
  · exact absurd (hk.symm.trans (exposures_kind hexp)) (by decide)

private theorem prefixTerms_symKemOK_ev0
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned n31Setup iw r)
    (hex : Explains iw.1 r S g ss vis [.run n31Ev0])
    {t : DY.Bytes} (ht : t ∈ prefixTerms r (runTrace r ss) vis)
    {x : DY.Bytes × DY.Bytes × HwBytes} (hx : x ∈ (gamma' iw.1 S g t).memo) :
    SymKemRowOK iw.1 S g (runTrace r ss) x := by
  have halice : r.alice = "alice" := hfit.2.2.1
  have hbob : r.bob = "bob" := hfit.2.2.2
  have hopk : r.withOpk = true := hfit.1.1.2.1.1
  have hsetup : TraceEntriesSymKem (i := iw.1) (S := S) (g := g)
      (T := runTrace r ss) (setupTrace r) := by
    rw [setupTrace_eq_t4Opk halice hbob hopk]
    exact traceEntriesSymKem_t4Opk hfit.1.1.1 hex.1
  have hnr0 : ¬ RunRejected n31Ev0 := fun h => h [] rfl
  have hme := hex.2.2.2
  have hwf := hex.2.2.1.2.2.1
  have ⟨htr, hno_pt⟩ : TraceEntriesSymKem (i := iw.1) (S := S) (g := g)
      (T := runTrace r ss) (runTrace r ss) ∧ (∀ v ∈ vis, v.kind ≠ .pt) := by
    cases hme with
    | run0 _ hrej _ => exact False.elim (hnr0 hrej)
    | @run1 _ _ pre₀ s₀ post₀ _ _ v₀ vs₀ hinv₀ hrm₀ hme_nil =>
      cases hme_nil with
      | nil hinv₁ =>
        let T₀ := runTrace r (pre₀ ++ s₀ :: post₀)
        have hle_all : runSteps (pre₀ ++ s₀ :: post₀) (setupTrace r) ≤ T₀ :=
          DY.Trace.le_refl _
        rw [runSteps_append] at hle_all
        dsimp only [runSteps] at hle_all
        have hwf_s := stepsWF_append_right pre₀ hwf
        obtain ⟨_, _, hwf_post⟩ := hwf_s
        have hle_s : s₀.next (runSteps pre₀ (setupTrace r)) ≤ T₀ :=
          DY.Trace.le_trans _ _ _ (runSteps_le post₀ _) hle_all
        have hle_pre : runSteps pre₀ (setupTrace r) ≤ T₀ :=
          DY.Trace.le_trans _ _ _ (step_le_next s₀ _) hle_s
        have htr_pre := traceEntriesSymKem_runSteps_invisible pre₀ hinv₀ hwf hle_pre hsetup
        have hfits₀ := hrm₀.2.2.1
        have ⟨htr_s, hno_pt_v₀⟩ : TraceEntriesSymKem (i := iw.1) (S := S) (g := g)
            (T := T₀) (s₀.next (runSteps pre₀ (setupTrace r))) ∧
            (∀ v ∈ v₀, v.kind ≠ .pt) := by
          cases hs₀ : s₀ <;> rw [hs₀] at hfits₀ hrm₀ hle_s
          case aliceStart a b idS regB bh =>
            have hpq_len := aliceStart_pqpk_len1568 hle_pre hrm₀
            refine ⟨?_, fun v hv hk => ?_⟩
            · dsimp only [Step.next, Step.toInput] at hle_s ⊢
              erw [stepIn_next] at hle_s ⊢
              exact (TSymKem.aliceStart a b idS regB bh hpq_len
                (runSteps pre₀ (setupTrace r)) hle_s htr_pre).1
            · rw [hrm₀.2.2.2.2.2.2.1] at hv
              exact aliceStart_stepView_no_pt a b idS regB bh _ _ hv hk
          all_goals cases hfits₀
        have htr_end : TraceEntriesSymKem (i := iw.1) (S := S) (g := g)
            (T := T₀) T₀ := by
          change TraceEntriesSymKem (runSteps (pre₀ ++ s₀ :: post₀) (setupTrace r))
          rw [runSteps_append]
          dsimp only [runSteps]
          exact traceEntriesSymKem_runSteps_invisible post₀ hinv₁
            (show StepsWF (post₀ ++ []) _ by rw [List.append_nil]; exact hwf_post) hle_all htr_s
        refine ⟨htr_end, fun v hv => ?_⟩
        rw [List.append_nil] at hv
        exact hno_pt_v₀ v hv
  have ht_ok : TermSymKemOK iw.1 S g (runTrace r ss) t := by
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
      obtain ⟨v, hv_filt, _⟩ := List.mem_flatMap.mp hpt
      obtain ⟨hv_vis, hv_kind⟩ := List.mem_filter.mp hv_filt
      exact False.elim (hno_pt v hv_vis (beq_iff_eq.mp hv_kind))
  exact ht_ok x hx

/-! ## 2. `assumedInjective` Output Length Elimination & `not_nextEventCollides_send_n31_real` -/

private def hasInfix (needle : HwBytes) : HwBytes → Bool
  | [] => needle.isEmpty
  | x :: xs => needle.isPrefixOf (x :: xs) || hasInfix needle xs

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

private theorem n31_pt_not_infix_c0 : hasInfix n31C1PtFast n31C0CoinsFast = false := by
  decide +kernel

private theorem setupRandomsAt_size_ge_32 {r : ProtocolSetup} {p : Nat × Nat}
    (hNe : r.alice ≠ r.bob) (hp : p ∈ setupRandomsAt r) : 32 ≤ p.2 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk
      rcases hopk with rfl
      decide
    · cases hopk

private theorem nonRandom_assumedInjective_real
    (interp : ExternInterpretation)
    (hlaws : ExternCryptoLawsHold interp)
    (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u sh : DY.Bytes)
    (hinj : assumedInjective u = true)
    (hnot_known : ¬ u.AttackerKnows tr)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (htrunc8 : Trunc8RowOK tr (u, sh, gamma interp S g u))
    (hsymkem : SymKemRowOK interp S g tr (u, sh, gamma interp S g u))
    (hlen_pos : 0 < (gamma interp S g u).length)
    (hlen_lt8 : (gamma interp S g u).length < 8) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dhPk interp S g x]
      dsimp only [gDhPk, concretizeDhPk, node]
      exact hlaws.x25519_public_key_length _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dh interp S g x]
      dsimp only [gDh, concretizeDh, node]
      exact hlaws.x25519_agreement_length _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kdf interp S g x]
      exact length_hmacWith_32 (sha256CompressFunction interp) _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    rcases hsymkem.1 x rfl with hkn | ⟨hk32, hiv16⟩
    · exact absurd hkn hnot_known
    · have hiv16' : ((gamma interp S g x.iv).take 16).length = 16 := by
        rw [List.length_take]; omega
      have henc := hReal.2.1 (gamma interp S g x.msg) (gamma interp S g x.key)
        ((gamma interp S g x.iv).take 16) hk32 hiv16'
      have hg : 16 ≤ (gamma interp S g x.pack).length := by
        unfold gamma; rw [ms_pack_sym interp S g x]
        dsimp only [gSym0, concretizeSym, node]
        change 16 ≤ ((interp aesCbcEncryptSymbol
          [gamma interp S g x.msg, gamma interp S g x.key,
           (gamma interp S g x.iv).take 16]).getD []).length
        rw [henc, Option.getD_some]
        exact le_length_aesCbcEncrypt _ _ _ _
      omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    rcases htrunc8 x rfl with hkn | hge8
    · exact absurd hkn hnot_known
    · dsimp only at hge8; omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    rcases hsymkem.2.1 x rfl with hkn | hpk1568
    · exact absurd hkn hnot_known
    · unfold gamma at hlen_pos hlen_lt8
      rw [ms_pack_kemEncap interp S g x] at hlen_pos hlen_lt8
      dsimp only [gKemEncap, concretizeKemEncap] at hlen_pos hlen_lt8
      split at hlen_pos
      · rename_i h32
        let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' interp S g x.pk).bytes, hpk1568⟩
        let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' interp S g x.entropy).bytes, h32⟩
        have henc := hReal.2.2.2.2.2.1 pkV eV
        have henc_len : ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
            [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes]).getD []).length =
            1600 := by
          change ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).length = 1600
          rw [henc, Option.getD_some, List.length_append,
              List.Vector.toList_length, List.Vector.toList_length]
        simp only [h32, ↓reduceIte, node, List.length_take, henc_len] at hlen_lt8
        omega
      · dsimp only [opaqueNode] at hlen_pos
        cases hlen_pos
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    rcases hsymkem.2.2 x rfl with hkn | hpk1568
    · exact absurd hkn hnot_known
    · have he32 : (gamma' interp S g x.entropy).bytes.length = 32 := hss32 x rfl
      let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' interp S g x.pk).bytes, hpk1568⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' interp S g x.entropy).bytes, he32⟩
      have henc := hReal.2.2.2.2.2.1 pkV eV
      have henc_len : ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
          [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes]).getD []).length =
          1600 := by
        change ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).length = 1600
        rw [henc, Option.getD_some, List.length_append,
            List.Vector.toList_length, List.Vector.toList_length]
      have hg : (gamma interp S g x.pack).length = 32 := by
        unfold gamma; rw [ms_pack_kemSS interp S g x]
        dsimp only [gKemSS, concretizeKemSS]
        simp only [he32, ↓reduceIte, node, List.length_drop, henc_len]
      omega

/-- Refutes `NextEventCollides` on any `.send` event in `n31Trace` under
`CliSetupMatchesRealPinned n31Setup`. -/
public theorem not_nextEventCollides_send_n31_real
    (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : CliSetupMatchesRealPinned n31Setup iw r)
    (hsplit : n31Trace = evs₁ ++ .run ev :: evs₂)
    (hex : Explains iw.1 r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides iw.1 r S g ss vis evs₁ ev := by
  rw [n31Trace_eq] at hsplit
  obtain ⟨peer, hcmd⟩ := hsend
  have ⟨hevs₁, hev⟩ : evs₁ = [.run n31Ev0] ∧ ev = n31Ev1 := by
    rcases evs₁ with _ | ⟨e0, _ | ⟨e1, rest⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsplit
      rcases hsplit with ⟨rfl, _⟩; nomatch hcmd
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsplit
      exact ⟨congrArg (· :: []) hsplit.1.symm, hsplit.2.1.symm⟩
    · have hlen := congrArg List.length hsplit
      simp at hlen
  subst hevs₁ hev
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  have hlaws : ExternCryptoLawsHold iw.1 := hfit.1.2.1.1
  have hReal : RealPrimsMatch iw.1 := hfit.1.2.2
  have hlen_pos : 0 < n31Ev1.input.length := by decide
  have hlen_lt8 : n31Ev1.input.length < 8 := by decide
  have hno_infix : ∀ rEv, .run rEv ∈ ([.run n31Ev0] : List CliEvent) →
      ¬ (n31Ev1.input <:+: rEv.coins) := by
    intro rEv hrEv hinf
    injection (List.mem_singleton.mp hrEv) with hrEv_eq
    subst hrEv_eq
    have htrue : hasInfix n31C1PtFast n31C0CoinsFast = true := hasInfix_of_isInfix hinf
    exact Bool.noConfusion (htrue.symm.trans n31_pt_not_infix_c0)
  unfold NextEventCollides
  rw [hcmd]
  rintro ⟨heme, hghosts⟩
  let tr := runTrace r ss
  have hgpt : gamma iw.1 S g (randTerm tr.length 32) = n31Ev1.input := by
    unfold BytesMatchEntry ptEntryAt at heme
    dsimp only [List.map] at heme
    exact List.head_eq_of_cons_eq heme.2
  have hg_mem : g ∈ PrefixExplainingGhosts iw.1 r S g ss [.run n31Ev0] :=
    ⟨rfl, vis, hex⟩
  have hmcol := hghosts g hg_mem
  unfold MemoCollisionOn ptEntryAt at hmcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmcol
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hsh_ne, _, hx₁_pts_imp, _, hbytes_eq⟩ := hmcol
  have ⟨hmemo_pt, hgam_pt_σ⟩ := gamma'_randTerm_32 iw.1 S g tr.length
  rw [hmemo_pt] at hx₁_new
  rcases List.mem_singleton.mp hx₁_new with rfl
  have hx₁_in_pts :
      randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hx₂_not_pts, hx₂_inj, hx₂_not_known⟩ := hx₁_pts_imp hx₁_in_pts
  have hb_sigma : g.σ tr.length 32 = n31Ev1.input := hgam_pt_σ.symm.trans hgpt
  have hx₂_bytes : x₂.2.2 = n31Ev1.input := hbytes_eq.symm.trans hb_sigma
  have hx₂_in_pre :
      x₂ ∈ (prefixTerms r tr vis).flatMap (fun t => (gamma' iw.1 S g t).memo) := by
    rcases List.mem_append.mp hx₂_terms with hpre | hnew
    · exact hpre
    · rw [hmemo_pt] at hnew
      rcases List.mem_singleton.mp hnew with rfl
      exact absurd rfl hsh_ne
  obtain ⟨t₀, ht₀, hx₂_memo⟩ := List.mem_flatMap.mp hx₂_in_pre
  rcases x₂ with ⟨u, sh, v⟩
  dsimp only at hx₂_not_pts hx₂_inj hx₂_not_known hx₂_bytes
  cases hx₂_bytes
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv iw.1 S g t₀ u sh n31Ev1.input hx₂_memo
  have htrunc_row : Trunc8RowOK tr (u, sh, gamma iw.1 S g u) := by
    rw [← hgam_u]
    exact prefixTerms_trunc8OK hex ht₀ (u, sh, n31Ev1.input) hx₂_memo
  have hsymkem_row : SymKemRowOK iw.1 S g tr (u, sh, gamma iw.1 S g u) := by
    rw [← hgam_u]
    exact prefixTerms_symKemOK_ev0 hfit hex ht₀ hx₂_memo
  have hlen_u_pos : 0 < (gamma iw.1 S g u).length := hgam_u ▸ hlen_pos
  have hlen_u_lt8 : (gamma iw.1 S g u).length < 8 := hgam_u ▸ hlen_lt8
  obtain ⟨rnd_u, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_real iw.1 hlaws hReal S g tr u sh
      hx₂_inj hx₂_not_known hss32 htrunc_row hsymkem_row hlen_u_pos hlen_u_lt8
  have hpack_u : u = rnd_u.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero iw.1 S g rnd_u hsz_ne
  have hb_eq_σ : n31Ev1.input = g.σ rnd_u.timestamp rnd_u.size := by
    rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd_u.timestamp rnd_u.size := hpack_u.trans hrnd_eq
  have hNe : r.alice ≠ r.bob := hwf.1
  have hrnd : RandAt tr rnd_u.timestamp rnd_u.size :=
    prefixTerms_termRandAt hex ht₀ u sh n31Ev1.input rnd_u hx₂_memo hview
  by_cases hsetup : rnd_u.timestamp < (setupTrace r).length
  · have hrnd_s : RandAt (setupTrace r) rnd_u.timestamp rnd_u.size :=
      randAt_of_le_of_lt (runSteps_le ss _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe hrnd_s
    have hfresh_eq : g.σ rnd_u.timestamp rnd_u.size = r.fresh rnd_u.timestamp rnd_u.size :=
      hex.1.1 (rnd_u.timestamp, rnd_u.size) hsetup_mem
    have hfresh_b : n31Ev1.input = r.fresh rnd_u.timestamp rnd_u.size :=
      hb_eq_σ.trans hfresh_eq
    have hfresh_len : (r.fresh rnd_u.timestamp rnd_u.size).length = rnd_u.size :=
      hwf.2.1 (rnd_u.timestamp, rnd_u.size) hsetup_mem
    have hge32 : 32 ≤ rnd_u.size := setupRandomsAt_size_ge_32 hNe hsetup_mem
    have hlen_eq : n31Ev1.input.length = rnd_u.size := by
      rw [hfresh_b, hfresh_len]
    omega
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 : (g.σ rnd_u.timestamp rnd_u.size).length = rnd_u.size :=
        hex.2.1.1 v_rng hv_mem hv_kind rnd_u.timestamp rnd_u.size hsz_ne hv_term
      have hlen_eq : n31Ev1.input.length = rnd_u.size := by
        rw [hb_eq_σ, hlen32]
      omega
    · unfold BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      dsimp only [List.map] at hbme
      have hp_eq : gamma iw.1 S g (randTerm rnd_u.timestamp rnd_u.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      have hb_eq_p : n31Ev1.input = p := by
        rw [hgam_u, hu_eq_rand, hp_eq]
      exact hno_infix rEv hrEv_mem (hb_eq_p ▸ hp_infix)

end Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.PtNoCollisionReal
