/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase

/-!
# Direct Keygen Send-Collision Refutation & Non-Valid-Recv `SpecHalf` Lift (Blocks 2–3)

Proves:
1. `not_memoCollisionOnKeygen_send_lt32_of_noPriorSendRecv` and
   `not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv`: for any `keygen`-bootstrapped prefix
   `evs₁Kg` with no prior exit-0 `.send` or exit-0 `.recv` event, every attacker-unknown
   `assumedInjectiveKg` memo entry in `prefixTermsKeygen` has byte length `≥ 32`, directly refuting
   `NextEventCollidesKeygen` for any `.send` event whose plaintext has length `< 32` (zero legacy
   send-collision proof required!).
2. `checkCollisionFreeTraceKg` and `not_collisionAfterExplainedPrefixKeygen_of_check`: computable
   checker refuting `CollisionAfterExplainedPrefixKeygen` for all traces containing only `.init`,
   `.clear`, `.env`, rejected `.recv`, non-v4 `.recv`, and pre-send/recv `.send` (`len < 32`)
   events (`AddrKeyLeak`, `UnackPrekeyOmitted`, `PqxdhKemSsOmitted`, `Exit1EagerSessionCommit`,
   `PrekeyStartV3Accept`, `Nat08`, etc.).
3. `specHalfKeygen_of_legacy_noValidRecv`: turnkey lift from legacy
   `cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0` to
   `(cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg` whenever
   `KeygenCompatLegacy`, `checkEventsCompat`, and `checkCollisionFreeTraceKg` hold.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH
  (BundleHandles PQXDHState PQXDHEvent agree aliceHandshake encodeEC encodeKEM pqxdhIkm pqxdhKdf
   pqxdhLabel serializedIk)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol parsePreKeyWire preKeyBundleByteLength)
open DY.Libsignal.TripleRatchet
  (KeyComponent TREvent TRState createChain hkdfBlock1 hkdfBlock2 hmac initAliceState kdfRk lit
   litByte)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent aliceStart)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics ProtocolSetup Step StepsWF VisEntry VisEventKind
   aliceDraws aliceVis concretizeAll concretizeConcat concretizeDh concretizeDhPk
   concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemRej concretizeKemSS
   concretizeLit concretizeRandom concretizeSign concretizeSpqrChainKey concretizeSpqrInit
   concretizeSpqrRecvKey concretizeSpqrRecvState concretizeSpqrSendKey concretizeSpqrSendMsg
   concretizeSpqrSendState concretizeSym concretizeTrWire concretizeTrunc concretizeVariant
   concretizeVk exposures gamma gamma' kyberKey lastSent newIndices newRandoms node opaqueNode
   randTerm received rngEntry runSteps spqrKeyNode stepIn stepView)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg CollisionAfterExplainedPrefixKeygen
   ExplainsKeygen ExternContractsHoldKeygen GhostAndSemMatchKeygenSetup GhostWFKeygen
   KeygenBoot KeygenSetup KeygenSetupWF MatchesEventsAtKeygen MemoCollisionOnKeygen
   NextEventCollidesKeygen RealPrimsMatchKg RunMatchesKeygen assumedInjectiveKg
   invertEntryKg kyberCoinEntropyKg plaintextTermsKg prefixTermsKeygen principalTermsKeygen
   ptEntryAtKg realCliHooksKg realOpaqueSem runTraceN setupRandomsAtN setupTraceN
   storedSecretsKg storedStatesN)
open Symbolic.BugInjection
  (KeygenFitsPinned KeygenWitnessRec PQXDHSpqrSetup cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (NetAt.baseAttackerKnows at?_append_cases at?_append_eq at?_append_of_lt
   baseAttackerKnows_append_cEv baseAttackerKnows_append_ev baseAttackerKnows_append_net
   baseAttackerKnows_append_rnd baseAttackerKnows_append_st baseAttackerKnows_append_trEv
   baseAttackerKnows_append_trSt kemPkInvert_eq_some)
open Symbolic.Swarm.CREF.TR
  (EvE NetE RndE StE length_hmacWith setupTr1 setupTr2 setupTr3 setupTr4 setupTr5)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_append runSteps_le step_le_next)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy appendGenPq appendGenSpk checkEventsCompat checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen keygenCompatLegacy_of_check realSpqrMatch_bridgeSem
   setupRandomsAtN_eq setupTr4_length setupTr5_length setupTraceNExplicit setupTraceN_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (rec_eq_concretizeAll)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg (composed_attackerKnows_ind)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (assumedInjectiveKg_concat assumedInjectiveKg_kemRej assumedInjectiveKg_lit
   assumedInjectiveKg_trWire assumedInjectiveKg_var not_nextEventCollidesKeygen_init
   not_nextEventCollidesKeygen_keygen not_nextEventCollidesKeygen_recv_nonV4
   not_nextEventCollidesKeygen_recv_rejected serialize_localTR_memo_fields serialize_pqxdh_memo_elim
   trStateFields)

/-! ## 1. `MemoGe32` Invariant on Keygen Traces -/

section MemoGe32Sec
unseal DY.Bytes

private def MemoGe32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (u : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g u).memo, assumedInjectiveKg x.1 = true →
    ¬ x.1.AttackerKnows tr → 32 ≤ x.2.2.length

private def TrMemoGe32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (trN tr_k : ExecTrace) : Prop :=
  (∀ m, tr_k.BaseAttackerKnows m → MemoGe32 interp S g trN m) ∧
  (∀ i ls, tr_k.getLocalStateAt TRState i = some ls →
    ∀ f ∈ trStateFields ls.state, MemoGe32 interp S g trN f) ∧
  (∀ i ls, tr_k.getLocalStateAt PQXDHState i = some ls → MemoGe32 interp S g trN ls.state.sk) ∧
  (∀ i s pk n seed rIdx srcIdx,
    tr_k.getEventAt TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
    MemoGe32 interp S g trN seed) ∧
  (∀ i p ikPk vk hon,
    tr_k.getEventAt PQXDHEvent i = some (.IdentityRegistered p ikPk vk hon) →
    MemoGe32 interp S g trN ikPk)

private theorem trMemoGe32_getMessageSentAt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr_k : ExecTrace}
    (h : TrMemoGe32 interp S g trN tr_k) {i : Nat} {m : DY.Bytes}
    (hm : tr_k.getMessageSentAt i = some m) :
    MemoGe32 interp S g trN m := by
  rw [DY.Trace.getMessageSentAt_eq_1] at hm
  cases hat : (tr_k.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at hm; cases hm
  | some e =>
    rw [hat] at hm; injection hm with hm; subst hm
    exact h.1 e.msg (NetAt.baseAttackerKnows hat)

private theorem gamma'_randTerm_nz_sl (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (hn : n ≠ 0) :
    gamma' interp S g (randTerm ts n) =
      { bytes := g.σ ts n, shape := randTerm ts n,
        memo := [(randTerm ts n, randTerm ts n, g.σ ts n)] } := by
  unfold gamma'
  change ({ timestamp := ts, size := n } : DY.Random.Random DY.Bytes).pack.rec (concretizeAll interp S g) = _
  rw [rec_eq_concretizeAll (concretizeRandom g)]
  simp only [concretizeRandom, hn, ↓reduceIte, node, List.flatMap_nil]
  rfl

private theorem memoGe32_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {ts sz : Nat}
    (hlen : sz ≠ 0 → 32 ≤ (g.σ ts sz).length) :
    MemoGe32 interp S g trN (randTerm ts sz) := by
  intro x hx _ _
  by_cases hsz : sz = 0
  · subst hsz
    unfold gamma' at hx
    change x ∈ (({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeRandom g)] at hx
    simp [concretizeRandom] at hx
  · rw [gamma'_randTerm_nz_sl interp S g ts sz hsz] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hlen hsz

private theorem memoGe32_lit (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (trN : ExecTrace) (bs : ByteArray) :
    MemoGe32 interp S g trN (DY.Literal.literalToBytes bs) := by
  intro x hx hinj _
  unfold gamma' at hx
  change x ∈ (({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll concretizeLit] at hx
  simp only [concretizeLit, node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  dsimp only at hinj
  rw [assumedInjectiveKg_lit] at hinj
  cases hinj

private theorem memoGe32_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {l r : DY.Bytes}
    (hl : MemoGe32 interp S g trN l) (hr : MemoGe32 interp S g trN r) :
    MemoGe32 interp S g trN (DY.Concat.concat l r) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll concretizeConcat] at hx
  simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxl | hxr
  · dsimp only at hinj
    have hfalse := assumedInjectiveKg_concat l r
    change assumedInjectiveKg ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack = false at hfalse
    rw [hfalse] at hinj; cases hinj
  · exact hl x hxl hinj hnk
  · exact hr x hxr hinj hnk

private theorem memoGe32_of_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {l r : DY.Bytes}
    (h : MemoGe32 interp S g trN (DY.Concat.concat l r)) :
    MemoGe32 interp S g trN l ∧ MemoGe32 interp S g trN r := by
  refine ⟨fun x hx hinj hnk => h x ?_ hinj hnk, fun x hx hinj hnk => h x ?_ hinj hnk⟩
  · unfold gamma'
    change x ∈ (({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo
    rw [rec_eq_concretizeAll concretizeConcat]
    simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl hx)
  · unfold gamma'
    change x ∈ (({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo
    rw [rec_eq_concretizeAll concretizeConcat]
    simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr hx)

private theorem memoGe32_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp) (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN (DY.DiffieHellman.dhPk sk) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeDhPk interp)] at hx
  simp only [concretizeDhPk, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons] at hx
  rcases hx with rfl | hxsk
  · change 32 ≤ ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol [_]).getD []).length
    rw [hc.1.x25519_public_key_length]
  · exact hsk x hxsk hinj hnk

private theorem memoGe32_of_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk : DY.Bytes}
    (h : MemoGe32 interp S g trN (DY.DiffieHellman.dhPk sk)) :
    MemoGe32 interp S g trN sk := by
  intro x hx hinj hnk
  apply h x _ hinj hnk
  unfold gamma'
  change x ∈ (({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo
  rw [rec_eq_concretizeAll (concretizeDhPk interp)]
  simp only [concretizeDhPk, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons]
  exact Or.inr hx

private theorem memoGe32_dh_pack {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {pk sk : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hpk : MemoGe32 interp S g trN pk) (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN ({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  intro x hx hinj hnk
  unfold gamma' at hx
  rw [rec_eq_concretizeAll (concretizeDh interp)] at hx
  simp only [concretizeDh, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxpk | hxsk
  · change 32 ≤ ((interp DY.Libsignal.Refinement.x25519AgreementSymbol [_, _]).getD []).length
    rw [hc.1.x25519_agreement_length]
  · exact hpk x hxpk hinj hnk
  · exact hsk x hxsk hinj hnk

private theorem memoGe32_dh {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {pk sk : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hpk : MemoGe32 interp S g trN pk) (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN (DY.DiffieHellman.dh pk sk) := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq
    rw [heq] at hv; simp only at hv; subst hv
    have hsk2 := memoGe32_of_dhPk hpk
    split
    · exact memoGe32_dh_pack hc hpk hsk
    · exact memoGe32_dh_pack hc (memoGe32_dhPk hc hsk) hsk2
  · exact memoGe32_dh_pack hc hpk hsk

private theorem memoGe32_kdfExtract {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {salt ikm : DY.Bytes}
    (hs : MemoGe32 interp S g trN salt) (hi : MemoGe32 interp S g trN ikm) :
    MemoGe32 interp S g trN (DY.KdfExtract.kdfExtract salt ikm) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ salt := salt, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeKdf interp)] at hx
  simp only [concretizeKdf, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxs | hxi
  · dsimp only
    rw [length_hmacWith]
  · exact hs x hxs hinj hnk
  · exact hi x hxi hinj hnk

private theorem memoGe32_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk : DY.Bytes}
    (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN (DY.PQKem.kemPk sk) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeKemPk S)] at hx
  simp only [concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact hsk x hx hinj hnk

private theorem memoGe32_of_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk : DY.Bytes}
    (h : MemoGe32 interp S g trN (DY.PQKem.kemPk sk)) :
    MemoGe32 interp S g trN sk := by
  intro x hx hinj hnk
  apply h x _ hinj hnk
  unfold gamma'
  change x ∈ (({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo
  rw [rec_eq_concretizeAll (concretizeKemPk S)]
  simp only [concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hx

private theorem memoGe32_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {pk e : DY.Bytes}
    (hreal : RealPrimsMatchKg interp)
    (hpk_len : (gamma interp S g pk).length = 1568)
    (hpk : MemoGe32 interp S g trN pk) (he : MemoGe32 interp S g trN e) :
    MemoGe32 interp S g trN (DY.PQKem.kemEncap pk e).1 ∧
    MemoGe32 interp S g trN (DY.PQKem.kemEncap pk e).2 := by
  constructor
  · intro x hx hinj hnk
    unfold gamma' at hx
    change x ∈ (({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeKemEncap interp)] at hx
    dsimp only [concretizeKemEncap] at hx
    split_ifs at hx with helen
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hxpk | hxe
      · let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll interp S g)).bytes, hpk_len⟩
        let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll interp S g)).bytes, helen⟩
        have h1 : (realCliHooksKg.Q.encaps pkV eV).1.toList.length = 1568 := (realCliHooksKg.Q.encaps pkV eV).1.2
        have h2 : (realCliHooksKg.Q.encaps pkV eV).2.toList.length = 32 := (realCliHooksKg.Q.encaps pkV eV).2.2
        change 32 ≤ (((interp kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).take 1568).length
        rw [hreal.2.2.2.2.2.1 pkV eV, Option.getD_some, List.length_take, List.length_append, h1, h2]
        omega
      · exact hpk x hxpk hinj hnk
      · exact he x hxe hinj hnk
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hx
      exact hx.elim (fun h => hpk x h hinj hnk) (fun h => he x h hinj hnk)
  · intro x hx hinj hnk
    unfold gamma' at hx
    change x ∈ (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeKemSS interp S)] at hx
    dsimp only [concretizeKemSS] at hx
    split_ifs at hx with helen
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hxpk | hxe
      · let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll interp S g)).bytes, hpk_len⟩
        let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll interp S g)).bytes, helen⟩
        have h1 : (realCliHooksKg.Q.encaps pkV eV).1.toList.length = 1568 := (realCliHooksKg.Q.encaps pkV eV).1.2
        have h2 : (realCliHooksKg.Q.encaps pkV eV).2.toList.length = 32 := (realCliHooksKg.Q.encaps pkV eV).2.2
        change 32 ≤ (((interp kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).drop 1568).length
        rw [hreal.2.2.2.2.2.1 pkV eV, Option.getD_some, List.length_drop, List.length_append, h1, h2]
      · exact hpk x hxpk hinj hnk
      · exact he x hxe hinj hnk
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hx
      exact hx.elim (fun h => hpk x h hinj hnk) (fun h => he x h hinj hnk)

private theorem memoGe32_kemRej {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk ct : DY.Bytes}
    (hsk : MemoGe32 interp S g trN sk) (hct : MemoGe32 interp S g trN ct) :
    MemoGe32 interp S g trN (DY.PQKem.kemRejKey sk ct) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeKemRej S)] at hx
  simp only [concretizeKemRej, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxs | hxc
  · dsimp only at hinj; rw [assumedInjectiveKg_kemRej] at hinj; cases hinj
  · exact hsk x hxs hinj hnk
  · exact hct x hxc hinj hnk

private theorem memoGe32_vk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk : DY.Bytes}
    (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN (DY.Signature.vk sk) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ sk := sk } : DY.Signature.Vk.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeVk S)] at hx
  simp only [concretizeVk, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact hsk x hx hinj hnk

private theorem memoGe32_sign {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {sk nonce msg : DY.Bytes}
    (hsk : MemoGe32 interp S g trN sk) (hn : MemoGe32 interp S g trN nonce)
    (hm : MemoGe32 interp S g trN msg) :
    MemoGe32 interp S g trN (DY.Signature.sign sk nonce msg) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ sk := sk, nonce := nonce, msg := msg } : DY.Signature.Sign.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeSign S)] at hx
  simp only [concretizeSign, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hx
  rcases hx with h1 | h2 | h3
  · exact hsk x h1 hinj hnk
  · exact hn x h2 hinj hnk
  · exact hm x h3 hinj hnk

private theorem memoGe32_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {a p : DY.Bytes}
    (ha : MemoGe32 interp S g trN a) (hp : MemoGe32 interp S g trN p) :
    MemoGe32 interp S g trN (DY.Spqr.spqrInit a p) := by
  intro x hx hinj hnk
  unfold gamma' at hx
  change x ∈ (({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes).pack.rec
    (concretizeAll interp S g)).memo at hx
  rw [rec_eq_concretizeAll (concretizeSpqrInit S)] at hx
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hx
  exact hx.elim (fun h => ha x h hinj hnk) (fun h => hp x h hinj hnk)

private theorem memoGe32_normalizeX25519Key {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {k : DY.Bytes}
    (hk : MemoGe32 interp S g trN k) :
    MemoGe32 interp S g trN (DY.X25519.normalizeX25519Key k) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : k.view? DY.X25519.Variant.SubF with
  | none => exact hk
  | some v =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF k
    rw [hv] at hp; dsimp only at hp; rw [← hp] at hk
    intro x hx hinj hnk
    apply hk x _ hinj hnk
    unfold gamma'
    rw [rec_eq_concretizeAll (concretizeVariant interp)]
    simp only [concretizeVariant, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons]
    exact Or.inr hx

private theorem memoGe32_agree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {pk sk : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hpk : MemoGe32 interp S g trN pk) (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN (agree pk sk) :=
  memoGe32_dh hc (memoGe32_normalizeX25519Key hpk) hsk

private theorem memoGe32_encodeEC {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {pk : DY.Bytes}
    (hpk : MemoGe32 interp S g trN pk) :
    MemoGe32 interp S g trN (encodeEC pk) := by
  unfold encodeEC; exact memoGe32_concat (memoGe32_lit interp S g trN _) hpk

private theorem memoGe32_encodeKEM {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {pk : DY.Bytes}
    (hpk : MemoGe32 interp S g trN pk) :
    MemoGe32 interp S g trN (encodeKEM pk) := by
  unfold encodeKEM; exact memoGe32_concat (memoGe32_lit interp S g trN _) hpk

private theorem memoGe32_serializedIk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {ik : DY.Bytes}
    (hik : MemoGe32 interp S g trN ik) :
    MemoGe32 interp S g trN (serializedIk ik) := by
  unfold serializedIk; exact memoGe32_encodeEC hik

private theorem memoGe32_hkdfBlock1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {prk info : DY.Bytes}
    (hprk : MemoGe32 interp S g trN prk) (hinfo : MemoGe32 interp S g trN info) :
    MemoGe32 interp S g trN (hkdfBlock1 prk info) := by
  unfold hkdfBlock1 hmac litByte
  exact memoGe32_kdfExtract hprk (memoGe32_concat hinfo (memoGe32_lit interp S g trN _))

private theorem memoGe32_hkdfBlock2 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {prk info : DY.Bytes}
    (hprk : MemoGe32 interp S g trN prk) (hinfo : MemoGe32 interp S g trN info) :
    MemoGe32 interp S g trN (hkdfBlock2 prk info) := by
  unfold hkdfBlock2 hmac litByte
  exact memoGe32_kdfExtract hprk
    (memoGe32_concat (memoGe32_hkdfBlock1 hprk hinfo)
      (memoGe32_concat hinfo (memoGe32_lit interp S g trN _)))

private theorem memoGe32_hkdfBlock3 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {prk info : DY.Bytes}
    (hprk : MemoGe32 interp S g trN prk) (hinfo : MemoGe32 interp S g trN info) :
    MemoGe32 interp S g trN (DY.Libsignal.TripleRatchet.hkdfBlock3 prk info) := by
  unfold DY.Libsignal.TripleRatchet.hkdfBlock3 hmac litByte
  exact memoGe32_kdfExtract hprk
    (memoGe32_concat (memoGe32_hkdfBlock2 hprk hinfo)
      (memoGe32_concat hinfo (memoGe32_lit interp S g trN _)))

private theorem memoGe32_pqxdhIkm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : MemoGe32 interp S g trN dh1) (h2 : MemoGe32 interp S g trN dh2)
    (h3 : MemoGe32 interp S g trN dh3)
    (h4 : ∀ d, dh4 = some d → MemoGe32 interp S g trN d)
    (hss : MemoGe32 interp S g trN ss) :
    MemoGe32 interp S g trN (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm DY.Libsignal.PQXDH.discontinuity
  cases dh4 with
  | none =>
    exact memoGe32_concat (memoGe32_lit interp S g trN _)
      (memoGe32_concat h1 (memoGe32_concat h2 (memoGe32_concat h3 hss)))
  | some d =>
    exact memoGe32_concat (memoGe32_lit interp S g trN _)
      (memoGe32_concat h1 (memoGe32_concat h2 (memoGe32_concat h3 (memoGe32_concat (h4 d rfl) hss))))

private theorem memoGe32_pqxdhKdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {ikm : DY.Bytes}
    (hikm : MemoGe32 interp S g trN ikm) :
    MemoGe32 interp S g trN (pqxdhKdf ikm).rk ∧
    MemoGe32 interp S g trN (pqxdhKdf ikm).ck ∧
    MemoGe32 interp S g trN (pqxdhKdf ikm).pqr := by
  unfold pqxdhKdf pqxdhLabel DY.Libsignal.TripleRatchet.zeroSalt hmac lit
  have hprk := memoGe32_kdfExtract (memoGe32_lit interp S g trN ⟨Array.replicate 32 0⟩) hikm
  have hinfo := memoGe32_lit interp S g trN "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8
  exact ⟨memoGe32_hkdfBlock1 hprk hinfo, memoGe32_hkdfBlock2 hprk hinfo, memoGe32_hkdfBlock3 hprk hinfo⟩

private theorem memoGe32_createChain {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} {rk pk sk : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hrk : MemoGe32 interp S g trN rk) (hpk : MemoGe32 interp S g trN pk)
    (hsk : MemoGe32 interp S g trN sk) :
    MemoGe32 interp S g trN (createChain rk pk sk).1 ∧
    MemoGe32 interp S g trN (createChain rk pk sk).2 := by
  unfold createChain kdfRk hmac lit
  have hprk := memoGe32_kdfExtract hrk (memoGe32_agree hc hpk hsk)
  have hinfo := memoGe32_lit interp S g trN ("WhisperRatchet".toUTF8)
  exact ⟨memoGe32_hkdfBlock1 hprk hinfo, memoGe32_hkdfBlock2 hprk hinfo⟩

/-! ### 1a. Closure under `AttackerKnows` (guarded by `¬ x.1.AttackerKnows trN`) -/

private theorem memoGe32_attackerKnows {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr_k : ExecTrace}
    (hle : tr_k ≤ trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MemoGe32 interp S g trN b)
    {u : DY.Bytes} (hu : u.AttackerKnows tr_k) :
    MemoGe32 interp S g trN u := by
  suffices h : u.AttackerKnows tr_k ∧ MemoGe32 interp S g trN u from h.2
  refine composed_attackerKnows_ind (tr := tr_k)
    (P := fun b => b.AttackerKnows tr_k ∧ MemoGe32 interp S g trN b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu
  · -- hBase
    intro b hbase
    exact ⟨DY.Bytes.AttackerKnows.prove_from_base b tr_k hbase, hBase b hbase⟩
  · -- hLit
    intro bs
    have hlit : (DY.Literal.literalToBytes bs : DY.Bytes).AttackerKnows tr_k := by
      refine DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr_k ?_
      rw [DY.Literal.literalToBytes.attackerKnowledge_pred]; exact ⟨bs, rfl⟩
    exact ⟨hlit, memoGe32_lit interp S g trN bs⟩
  · -- hConcat
    intro l r hl hr
    exact ⟨DY.Concat.attacker_knows_concat l r tr_k hl.1 hr.1, memoGe32_concat hl.2 hr.2⟩
  · -- hSplitL
    intro l r hlr
    have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length tr_k hlr.1
    rw [DY.Concat.split_concat] at hsp
    exact ⟨hsp.1, (memoGe32_of_concat hlr.2).1⟩
  · -- hSplitR
    intro l r hlr
    have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length tr_k hlr.1
    rw [DY.Concat.split_concat] at hsp
    exact ⟨hsp.2, (memoGe32_of_concat hlr.2).2⟩
  · -- hDhPk
    intro sk hsk
    have hak : (DY.DiffieHellman.dhPk sk).AttackerKnows tr_k :=
      DY.DiffieHellman.attacker_knows_dhPk sk tr_k hsk.1
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeDhPk interp)] at hx
    simp only [concretizeDhPk, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons] at hx
    rcases hx with rfl | hxsk
    · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak) hnk
    · exact hsk.2 x hxsk hinj hnk
  · -- hDh
    intro pk sk hpk hsk
    have hak : (DY.DiffieHellman.dh pk sk).AttackerKnows tr_k :=
      DY.DiffieHellman.attacker_knows_dh pk sk tr_k hpk.1 hsk.1
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
    simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh] at hx hak
    split at hx
    · rename_i sk2 heq
      rw [heq] at hv; simp only at hv; subst hv
      have hsk2 := memoGe32_of_dhPk hpk.2
      split at hx
      · rename_i hord
        unfold gamma' at hx
        rw [rec_eq_concretizeAll (concretizeDh interp)] at hx
        simp only [concretizeDh, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx1 | hx2
        · have hak' := hak
          rw [heq] at hak'; dsimp only at hak'; simp only [hord, ↓reduceIte] at hak'
          exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak') hnk
        · exact hpk.2 x hx1 hinj hnk
        · exact hsk.2 x hx2 hinj hnk
      · rename_i hord
        unfold gamma' at hx
        rw [rec_eq_concretizeAll (concretizeDh interp)] at hx
        simp only [concretizeDh, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx1 | hx2
        · have hak' := hak
          rw [heq] at hak'; dsimp only at hak'; simp only [hord, ↓reduceIte] at hak'
          exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak') hnk
        · change x ∈ (({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec
            (concretizeAll interp S g)).memo at hx1
          rw [rec_eq_concretizeAll (concretizeDhPk interp)] at hx1
          simp only [concretizeDhPk, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_cons] at hx1
          rcases hx1 with rfl | hxs
          · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle
              (DY.DiffieHellman.attacker_knows_dhPk sk tr_k hsk.1)) hnk
          · exact hsk.2 x hxs hinj hnk
        · exact hsk2 x hx2 hinj hnk
    · rename_i hne
      unfold gamma' at hx
      rw [rec_eq_concretizeAll (concretizeDh interp)] at hx
      simp only [concretizeDh, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx1 | hx2
      · have hak' := hak; rw [hne] at hak'
        exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak') hnk
      · exact hpk.2 x hx1 hinj hnk
      · exact hsk.2 x hx2 hinj hnk
  · -- hKdf
    intro salt ikm hs hi
    exact ⟨DY.KdfExtract.attacker_knows_kdfExtract salt ikm tr_k hs.1 hi.1,
      memoGe32_kdfExtract hs.2 hi.2⟩
  · -- hSymEnc
    intro k iv m hk hiv hm
    have hak : (DY.SymEnc.symEnc k iv m).AttackerKnows tr_k :=
      DY.SymEnc.attacker_knows_symEnc k iv m tr_k hk.1 hiv.1 hm.1
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeSym interp)] at hx
    simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | h2 | h3
    · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak) hnk
    · exact hk.2 x h1 hinj hnk
    · exact hiv.2 x h2 hinj hnk
    · exact hm.2 x h3 hinj hnk
  · -- hSymDec
    intro k iv m hk hiv hc_enc
    refine ⟨DY.SymEnc.attacker_knows_symDec k iv _ m tr_k hk.1 hiv.1 hc_enc.1 (DY.SymEnc.symDec_symEnc _ _ _),
      fun x hx hinj hnk => hc_enc.2 x ?_ hinj hnk⟩
    unfold gamma'
    change x ∈ (({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo
    rw [rec_eq_concretizeAll (concretizeSym interp)]
    simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr hx))
  · -- hTrunc
    intro m hm
    have hak : (DY.Trunc.trunc8 m).AttackerKnows tr_k :=
      DY.Trunc.attacker_knows_trunc8 m tr_k hm.1
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ input := m } : DY.Trunc.Trunc8.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll concretizeTrunc] at hx
    simp only [concretizeTrunc, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons] at hx
    rcases hx with rfl | hxm
    · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak) hnk
    · exact hm.2 x hxm hinj hnk
  · -- hVar
    intro k v t hk
    have hak : (DY.X25519.x25519TorsionVariant k v t).AttackerKnows tr_k :=
      DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr_k ⟨k, v, t, rfl, hk.1⟩
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold DY.X25519.x25519TorsionVariant at hx
    have hnorm : MemoGe32 interp S g trN (DY.X25519.normalizeX25519Key k) := memoGe32_normalizeX25519Key hk.2
    split at hx
    · exact hnorm x hx hinj hnk
    · unfold gamma' at hx
      rw [rec_eq_concretizeAll (concretizeVariant interp)] at hx
      simp only [concretizeVariant, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons] at hx
      rcases hx with rfl | hxk
      · dsimp only at hinj; rw [assumedInjectiveKg_var] at hinj; cases hinj
      · exact hnorm x hxk hinj hnk
  · -- hNorm
    intro v hv
    have hak : v.key.AttackerKnows tr_k :=
      DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ tr_k ⟨v, hv.1, rfl⟩
    refine ⟨hak, fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩
    unfold gamma'
    rw [rec_eq_concretizeAll (concretizeVariant interp)]
    simp only [concretizeVariant, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons]
    exact Or.inr hx
  · -- hKemPk
    intro sk hsk
    exact ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ tr_k ⟨sk, rfl, hsk.1⟩,
      memoGe32_kemPk hsk.2⟩
  · -- hKemEnc
    intro pk e hpk he
    have hak : (DY.PQKem.kemEncap pk e).1.AttackerKnows tr_k :=
      DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ tr_k
        ⟨pk, e, (DY.PQKem.kemEncap pk e).2, rfl, hpk.1, he.1⟩
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeKemEncap interp)] at hx
    dsimp only [concretizeKemEncap] at hx
    split_ifs at hx
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | h1 | h2
      · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak) hnk
      · exact hpk.2 x h1 hinj hnk
      · exact he.2 x h2 hinj hnk
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hx
      exact hx.elim (fun h => hpk.2 x h hinj hnk) (fun h => he.2 x h hinj hnk)
  · -- hKemSS
    intro pk e hpk he
    have hak : (DY.PQKem.kemEncap pk e).2.AttackerKnows tr_k :=
      DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr_k
        ⟨pk, e, (DY.PQKem.kemEncap pk e).1, rfl, hpk.1, he.1⟩
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeKemSS interp S)] at hx
    dsimp only [concretizeKemSS] at hx
    split_ifs at hx
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | h1 | h2
      · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak) hnk
      · exact hpk.2 x h1 hinj hnk
      · exact he.2 x h2 hinj hnk
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hx
      exact hx.elim (fun h => hpk.2 x h hinj hnk) (fun h => he.2 x h hinj hnk)
  · -- hKemDec
    intro sk e hsk hct
    have hdec : some (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2 =
        DY.PQKem.kemDecap sk (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 := by
      simp [DY.PQKem.kemDecap, DY.PQKem.kemEncap, DY.PQKem.kemPk, DY.BytesView.view_pack]
    have hak : (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2.AttackerKnows tr_k :=
      DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ tr_k
        ⟨sk, _, hdec, hsk.1, hct.1⟩
    refine ⟨hak, fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ pk := DY.PQKem.kemPk sk, entropy := e } :
      DY.PQKem.SharedSecret.SubF DY.Bytes).pack.rec (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeKemSS interp S)] at hx
    dsimp only [concretizeKemSS] at hx
    have hct_children : ∀ y,
        (y ∈ (gamma' interp S g (DY.PQKem.kemPk sk)).memo ∨ y ∈ (gamma' interp S g e).memo) →
        y ∈ (gamma' interp S g (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1).memo := by
      intro y hy
      unfold gamma'
      change y ∈ (({ pk := DY.PQKem.kemPk sk, entropy := e } :
        DY.PQKem.Encap.SubF DY.Bytes).pack.rec (concretizeAll interp S g)).memo
      rw [rec_eq_concretizeAll (concretizeKemEncap interp)]
      dsimp only [concretizeKemEncap]
      split_ifs
      · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.mem_append]
        exact Or.inr hy
      · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append]
        exact hy
    split_ifs at hx
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | h1 | h2
      · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hak) hnk
      · exact hct.2 x (hct_children x (Or.inl h1)) hinj hnk
      · exact hct.2 x (hct_children x (Or.inr h2)) hinj hnk
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hx
      exact hct.2 x (hct_children x hx) hinj hnk
  · -- hKemRej
    intro sk ct hsk hct
    exact ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ tr_k ⟨sk, ct, rfl, hsk.1, hct.1⟩,
      memoGe32_kemRej hsk.2 hct.2⟩
  · -- hVk
    intro sk hsk
    exact ⟨DY.Signature.attacker_knows_vk sk tr_k hsk.1, memoGe32_vk hsk.2⟩
  · -- hSign
    intro sk n m hsk hn hm
    exact ⟨DY.Signature.attacker_knows_sign sk n m tr_k hsk.1 hn.1 hm.1,
      memoGe32_sign hsk.2 hn.2 hm.2⟩
  · -- hSpqrInit
    intro a p ha hp
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ tr_k ⟨a, p, rfl, ha.1, hp.1⟩,
      memoGe32_spqrInit ha.2 hp.2⟩
  · -- hSpqrCK
    intro a p i ha hp hi
    refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ tr_k ⟨a, p, i, rfl, ha.1, hp.1, hi.1⟩,
      fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ authKey := a, params := p, idx := i } : DY.Spqr.ChainKey.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeSpqrChainKey S)] at hx
    simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hx
    rcases hx with h1 | h2 | h3
    · exact ha.2 x h1 hinj hnk
    · exact hp.2 x h2 hinj hnk
    · exact hi.2 x h3 hinj hnk
  · -- hSpqrSS
    intro st c hst hc_
    refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ tr_k ⟨st, c, rfl, hst.1, hc_.1⟩,
      fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeSpqrSendState S)] at hx
    simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hx
    exact hx.elim (fun h => hst.2 x h hinj hnk) (fun h => hc_.2 x h hinj hnk)
  · -- hSpqrSK
    intro st c hst hc_
    refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ tr_k ⟨st, c, rfl, hst.1, hc_.1⟩,
      fun x hx hinj hnk => ?_⟩
    unfold DY.Spqr.spqrSend at hx; dsimp only at hx
    cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hx; dsimp only at hx
      unfold gamma' at hx
      rw [rec_eq_concretizeAll (concretizeSpqrSendKey S)] at hx
      simp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hx
      exact hx.elim (fun h => hst.2 x h hinj hnk) (fun h => hc_.2 x h hinj hnk)
    | some v =>
      rw [hv] at hx; dsimp only at hx
      have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
      rw [hv] at hp; dsimp only at hp
      have hst_sub : MemoGe32 interp S g trN v.authKey ∧ MemoGe32 interp S g trN v.params := by
        have hst' := hst.2; rw [← hp] at hst'
        refine ⟨fun y hy hi' hn' => hst' y ?_ hi' hn', fun y hy hi' hn' => hst' y ?_ hi' hn'⟩
        · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]
          simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append]; exact Or.inl hy
        · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]
          simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append]; exact Or.inr hy
      unfold gamma' DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm at hx
      rw [rec_eq_concretizeAll (concretizeSpqrChainKey S)] at hx
      simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hx
      rcases hx with h1 | h2 | h3
      · exact hst_sub.1 x h1 hinj hnk
      · exact hst_sub.2 x h2 hinj hnk
      · exact memoGe32_lit interp S g trN _ x h3 hinj hnk
  · -- hSpqrSM
    intro st c hst hc_
    refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ tr_k ⟨st, c, rfl, hst.1, hc_.1⟩,
      fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    change x ∈ (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack.rec
      (concretizeAll interp S g)).memo at hx
    rw [rec_eq_concretizeAll (concretizeSpqrSendMsg S)] at hx
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hx
    exact hx.elim (fun h => hst.2 x h hinj hnk) (fun h => hc_.2 x h hinj hnk)
  · -- hSpqrRS
    intro st m i r hrec hst hm
    have hr1 : r.1 = ({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack := by
      unfold DY.Spqr.spqrRecv at hrec
      split at hrec; cases hrec
      cases hv : st.view? DY.Spqr.InitState.SubF with
      | none => rw [hv] at hrec; injection hrec with h'; rw [← h']
      | some v =>
        rw [hv] at hrec; dsimp only at hrec
        cases hd : DY.Spqr.spqrParamsDir? v.params with
        | none => rw [hd] at hrec; cases hrec
        | some _ => rw [hd] at hrec; injection hrec with h'; rw [← h']
    refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ tr_k ⟨st, m, i, r, hrec, rfl, hst.1, hm.1⟩,
      fun x hx hinj hnk => ?_⟩
    rw [hr1] at hx
    unfold gamma' at hx
    rw [rec_eq_concretizeAll (concretizeSpqrRecvState S)] at hx
    simp only [concretizeSpqrRecvState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hx
    exact hx.elim (fun h => hst.2 x h hinj hnk) (fun h => hm.2 x h hinj hnk)
  · -- hSpqrRK
    intro st m i r hrec hst hm
    refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ tr_k ⟨st, m, i, r, hrec, rfl, hst.1, hm.1⟩,
      fun x hx hinj hnk => ?_⟩
    unfold DY.Spqr.spqrRecv at hrec
    split at hrec; cases hrec
    cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hrec; injection hrec with h'; rw [← h'] at hx; dsimp only at hx
      unfold gamma' at hx
      rw [rec_eq_concretizeAll (concretizeSpqrRecvKey S)] at hx
      simp only [concretizeSpqrRecvKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hx
      exact hx.elim (fun h => hst.2 x h hinj hnk) (fun h => hm.2 x h hinj hnk)
    | some v =>
      rw [hv] at hrec; dsimp only at hrec
      cases hd : DY.Spqr.spqrParamsDir? v.params with
      | none => rw [hd] at hrec; cases hrec
      | some _ =>
        rw [hd] at hrec; injection hrec with h'; rw [← h'] at hx; dsimp only at hx
        split at hx
        · unfold DY.Spqr.zeroKey at hx
          exact memoGe32_lit interp S g trN _ x hx hinj hnk
        · have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
          rw [hv] at hp; dsimp only at hp
          have hst_sub : MemoGe32 interp S g trN v.authKey ∧ MemoGe32 interp S g trN v.params := by
            have hst' := hst.2; rw [← hp] at hst'
            refine ⟨fun y hy hi' hn' => hst' y ?_ hi' hn', fun y hy hi' hn' => hst' y ?_ hi' hn'⟩
            · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]
              simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.mem_append]; exact Or.inl hy
            · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]
              simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.mem_append]; exact Or.inr hy
          unfold gamma' DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm
            DY.Spqr.encodeSpqrDirectionParams at hx
          rw [rec_eq_concretizeAll (concretizeSpqrChainKey S)] at hx
          simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append] at hx
          rcases hx with h1 | h2 | h3
          · exact hst_sub.1 x h1 hinj hnk
          · exact memoGe32_lit interp S g trN _ x h2 hinj hnk
          · exact memoGe32_lit interp S g trN _ x h3 hinj hnk
  · -- hSpqrArgInit
    intro v hv
    refine ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inl ⟨v, hv.1, Or.inl rfl⟩),
        fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩,
      ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inl ⟨v, hv.1, Or.inr rfl⟩),
        fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩⟩
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]
      simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]; exact Or.inl hx
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]
      simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]; exact Or.inr hx
  · -- hSpqrArgSS
    intro v hv
    refine ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inl ⟨v, hv.1, Or.inl rfl⟩)),
        fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩,
      ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inl ⟨v, hv.1, Or.inr rfl⟩)),
        fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩⟩
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendState S)]
      simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]; exact Or.inl hx
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendState S)]
      simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]; exact Or.inr hx
  · -- hSpqrArgRS
    intro v hv
    refine ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inr ⟨v, hv.1, Or.inl rfl⟩)),
        fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩,
      ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inr ⟨v, hv.1, Or.inr rfl⟩)),
        fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩⟩
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrRecvState S)]
      simp only [concretizeSpqrRecvState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]; exact Or.inl hx
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrRecvState S)]
      simp only [concretizeSpqrRecvState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]; exact Or.inr hx
  · -- hTrWire
    intro v hrk hct hpq
    refine ⟨DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ tr_k hrk.1 hct.1 hpq.1,
      fun x hx hinj hnk => ?_⟩
    unfold gamma' at hx
    rw [rec_eq_concretizeAll (concretizeTrWire g)] at hx
    simp only [concretizeTrWire, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h1 | h2 | h3
    · dsimp only at hinj; rw [assumedInjectiveKg_trWire] at hinj; cases hinj
    · exact hrk.2 x h1 hinj hnk
    · exact hct.2 x h2 hinj hnk
    · exact hpq.2 x h3 hinj hnk
  · -- hTrWireArg
    intro v hv
    have ⟨hk1, hk2, hk3⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr_k hv.1
    refine ⟨⟨hk1, fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩,
      ⟨hk2, fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩,
      ⟨hk3, fun x hx hinj hnk => hv.2 x ?_ hinj hnk⟩⟩
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeTrWire g)]
      simp only [concretizeTrWire, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hx)
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeTrWire g)]
      simp only [concretizeTrWire, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inl hx))
    · unfold gamma'; rw [rec_eq_concretizeAll (concretizeTrWire g)]
      simp only [concretizeTrWire, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr hx))

/-! ### 1b. `TrMemoGe32` Preservation Across Appends and Setup -/

private theorem trMemoGe32_append_rnd {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (n : Nat) (h : TrMemoGe32 interp S g trN tr) :
    TrMemoGe32 interp S g trN (tr.append (RndE n)) := by
  refine ⟨fun m hm => h.1 m ((baseAttackerKnows_append_rnd tr n m).mp hm), ?_, ?_, ?_, ?_⟩
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (RndE n)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (RndE n)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i s pk n' seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (RndE n)).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n' seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp
  · intro i p ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (RndE n)).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i p ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp

private theorem trMemoGe32_append_pqEv {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (ev : PQXDHEvent)
    (h : TrMemoGe32 interp S g trN tr)
    (hid : ∀ p ikPk vk hon, ev = .IdentityRegistered p ikPk vk hon → MemoGe32 interp S g trN ikPk) :
    TrMemoGe32 interp S g trN (tr.append (EvE ev)) := by
  refine ⟨fun m hm => h.1 m ((baseAttackerKnows_append_ev tr ev m).mp hm), ?_, ?_, ?_, ?_⟩
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (EvE ev)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (EvE ev)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i s pk n' seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (EvE ev)).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n' seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp
  · intro i p ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (EvE ev)).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i p ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases x with
        | mk ev' =>
          have h_eq : (some (EvE ev) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some ⟨ev'⟩ := hp
          have hev' : ev = ev' := congrArg DY.ProtocolEvent.ExecEntryT.ev (Option.some.inj h_eq)
          subst hev'
          simp only [Option.some.injEq] at hev
          exact hid p ikPk vk hon hev

private theorem trMemoGe32_append_cEv {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (ev : ComposedEvent) (h : TrMemoGe32 interp S g trN tr) :
    TrMemoGe32 interp S g trN (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)) := by
  refine ⟨fun m hm => h.1 m ((baseAttackerKnows_append_cEv tr ev m).mp hm), ?_, ?_, ?_, ?_⟩
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i s pk n' seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).at? i :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n' seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp
  · intro i p ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).at? i :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i p ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp

private theorem trMemoGe32_append_trEv_nonSkipped {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr : ExecTrace} (ev : TREvent)
    (hns : ∀ s pk n seed rIdx srcIdx, ev ≠ .SkippedKeyStored s pk n seed rIdx srcIdx)
    (h : TrMemoGe32 interp S g trN tr) :
    TrMemoGe32 interp S g trN (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)) := by
  refine ⟨fun m hm => h.1 m ((baseAttackerKnows_append_trEv tr ev m).mp hm), ?_, ?_, ?_, ?_⟩
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i s pk n seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).at? i :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases x with
        | mk ev' =>
          have h_eq : (some ⟨ev⟩ : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some ⟨ev'⟩ := hp
          have hev' : ev = ev' := congrArg DY.ProtocolEvent.ExecEntryT.ev (Option.some.inj h_eq)
          subst hev'
          simp only [Option.some.injEq] at hev
          exact absurd hev (hns s pk n seed rIdx srcIdx)
  · intro i p ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).at? i :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i p ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp

private theorem trMemoGe32_append_net {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} {m : DY.Bytes}
    (h : TrMemoGe32 interp S g trN tr) (hm : MemoGe32 interp S g trN m) :
    TrMemoGe32 interp S g trN (tr.append (NetE m)) := by
  refine ⟨fun b hb => ?_, ?_, ?_, ?_, ?_⟩
  · rcases (baseAttackerKnows_append_net tr m b).mp hb with rfl | hb'
    · exact hm
    · exact h.1 b hb'
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (NetE m)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (NetE m)).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i s pk n seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (NetE m)).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp
  · intro i p ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (NetE m)).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i p ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp

private theorem trMemoGe32_append_pqSt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (p : Participant) (st : PQXDHState)
    (h : TrMemoGe32 interp S g trN tr) (hsk : MemoGe32 interp S g trN st.sk) :
    TrMemoGe32 interp S g trN (tr.append (StE p st)) := by
  refine ⟨fun b hb => h.1 b ((baseAttackerKnows_append_st tr p st b).mp hb), ?_, ?_, ?_, ?_⟩
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (StE p st)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (StE p st)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · have h_eq : (some (StE p st) : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState PQXDHState))) = some x := hp
        have hx : x = StE p st := (Option.some.inj h_eq).symm
        subst hx
        simp only [Option.map_some, Option.some.injEq] at hls
        subst hls; exact hsk
  · intro i s pk n seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (StE p st)).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp
  · intro i q ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (StE p st)).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i q ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp

private theorem trMemoGe32_append_trSt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (p : Participant) (st : TRState)
    (h : TrMemoGe32 interp S g trN tr)
    (hf : ∀ f ∈ trStateFields st, MemoGe32 interp S g trN f) :
    TrMemoGe32 interp S g trN
      (tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) := by
  refine ⟨fun b hb => h.1 b ((baseAttackerKnows_append_trSt tr p st b).mp hb), ?_, ?_, ?_, ?_⟩
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · have h_eq : (some ⟨⟨p, st⟩⟩ : Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) = some x := hp
        have hx : x = ⟨⟨p, st⟩⟩ := (Option.some.inj h_eq).symm
        subst hx
        simp only [Option.map_some, Option.some.injEq] at hls
        subst hls; exact hf
  · intro i ls hls
    unfold DY.ExecTrace.getLocalStateAt at hls
    cases hat : ((tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rw [hat] at hls; cases hls
    | some x =>
      rw [hat] at hls
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.1 i ls (by unfold DY.ExecTrace.getLocalStateAt; rw [h0]; exact hls)
      · cases hp
  · intro i s pk n seed rIdx srcIdx hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).at? i :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.1 i s pk n seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp
  · intro i q ikPk vk hon hev
    rw [DY.Trace.getEventAt_eq_1] at hev
    cases hat : ((tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))).at? i :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rw [hat] at hev; cases hev
    | some x =>
      rw [hat] at hev
      rcases at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
      · exact h.2.2.2.2 i q ikPk vk hon (by rw [DY.Trace.getEventAt_eq_1, h0]; exact hev)
      · cases hp

private theorem trMemoGe32_nil (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (trN : ExecTrace) : TrMemoGe32 interp S g trN Trace.nil := by
  refine ⟨fun m hm => ?_, fun i ls hls => ?_, fun i ls hls => ?_,
    fun i s pk n seed rIdx srcIdx hev => ?_, fun i p ikPk vk hon hev => ?_⟩
  · simp [DY.Trace.BaseAttackerKnows_eq_1] at hm
  · unfold DY.ExecTrace.getLocalStateAt at hls; simp [DY.Trace.at?] at hls
  · unfold DY.ExecTrace.getLocalStateAt at hls; simp [DY.Trace.at?] at hls
  · rw [DY.Trace.getEventAt_eq_1] at hev; simp [DY.Trace.at?] at hev
  · rw [DY.Trace.getEventAt_eq_1] at hev; simp [DY.Trace.at?] at hev

private theorem keygenFresh_len_ge32 {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {ts sz : Nat} (hmem : (ts, sz) ∈ setupRandomsAtN ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1) :
    32 ≤ (ks.fresh ts sz).length := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hlenA : ks.coinsA.length = 452 := by
    have h := hwf.2.2.2.2.1; rw [hnA] at h; exact h
  have hslice32 : ∀ (c : HwBytes) (off : Nat), off + 32 ≤ c.length →
      (DY.Libsignal.Composed.Refinement.clamp (DY.Libsignal.Refinement.slice c off 32)).length = 32 := by
    intro c off hoff
    unfold DY.Libsignal.Composed.Refinement.clamp DY.Libsignal.Refinement.slice
    have hlen : ((c.drop off).take 32).length = 32 := by
      rw [List.length_take, List.length_drop]; omega
    simp only [hlen, ↓reduceIte, List.length_mapIdx]
  have hslice64 : ∀ (c : HwBytes) (off : Nat), off + 64 ≤ c.length →
      (DY.Libsignal.Refinement.slice c off 64).length = 64 := by
    intro c off hoff
    unfold DY.Libsignal.Refinement.slice
    rw [List.length_take, List.length_drop]; omega
  have hstride64 : ∀ (c : HwBytes) (off : Nat),
      (DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes c off 64).length = 64 := by
    intro c off
    unfold DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes
    rw [List.length_map, List.length_range]
  rcases hnB with hnB0 | hnB1
  · have hlenB : ks.coinsB.length = 452 := by
      have h := hwf.2.2.2.2.2; rw [hnB0] at h; exact h
    rw [setupRandomsAtN_eq ks (withOpk := false) hNe hnA (by simp [hnB0])] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh, hnB0,
        DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkNonce,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce,
        Nat.mul_zero, Nat.add_zero, Nat.reduceAdd,
        Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hstride64]; decide
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hstride64]; decide
    · rw [hslice64 _ _ (by omega)]; decide
  · have hlenB : ks.coinsB.length = 804 := by
      have h := hwf.2.2.2.2.2; rw [hnB1] at h; exact h
    rw [setupRandomsAtN_eq ks (withOpk := true) hNe hnA (by simp [hnB1])] at hmem
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh, hnB1,
        DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkNonce,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed,
        DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce,
        DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec,
        DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed,
        DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce,
        Nat.mul_one, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hstride64]; decide
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hslice32 _ _ (by omega)]
    · rw [hstride64]; decide
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hslice32 _ _ (by omega)]
    · rw [hslice64 _ _ (by omega)]; decide
    · rw [hstride64]; decide
    · rw [hslice64 _ _ (by omega)]; decide

private theorem trMemoGe32_appendGenSpk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace} (hc : ExternContractsHoldKeygen interp)
    (p : Participant) (idTerm : DY.Bytes)
    (h : TrMemoGe32 interp S g trN tr)
    (hid : MemoGe32 interp S g trN idTerm)
    (h0 : MemoGe32 interp S g trN (randTerm tr.length 32))
    (h1 : MemoGe32 interp S g trN (randTerm (tr.length + 1) 64)) :
    TrMemoGe32 interp S g trN (appendGenSpk tr p idTerm) := by
  unfold appendGenSpk
  have hspk := memoGe32_dhPk hc h0
  have hsig := memoGe32_sign hid h1 (memoGe32_encodeEC hspk)
  exact trMemoGe32_append_net
    (trMemoGe32_append_net
      (trMemoGe32_append_pqSt _ _
        (trMemoGe32_append_pqEv _
          (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h))
          (fun _ _ _ _ h => by cases h)) h0) hspk) hsig

private theorem trMemoGe32_appendGenPq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr : ExecTrace}
    (p : Participant) (idTerm : DY.Bytes)
    (h : TrMemoGe32 interp S g trN tr)
    (hid : MemoGe32 interp S g trN idTerm)
    (h0 : MemoGe32 interp S g trN (randTerm tr.length 64))
    (h1 : MemoGe32 interp S g trN (randTerm (tr.length + 1) 64)) :
    TrMemoGe32 interp S g trN (appendGenPq tr p idTerm) := by
  unfold appendGenPq
  have hpq := memoGe32_kemPk h0
  have hsig := memoGe32_sign hid h1 (memoGe32_encodeKEM hpq)
  exact trMemoGe32_append_net
    (trMemoGe32_append_net
      (trMemoGe32_append_pqSt _ _
        (trMemoGe32_append_pqEv _
          (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h))
          (fun _ _ _ _ h => by cases h)) h0) hpq) hsig

private theorem trMemoGe32_setup {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {ks : KeygenSetup} {g : Ghost} {trN : ExecTrace}
    (hc : ExternContractsHoldKeygen interp) (hwf : KeygenSetupWF ks)
    (hgas : GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks S g)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1) :
    TrMemoGe32 interp S g trN (setupTraceN ks) := by
  have hNe : ks.alice ≠ ks.bob := hwf.1
  have hr : ∀ ts sz, (ts, sz) ∈ setupRandomsAtN ks → MemoGe32 interp S g trN (randTerm ts sz) := by
    intro ts sz hmem
    refine memoGe32_rand fun _ => ?_
    rw [hgas.1 (ts, sz) hmem]
    exact keygenFresh_len_ge32 hwf hmem hnA hnB
  have h4 : ∀ (hr0 : MemoGe32 interp S g trN (randTerm 0 32))
      (hr5 : MemoGe32 interp S g trN (randTerm 5 32))
      (hr10 : MemoGe32 interp S g trN (randTerm 10 32))
      (hr11 : MemoGe32 interp S g trN (randTerm 11 64))
      (hr16 : MemoGe32 interp S g trN (randTerm 16 64))
      (hr17 : MemoGe32 interp S g trN (randTerm 17 64)),
      TrMemoGe32 interp S g trN (setupTr4 ks.alice ks.bob) := by
    intro hr0 hr5 hr10 hr11 hr16 hr17
    have h1 : TrMemoGe32 interp S g trN (setupTr1 ks.alice) := by
      unfold setupTr1
      exact trMemoGe32_append_pqSt _ _
        (trMemoGe32_append_net
          (trMemoGe32_append_net
            (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_nil interp S g trN))
              (fun _ _ _ _ h => by injection h with _ hik; subst hik; exact memoGe32_dhPk hc hr0))
            (memoGe32_dhPk hc hr0)) (memoGe32_vk hr0)) hr0
    have h2 : TrMemoGe32 interp S g trN (setupTr2 ks.alice ks.bob) := by
      unfold setupTr2
      exact trMemoGe32_append_pqSt _ _
        (trMemoGe32_append_net
          (trMemoGe32_append_net
            (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ h1)
              (fun _ _ _ _ h => by injection h with _ hik; subst hik; exact memoGe32_dhPk hc hr5))
            (memoGe32_dhPk hc hr5)) (memoGe32_vk hr5)) hr5
    have h3 : TrMemoGe32 interp S g trN (setupTr3 ks.alice ks.bob) := by
      unfold setupTr3
      exact trMemoGe32_append_net
        (trMemoGe32_append_net
          (trMemoGe32_append_pqSt _ _
            (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h2))
              (fun _ _ _ _ h => by cases h))
            hr10)
          (memoGe32_dhPk hc hr10))
        (memoGe32_sign hr5 hr11 (memoGe32_encodeEC (memoGe32_dhPk hc hr10)))
    unfold setupTr4
    exact trMemoGe32_append_net
      (trMemoGe32_append_net
        (trMemoGe32_append_pqSt _ _
          (trMemoGe32_append_pqEv _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ h3))
            (fun _ _ _ _ h => by cases h))
          hr16)
        (memoGe32_kemPk hr16))
      (memoGe32_sign hr5 hr17 (memoGe32_encodeKEM (memoGe32_kemPk hr16)))
  rcases hnB with hnB0 | hnB1
  · have hr' : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64),
        (22, 32), (23, 64), (28, 64), (29, 64)],
        MemoGe32 interp S g trN (randTerm p.1 p.2) := fun p hp =>
      hr p.1 p.2 (by rw [setupRandomsAtN_eq ks (withOpk := false) hNe hnA (by simp [hnB0])]; simpa using hp)
    rw [setupTraceN_eq_explicit ks (withOpk := false) hNe hnA (by simp [hnB0])]
    unfold setupTraceNExplicit
    have h4' := h4 (hr' (0, 32) (by decide)) (hr' (5, 32) (by decide)) (hr' (10, 32) (by decide))
      (hr' (11, 64) (by decide)) (hr' (16, 64) (by decide)) (hr' (17, 64) (by decide))
    have hlen4 : (setupTr4 ks.alice ks.bob).length = 22 := setupTr4_length ks.alice ks.bob
    have hspkA := trMemoGe32_appendGenSpk hc ks.alice (randTerm 0 32) h4'
      (hr' (0, 32) (by decide))
      (by rw [hlen4]; exact hr' (22, 32) (by decide))
      (by rw [hlen4]; exact hr' (23, 64) (by decide))
    have hlenA : (appendGenSpk (setupTr4 ks.alice ks.bob) ks.alice (randTerm 0 32)).length = 28 := by
      simp [appendGenSpk, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen4]
    exact trMemoGe32_appendGenPq ks.alice (randTerm 0 32) hspkA
      (hr' (0, 32) (by decide))
      (by rw [hlenA]; exact hr' (28, 64) (by decide))
      (by rw [hlenA]; exact hr' (29, 64) (by decide))
  · have hr' : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64),
        (22, 32), (26, 64), (27, 64), (32, 32), (33, 64), (38, 64), (39, 64)],
        MemoGe32 interp S g trN (randTerm p.1 p.2) := fun p hp =>
      hr p.1 p.2 (by rw [setupRandomsAtN_eq ks (withOpk := true) hNe hnA (by simp [hnB1])]; simpa using hp)
    rw [setupTraceN_eq_explicit ks (withOpk := true) hNe hnA (by simp [hnB1])]
    unfold setupTraceNExplicit
    have h4' := h4 (hr' (0, 32) (by decide)) (hr' (5, 32) (by decide)) (hr' (10, 32) (by decide))
      (hr' (11, 64) (by decide)) (hr' (16, 64) (by decide)) (hr' (17, 64) (by decide))
    have h5' : TrMemoGe32 interp S g trN (setupTr5 ks.alice ks.bob) := by
      unfold setupTr5
      exact trMemoGe32_append_net
        (trMemoGe32_append_pqSt _ _
          (trMemoGe32_append_pqEv _
            (trMemoGe32_append_rnd _ h4') (fun _ _ _ _ h => by cases h)) (hr' (22, 32) (by decide)))
        (memoGe32_dhPk hc (hr' (22, 32) (by decide)))
    have hlen5 : (setupTr5 ks.alice ks.bob).length = 26 := setupTr5_length ks.alice ks.bob
    have hotB := trMemoGe32_appendGenPq ks.bob (randTerm 5 32) h5'
      (hr' (5, 32) (by decide))
      (by rw [hlen5]; exact hr' (26, 64) (by decide))
      (by rw [hlen5]; exact hr' (27, 64) (by decide))
    have hlenOt : (appendGenPq (setupTr5 ks.alice ks.bob) ks.bob (randTerm 5 32)).length = 32 := by
      simp [appendGenPq, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen5]
    have hspkA := trMemoGe32_appendGenSpk hc ks.alice (randTerm 0 32) hotB
      (hr' (0, 32) (by decide))
      (by rw [hlenOt]; exact hr' (32, 32) (by decide))
      (by rw [hlenOt]; exact hr' (33, 64) (by decide))
    have hlenSpkA : (appendGenSpk (appendGenPq (setupTr5 ks.alice ks.bob) ks.bob (randTerm 5 32))
        ks.alice (randTerm 0 32)).length = 38 := by
      simp [appendGenSpk, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlenOt]
    exact trMemoGe32_appendGenPq ks.alice (randTerm 0 32) hspkA
      (hr' (0, 32) (by decide))
      (by rw [hlenSpkA]; exact hr' (38, 64) (by decide))
      (by rw [hlenSpkA]; exact hr' (39, 64) (by decide))

/-! ### 1c. `Traceful` Step Lemmas for `TrMemoGe32` -/

private theorem stepIn_next_eq_sl (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq_sl (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem run_bind_some_sl {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β} (h : ((x >>= f).run tr).1 = some b) :
    ∃ a : α, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1 = some b ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [DY.Traceful.run_bind] at h ⊢
  cases hx : x.run tr with
  | mk o tr1 =>
    cases o with
    | none => rw [hx] at h; cases h
    | some a => rw [hx] at h; exact ⟨a, rfl, h, rfl⟩

private theorem run_genRand_eq_sl (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).1 = some (randTerm tr.length n) ∧
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).2.val = tr.append (RndE n) := by
  simp [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure, randTerm, RndE]

private theorem run_sendMessage_eq_sl (m : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage m).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage m).run tr).2.val = tr.append (NetE m) := by
  simp [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, NetE]

private theorem run_logEvent_eq_sl {E : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (ev : E) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev).run tr).2.val =
      tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E) := by
  simp [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]

private theorem run_storeLocalState_eq_sl {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (st : S) (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState p st).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState p st).run tr).2.val =
      tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S)) := by
  simp [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]

private theorem run_receiveMessage_some_sl {idx : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some m) :
    tr.getMessageSentAt idx = some m ∧ ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind] at h ⊢
  have hge : (DY.getEntry idx : Traceful DY.Network.ExecEntryT).run tr =
      ((tr.at? idx : Option DY.Network.ExecEntryT), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge] at h ⊢
  cases hat : (tr.at? idx : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; dsimp only at h
    rw [DY.Traceful.run_pure] at h; injection h with hm; subst hm
    exact ⟨by rw [DY.Trace.getMessageSentAt_eq_1, hat], by simp [DY.Traceful.run_pure]⟩

private theorem run_getLocalState_some_sl {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {p : Participant} {idx : Nat} {tr : ExecTrace} {st : S}
    (h : ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).1 = some st) :
    tr.getLocalStateAt S idx = some ⟨p, st⟩ ∧
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind] at h ⊢
  have hgs : (DY.PersistentGlobalState.getGlobalState idx :
      Traceful (DY.PersistentLocalState.LocalState S)).run tr =
      ((tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))).map (·.st),
       ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.PersistentGlobalState.getGlobalState_eq_1, DY.Traceful.run_bind,
      DY.getEntry_eq_1, DY.Traceful.run_mk]
    cases (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) <;> simp [DY.Traceful.run_pure]
  rw [hgs] at h ⊢
  cases hat : (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; dsimp only at h
    by_cases hp : e.st.participant = p
    · simp only [Option.map_some, hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind,
        DY.Traceful.run_pure, Option.some.injEq] at h ⊢
      subst h
      exact ⟨by unfold DY.ExecTrace.getLocalStateAt; rw [hat, Option.map_some]; cases e with | mk st_e => cases st_e with | mk p_e s_e => dsimp only at hp ⊢; subst hp; rfl, trivial⟩
    · simp only [Option.map_some, hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind,
        DY.Traceful.run_failure] at h
      cases h

private theorem run_getLocalState_tr_eq_sl {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind]
  have hgs : (DY.PersistentGlobalState.getGlobalState idx :
      Traceful (DY.PersistentLocalState.LocalState S)).run tr =
      ((tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))).map (·.st),
       ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.PersistentGlobalState.getGlobalState_eq_1, DY.Traceful.run_bind,
      DY.getEntry_eq_1, DY.Traceful.run_mk]
    cases (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) <;> simp [DY.Traceful.run_pure]
  rw [hgs]
  cases (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) with
  | none => rfl
  | some e =>
    dsimp only
    by_cases hp : e.st.participant = p <;>
      simp [hp, _root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_failure]

private theorem run_lookupIdentity_some_sl {p : Participant} {idx : Nat} {tr : ExecTrace}
    {ikPk vkPk : DY.Bytes}
    (h : ((DY.Libsignal.PQXDH.lookupIdentity p idx).run tr).1 = some (ikPk, vkPk)) :
    (∃ hon, tr.getEventAt PQXDHEvent idx = some (.IdentityRegistered p ikPk vkPk hon)) ∧
    ((DY.Libsignal.PQXDH.lookupIdentity p idx).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.lookupIdentity at h ⊢
  rw [DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk] at h ⊢
  cases hat : (tr.at? idx : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; dsimp only at h ⊢
    cases hev : e.ev with
    | IdentityRegistered p' ik' vk' hon =>
      rw [hev] at h; dsimp only at h ⊢
      by_cases hp : p' = p
      · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
          Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        exact ⟨⟨hon, by rw [DY.Trace.getEventAt_eq_1, hat]; dsimp only; rw [hev, hp]⟩, trivial⟩
      · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h
        cases h
    | _ => rw [hev] at h; simp only [DY.Traceful.run_failure] at h; cases h

private theorem run_getKey_some_sl {p : Participant} {idx : Nat} {k : DY.Libsignal.PQXDH.KeyKind}
    {tr : ExecTrace} {sk : DY.Bytes}
    (h : ((DY.Libsignal.PQXDH.getKey p idx k).run tr).1 = some sk) :
    tr.getLocalStateAt PQXDHState idx = some ⟨p, { kind := k, sk := sk }⟩ ∧
    ((DY.Libsignal.PQXDH.getKey p idx k).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey at h ⊢
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some_sl h
  have hls := run_getLocalState_some_sl (S := PQXDHState) h1
  rw [hls.2] at h2 htr
  by_cases hk : st.kind = k
  · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
      Option.some.injEq] at h2 htr
    subst h2
    exact ⟨by cases st; dsimp only at hk ⊢; subst hk; exact hls.1,
      by rw [DY.Traceful.run_bind]; simp only [h1, hls.2, hk, _root_.guard, ↓reduceIte,
        DY.Traceful.run_bind, DY.Traceful.run_pure]⟩
  · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h2
    cases h2

private theorem run_getKey_tr_eq_sl (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind)
    (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.getKey p idx k).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [DY.Traceful.run_bind]
  have hls := run_getLocalState_tr_eq_sl (S := PQXDHState) p idx tr
  cases h1 : (DY.PersistentLocalState.getLocalState p idx : Traceful PQXDHState).run tr with
  | mk o tr1 =>
    rw [h1] at hls; dsimp only at hls
    cases o with
    | none => exact hls
    | some st =>
      dsimp only; rw [hls]
      by_cases hk : st.kind = k <;>
        simp [hk, _root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_failure]

private theorem run_guard_some_sl {P : Prop} [Decidable P] {tr : ExecTrace} {u : Unit}
    (h : ((_root_.guard P : Traceful Unit).run tr).1 = some u) :
    P ∧ ((_root_.guard P : Traceful Unit).run tr).2.val = tr := by
  by_cases hp : P
  · exact ⟨hp, by simp [hp, _root_.guard, DY.Traceful.run_pure]⟩
  · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_failure] at h; cases h

private theorem run_guardTrace_some_sl {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace at h ⊢
  rw [DY.Traceful.run_mk] at h ⊢
  by_cases hp : p tr = true
  · exact ⟨hp, by split_ifs; rfl⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem trMemoGe32_invisible {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN : ExecTrace} :
    ∀ {ss : List Step} {tr_k : ExecTrace},
      (∀ x ∈ ss, x.cls = .invisible) →
      StepsWF ss tr_k →
      runSteps ss tr_k ≤ trN →
      TrMemoGe32 interp S g trN tr_k →
      TrMemoGe32 interp S g trN (runSteps ss tr_k)
  | [], _, _, _, _, h => h
  | s :: ss, tr_k, hinv, hwf, hle, h => by
    have hs_inv := hinv s (List.mem_cons_self ..)
    cases s with
    | network m =>
      simp only [StepsWF] at hwf
      have hle_k : tr_k ≤ trN :=
        DY.Trace.le_trans _ _ _ (step_le_next _ _) (DY.Trace.le_trans _ _ _ (runSteps_le ss _) hle)
      have hnext : (Step.network m).next tr_k = tr_k.append (NetE m) := by
        unfold Step.next; dsimp only [Step.toInput]
        rw [stepIn_next_eq_sl]
        exact (run_sendMessage_eq_sl m tr_k).2
      rw [runSteps, hnext] at hle ⊢
      rw [hnext] at hwf
      exact trMemoGe32_invisible (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hwf.2.2 hle
        (trMemoGe32_append_net h (memoGe32_attackerKnows hle_k h.1 hwf.1))
    | _ => simp [Step.cls] at hs_inv

private theorem trMemoGe32_aliceStart {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {trN tr_k : ExecTrace}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    {a b : Participant} {idStateIdx regIdxB : Nat} {hb : BundleHandles}
    (hinv : TrMemoGe32 interp S g trN tr_k)
    (hok : (Step.aliceStart a b idStateIdx regIdxB hb).ok tr_k = true)
    (hpq_len : ∀ pqpk, tr_k.getMessageSentAt hb.pqpk = some pqpk → (gamma interp S g pqpk).length = 1568)
    (hr0 : 32 ≤ (g.σ tr_k.length 32).length)
    (hr1 : 32 ≤ (g.σ (tr_k.length + 1) 32).length)
    (hr2 : 32 ≤ (g.σ (tr_k.length + 2) 32).length) :
    TrMemoGe32 interp S g trN ((Step.aliceStart a b idStateIdx regIdxB hb).next tr_k) := by
  have hok' : ((aliceStart a b idStateIdx regIdxB hb).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sl DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, hb) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold Step.next Step.toInput
  rw [stepIn_next_eq_sl DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, hb) tr_k]
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability]
  unfold aliceStart at hrun ⊢
  obtain ⟨o, h1, h2, htr1⟩ := run_bind_some_sl hrun
  unfold aliceHandshake at h1
  obtain ⟨ikASk, ha1, ha2, hta1⟩ := run_bind_some_sl h1
  have hikA := run_getKey_some_sl ha1
  rw [hikA.2] at ha2 hta1
  obtain ⟨⟨ikB, vkB⟩, ha3, ha4, hta2⟩ := run_bind_some_sl ha2
  have hikB := run_lookupIdentity_some_sl ha3
  rw [hikB.2] at ha4 hta2
  obtain ⟨spk, ha5, ha6, hta3⟩ := run_bind_some_sl ha4
  have hspk := run_receiveMessage_some_sl ha5
  rw [hspk.2] at ha6 hta3
  obtain ⟨spkSig, ha7, ha8, hta4⟩ := run_bind_some_sl ha6
  have hssig := run_receiveMessage_some_sl ha7
  rw [hssig.2] at ha8 hta4
  obtain ⟨pqpk, ha9, ha10, hta5⟩ := run_bind_some_sl ha8
  have hpq := run_receiveMessage_some_sl ha9
  rw [hpq.2] at ha10 hta5
  obtain ⟨pqSig, ha11, ha12, hta6⟩ := run_bind_some_sl ha10
  have hpqsig := run_receiveMessage_some_sl ha11
  rw [hpqsig.2] at ha12 hta6
  obtain ⟨_, ha12a, ha12b, hta6a⟩ := run_bind_some_sl ha12
  rw [(run_guard_some_sl ha12a).2] at ha12b hta6a
  obtain ⟨_, ha12c, ha12d, hta6b⟩ := run_bind_some_sl ha12b
  rw [(run_guard_some_sl ha12c).2] at ha12d hta6b
  have ⟨opk, hopk, ha14, hta7⟩ : ∃ opk : Option DY.Bytes,
      (∀ p, opk = some p → MemoGe32 interp S g trN p) ∧
      ((do let ek ← DY.Random.genRand 32
           guard (!DY.X25519.x25519LowOrder spk)
           guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
           let entropy ← DY.Random.genRand 32
           let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASk ek ikB spk pqpk opk entropy
           pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB, spk, pqpk, opk,
                   ek := DY.DiffieHellman.dhPk ek, ct, keys } :
             DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).1 = some o ∧
      ((have __do_jp := fun (opk : Option DY.Bytes) => do
          let ek ← DY.Random.genRand 32
          guard (!DY.X25519.x25519LowOrder spk)
          guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
          let entropy ← DY.Random.genRand 32
          let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASk ek ikB spk pqpk opk entropy
          pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB, spk, pqpk, opk,
                  ek := DY.DiffieHellman.dhPk ek, ct, keys } :
            DY.Libsignal.PQXDH.AliceHandshakeOut)
        match hb.opk with
        | some i => do let x ← DY.Network.receiveMessage i; __do_jp (some x)
        | none => __do_jp none).run tr_k).2.val =
      ((do let ek ← DY.Random.genRand 32
           guard (!DY.X25519.x25519LowOrder spk)
           guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
           let entropy ← DY.Random.genRand 32
           let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASk ek ikB spk pqpk opk entropy
           pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB, spk, pqpk, opk,
                   ek := DY.DiffieHellman.dhPk ek, ct, keys } :
             DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val := by
    cases hopk_hb : hb.opk with
    | none =>
      rw [hopk_hb] at ha12d
      exact ⟨none, (fun _ h => by cases h), ha12d, rfl⟩
    | some oi =>
      rw [hopk_hb] at ha12d
      obtain ⟨m, hm1, hm2, htm⟩ := run_bind_some_sl ha12d
      have hrm := run_receiveMessage_some_sl hm1
      rw [hrm.2] at hm2 htm
      exact ⟨some m, (fun p hp => by injection hp with h'; subst h'; exact trMemoGe32_getMessageSentAt hinv hrm.1),
        hm2, htm⟩
  obtain ⟨ek, ha15, ha16, hta8⟩ := run_bind_some_sl ha14
  have hek := run_genRand_eq_sl 32 tr_k
  rw [hek.1] at ha15; injection ha15 with hek_eq; subst hek_eq
  rw [hek.2] at ha16 hta8
  obtain ⟨_, ha17, ha18, hta9⟩ := run_bind_some_sl ha16
  rw [(run_guard_some_sl ha17).2] at ha18 hta9
  obtain ⟨_, ha19, ha20, hta10⟩ := run_bind_some_sl ha18
  rw [(run_guard_some_sl ha19).2] at ha20 hta10
  obtain ⟨entropy, ha21, ha22, hta11⟩ := run_bind_some_sl ha20
  have hent := run_genRand_eq_sl 32 (tr_k.append (RndE 32))
  rw [hent.1] at ha21; injection ha21 with hent_eq; subst hent_eq
  rw [hent.2] at ha22 hta11
  simp only [DY.Traceful.run_pure, Option.some.injEq] at ha22
  subst ha22
  have htr_ah : ((aliceHandshake a b idStateIdx regIdxB hb).run tr_k).2.val =
      (tr_k.append (RndE 32)).append (RndE 32) := by
    unfold aliceHandshake
    exact hta1.trans (hta2.trans (hta3.trans (hta4.trans (hta5.trans (hta6.trans
      (hta6a.trans (hta6b.trans (hta7.trans (hta8.trans (hta9.trans (hta10.trans (hta11.trans (by simp [DY.Traceful.run_pure])))))))))))))
  rw [htr_ah] at h2 htr1
  set tr2 := (tr_k.append (RndE 32)).append (RndE 32)
  obtain ⟨dhs, h3, h4, htr2⟩ := run_bind_some_sl h2
  have hdhs := run_genRand_eq_sl 32 tr2
  rw [hdhs.1] at h3; injection h3 with hdhs_eq; subst hdhs_eq
  rw [hdhs.2] at h4 htr2
  set tr3 := tr2.append (RndE 32)
  obtain ⟨_, h5, h6, htr3⟩ := run_bind_some_sl h4
  rw [(run_sendMessage_eq_sl _ tr3).2] at h6 htr3
  obtain ⟨_, h7, h8, htr4⟩ := run_bind_some_sl h6
  rw [(run_sendMessage_eq_sl _ _).2] at h8 htr4
  obtain ⟨doneIdx, h9, h10, htr5⟩ := run_bind_some_sl h8
  have htl : ∀ tr' : ExecTrace, ((DY.Libsignal.TripleRatchet.traceLength).run tr').2.val = tr' :=
    fun tr' => by simp [DY.Libsignal.TripleRatchet.traceLength, DY.Traceful.run_mk]
  rw [htl] at h10 htr5
  obtain ⟨_, h11, h12, htr6⟩ := run_bind_some_sl h10
  rw [(run_logEvent_eq_sl _ _).2] at h12 htr6
  obtain ⟨_, h13, h14, htr7⟩ := run_bind_some_sl h12
  rw [(run_logEvent_eq_sl _ _).2] at h14 htr7
  obtain ⟨_, h15, h16, htr8⟩ := run_bind_some_sl h14
  rw [(run_logEvent_eq_sl _ _).2] at h16 htr8
  rw [(run_storeLocalState_eq_sl (S := TRState) _ _ _).2] at htr8
  rw [htr1, htr2, htr3, htr4, htr5, htr6, htr7, htr8]
  dsimp only [DY.Libsignal.PQXDH.aliceAgreement]
  have hlen1 : (tr_k.append (RndE 32)).length = tr_k.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlen2 : tr2.length = tr_k.length + 2 := by
    simp [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hm_ek : MemoGe32 interp S g trN (randTerm tr_k.length 32) := memoGe32_rand fun _ => hr0
  have hm_ent : MemoGe32 interp S g trN (randTerm (tr_k.append (RndE 32)).length 32) :=
    memoGe32_rand fun _ => by rw [hlen1]; exact hr1
  have hm_dhs : MemoGe32 interp S g trN (randTerm tr2.length 32) :=
    memoGe32_rand fun _ => by rw [hlen2]; exact hr2
  have hm_ikASk : MemoGe32 interp S g trN ikASk := hinv.2.2.1 idStateIdx _ hikA.1
  obtain ⟨honB, hregB⟩ := hikB.1
  have hm_ikB : MemoGe32 interp S g trN ikB := hinv.2.2.2.2 regIdxB b ikB vkB honB hregB
  have hm_spk : MemoGe32 interp S g trN spk := trMemoGe32_getMessageSentAt hinv hspk.1
  have hm_pqpk : MemoGe32 interp S g trN pqpk := trMemoGe32_getMessageSentAt hinv hpq.1
  have hm_kem := memoGe32_kemEncap hreal (hpq_len pqpk hpq.1) hm_pqpk hm_ent
  have hm_keys := memoGe32_pqxdhKdf (memoGe32_pqxdhIkm
    (dh4 := Option.map (agree · (randTerm tr_k.length 32)) opk)
    (memoGe32_agree hc hm_spk hm_ikASk)
    (memoGe32_agree hc hm_ikB hm_ek)
    (memoGe32_agree hc hm_spk hm_ek)
    (fun d hd => by
      cases opk with
      | none => simp only [Option.map_none] at hd; cases hd
      | some p =>
        simp only [Option.map_some, Option.some.injEq] at hd; subst hd
        exact memoGe32_agree hc (hopk p rfl) hm_ek)
    hm_kem.2)
  have hm_cc := memoGe32_createChain hc hm_keys.1 hm_spk hm_dhs
  refine trMemoGe32_append_trSt a _
    (trMemoGe32_append_cEv _
      (trMemoGe32_append_trEv_nonSkipped _ (fun _ _ _ _ _ _ h => by cases h)
        (trMemoGe32_append_pqEv _
          (trMemoGe32_append_net
            (trMemoGe32_append_net
              (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ (trMemoGe32_append_rnd _ hinv)))
              (memoGe32_dhPk hc hm_ek))
            hm_kem.1)
          (fun _ _ _ _ h => by cases h)))) ?_
  intro f hf
  simp only [trStateFields, initAliceState, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf
  rcases hf with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · exact memoGe32_serializedIk (memoGe32_dhPk hc hm_ikASk)
  · exact memoGe32_serializedIk hm_ikB
  · exact hm_cc.1
  · exact hm_dhs
  · exact hm_cc.2
  · exact memoGe32_concat (memoGe32_dhPk hc hm_dhs) hm_keys.1
  · exact memoGe32_spqrInit hm_keys.2.2 (memoGe32_lit interp S g trN _)
  · exact hm_spk
  · exact hm_keys.2.1

private theorem exposures_kind_leak_sl {tr tr' : ExecTrace} {u : VisEntry}
    (hu : u ∈ exposures tr tr') : u.kind = .leak := by
  unfold exposures at hu
  rcases List.mem_append.mp hu with h1 | h2
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h1
    unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
    cases hget : tr'.getEventAt PQXDHEvent j with
    | none => rw [hget] at hj; cases hj
    | some ev =>
      rw [hget] at hj
      cases ev <;> simp only [Option.some.injEq, reduceCtorEq] at hj
      all_goals (subst hj; rfl)
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h2
    unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
    cases hget : tr'.getEventAt TREvent j with
    | none => rw [hget] at hj; cases hj
    | some ev =>
      rw [hget] at hj
      cases ev <;> simp only [Option.some.injEq, reduceCtorEq] at hj
      all_goals (subst hj; rfl)

private theorem trMemoGe32_compromise_core {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr_k : ExecTrace}
    (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind)
    (mkEv : DY.Bytes → PQXDHEvent)
    (hnid : ∀ sk q ikPk vk hon, mkEv sk ≠ .IdentityRegistered q ikPk vk hon)
    (hinv : TrMemoGe32 interp S g trN tr_k) :
    TrMemoGe32 interp S g trN
      ((do let sk ← DY.Libsignal.PQXDH.getKey p idx k
           DY.ProtocolEvent.logEvent (mkEv sk)
           DY.Network.sendMessage sk).run tr_k).2.val := by
  rw [DY.Traceful.run_bind]
  cases h1 : (DY.Libsignal.PQXDH.getKey p idx k).run tr_k with
  | mk o tr1 =>
    have ht1 : tr1.val = tr_k := by
      have := run_getKey_tr_eq_sl p idx k tr_k; rw [h1] at this; exact this
    cases o with
    | none => dsimp only; rw [ht1]; exact hinv
    | some sk =>
      have hgk : tr_k.getLocalStateAt PQXDHState idx = some ⟨p, { kind := k, sk := sk }⟩ :=
        (run_getKey_some_sl (by rw [h1])).1
      dsimp only; rw [ht1, DY.Traceful.run_bind]
      have hl := run_logEvent_eq_sl (mkEv sk) tr_k
      cases h2 : (DY.ProtocolEvent.logEvent (mkEv sk)).run tr_k with
      | mk o2 tr2 =>
        rw [h2] at hl; dsimp only at hl; rcases hl with ⟨rfl, ht2⟩
        dsimp only; rw [ht2, (run_sendMessage_eq_sl sk _).2]
        exact trMemoGe32_append_net
          (trMemoGe32_append_pqEv _ hinv (fun q ikPk vk hon h => absurd h (hnid sk q ikPk vk hon)))
          (hinv.2.2.1 idx _ hgk)

private theorem trMemoGe32_envStep {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {trN tr_k : ExecTrace}
    {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hinv : TrMemoGe32 interp S g trN tr_k)
    (hEnv : DY.Libsignal.Composed.Refinement.Keygen.EnvMatchesKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks S g tr_k s ev v) :
    TrMemoGe32 interp S g trN (s.next tr_k) ∧ (∀ u ∈ v, u.kind ≠ .send ∧ u.kind ≠ .pt) := by
  cases ev with
  | leak p k =>
    obtain ⟨_, his, _, hv_eq, _, _, _⟩ := hEnv
    have hvis_ne : ∀ u ∈ v, u.kind ≠ .send ∧ u.kind ≠ .pt := by
      intro u hu
      rw [hv_eq] at hu
      cases s <;> simp [DY.Libsignal.Composed.Refinement.Keygen.IsLeakKg] at his <;>
        simp [stepView] at hu
      all_goals (have hk := exposures_kind_leak_sl hu; rw [hk]; exact ⟨by decide, by decide⟩)
    refine ⟨?_, hvis_ne⟩
    cases s with
    | compromiseIK q idx =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.compromiseIK.reachability (q, idx) tr_k]
      exact trMemoGe32_compromise_core q idx .identity (fun sk => .CompromisedIK q (DY.DiffieHellman.dhPk sk))
        (fun _ _ _ _ _ h => by cases h) hinv
    | compromiseSPK b idx =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr_k]
      exact trMemoGe32_compromise_core b idx .signedPrekey (fun sk => .CompromisedSPK b (DY.DiffieHellman.dhPk sk))
        (fun _ _ _ _ _ h => by cases h) hinv
    | compromisePQSPK b idx =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr_k]
      exact trMemoGe32_compromise_core b idx .pqPrekey (fun sk => .CompromisedPQSPK b (DY.PQKem.kemPk sk))
        (fun _ _ _ _ _ h => by cases h) hinv
    | compromiseOPK b idx =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr_k]
      dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability]
      unfold DY.Libsignal.PQXDH.compromiseOPK
      rw [DY.Traceful.run_bind]
      cases h1 : (DY.Libsignal.PQXDH.getKey b idx .oneTimePrekey).run tr_k with
      | mk o tr1 =>
        have ht1 : tr1.val = tr_k := by
          have := run_getKey_tr_eq_sl b idx .oneTimePrekey tr_k; rw [h1] at this; exact this
        cases o with
        | none => dsimp only; rw [ht1]; exact hinv
        | some opk =>
          have hgk := (run_getKey_some_sl (by rw [h1])).1
          dsimp only; rw [ht1, DY.Traceful.run_bind]
          unfold DY.Libsignal.TripleRatchet.guardTrace
          rw [DY.Traceful.run_mk]
          split_ifs
          · dsimp only; rw [DY.Traceful.run_bind]
            have hl := run_logEvent_eq_sl (PQXDHEvent.CompromisedOPK b (DY.DiffieHellman.dhPk opk)) tr_k
            cases h2 : (DY.ProtocolEvent.logEvent (PQXDHEvent.CompromisedOPK b (DY.DiffieHellman.dhPk opk))).run tr_k with
            | mk o2 tr2 =>
              rw [h2] at hl; dsimp only at hl; rcases hl with ⟨rfl, ht2⟩
              dsimp only; rw [ht2, (run_sendMessage_eq_sl opk _).2]
              exact trMemoGe32_append_net
                (trMemoGe32_append_pqEv _ hinv (fun _ _ _ _ h => by cases h)) (hinv.2.2.1 idx _ hgk)
          · exact hinv
    | exposeKey me idx comp =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, comp) tr_k]
      dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]
      unfold DY.Libsignal.TripleRatchet.exposeKey
      rw [DY.Traceful.run_bind]
      cases h1 : (DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr_k with
      | mk o tr1 =>
        have ht1 : tr1.val = tr_k := by
          have := run_getLocalState_tr_eq_sl (S := TRState) me idx tr_k; rw [h1] at this; exact this
        cases o with
        | none => dsimp only; rw [ht1]; exact hinv
        | some st =>
          have hst := (run_getLocalState_some_sl (S := TRState) (by rw [h1])).1
          dsimp only; rw [ht1]
          have hlog_send : ∀ (ev' : TREvent) (val : DY.Bytes),
              (∀ s pk n seed rIdx srcIdx, ev' ≠ .SkippedKeyStored s pk n seed rIdx srcIdx) →
              MemoGe32 interp S g trN val →
              TrMemoGe32 interp S g trN
                ((do DY.ProtocolEvent.logEvent ev'; DY.Network.sendMessage val).run tr_k).2.val := by
            intro ev' val hns hval
            rw [DY.Traceful.run_bind]
            have hl := run_logEvent_eq_sl ev' tr_k
            cases h2 : (DY.ProtocolEvent.logEvent ev').run tr_k with
            | mk o2 tr2 =>
              rw [h2] at hl; dsimp only at hl; rcases hl with ⟨rfl, ht2⟩
              dsimp only; rw [ht2, (run_sendMessage_eq_sl val _).2]
              exact trMemoGe32_append_net (trMemoGe32_append_trEv_nonSkipped ev' hns hinv) hval
          cases comp with
          | rk =>
            exact hlog_send _ st.rk (fun _ _ _ _ _ _ h => by cases h) (hinv.2.1 idx _ hst _ (by simp [trStateFields]))
          | dhs =>
            exact hlog_send _ st.dhs (fun _ _ _ _ _ _ h => by cases h) (hinv.2.1 idx _ hst _ (by simp [trStateFields]))
          | cks =>
            exact hlog_send _ st.cks (fun _ _ _ _ _ _ h => by cases h) (hinv.2.1 idx _ hst _ (by simp [trStateFields]))
          | ckr pk =>
            dsimp only
            cases hf : DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
            | none => dsimp only; rw [DY.Traceful.run_failure]; exact hinv
            | some c =>
              dsimp only
              unfold DY.Libsignal.TripleRatchet.findRecvChain at hf
              exact hlog_send _ c.chainKey (fun _ _ _ _ _ _ h => by cases h)
                (hinv.2.1 idx _ hst _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨c, List.mem_of_find?_eq_some hf, by simp⟩)))
    | exposeSpqr me idx =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr_k]
      dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability]
      unfold DY.Libsignal.TripleRatchet.exposeSpqr
      rw [DY.Traceful.run_bind]
      cases h1 : (DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr_k with
      | mk o tr1 =>
        have ht1 : tr1.val = tr_k := by
          have := run_getLocalState_tr_eq_sl (S := TRState) me idx tr_k; rw [h1] at this; exact this
        cases o with
        | none => dsimp only; rw [ht1]; exact hinv
        | some st =>
          have hst := (run_getLocalState_some_sl (S := TRState) (by rw [h1])).1
          dsimp only; rw [ht1, DY.Traceful.run_bind]
          have hl := run_logEvent_eq_sl (TREvent.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx) tr_k
          cases h2 : (DY.ProtocolEvent.logEvent (TREvent.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)).run tr_k with
          | mk o2 tr2 =>
            rw [h2] at hl; dsimp only at hl; rcases hl with ⟨rfl, ht2⟩
            dsimp only; rw [ht2, (run_sendMessage_eq_sl st.spqr _).2]
            exact trMemoGe32_append_net
              (trMemoGe32_append_trEv_nonSkipped _ (fun _ _ _ _ _ _ h => by cases h) hinv)
              (hinv.2.1 idx _ hst _ (by simp [trStateFields]))
    | exposeSkipped skIdx =>
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr_k]
      dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability]
      unfold DY.Libsignal.TripleRatchet.exposeSkipped
      rw [DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk]
      cases hat : (tr_k.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
      | none => exact hinv
      | some e =>
        dsimp only
        cases hev : e.ev with
        | SkippedKeyStored s pk n seed rIdx srcIdx =>
          dsimp only; rw [DY.Traceful.run_bind]
          unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
          split_ifs
          · dsimp only; rw [DY.Traceful.run_bind]
            have hl := run_logEvent_eq_sl (TREvent.ExposedMK s seed n rIdx) tr_k
            cases h2 : (DY.ProtocolEvent.logEvent (TREvent.ExposedMK s seed n rIdx)).run tr_k with
            | mk o2 tr2 =>
              rw [h2] at hl; dsimp only at hl; rcases hl with ⟨rfl, ht2⟩
              dsimp only; rw [ht2, (run_sendMessage_eq_sl seed _).2]
              have hsk_at : tr_k.getEventAt TREvent skIdx = some (.SkippedKeyStored s pk n seed rIdx srcIdx) := by
                rw [DY.Trace.getEventAt_eq_1, hat]; dsimp only; rw [hev]
              exact trMemoGe32_append_net
                (trMemoGe32_append_trEv_nonSkipped _ (fun _ _ _ _ _ _ h => by cases h) hinv)
                (hinv.2.2.2.1 skIdx s pk n seed rIdx srcIdx hsk_at)
          · exact hinv
        | _ => rw [DY.Traceful.run_failure]; exact hinv
    | _ => simp [DY.Libsignal.Composed.Refinement.Keygen.IsLeakKg] at his
  | breakDH =>
    rcases hEnv with ⟨rfl, rfl⟩
    refine ⟨?_, fun _ hu => by cases hu⟩
    unfold Step.next Step.toInput
    rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.breakDH.reachability () tr_k]
    dsimp only [DY.Libsignal.PQXDH.breakDH.reachability]
    unfold DY.Libsignal.PQXDH.breakDH
    rw [(run_logEvent_eq_sl _ _).2]
    exact trMemoGe32_append_pqEv _ hinv (fun _ _ _ _ h => by cases h)
  | breakKEM =>
    rcases hEnv with ⟨rfl, rfl⟩
    refine ⟨?_, fun _ hu => by cases hu⟩
    unfold Step.next Step.toInput
    rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.breakKEM.reachability () tr_k]
    dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability]
    unfold DY.Libsignal.PQXDH.breakKEM
    rw [(run_logEvent_eq_sl _ _).2]
    exact trMemoGe32_append_pqEv _ hinv (fun _ _ _ _ h => by cases h)
  | invertDH pk sk =>
    obtain ⟨h, rfl, hok, _, hv_eq, _, _, _⟩ := hEnv
    refine ⟨?_, fun u hu => ?_⟩
    · unfold Step.ok Step.toInput at hok
      rw [stepIn_ok_eq_sl DY.Libsignal.PQXDH.invertDH.reachability h tr_k] at hok
      obtain ⟨ret, hrun⟩ := Option.isSome_iff_exists.mp hok
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.invertDH.reachability h tr_k]
      dsimp only [DY.Libsignal.PQXDH.invertDH.reachability] at hrun ⊢
      unfold DY.Libsignal.PQXDH.invertDH at hrun ⊢
      obtain ⟨_, h1, h2, htr1⟩ := run_bind_some_sl hrun
      rw [(run_guardTrace_some_sl h1).2] at h2 htr1
      obtain ⟨pkT, h3, h4, htr2⟩ := run_bind_some_sl h2
      have hpk := run_receiveMessage_some_sl h3
      rw [hpk.2] at h4 htr2
      cases hex : DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pkT) with
      | none => rw [hex, DY.Traceful.run_failure] at h4; cases h4
      | some skT =>
        rw [hex] at h4 htr2; dsimp only at h4 htr2
        rw [(run_sendMessage_eq_sl skT tr_k).2] at htr2
        rw [htr1, htr2]
        have hm_pk : MemoGe32 interp S g trN pkT := trMemoGe32_getMessageSentAt hinv hpk.1
        have hm_norm : MemoGe32 interp S g trN (DY.X25519.normalizeX25519Key pkT) :=
          memoGe32_normalizeX25519Key hm_pk
        have hskT : MemoGe32 interp S g trN skT := by
          unfold DY.Libsignal.PQXDH.extractDhSecretKey at hex
          cases hv : (DY.X25519.normalizeX25519Key pkT).view? DY.DiffieHellman.DhPk.SubF with
          | none => rw [hv] at hex; cases hex
          | some dp =>
            rw [hv] at hex; simp only [Option.some.injEq] at hex; subst hex
            have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (DY.X25519.normalizeX25519Key pkT)
            rw [hv] at hp; dsimp only at hp; rw [← hp] at hm_norm
            exact memoGe32_of_dhPk hm_norm
        exact trMemoGe32_append_net hinv hskT
    · rw [hv_eq] at hu; unfold invertEntryKg at hu
      cases hls : lastSent tr_k ((Step.invertDH h).next tr_k) with
      | none => rw [hls] at hu; cases hu
      | some m =>
        rw [hls] at hu; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hu
        subst hu; exact ⟨by dsimp only; decide, by dsimp only; decide⟩
  | invertKEM pk sk =>
    obtain ⟨h, rfl, hok, _, hv_eq, _, _, _⟩ := hEnv
    refine ⟨?_, fun u hu => ?_⟩
    · unfold Step.ok Step.toInput at hok
      rw [stepIn_ok_eq_sl DY.Libsignal.PQXDH.invertKEM.reachability h tr_k] at hok
      obtain ⟨ret, hrun⟩ := Option.isSome_iff_exists.mp hok
      unfold Step.next Step.toInput
      rw [stepIn_next_eq_sl DY.Libsignal.PQXDH.invertKEM.reachability h tr_k]
      dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability] at hrun ⊢
      unfold DY.Libsignal.PQXDH.invertKEM at hrun ⊢
      obtain ⟨_, h1, h2, htr1⟩ := run_bind_some_sl hrun
      rw [(run_guardTrace_some_sl h1).2] at h2 htr1
      obtain ⟨pkT, h3, h4, htr2⟩ := run_bind_some_sl h2
      have hpk := run_receiveMessage_some_sl h3
      rw [hpk.2] at h4 htr2
      obtain ⟨skT, h5, h6, htr3⟩ := run_bind_some_sl h4
      have hinvK : pkT = DY.PQKem.kemPk skT ∧
          ((liftM (DY.PQKem.invertKemPublicKey pkT) : Traceful DY.Bytes).run tr_k).2.val = tr_k := by
        dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h5 ⊢
        rw [DY.Traceful.run_mk] at h5 ⊢
        cases hkem : DY.PQKem.invertKemPublicKey pkT with
        | none => rw [hkem] at h5; cases h5
        | some sk' =>
          rw [hkem] at h5; injection h5 with hsk; subst hsk
          exact ⟨kemPkInvert_eq_some hkem, rfl⟩
      rw [hinvK.2] at h6 htr3
      rw [(run_sendMessage_eq_sl skT tr_k).2] at htr3
      rw [htr1, htr2, htr3]
      have hm_pk : MemoGe32 interp S g trN pkT := trMemoGe32_getMessageSentAt hinv hpk.1
      rw [hinvK.1] at hm_pk
      exact trMemoGe32_append_net hinv (memoGe32_of_kemPk hm_pk)
    · rw [hv_eq] at hu; unfold invertEntryKg at hu
      cases hls : lastSent tr_k ((Step.invertKEM h).next tr_k) with
      | none => rw [hls] at hu; cases hu
      | some m =>
        rw [hls] at hu; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hu
        subst hu; exact ⟨by dsimp only; decide, by dsimp only; decide⟩
  | registerCorrupt _ _ => exact hEnv.elim

/-! ### 1d. Induction on `MatchesEventsAtKeygen` for Prefixes With No Exit-0 `.send`/`.recv` -/

/-- Returns `true` iff `evs` contains no exit-0 `.send` and no exit-0 `.recv` event. -/
@[expose] def checkNoExit0SendRecv : List CliEventKg → Bool
  | [] => true
  | .clear _ :: rest => checkNoExit0SendRecv rest
  | .env _ :: rest => checkNoExit0SendRecv rest
  | .run ev :: rest =>
    let ok := match ev.cmd, ev.exit with
      | .send _, some (0, _) => false
      | .recv _, some (0, _) => false
      | _, _ => true
    ok && checkNoExit0SendRecv rest

private theorem stepsWF_append_sl {ss1 ss2 : List Step} {tr : ExecTrace} :
    StepsWF (ss1 ++ ss2) tr ↔ StepsWF ss1 tr ∧ StepsWF ss2 (runSteps ss1 tr) := by
  induction ss1 generalizing tr with
  | nil => simp [StepsWF, runSteps]
  | cons s ss ih => simp only [List.cons_append, StepsWF, runSteps, ih, and_assoc]

private theorem aliceStart_newRandoms_sl {a b : Participant} {idStateIdx regIdxB : Nat}
    {hb : BundleHandles} {tr_k : ExecTrace} (hok : (Step.aliceStart a b idStateIdx regIdxB hb).ok tr_k = true) :
    (newRandoms tr_k ((Step.aliceStart a b idStateIdx regIdxB hb).next tr_k)).map (·.1) =
      [randTerm tr_k.length 32, randTerm (tr_k.length + 1) 32, randTerm (tr_k.length + 2) 32] := by
  have hok' : ((aliceStart a b idStateIdx regIdxB hb).run tr_k).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq_sl DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, hb) tr_k] at hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold Step.next Step.toInput
  rw [stepIn_next_eq_sl DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, hb) tr_k]
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability]
  unfold aliceStart at hrun ⊢
  obtain ⟨o, h1, h2, htr1⟩ := run_bind_some_sl hrun
  have htr_ah : ((aliceHandshake a b idStateIdx regIdxB hb).run tr_k).2.val =
      (tr_k.append (RndE 32)).append (RndE 32) := by
    unfold aliceHandshake at h1 ⊢
    obtain ⟨ikASk, ha1, ha2, hta1⟩ := run_bind_some_sl h1; rw [(run_getKey_some_sl ha1).2] at ha2 hta1
    obtain ⟨⟨ikB, vkB⟩, ha3, ha4, hta2⟩ := run_bind_some_sl ha2; rw [(run_lookupIdentity_some_sl ha3).2] at ha4 hta2
    obtain ⟨spk, ha5, ha6, hta3⟩ := run_bind_some_sl ha4; rw [(run_receiveMessage_some_sl ha5).2] at ha6 hta3
    obtain ⟨spkSig, ha7, ha8, hta4⟩ := run_bind_some_sl ha6; rw [(run_receiveMessage_some_sl ha7).2] at ha8 hta4
    obtain ⟨pqpk, ha9, ha10, hta5⟩ := run_bind_some_sl ha8; rw [(run_receiveMessage_some_sl ha9).2] at ha10 hta5
    obtain ⟨pqSig, ha11, ha12, hta6⟩ := run_bind_some_sl ha10; rw [(run_receiveMessage_some_sl ha11).2] at ha12 hta6
    obtain ⟨_, ha12a, ha12b, hta6a⟩ := run_bind_some_sl ha12; rw [(run_guard_some_sl ha12a).2] at ha12b hta6a
    obtain ⟨_, ha12c, ha12d, hta6b⟩ := run_bind_some_sl ha12b; rw [(run_guard_some_sl ha12c).2] at ha12d hta6b
    have htr_tail : ∀ (opk : Option DY.Bytes),
        ((do let ek ← DY.Random.genRand 32
             guard (!DY.X25519.x25519LowOrder spk)
             guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
             let entropy ← DY.Random.genRand 32
             let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASk ek ikB spk pqpk opk entropy
             pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB := ikB, spk := spk, pqpk := pqpk, opk := opk,
                     ek := DY.DiffieHellman.dhPk ek, ct := ct, keys := keys } :
               DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).1 = some o →
        ((do let ek ← DY.Random.genRand 32
             guard (!DY.X25519.x25519LowOrder spk)
             guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
             let entropy ← DY.Random.genRand 32
             let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASk ek ikB spk pqpk opk entropy
             pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB := ikB, spk := spk, pqpk := pqpk, opk := opk,
                     ek := DY.DiffieHellman.dhPk ek, ct := ct, keys := keys } :
               DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val =
          (tr_k.append (RndE 32)).append (RndE 32) := by
      intro opk ha14
      obtain ⟨_, ha15, ha16, hta8⟩ := run_bind_some_sl ha14; rw [(run_genRand_eq_sl 32 tr_k).2] at ha16 hta8
      obtain ⟨_, ha17, ha18, hta9⟩ := run_bind_some_sl ha16; rw [(run_guard_some_sl ha17).2] at ha18 hta9
      obtain ⟨_, ha19, ha20, hta10⟩ := run_bind_some_sl ha18; rw [(run_guard_some_sl ha19).2] at ha20 hta10
      obtain ⟨_, ha21, ha22, hta11⟩ := run_bind_some_sl ha20
      rw [(run_genRand_eq_sl 32 (tr_k.append (RndE 32))).2] at ha22 hta11
      exact hta8.trans (hta9.trans (hta10.trans (hta11.trans (by simp [DY.Traceful.run_pure]))))
    have hta7 :
        ((have __do_jp := fun (opk : Option DY.Bytes) => do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASk ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB := ikB, spk := spk, pqpk := pqpk, opk := opk,
                    ek := DY.DiffieHellman.dhPk ek, ct := ct, keys := keys } :
              DY.Libsignal.PQXDH.AliceHandshakeOut)
          match hb.opk with
          | some i => do let x ← DY.Network.receiveMessage i; __do_jp (some x)
          | none => __do_jp none).run tr_k).2.val = (tr_k.append (RndE 32)).append (RndE 32) := by
      cases hopk_hb : hb.opk with
      | none => rw [hopk_hb] at ha12d; exact htr_tail none ha12d
      | some oi =>
        rw [hopk_hb] at ha12d
        obtain ⟨m, hm1, hm2, htm⟩ := run_bind_some_sl ha12d
        rw [(run_receiveMessage_some_sl hm1).2] at hm2 htm
        exact htm.trans (htr_tail (some m) hm2)
    exact hta1.trans (hta2.trans (hta3.trans (hta4.trans (hta5.trans (hta6.trans
      (hta6a.trans (hta6b.trans hta7)))))))
  rw [htr_ah] at h2 htr1
  set tr2 := (tr_k.append (RndE 32)).append (RndE 32)
  obtain ⟨dhs, h3, h4, htr2⟩ := run_bind_some_sl h2; rw [(run_genRand_eq_sl 32 tr2).2] at h4 htr2
  obtain ⟨_, h5, h6, htr3⟩ := run_bind_some_sl h4; rw [(run_sendMessage_eq_sl _ _).2] at h6 htr3
  obtain ⟨_, h7, h8, htr4⟩ := run_bind_some_sl h6; rw [(run_sendMessage_eq_sl _ _).2] at h8 htr4
  obtain ⟨doneIdx, h9, h10, htr5⟩ := run_bind_some_sl h8
  have htl : ∀ tr' : ExecTrace, ((DY.Libsignal.TripleRatchet.traceLength).run tr').2.val = tr' :=
    fun tr' => by simp [DY.Libsignal.TripleRatchet.traceLength, DY.Traceful.run_mk]
  rw [htl] at h10 htr5
  obtain ⟨_, h11, h12, htr6⟩ := run_bind_some_sl h10; rw [(run_logEvent_eq_sl _ _).2] at h12 htr6
  obtain ⟨_, h13, h14, htr7⟩ := run_bind_some_sl h12; rw [(run_logEvent_eq_sl _ _).2] at h14 htr7
  obtain ⟨_, h15, h16, htr8⟩ := run_bind_some_sl h14; rw [(run_logEvent_eq_sl _ _).2] at h16 htr8
  rw [(run_storeLocalState_eq_sl (S := TRState) _ _ _).2] at htr8
  let stA := initAliceState b (serializedIk o.ikA) (serializedIk o.ikB) dhs o.spk o.keys.rk o.keys.ck o.keys.pqr
  set trN' := (((((((((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE o.ek)).append
    (NetE o.ct)).append (EvE (PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (⟨TREvent.InitSession a b (DY.DiffieHellman.dhPk dhs) o.spk⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append
    (⟨ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)).append
    (⟨⟨a, stA⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)))
  rw [htr1, htr2, htr3, htr4, htr5, htr6, htr7, htr8]
  have hlen : trN'.length = tr_k.length + 9 := by
    simp [trN', DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hni : newIndices tr_k trN' =
      [tr_k.length, tr_k.length + 1, tr_k.length + 2, tr_k.length + 3,
       tr_k.length + 4, tr_k.length + 5, tr_k.length + 6, tr_k.length + 7, tr_k.length + 8] := by
    unfold newIndices
    rw [hlen, show tr_k.length + 9 - tr_k.length = 9 by omega]
    simp only [List.range']
  have hlt_app : ∀ {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) (i : Nat),
      i < tr.length →
      ((tr.append e).at? i : Option DY.Random.ExecEntryT) = (tr.at? i : Option DY.Random.ExecEntryT) :=
    fun tr e _ hi => at?_append_of_lt tr e hi
  have hat_proj : ∀ {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) (i : Nat)
      (res : Option DY.Random.ExecEntryT),
      i = tr.length →
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Random.ExecEntryT) = res →
      ((tr.append e).at? i : Option DY.Random.ExecEntryT) = res := by
    intro E1 _ tr e i res hi hp
    subst hi
    rw [DY.Trace.append_eq_1]
    have hlt' : tr.length < (tr.snoc (DY.TraceEntryHas.inj e)).length := by simp [DY.Trace.length_eq_2]
    simp only [DY.Trace.at?, hlt', ↓reduceDIte, DY.Trace.at_eq_2]
    exact hp
  have hat0 : (trN'.at? tr_k.length : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    dsimp only [trN']
    rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
    exact at?_append_eq _ _
  have hat1 : (trN'.at? (tr_k.length + 1) : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    dsimp only [trN']
    rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
    exact hat_proj _ _ _ (some (RndE 32)) (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
  have hat2 : (trN'.at? (tr_k.length + 2) : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    dsimp only [trN']
    rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
    exact hat_proj _ _ _ (some (RndE 32)) (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
  have hat_none : ∀ d, 3 ≤ d → d < 9 → (trN'.at? (tr_k.length + d) : Option DY.Random.ExecEntryT) = none := by
    intro d hd1 hd2
    have hcases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    dsimp only [trN']
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      exact hat_proj _ _ _ none (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
    · rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      exact hat_proj _ _ _ none (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
    · rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      exact hat_proj _ _ _ none (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
    · rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      exact hat_proj _ _ _ none (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
    · rw [hlt_app _ _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      exact hat_proj _ _ _ none (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
    · exact hat_proj _ _ _ none (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) rfl
  unfold newRandoms; rw [hni]
  simp only [List.filterMap_cons, List.filterMap_nil, hat0, hat1, hat2,
    hat_none 3 (by decide) (by decide), hat_none 4 (by decide) (by decide),
    hat_none 5 (by decide) (by decide), hat_none 6 (by decide) (by decide),
    hat_none 7 (by decide) (by decide), hat_none 8 (by decide) (by decide),
    Option.map_some, Option.map_none, List.map_cons, List.map_nil]

private theorem trMemoGe32_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {trN : ExecTrace} {visN : List VisEntry}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hgwf : GhostWFKeygen ks g visN)
    {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr_k : ExecTrace} {ss_rem : List Step} {evs_rem : List CliEventKg} {vis_rem : List VisEntry}
    (hm : MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g
      idsKg bobBk tr_k ss_rem evs_rem vis_rem) :
    StepsWF ss_rem tr_k →
    runSteps ss_rem tr_k ≤ trN →
    (∀ u ∈ vis_rem, u ∈ visN) →
    checkNoExit0SendRecv evs_rem = true →
    TrMemoGe32 interp S g trN tr_k →
    TrMemoGe32 interp S g trN (runSteps ss_rem tr_k) ∧
    (∀ u ∈ vis_rem, u.kind ≠ .send ∧ u.kind ≠ .pt) := by
  induction hm with
  | nil hss =>
    intro hwf hle _ _ hinv
    exact ⟨trMemoGe32_invisible hss hwf hle hinv, fun _ hu => by cases hu⟩
  | @run0 _ _ _ pre ss' evKg evsKg' vs hpre _ hrest ih =>
    intro hwf hle hvis_sub hno hinv
    obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_append_sl.mp hwf
    rw [runSteps_append] at hle ⊢
    have hle_pre : runSteps pre _ ≤ trN := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle
    have hno' : checkNoExit0SendRecv evsKg' = true := by
      unfold checkNoExit0SendRecv at hno; exact (Bool.and_eq_true _ _ |>.mp hno).2
    exact ih hwf_ss hle hvis_sub hno' (trMemoGe32_invisible hpre hwf_pre hle_pre hinv)
  | clear hrest ih =>
    intro hwf hle hvis_sub hno hinv
    exact ih hwf hle hvis_sub hno hinv
  | env hpre henv hrest ih =>
    intro hwf hle hvis_sub hno hinv
    obtain ⟨hwf_pre, _, _, hwf_ss⟩ := stepsWF_append_sl.mp hwf
    rw [runSteps_append, runSteps] at hle ⊢
    have hle_s : _ ≤ trN := DY.Trace.le_trans _ _ _ (runSteps_le _ _) hle
    have hle_pre : _ ≤ trN := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle_s
    have hinv_pre := trMemoGe32_invisible hpre hwf_pre hle_pre hinv
    obtain ⟨hinv_next, hvis_v⟩ := trMemoGe32_envStep hinv_pre henv
    obtain ⟨hinv_end, hvis_vs⟩ := ih hwf_ss hle
      (fun u hu => hvis_sub u (List.mem_append_right _ hu)) hno hinv_next
    refine ⟨hinv_end, fun u hu => ?_⟩
    rcases List.mem_append.mp hu with h1 | h2
    · exact hvis_v u h1
    · exact hvis_vs u h2
  | run1 hpre hrun hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre s ss' evKg evsKg' v vs
    intro hwf hle hvis_sub hno hinv
    obtain ⟨hwf_pre, _, _, hwf_ss⟩ := stepsWF_append_sl.mp hwf
    rw [runSteps_append, runSteps] at hle ⊢
    have hle_s : s.next (runSteps pre tr_k') ≤ trN := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle
    have hle_pre : runSteps pre tr_k' ≤ trN := DY.Trace.le_trans _ _ _ (step_le_next s _) hle_s
    have hinv_pre := trMemoGe32_invisible hpre hwf_pre hle_pre hinv
    obtain ⟨_, _, hfits, _, hok, ⟨out, hexit⟩, hvis_eq, inp, drs, outs, hv_split, hbme_inp, _, _, _, _⟩ := hrun
    unfold checkNoExit0SendRecv at hno
    rw [Bool.and_eq_true] at hno
    obtain ⟨hok_ev, hno_rest⟩ := hno
    cases hcmd : evKg.cmd with
    | keygen _ _ => rw [hcmd] at hfits; cases s <;> cases hfits
    | send _ => rw [hcmd, hexit] at hok_ev; cases hok_ev
    | recv _ => rw [hcmd, hexit] at hok_ev; cases hok_ev
    | init peer dir =>
      rw [hcmd] at hfits
      cases s with
      | aliceStart a b idStateIdx regIdxB hb =>
        set tr1 := runSteps pre tr_k'
        have hnr := aliceStart_newRandoms_sl hok
        have hv_alice : v = aliceVis tr1 ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1) hb ++
            exposures tr1 ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1) := by
          unfold stepView at hvis_eq; simp only [hok, ↓reduceIte] at hvis_eq; exact hvis_eq
        have hdraws_in : ∀ u ∈ aliceDraws (DY.Libsignal.Composed.Refinement.eventIdx
            DY.Libsignal.Composed.Refinement.isAliceDone tr1
              ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1))
            [randTerm tr1.length 32, randTerm (tr1.length + 1) 32, randTerm (tr1.length + 2) 32],
            u ∈ visN := by
          intro u hu
          apply hvis_sub u
          refine List.mem_append_left _ ?_
          rw [hv_alice]; refine List.mem_append_left _ ?_
          unfold aliceVis; rw [hnr]
          exact List.mem_cons_of_mem _ hu
        have hr0 : 32 ≤ (g.σ tr1.length 32).length := by
          have hu := hdraws_in (rngEntry (randTerm tr1.length 32)) (by simp [aliceDraws])
          have hlen := hgwf.1 _ hu rfl tr1.length 32 (by decide) (by simp [rngEntry])
          omega
        have hr1 : 32 ≤ (g.σ (tr1.length + 1) 32).length := by
          have hu := hdraws_in ⟨.rng, [randTerm (tr1.length + 1) 32], .kyberCoin 0, none⟩ (by
            simp [aliceDraws, DY.Libsignal.Composed.Refinement.kyberCoinEntries])
          have hlen := hgwf.1 _ hu rfl (tr1.length + 1) 32 (by decide) (by simp)
          omega
        have hr2 : 32 ≤ (g.σ (tr1.length + 2) 32).length := by
          have hu := hdraws_in { rngEntry (randTerm (tr1.length + 2) 32) with
              anchor := DY.Libsignal.Composed.Refinement.eventIdx
                DY.Libsignal.Composed.Refinement.isAliceDone tr1
                  ((Step.aliceStart a b idStateIdx regIdxB hb).next tr1) }
            (by simp [aliceDraws])
          have hlen := hgwf.1 _ hu rfl (tr1.length + 2) 32 (by decide) (by simp [rngEntry])
          omega
        have hpq_len : ∀ pqpk, tr1.getMessageSentAt hb.pqpk = some pqpk →
            (gamma interp S g pqpk).length = 1568 := by
          intro pqpk hpq_at
          have hinp_eq : inp = ⟨.recv, received tr1 ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
              .bundle, none⟩ := by
            rw [hv_split] at hv_alice; unfold aliceVis at hv_alice
            rw [List.cons_append] at hv_alice
            exact (List.cons.inj hv_alice).1
          rw [hinp_eq] at hbme_inp
          have hbun : DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg interp S g
              evKg.input (received tr1 ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList)) :=
            hbme_inp.2
          have ⟨t0, h0, t1, h1', t3, h3'⟩ :
              ∃ t0, tr1.getMessageSentAt hb.spk = some t0 ∧
              ∃ t1, tr1.getMessageSentAt hb.spkSig = some t1 ∧
              ∃ t3, tr1.getMessageSentAt hb.pqpkSig = some t3 := by
            have hok' : ((aliceStart a b idStateIdx regIdxB hb).run tr1).1.isSome = true := by
              unfold Step.ok Step.toInput at hok
              rwa [stepIn_ok_eq_sl DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, hb) tr1] at hok
            obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
            unfold aliceStart at hrun
            obtain ⟨_, ha0, _, _⟩ := run_bind_some_sl hrun
            unfold aliceHandshake at ha0
            obtain ⟨_, ha1, ha2, _⟩ := run_bind_some_sl ha0; rw [(run_getKey_some_sl ha1).2] at ha2
            obtain ⟨_, ha3, ha4, _⟩ := run_bind_some_sl ha2; rw [(run_lookupIdentity_some_sl ha3).2] at ha4
            obtain ⟨t0, ha5, ha6, _⟩ := run_bind_some_sl ha4
            have hr0' := run_receiveMessage_some_sl ha5; rw [hr0'.2] at ha6
            obtain ⟨t1, ha7, ha8, _⟩ := run_bind_some_sl ha6
            have hr1' := run_receiveMessage_some_sl ha7; rw [hr1'.2] at ha8
            obtain ⟨_, ha9, ha10, _⟩ := run_bind_some_sl ha8
            have hr2' := run_receiveMessage_some_sl ha9; rw [hr2'.2] at ha10
            obtain ⟨t3, ha11, _, _⟩ := run_bind_some_sl ha10
            exact ⟨t0, hr0'.1, t1, hr1'.1, t3, (run_receiveMessage_some_sl ha11).1⟩
          have ⟨hkpk_eq, hblen⟩ :
              DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input = kyberKey (gamma interp S g pqpk) ∧
              evKg.input.length = preKeyBundleByteLength := by
            cases hopk_o : hb.opk with
            | none =>
              simp only [received, List.cons_append, List.nil_append, hopk_o, Option.toList_none,
                List.filterMap_cons, List.filterMap_nil, h0, h1', hpq_at, h3',
                DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
                DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbun
              exact ⟨hbun.1.2.2.2.1, hbun.1.1⟩
            | some oi =>
              cases hoi : tr1.getMessageSentAt oi <;> (
                simp only [received, List.cons_append, List.nil_append, hopk_o, Option.toList_some,
                  List.filterMap_cons, List.filterMap_nil, h0, h1', hpq_at, h3', hoi,
                  DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
                  DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbun
                exact ⟨hbun.1.2.2.2.1, hbun.1.1⟩)
          have h1569 : (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input).length = 1569 := by
            unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub DY.Libsignal.Refinement.slice
            rw [List.length_take, List.length_drop, hblen]
            decide
          rw [hkpk_eq] at h1569
          unfold kyberKey at h1569
          simp only [List.length_cons] at h1569
          omega
        have hinv_next := trMemoGe32_aliceStart hc hreal hinv_pre hok hpq_len hr0 hr1 hr2
        obtain ⟨hinv_end, hvis_vs⟩ := ih hwf_ss hle
          (fun u hu => hvis_sub u (List.mem_append_right _ hu)) hno_rest hinv_next
        refine ⟨hinv_end, fun u hu => ?_⟩
        rcases List.mem_append.mp hu with h1 | h2
        · rw [hv_alice] at h1
          rcases List.mem_append.mp h1 with h1a | h1b
          · unfold aliceVis at h1a; rw [hnr] at h1a
            simp only [List.mem_cons, aliceDraws, List.mem_append, rngEntry,
              DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.mem_map, List.mem_range,
              List.take_succ_cons, List.take_zero, List.not_mem_nil, or_false] at h1a
            rcases h1a with rfl | (rfl | ⟨j, _, rfl⟩) | ⟨_, rfl, rfl⟩ <;>
              exact ⟨by dsimp only; decide, by dsimp only; decide⟩
          · have hk := exposures_kind_leak_sl h1b; rw [hk]; exact ⟨by decide, by decide⟩
        · exact hvis_vs u h2
      | _ => cases hfits

end MemoGe32Sec

/-! ## 2. Direct Keygen `.send` Collision Refutation & Computable Non-Valid-Recv Checker -/

/-- **Block 2 Direct Keygen Theorem (Zero Legacy Send Proof Required!):**
If `evs₁Kg` has no prior exit-0 `.send` or exit-0 `.recv` event (`checkNoExit0SendRecv evs₁Kg = true`),
and `ptBytes.length < 32`, then `MemoCollisionOnKeygen` on `[randTerm trN.length 32]` is
unconditionally false for every explanation `(gN, ssN, visN)` of `evs₁Kg`! -/
theorem not_memoCollisionOnKeygen_send_lt32_of_noPriorSendRecv {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ptBytes : HwBytes}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hnoSR : checkNoExit0SendRecv evs₁Kg = true)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ptBytes)
    (hpt_lt32 : ptBytes.length < 32) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp) gN
      (fun u => u.AttackerKnows (runTraceN ks ssN)) (runTraceN ks ssN) visN
      [randTerm (runTraceN ks ssN).length 32] [randTerm (runTraceN ks ssN).length 32] := by
  intro hcol
  let trN := runTraceN ks ssN
  have hsetup_inv := trMemoGe32_setup (trN := trN) hc hwf hexp.2.1 hnA hnB
  obtain ⟨hinv_end, hvis_no⟩ := trMemoGe32_of_matchesEventsAtKeygen hc hreal hexp.2.2.1
    hexp.2.2.2.2 hexp.2.2.2.1.2.2.1 (DY.Trace.le_refl trN) (fun _ h => h) hnoSR hsetup_inv
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, _, _, hx₁_pt, _, hbytes_eq⟩ := hcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx₁_new
  rw [gamma'_randTerm_nz_sl _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hx₁_new
  simp only [List.mem_singleton] at hx₁_new
  subst hx₁_new
  dsimp only at hx₁_pt hbytes_eq
  have hx₁_in_pts : randTerm trN.length 32 ∈ plaintextTermsKg visN ++ [randTerm trN.length 32] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hx₂_not_pt, hx₂_inj, hx₂_not_know⟩ := hx₁_pt hx₁_in_pts
  have hx₂_not_new : x₂ ∉ [randTerm trN.length 32].flatMap
      (fun t => (gamma' interp (realOpaqueSem interp) gN t).memo) := by
    intro hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem
    rw [gamma'_randTerm_nz_sl _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hmem
    simp only [List.mem_singleton] at hmem
    subst hmem; exact hx₂_not_pt hx₁_in_pts
  have hx₂_pre : x₂ ∈ (prefixTermsKeygen ks trN visN).flatMap
      (fun t => (gamma' interp (realOpaqueSem interp) gN t).memo) := by
    rcases List.mem_append.mp hx₂_terms with h1 | h2
    · exact h1
    · exact absurd h2 hx₂_not_new
  obtain ⟨w_t, hw_mem, hx₂_in_w⟩ := List.mem_flatMap.mp hx₂_pre
  have hge32 : 32 ≤ x₂.2.2.length := by
    unfold prefixTermsKeygen principalTermsKeygen at hw_mem
    rcases List.mem_append.mp hw_mem with hprin | hpt_m
    · rcases List.mem_append.mp hprin with hss_m | hsec_m
      · rcases List.mem_append.mp hss_m with hsend_m | hst_m
        · obtain ⟨v, hv_f, _⟩ := List.mem_flatMap.mp hsend_m
          rw [List.mem_filter] at hv_f
          exact absurd (beq_iff_eq.mp hv_f.2) (hvis_no v hv_f.1).1
        · obtain ⟨ls, hls_in, rfl⟩ := List.mem_map.mp hst_m
          obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hls_in
          obtain ⟨f, hf, hxf⟩ := serialize_localTR_memo_fields interp (realOpaqueSem interp) gN ls hx₂_in_w hx₂_inj
          exact hinv_end.2.1 i ls hget f hf x₂ hxf hx₂_inj hx₂_not_know
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec_m
        cases hget : trN.getLocalStateAt PQXDHState i with
        | none => rw [hget] at hi; cases hi
        | some ls =>
          rw [hget] at hi; injection hi with hser; subst hser
          have hxsk := serialize_pqxdh_memo_elim interp (realOpaqueSem interp) gN ls hx₂_in_w hx₂_inj
          exact hinv_end.2.2.1 i ls hget x₂ hxsk hx₂_inj hx₂_not_know
    · obtain ⟨v, hv_f, _⟩ := List.mem_flatMap.mp hpt_m
      rw [List.mem_filter] at hv_f
      exact absurd (beq_iff_eq.mp hv_f.2) (hvis_no v hv_f.1).2
  rw [← hbytes_eq, hpt_eq] at hge32
  omega

/-- Direct refutation of `NextEventCollidesKeygen` on `.send` (`ev.input.length < 32`) whenever
`evs₁Kg` has no prior exit-0 `.send` or `.recv` event. -/
theorem not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : CryptoVerification.SignalSession.Address}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hnoSR : checkNoExit0SendRecv evs₁Kg = true)
    (hcmd : ev.cmd = .send peer)
    (hpt_lt32 : ev.input.length < 32)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gN ssN visN evs₁Kg ev := by
  intro hnext
  unfold NextEventCollidesKeygen at hnext
  rw [hcmd] at hnext
  obtain ⟨hbme, hcol_all⟩ := hnext
  have hcol_gN := hcol_all gN ⟨rfl, visN, hexp⟩
  obtain ⟨_, hmap⟩ := hbme
  simp only [ptEntryAtKg, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  have hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ev.input := by
    rw [← hmap]; unfold gamma
    rw [gamma'_randTerm_nz_sl _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)]
  exact not_memoCollisionOnKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA hnB hnoSR
    hexp hpt_eq hpt_lt32 hcol_gN

/-- Computable checker guaranteeing that every run event in `evs` is either `.keygen`, `.init`,
rejected `.recv`, non-v4 `.recv`, or a `.send` of `< 32` bytes occurring before any exit-0 `.send`
or `.recv`. -/
@[expose] def checkCollisionFreeTraceKgGo (seenExit0SendRecv : Bool) : List CliEventKg → Bool
  | [] => true
  | .clear _ :: rest => checkCollisionFreeTraceKgGo seenExit0SendRecv rest
  | .env _ :: rest => checkCollisionFreeTraceKgGo seenExit0SendRecv rest
  | .run ev :: rest =>
    let thisOk := match ev.cmd with
      | .keygen _ _ => true
      | .init _ _ => true
      | .send _ => !seenExit0SendRecv && decide (ev.input.length < 32)
      | .recv _ =>
        match ev.exit with
        | some (0, _) =>
          (ev.input.head? != some wireWhisperTag) &&
          match parsePreKeyWire ev.input with
          | none => true
          | some p => p.version != 4
        | _ => true
    let nextSeen := seenExit0SendRecv || match ev.cmd, ev.exit with
      | .send _, some (0, _) => true
      | .recv _, some (0, _) => true
      | _, _ => false
    thisOk && checkCollisionFreeTraceKgGo nextSeen rest

/-- Top-level computable collision-freedom checker for non-valid-recv `keygen` traces. -/
@[expose] def checkCollisionFreeTraceKg (evs : List CliEventKg) : Bool :=
  checkCollisionFreeTraceKgGo false evs

private theorem checkCollisionFreeTraceKgGo_split :
    ∀ (seen : Bool) (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg),
      checkCollisionFreeTraceKgGo seen (evs₁ ++ .run ev :: evs₂) = true →
      (seen = false →
        (match ev.cmd with
         | .keygen _ _ => True
         | .init _ _ => True
         | .send _ => checkNoExit0SendRecv evs₁ = true ∧ ev.input.length < 32
         | .recv _ =>
           (∀ out, ev.exit ≠ some (0, out)) ∨
           (ev.input.head? ≠ some wireWhisperTag ∧
             ∀ p, parsePreKeyWire ev.input = some p → p.version ≠ 4))) := by
  intro seen evs₁ ev evs₂ hchk hseen
  subst hseen
  induction evs₁ with
  | nil =>
    simp only [List.nil_append, checkCollisionFreeTraceKgGo, Bool.and_eq_true] at hchk
    have hthis := hchk.1
    cases hcmd : ev.cmd with
    | keygen _ _ => trivial
    | init _ _ => trivial
    | send _ =>
      rw [hcmd] at hthis
      simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at hthis
      exact ⟨rfl, hthis⟩
    | recv _ =>
      rw [hcmd] at hthis
      cases hex : ev.exit with
      | none => exact Or.inl fun _ h => by cases h
      | some p =>
        cases p with
        | mk code out =>
          cases code with
          | zero =>
            rw [hex] at hthis
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hthis
            refine Or.inr ⟨hthis.1, fun pk hpk => ?_⟩
            rw [hpk] at hthis
            simpa [bne_iff_ne] using hthis.2
          | succ n => exact Or.inl fun _ h => by injection h with h'; cases h'
  | cons e rest ih =>
    simp only [List.cons_append] at hchk
    cases e with
    | clear _ => exact ih hchk
    | env _ => exact ih hchk
    | run ev0 =>
      simp only [checkCollisionFreeTraceKgGo, Bool.and_eq_true] at hchk
      have hrest := hchk.2
      by_cases hsr : (match ev0.cmd, ev0.exit with
        | .send _, some (0, _) => true
        | .recv _, some (0, _) => true
        | _, _ => false) = true
      · have hgo_true : ∀ (xs : List CliEventKg),
            checkCollisionFreeTraceKgGo true (xs ++ .run ev :: evs₂) = true →
            match ev.cmd with
            | .keygen _ _ => True
            | .init _ _ => True
            | .send _ => False
            | .recv _ =>
              (∀ out, ev.exit ≠ some (0, out)) ∨
              (ev.input.head? ≠ some wireWhisperTag ∧
                ∀ p, parsePreKeyWire ev.input = some p → p.version ≠ 4) := by
          intro xs hxs
          induction xs with
          | nil =>
            simp only [List.nil_append, checkCollisionFreeTraceKgGo, Bool.and_eq_true] at hxs
            have ht := hxs.1
            cases hcmd : ev.cmd with
            | keygen _ _ => trivial
            | init _ _ => trivial
            | send _ => rw [hcmd] at ht; simp at ht
            | recv _ =>
              rw [hcmd] at ht
              cases hex : ev.exit with
              | none => exact Or.inl fun _ h => by cases h
              | some p =>
                cases p with
                | mk code out =>
                  cases code with
                  | zero =>
                    rw [hex] at ht; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
                    refine Or.inr ⟨ht.1, fun pk hpk => ?_⟩
                    rw [hpk] at ht; simpa [bne_iff_ne] using ht.2
                  | succ n => exact Or.inl fun _ h => by injection h with h'; cases h'
          | cons e' xs' ih' =>
            simp only [List.cons_append] at hxs
            cases e' with
            | clear _ => exact ih' hxs
            | env _ => exact ih' hxs
            | run _ =>
              simp only [checkCollisionFreeTraceKgGo, Bool.true_or, Bool.and_eq_true] at hxs
              exact ih' hxs.2
        have hrest_t : checkCollisionFreeTraceKgGo true (rest ++ CliEventKg.run ev :: evs₂) = true := by
          simp only [Bool.false_or] at hrest
          cases h0 : ev0.cmd <;> cases h1 : ev0.exit <;> simp only [h0, h1] at hsr hrest
          · cases hsr
          · cases hsr
          · cases hsr
          · cases hsr
          · cases hsr
          · rename_i p; cases p with | mk c o => cases c with | zero => exact hrest | succ _ => cases hsr
          · cases hsr
          · rename_i p; cases p with | mk c o => cases c with | zero => exact hrest | succ _ => cases hsr
        have ht := hgo_true rest hrest_t
        cases hcmd : ev.cmd <;> rw [hcmd] at ht
        · exact ht
        · exact ht
        · exact ht.elim
        · exact ht
      · have hsr_f : (match ev0.cmd, ev0.exit with
          | .send _, some (0, _) => true
          | .recv _, some (0, _) => true
          | _, _ => false) = false := Bool.eq_false_iff.mpr hsr
        have hrest_f : checkCollisionFreeTraceKgGo false (rest ++ CliEventKg.run ev :: evs₂) = true := by
          simp only [Bool.false_or] at hrest
          cases h0 : ev0.cmd <;> cases h1 : ev0.exit <;> simp only [h0, h1] at hsr_f hrest
          · exact hrest
          · exact hrest
          · exact hrest
          · exact hrest
          · exact hrest
          · rename_i p; cases p with | mk c o => cases c with | zero => cases hsr_f | succ _ => exact hrest
          · exact hrest
          · rename_i p; cases p with | mk c o => cases c with | zero => cases hsr_f | succ _ => exact hrest
        have hih := ih hrest_f
        cases hcmd : ev.cmd <;> rw [hcmd] at hih
        · trivial
        · exact hih
        · refine ⟨?_, hih.2⟩
          unfold checkNoExit0SendRecv
          rw [Bool.and_eq_true]
          refine ⟨?_, hih.1⟩
          cases h0 : ev0.cmd <;> cases h1 : ev0.exit <;> simp only [h0, h1] at hsr_f ⊢
          all_goals (rename_i p; cases p with | mk c o => cases c with | zero => cases hsr_f | succ _ => rfl)
        · trivial

/-- Refutes `CollisionAfterExplainedPrefixKeygen` whenever `checkCollisionFreeTraceKg evsKg = true`! -/
theorem not_collisionAfterExplainedPrefixKeygen_of_check {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {evsKg : List CliEventKg}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hchk : checkCollisionFreeTraceKg evsKg = true) :
    ¬ CollisionAfterExplainedPrefixKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) evsKg := by
  rintro ⟨evs₁, ev, evs₂, gN, ssN, visN, heq, hexp, hnext⟩
  rw [heq] at hchk
  have hsp := checkCollisionFreeTraceKgGo_split false evs₁ ev evs₂ hchk rfl
  cases hcmd : ev.cmd with
  | keygen a n =>
    exact not_nextEventCollidesKeygen_keygen hcmd hnext
  | init peer dir =>
    exact not_nextEventCollidesKeygen_init hcmd hnext
  | send peer =>
    rw [hcmd] at hsp
    exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA hnB
      hsp.1 hcmd hsp.2 hexp hnext
  | recv peer =>
    rw [hcmd] at hsp
    rcases hsp with hrej | ⟨hnw, hnv4⟩
    · exact not_nextEventCollidesKeygen_recv_rejected hcmd hrej hnext
    · exact not_nextEventCollidesKeygen_recv_nonV4 hcmd hnw hnv4 hnext

/-- **Turnkey `SpecHalf` Lift for All Non-Valid-Recv Bugs:**
Directly lifts any legacy `cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0` proof
to `(cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg` whenever
`KeygenCompatLegacy`, `checkEventsCompat`, and `checkCollisionFreeTraceKg` hold. -/
theorem specHalfKeygen_of_legacy_noValidRecv {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hcolFree : checkCollisionFreeTraceKg evsKg = true)
    (hlegacy : cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg := by
  intro interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol
  subst hks
  have hcompat' : KeygenCompatLegacy ks' w kb.rawDirA kb.rawDirB := by
    rw [hdirA, hdirB]; exact hcompat
  have hnA : ks'.nA = 0 := hcompat'.2.2.2.2.1
  have hnB : ks'.nB = 0 ∨ ks'.nB = 1 := by
    have h := hcompat'.2.2.2.2.2.1
    cases hw : w.withOpk with
    | false => rw [hw] at h; exact Or.inl h
    | true => rw [hw] at h; exact Or.inr h
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ | hcol
  · refine not_explainsKeygen_of_legacy hc hreal hcompat' hevs ?_ gN ssN visN hexp
    intro interp' r0 S g0 ss0 vis0 hpinned hspqr hexp0
    exact (hlegacy (interp', realCliHooks) r0 hpinned).2 S hspqr (Or.inl ⟨g0, ss0, vis0, hexp0⟩)
  · exact not_collisionAfterExplainedPrefixKeygen_of_check hc hreal hwf hnA hnB hcolFree hcol

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
