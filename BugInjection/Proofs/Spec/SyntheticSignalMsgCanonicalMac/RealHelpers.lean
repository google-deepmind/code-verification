/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive `KyberMismatchOn`, `MacTagForgery`, `gamma_spqr*`, and `CandEntry` Collision Helpers
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers

open DY (ExecTrace)
open DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg TRState computeMac hkdfBlock1 hkdfBlock2 hkdfBlock3 lit litByte trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Ghost KyberMismatchOn MemoCollisionOn MacTagForgeryOrCollision OpaqueSymbolSemantics
   PreKeyFields PreKeyRep ProtocolSetup TrialCtx VisEntry assumedInjective gamma gamma'
   kyberDecapsBytes kyberEncapsBytes ofByteArray plaintextTerms prefixTerms principalTerms
   spqrKeyBytes storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (kyber1024DecapsBounded kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_literalToBytes gamma_concat gamma_hmac_real gamma_trunc8 hkdfBlock1Fast hkdfBlock2Fast
   hkdfBlock3Fast hmacSha256Fast interp_kyberEncaps_real_of_bounded
   kyberDecapsBytes_real_of_bounded kyberEncapsBytes_real_of_bounded)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrRecvKey_real spqrRecvFuelOk spqrRecvKeyFast)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce forceTrieOnce_eq trieBucket trieInsert
   withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)

theorem gamma_spqrRecvKey_real (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (g : Ghost) (hSpqr : RealSpqrSemantics S) {maxExtra : Nat} {st msg : DY.Bytes}
    (hok : spqrRecvFuelOk maxExtra (gamma interp S g st) (gamma interp S g msg) = true) :
    gamma interp S g (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes (spqrRecvKeyFast maxExtra (gamma interp S g st) (gamma interp S g msg)) := by
  conv_lhs => unfold gamma
  rw [gamma'_spqrRecvKey_real interp g hSpqr hok]; rfl

theorem kemEncap_fst_inj {pk₁ e₁ pk₂ e₂ : DY.Bytes}
    (h : (DY.PQKem.kemEncap pk₁ e₁).1 = (DY.PQKem.kemEncap pk₂ e₂).1) :
    pk₁ = pk₂ ∧ e₁ = e₂ := by
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) h
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hsub; cases hsub; exact ⟨rfl, rfl⟩

/-- Refutes `KyberMismatchOn` under `RealPrimsMatch interp` when `x.ct` is
`(DY.PQKem.kemEncap r.pqpkPubTerm e₀).1` and bounded-fuel real Kyber-1024 roundtrips. -/
theorem not_kyberMismatchOn_of_kemEncap_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep} {e₀ : DY.Bytes}
    {maxExtra : Nat} {ct ss : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hxct : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : (r.opaqueBytes r.pqpkPubTerm).length = 1568)
    (hsk : (r.kyberSecB.drop 1).length = 3168)
    (he : (gamma interp S g e₀).length = 32)
    (hbEnc : kyber1024EncapsBounded maxExtra (r.opaqueBytes r.pqpkPubTerm)
      (gamma interp S g e₀) = some (ct, ss))
    (hbDec : kyber1024DecapsBounded maxExtra (r.kyberSecB.drop 1) ct = some ss) :
    ¬ KyberMismatchOn interp r S g p x := by
  rintro ⟨eTerm, ct', ss', hct_eq, _, _, henc', hndec'⟩
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj (hxct.symm.trans hct_eq)
  have henc := kyberEncapsBytes_real_of_bounded hReal hpk he hbEnc
  obtain ⟨_, hct_len, _⟩ := interp_kyberEncaps_real_of_bounded hReal hpk he hbEnc
  have hdec := kyberDecapsBytes_real_of_bounded hReal hsk hct_len hbDec
  rw [henc] at henc'; rcases henc' with ⟨rfl, rfl⟩; exact hndec' hdec

@[expose] def whisperMessageKeysBytes : HwBytes := ofByteArray "WhisperMessageKeys".toUTF8

@[expose] def computeTrMacFast (salt seed senderIk receiverIk wire : HwBytes) : HwBytes :=
  let macKey := hkdfBlock2Fast (hmacSha256Fast salt seed) whisperMessageKeysBytes
  forceListBV8 (hmacSha256Fast macKey (senderIk ++ (receiverIk ++ wire))) (·.take 8)

theorem gamma_literalToBytes_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes b) = ofByteArray b := by
  unfold gamma; rw [gamma'_literalToBytes]; rfl

theorem gamma_litByte_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : UInt8) :
    gamma interp S g (litByte b) = [b.toBitVec] := by
  unfold litByte; rw [gamma_literalToBytes_eq]; rfl

theorem gamma_hkdfBlock1_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (prk info : DY.Bytes) :
    gamma interp S g (hkdfBlock1 prk info) =
      hkdfBlock1Fast (gamma interp S g prk) (gamma interp S g info) := by
  unfold hkdfBlock1 hkdfBlock1Fast
  rw [gamma_hmac_real S g hReal, gamma_concat, gamma_litByte_eq]; rfl

theorem gamma_hkdfBlock2_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (prk info : DY.Bytes) :
    gamma interp S g (hkdfBlock2 prk info) =
      hkdfBlock2Fast (gamma interp S g prk) (gamma interp S g info) := by
  unfold hkdfBlock2 hkdfBlock2Fast; simp only [forceListBV8_eq]
  rw [gamma_hmac_real S g hReal, gamma_concat, gamma_hkdfBlock1_real S g hReal,
    gamma_concat, gamma_litByte_eq]; rfl

theorem gamma_hkdfBlock3_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (prk info : DY.Bytes) :
    gamma interp S g (hkdfBlock3 prk info) =
      hkdfBlock3Fast (gamma interp S g prk) (gamma interp S g info) := by
  unfold hkdfBlock3 hkdfBlock3Fast; simp only [forceListBV8_eq]
  rw [gamma_hmac_real S g hReal, gamma_concat, gamma_hkdfBlock2_real S g hReal,
    gamma_concat, gamma_litByte_eq]; rfl

theorem gamma_computeMac_trMsgKeys_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp)
    (salt seed senderIk receiverIk wire : DY.Bytes) :
    gamma interp S g (computeMac (trMsgKeys salt seed).macKey senderIk receiverIk wire) =
      computeTrMacFast (gamma interp S g salt) (gamma interp S g seed)
        (gamma interp S g senderIk) (gamma interp S g receiverIk) (gamma interp S g wire) := by
  unfold computeMac trMsgKeys computeTrMacFast; dsimp only
  rw [forceListBV8_eq, gamma_trunc8, gamma_hmac_real S g hReal, gamma_hkdfBlock2_real S g hReal,
    gamma_hmac_real S g hReal, gamma_concat, gamma_concat]
  exact congrArg (fun x => (hmacSha256Fast (hkdfBlock2Fast _ x) _).take 8)
    (gamma_literalToBytes_eq interp S g _)

theorem not_macTagForgeryOrCollision_of_ne {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {honest : List DY.Bytes} {msg : TRSignalMsg} {ctxs : List TrialCtx}
    (hne : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed → ∀ k ∈ ctx.ownSalts,
      gamma interp S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) ≠
        gamma interp S g msg.mac) :
    ¬ MacTagForgeryOrCollision interp S g known honest msg ctxs := by
  rintro (⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩ | ⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩) <;>
    exact hne ctx hctx seed hseed k hk heq

theorem assumedInjective_lit (b : ByteArray) :
    assumedInjective (DY.Literal.literalToBytes b) = false :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_lit_eq b

theorem assumedInjective_concat (a b : DY.Bytes) :
    assumedInjective (DY.Concat.concat a b) = false :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_concat_eq a b

theorem assumedInjective_trWireMsg (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation) :
    assumedInjective (DY.TrWire.trWireMsg v rk c pc ct pq ev) = false := by
  unfold assumedInjective
  dsimp only [DY.TrWire.trWireMsg, DY.TrWire.CanTrWireMsg.trWireMsg,
    DY.TrWire.instCanTrWireMsgBytes]
  simp (disch := decide) only [
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

/-- Candidate memo entry abstracting `(subterm, shape, bytes)` across symbolic trace timestamps. -/
structure CandEntry where
  shapeTag : Nat
  ai : Bool
  isPt : Bool
  bytes : HwBytes
  deriving DecidableEq, Repr

@[expose] def EntryCovered (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (c : CandEntry)
    (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  c.bytes = x.2.2 ∧
  (assumedInjective x.1 = true → c.ai = true) ∧
  (c.shapeTag ≠ 0 → x.2.1 = shapeFn c.shapeTag) ∧
  (c.isPt = true → x.1 ∈ pts)

@[expose] def ListCovers (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (cs : List CandEntry)
    (xs : List (DY.Bytes × DY.Bytes × HwBytes)) : Prop :=
  ∀ x ∈ xs, ∃ c ∈ cs, EntryCovered pts shapeFn c x

theorem listCovers_nil (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (cs : List CandEntry) :
    ListCovers pts shapeFn cs [] :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem listCovers_append {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cs₁ cs₂ : List CandEntry} {xs₁ xs₂ : List (DY.Bytes × DY.Bytes × HwBytes)}
    (h₁ : ListCovers pts shapeFn cs₁ xs₁) (h₂ : ListCovers pts shapeFn cs₂ xs₂) :
    ListCovers pts shapeFn (cs₁ ++ cs₂) (xs₁ ++ xs₂) := fun x hx => by
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · obtain ⟨c, hc, hcov⟩ := h₁ x hx₁; exact ⟨c, List.mem_append_left _ hc, hcov⟩
  · obtain ⟨c, hc, hcov⟩ := h₂ x hx₂; exact ⟨c, List.mem_append_right _ hc, hcov⟩

theorem listCovers_cons {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {c : CandEntry} {cs : List CandEntry}
    {x : DY.Bytes × DY.Bytes × HwBytes} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (hx : EntryCovered pts shapeFn c x) (hxs : ListCovers pts shapeFn cs xs) :
    ListCovers pts shapeFn (c :: cs) (x :: xs) := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ⟨c, List.mem_cons_self, hx⟩
  · obtain ⟨c', hc', hcov⟩ := hxs y hy'; exact ⟨c', List.mem_cons_of_mem c hc', hcov⟩

@[expose] def candPairSafe (c₁ c₂ : CandEntry) : Bool :=
  !(c₁.bytes == c₂.bytes) ||
  (decide (c₁.shapeTag ≠ 0) && Nat.beq c₁.shapeTag c₂.shapeTag) ||
  (!c₁.ai && !c₂.ai) ||
  (c₁.isPt && (c₂.isPt || !c₂.ai)) ||
  (c₂.isPt && (c₁.isPt || !c₁.ai))

theorem candPairSafe_sound {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {known : DY.Bytes → Prop} {c₁ c₂ : CandEntry}
    {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes}
    (hc₁ : EntryCovered pts shapeFn c₁ x₁) (hc₂ : EntryCovered pts shapeFn c₂ x₂)
    (hsafe : candPairSafe c₁ c₂ = true) :
    ¬ (x₁.2.1 ≠ x₂.2.1 ∧
       (assumedInjective x₁.1 = true ∨ assumedInjective x₂.1 = true) ∧
       (x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjective x₂.1 = true ∧ ¬ known x₂.1) ∧
       (x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjective x₁.1 = true ∧ ¬ known x₁.1) ∧
       x₁.2.2 = x₂.2.2) := by
  rintro ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  unfold candPairSafe at hsafe
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, Nat.beq_eq, decide_eq_true_eq] at hsafe
  rcases hsafe with (((hb_ne | ⟨hnz, htag_eq⟩) | ⟨hai₁, hai₂⟩) | ⟨hpt_c₁, hpt_c₂ | hai₂⟩) |
      ⟨hpt_c₂, hpt_c₁ | hai₁⟩
  · exact hb_ne (hc₁.1.trans (hbytes.trans hc₂.1.symm))
  · exact hne_sh ((hc₁.2.2.1 hnz).trans (htag_eq ▸ (hc₂.2.2.1 (htag_eq ▸ hnz)).symm))
  · rcases hinj with h1 | h2
    · rw [hc₁.2.1 h1] at hai₁; cases hai₁
    · rw [hc₂.2.1 h2] at hai₂; cases hai₂
  · exact (hpt₁ (hc₁.2.2.2 hpt_c₁)).1 (hc₂.2.2.2 hpt_c₂)
  · have h2 := (hpt₁ (hc₁.2.2.2 hpt_c₁)).2.1; rw [hc₂.2.1 h2] at hai₂; cases hai₂
  · exact (hpt₂ (hc₂.2.2.2 hpt_c₂)).1 (hc₁.2.2.2 hpt_c₁)
  · have h1 := (hpt₂ (hc₂.2.2.2 hpt_c₂)).2.1; rw [hc₁.2.1 h1] at hai₁; cases hai₁

@[expose] def noCandCollisionHsBool (newCs proxyCs : List CandEntry)
    (anchorSfxs : List HwBytes) : Bool :=
  withForcedList newCs [] fun newMemos =>
  withForcedList (proxyCs ++ newMemos) [] fun allMemos =>
  forceTrieOnce (allMemos.foldl
    (fun mt c => trieInsert mt (firstTwoBytesKey c.bytes) c) (emptyTrie 8)) fun memoTrie =>
  (newMemos.all fun c₁ =>
    !c₁.ai || anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ c₁.bytes.length) &&
        (c₁.bytes.drop (c₁.bytes.length - sfx.length) == sfx))) &&
  (newMemos.all fun c₁ =>
    (trieBucket memoTrie (firstTwoBytesKey c₁.bytes)).all fun c₂ =>
      candPairSafe c₁ c₂)

theorem not_memoCollisionOn_of_candHsBool {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends secrets visPts newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    (hsts : storedStates r tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr = secrets)
    (hpts : plaintextTerms vis = visPts)
    (hNew : ListCovers (visPts ++ newPts) shapeFn newCs
      (newTerms.flatMap fun t => (gamma' interp S g t).memo))
    (hProxy : ListCovers (visPts ++ newPts) shapeFn proxyCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts).flatMap
        fun t => (gamma' interp S g t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
        anchorSfxs)
    (hb : noCandCollisionHsBool newCs proxyCs anchorSfxs = true) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold noCandCollisionHsBool at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append, forceTrieOnce_eq] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hAnchorOk, hallPairs⟩ := hb
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hpts] at hpt₁ hpt₂
  obtain ⟨c₁, hc₁_mem, hc₁_cov⟩ := hNew x₁ hx₁
  have hcheckPair : ∀ {c₂ : CandEntry}, c₂ ∈ proxyCs ++ newCs →
      EntryCovered (visPts ++ newPts) shapeFn c₂ x₂ → False := fun {c₂} hc₂_mem hc₂_cov => by
    have hb_eq : c₁.bytes = c₂.bytes := hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm)
    have hbuck := foldl_memoTrie_mem (fun m : CandEntry => firstTwoBytesKey m.bytes)
      (proxyCs ++ newCs) (emptyTrie 8) c₂ (Or.inl hc₂_mem)
    rw [← hb_eq] at hbuck
    exact candPairSafe_sound hc₁_cov hc₂_cov
      (List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck)
      ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
    dsimp only [prefixTerms, principalTerms] at ht₂
    rw [hsts, hsends, hsec, hpts] at ht₂
    simp only [List.mem_append, List.mem_map] at ht₂
    rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec') | hpt
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hsend], hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · rcases serialize_localTR_memo interp S g ls hmx₂ with ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
      · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨p, by
          simp only [List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hmxp⟩)
        exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
      · have hinj₁ : assumedInjective x₁.1 = true :=
          hinj.elim id (fun h2 => by rw [hinj₂] at h2; cases h2)
        have hanc₁ := List.all_eq_true.mp hAnchorOk c₁ hc₁_mem
        simp only [hc₁_cov.2.1 hinj₁, Bool.not_true, Bool.false_or] at hanc₁
        have hno_sfx := List.all_eq_true.mp hanc₁ _ (hAnchors ls hls)
        rw [← hbytes, ← hc₁_cov.1] at hsfx₂
        obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsfx₂
        rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hno_sfx
        exact hno_sfx hdrop
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hsec'], hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hpt], hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
  · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hNew x₂ hx₂_new
    exact hcheckPair (List.mem_append_right _ hc₂_mem) hc₂_cov

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers
