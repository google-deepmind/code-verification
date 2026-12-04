/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8Prim
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtRealRowOK
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.Sem

/-!
# `.send` Non-Collision Lift for `EvictedChainSkippedKey` (`keygen` Migration)

Lifts `PtNoCollisionReal` onto all 12 `.send` events of `EvictedChainSkippedKeyCli.traceKg`
(`sendCallIndices = [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]`) via
`ShiftLift.not_nextEventCollidesKeygen_send_of_legacy`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome filesOf)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement
  (aesCbcEncryptSymbol sha256CompressFunction ExternCryptoLawsHold)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry Explains
   BytesMatchEntry MemoCollisionOn
   plaintextTerms prefixTerms randTerm runTrace setupTrace setupRandomsAt
   gamma gamma' gDhPk gDh gSym0 gKemEncap gKemSS
   concretizeDhPk concretizeDh concretizeSym concretizeKemEncap concretizeKemSS
   node opaqueNode assumedInjective)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation RealPrimsMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExplainsKeygen ExternContractsHoldKeygen KeygenBoot NextEventCollidesKeygen RealPrimsMatchKg
   realOpaqueSem)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files (evKgFilesA evKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
  (evKg evKg_send_facts ev_events_compat_take ev_keygenCompat sendCallIndices)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt (hooks_encaps_drop_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dhPk ms_pack_dh ms_pack_kdf ms_pack_sym ms_pack_kemEncap ms_pack_kemSS)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (runSteps_le randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt prefixTerms_termRandAt)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (RandAt pack_of_view_eq_some memo_entry_inv gamma'_randTerm_32 gamma_randTerm_of_ne_zero)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix evicted_send_input_facts)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8Prim (Trunc8RowOK)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8 (prefixTerms_trunc8OK)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK
  (RealRowOK prefixTerms_realRowOK)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (trace0_eq_cliTrace trace0_getElem?_eq_ev)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (not_nextEventCollidesKeygen_send_of_legacy)

/-- `CliSetupMatchesRealPinned setup` directly implies `evictedCompFitsReal`. -/
theorem evictedCompFitsReal_of_pinned
    {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (h : CliSetupMatchesRealPinned setup iw r) :
    evictedCompFitsReal iw r :=
  ⟨h.1, h.2.2.1, h.2.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2⟩

private theorem setupRandomsAt_size_ge_32 {r : ProtocolSetup} (hNe : r.alice ≠ r.bob)
    {p : Nat × Nat} (hp : p ∈ setupRandomsAt r) : 32 ≤ p.2 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk
      rcases hopk with rfl
      decide
    · cases hopk

private theorem aesCbcEncrypt_length_ge_16
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (pt : HwBytes) :
    16 ≤ (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv pt).length := by
  unfold CryptoGames.LibsignalSession.aesCbcEncrypt
  rcases h : ((CryptoGames.CBC.cbcPkcs7EncryptOnly E pt.length).enc (k, iv) ⟨pt, rfl⟩).toList
    with _ | ⟨b0, _⟩
  · have hlen := List.Vector.toList_length
      ((CryptoGames.CBC.cbcPkcs7EncryptOnly E pt.length).enc (k, iv) ⟨pt, rfl⟩)
    rw [h] at hlen
    simp only [List.length_nil, CryptoGames.CBC.nBlocks] at hlen
    omega
  · simp only [List.flatMap_cons, List.length_append]
    have hb0 : (CryptoGames.CBC.blockToBytesLE b0).length = 16 := rfl
    omega

private theorem hooks_encaps_take_length (W : CryptoVerification.SignalSession.CliHooks)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList).take 1568).length = 1568 := by
  have h1 : (W.Q.encaps pk rand).1.toList.length = 1568 := List.Vector.toList_length _
  simp [h1]

private theorem nonRandom_assumedInjective_real
    {interp : ExternInterpretation}
    (hlaws : ExternCryptoLawsHold interp)
    (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u sh : DY.Bytes)
    (hinj : assumedInjective u = true)
    (hnot_known : ¬ u.AttackerKnows tr)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (htrunc8 : Trunc8RowOK tr (u, sh, gamma interp S g u))
    (hreal_row : RealRowOK interp S g tr (u, sh, gamma interp S g u))
    (hlen_pos : 0 < (gamma interp S g u).length)
    (hlen_lt8 : (gamma interp S g u).length < 8) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  have hhooks : HooksMatchInterpretation interp realCliHooks := hReal
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_dhPk interp S g x]
      dsimp only [gDhPk, concretizeDhPk, node]
      exact hlaws.x25519_public_key_length _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_dh interp S g x]
      dsimp only [gDh, concretizeDh, node]
      exact hlaws.x25519_agreement_length _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_kdf interp S g x]
      exact length_hmacWith_32 (sha256CompressFunction interp) _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    rcases hreal_row.1 x rfl with hkn | ⟨hk_len, hiv_len⟩
    · exact absurd hkn hnot_known
    · have hiv_take : ((gamma interp S g x.iv).take 16).length = 16 :=
        List.length_take_of_le hiv_len
      have haes := hhooks.2.1 (gamma interp S g x.msg) (gamma interp S g x.key)
        ((gamma interp S g x.iv).take 16) hk_len hiv_take
      have hg : 16 ≤ (gamma interp S g x.pack).length := by
        unfold gamma
        rw [ms_pack_sym interp S g x]
        dsimp only [gSym0, concretizeSym, node]
        change 16 ≤ ((interp aesCbcEncryptSymbol
          [gamma interp S g x.msg, gamma interp S g x.key,
            (gamma interp S g x.iv).take 16]).getD []).length
        rw [haes, Option.getD_some]
        exact aesCbcEncrypt_length_ge_16 _ _ _ _
      omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    rcases htrunc8 x rfl with hkn | hge8
    · exact absurd hkn hnot_known
    · dsimp only at hge8
      omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    rcases hreal_row.2.1 x rfl with hkn | hpk_len
    · exact absurd hkn hnot_known
    · unfold gamma at hlen_pos hlen_lt8
      rw [ms_pack_kemEncap interp S g x] at hlen_pos hlen_lt8
      dsimp only [gKemEncap, concretizeKemEncap] at hlen_pos hlen_lt8
      split at hlen_pos
      · rename_i h32
        let pkVec : List.Vector (BitVec 8) 1568 := ⟨gamma interp S g x.pk, hpk_len⟩
        let eVec : List.Vector (BitVec 8) 32 := ⟨gamma interp S g x.entropy, h32⟩
        have hkyb : interp kyberEncapsSymbol
            [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes] =
            some ((realCliHooks.Q.encaps pkVec eVec).1.toList ++
              (realCliHooks.Q.encaps pkVec eVec).2.toList) :=
          hhooks.2.2.2.2.2.1 pkVec eVec
        simp only [h32, ↓reduceIte, node, hkyb, Option.getD_some,
          hooks_encaps_take_length] at hlen_lt8
        omega
      · dsimp only [opaqueNode] at hlen_pos
        cases hlen_pos
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    rcases hreal_row.2.2 x rfl with hkn | hpk_len
    · exact absurd hkn hnot_known
    · have he32 : (gamma' interp S g x.entropy).bytes.length = 32 := hss32 x rfl
      let pkVec : List.Vector (BitVec 8) 1568 := ⟨gamma interp S g x.pk, hpk_len⟩
      let eVec : List.Vector (BitVec 8) 32 := ⟨gamma interp S g x.entropy, he32⟩
      have hkyb : interp kyberEncapsSymbol
          [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes] =
          some ((realCliHooks.Q.encaps pkVec eVec).1.toList ++
            (realCliHooks.Q.encaps pkVec eVec).2.toList) :=
        hhooks.2.2.2.2.2.1 pkVec eVec
      have hg : (gamma interp S g x.pack).length = 32 := by
        unfold gamma
        rw [ms_pack_kemSS interp S g x]
        dsimp only [gKemSS, concretizeKemSS]
        simp only [he32, ↓reduceIte, node, hkyb, Option.getD_some]
        exact hooks_encaps_drop_length realCliHooks pkVec eVec
      omega

/-- Legacy `MemoCollisionOn` refutation for any `.send` event of `EvictedChainSkippedKeyCli.trace`
when `g.σ (runTrace r ss).length 32 = ev0.input`. -/
theorem not_memoCollisionOn_send_evicted_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev0 : RunEvent) (evs₂ : List CliEvent)
    (hfit : evictedCompFitsReal (interp, W) r)
    (hsplit : trace = evs₁ ++ .run ev0 :: evs₂)
    (hex : Explains interp r S g ss vis evs₁)
    (hsend : ∃ peer, ev0.cmd = .send peer)
    (hsigma : g.σ (runTrace r ss).length 32 = ev0.input) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  obtain ⟨⟨hlen_pos, hlen_lt8⟩, hno_infix⟩ := evicted_send_input_facts hsplit hsend
  intro hmcol
  let tr := runTrace r ss
  unfold MemoCollisionOn at hmcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmcol
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hsh_ne, _, hx₁_pts_imp, _, hbytes_eq⟩ := hmcol
  have ⟨hmemo_pt, _⟩ := gamma'_randTerm_32 interp S g tr.length
  rw [hmemo_pt] at hx₁_new
  rcases List.mem_singleton.mp hx₁_new with rfl
  have hx₁_in_pts :
      randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hx₂_not_pts, hx₂_inj, hx₂_not_known⟩ := hx₁_pts_imp hx₁_in_pts
  have hx₂_bytes : x₂.2.2 = ev0.input := hbytes_eq.symm.trans hsigma
  have hx₂_in_pre :
      x₂ ∈ (prefixTerms r tr vis).flatMap (fun t => (gamma' interp S g t).memo) := by
    rcases List.mem_append.mp hx₂_terms with hpre | hnew
    · exact hpre
    · rw [hmemo_pt] at hnew
      rcases List.mem_singleton.mp hnew with rfl
      exact absurd rfl hsh_ne
  obtain ⟨t₀, ht₀, hx₂_memo⟩ := List.mem_flatMap.mp hx₂_in_pre
  rcases x₂ with ⟨u, sh, v⟩
  dsimp only at hx₂_not_pts hx₂_inj hx₂_not_known hx₂_bytes
  cases hx₂_bytes
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv interp S g t₀ u sh ev0.input hx₂_memo
  have htrunc_row : Trunc8RowOK tr (u, sh, gamma interp S g u) := by
    rw [← hgam_u]
    exact prefixTerms_trunc8OK hex ht₀ (u, sh, ev0.input) hx₂_memo
  have hreal_row : RealRowOK interp S g tr (u, sh, gamma interp S g u) := by
    rw [← hgam_u]
    exact prefixTerms_realRowOK hwf hex ht₀ (u, sh, ev0.input) hx₂_memo
  have hlen_u_pos : 0 < (gamma interp S g u).length := hgam_u ▸ hlen_pos
  have hlen_u_lt8 : (gamma interp S g u).length < 8 := hgam_u ▸ hlen_lt8
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_real hc.1 hReal S g tr u sh
      hx₂_inj hx₂_not_known hss32 htrunc_row hreal_row hlen_u_pos hlen_u_lt8
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero interp S g rnd hsz_ne
  have hb_eq_σ : ev0.input = g.σ rnd.timestamp rnd.size := by
    rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hNe : r.alice ≠ r.bob := hwf.1
  have hrnd : RandAt tr rnd.timestamp rnd.size :=
    prefixTerms_termRandAt hex ht₀ u sh ev0.input rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r).length
  · have hrnd_s : RandAt (setupTrace r) rnd.timestamp rnd.size :=
      randAt_of_le_of_lt (runSteps_le ss _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe hrnd_s
    have hfresh_eq : g.σ rnd.timestamp rnd.size = r.fresh rnd.timestamp rnd.size :=
      hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hfresh_b : ev0.input = r.fresh rnd.timestamp rnd.size :=
      hb_eq_σ.trans hfresh_eq
    have hfresh_len : (r.fresh rnd.timestamp rnd.size).length = rnd.size :=
      hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hge32 : 32 ≤ rnd.size := setupRandomsAt_size_ge_32 hNe hsetup_mem
    have hlen_eq : ev0.input.length = rnd.size := by
      rw [hfresh_b, hfresh_len]
    omega
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 : (g.σ rnd.timestamp rnd.size).length = rnd.size :=
        hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term
      have hlen_eq : ev0.input.length = rnd.size := by
        rw [hb_eq_σ, hlen32]
      omega
    · unfold BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      dsimp only [List.map] at hbme
      have hp_eq : gamma interp S g (randTerm rnd.timestamp rnd.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      have hb_eq_p : ev0.input = p := by
        rw [hgam_u, hu_eq_rand, hp_eq]
      exact hno_infix rEv hrEv_mem (hb_eq_p ▸ hp_infix)

private theorem trace_split_at {k : Nat} (hk : k < 25) :
    trace = trace.take k ++ .run (ev k) :: trace.drop (k + 1) := by
  have hget : (trace)[k]? = some (.run (ev k)) := by
    change Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.cliTrace[k]? = _
    rw [← trace0_eq_cliTrace]
    exact trace0_getElem?_eq_ev hk
  have hdrop : trace.drop k = .run (ev k) :: trace.drop (k + 1) := by
    cases hd : trace.drop k with
    | nil =>
      have h0 : (trace.drop k)[0]? = none := by rw [hd]; rfl
      rw [List.getElem?_drop, Nat.add_zero, hget] at h0
      cases h0
    | cons x xs =>
      have h0 : (trace.drop k)[0]? = some x := by rw [hd]; rfl
      rw [List.getElem?_drop, Nat.add_zero, hget, Option.some.injEq] at h0
      subst h0
      have htl : xs = trace.drop (k + 1) := by
        have hdrop1 := congrArg (List.drop 1) hd
        simpa [List.drop_drop] using hdrop1.symm
      rw [htl]
  rw [← hdrop, List.take_append_drop]

/-- Keygen `NextEventCollidesKeygen` refutation for any `.send` call `k ∈ sendCallIndices`. -/
theorem not_nextEventCollidesKeygen_send_evicted {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry} {k : Nat}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hrawA : kb.rawDirA = filesOf evKgFilesA)
    (hrawB : kb.rawDirB = filesOf evKgFilesB)
    (hk : k ∈ sendCallIndices)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
      (realOpaqueSem interp) gN ssN visN (traceKg.take k)) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
      (realOpaqueSem interp) gN ssN visN (traceKg.take k) (evKg k) := by
  have hk25 : k < 25 := by
    simp only [sendCallIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  obtain ⟨⟨peer, hcmdKg, hcmd0⟩, hin_eq, hlen32, hlen64⟩ := evKg_send_facts hk
  refine not_nextEventCollidesKeygen_send_of_legacy hc hreal
    (hrawA ▸ hrawB ▸ ev_keygenCompat) (ev_events_compat_take (k := k) (by omega))
    hcmdKg hlen32 hlen64 hexp ?_
  intro interp' r0 S g0 ss0 vis0 hpin _ hex0 hsig
  exact not_memoCollisionOn_send_evicted_real r0 S g0 ss0 vis0
    (trace.take k) (ev k) (trace.drop (k + 1))
    (evictedCompFitsReal_of_pinned hpin) (trace_split_at hk25) hex0 ⟨peer, hcmd0⟩
    (hsig.trans hin_eq)

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend
