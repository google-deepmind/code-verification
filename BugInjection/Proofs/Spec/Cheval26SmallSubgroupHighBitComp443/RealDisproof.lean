/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Specifications.Model.Instance
import Symbolic.Specifications.Model.PQXDH
import Symbolic.Specifications.Model.TripleRatchet
import Symbolic.Specifications.Model.Composed
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Refinement.ModelTraces
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import BugInjection.Proofs.Spec.Common443.CompRX0Split38
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompExcuse

/-!
# Real-Primitive `SpecHalf`, `ImplHalf`, and Disproof Bridge for `Cheval26SmallSubgroupHighBitCli`

Proves the real-primitive specification half (`spec_half_real`) at `CliSetupMatchesRealPinned` and
`cliCompShapeRealSpec`, the direct-ELF 0-hook implementation half (`impl_half_real_of_three_calls_elf`),
setup satisfiability (`cliSetupMatchesRealPinned_satisfiable`), `CoinsFresh`
(`coinsFresh_cheval26SmallSubgroupHighBitCli_real`), and the `SignalSessionSecureLegacy` negation
bridge (`not_signalSessionSecureReal_of_implHalf`) for `Cheval26SmallSubgroupHighBitCli`
(`cheval26-small-subgroup`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh runEventOf runInput)
open Symbolic.BugInjection
  (PQXDHSpqrSetup cliCompShapeReal cliCompShapeRealSpec
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh
  (coinsFresh_unpinned_cheval26SmallSubgroupHighBitCli setupDHSecrets_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned realPubKeysMatchTable_hb)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.Swarm.CREF
open Symbolic.Swarm.COMPOSED.CompTrace

private theorem not_memoCollisionOn_ms'_of_candHsBool
    {w : PQXDHSpqrSetup} {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat}
    {extraCs : List CandEntry} {newTerms : List DY.Bytes}
    (hw : SameSetupAsHB w)
    (hfit : CliSetupMatchesRealPinned w iw r)
    (hSpqr : RealSpqrSemantics S)
    (hns₀ : ∀ m ∈ pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post,
      m.isSetup = false)
    (hreach₀ : (runTraceMoves r
      (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)).Reachable
      DY.Libsignal.Composed.reachability)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob
        (CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
          (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    (hpins : RealCoins38 iw.1 S g (runMoves pre (setupTrace r)).1
      (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
        (runMoves pre (setupTrace r)).1)).1 cl)
    (hNew : ∀ t ∈ newTerms,
      ListCovers
        ([randTerm ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1).length 32])
        (shapeFn38 iw.1 S g (runMoves pre (setupTrace r)).1
          (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1 cl)
        (allDagCands38 ++ extraCs)
        (gamma' iw.1 S g t).memo)
    (hb' : noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let ms' := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post
    ¬ MemoCollisionOn iw.1 r S g (fun u => u.AttackerKnows (runTraceMoves r ms'))
        (runTraceMoves r ms') (runVis r ms') newTerms [] := by
  intro tr₁ m₀ tr₂ ms'
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hA : r.alice = "alice" := hfit.2.2.1
  have hB : r.bob = "bob" := hfit.2.2.2
  have hopk : r.withOpk = false := by
    have h := hfit.1.1.2.1
    rw [hw.hopk] at h
    exact h
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
    CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
  have htr_eq := CompRVariantFree38.runTrace_split38_swap_eq r pre mid post m₀ r.alice
    (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))
  have hns' : ∀ m ∈ ms', m.isSetup = false := by
    intro m hm
    simp only [ms', List.mem_append, List.mem_cons] at hm
    rcases hm with (hm_pre | rfl | hm_mid) | rfl | hm_post
    · exact hns₀ m (by simp [hm_pre])
    · exact hns₀ m₀ (by simp [m₀])
    · exact hns₀ m (by simp [hm_mid])
    · rfl
    · exact hns₀ m (by simp [hm_post])
  have hreach' : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability :=
    htr_eq ▸ hreach₀
  have ho_canon := canonicalOut_eq_iniAliceOut hNe tr₁
  have hstA_canon := canonicalStA_eq_iniAliceStartState hNe hB tr₁
  have hsts : ∀ ls ∈ storedStates r (runTraceMoves r ms'),
      ls ∈ ([⟨"alice", canonicalStA tr₁⟩,
             ⟨"alice", CompPrefixInvEnc.encSt tr₂ (canonicalStA tr₁) cl⟩] :
        List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
    intro ls hls
    rcases CompRVariantFree38.storedStates_split38_cases rfl hpre hmid hpost' hm₀ hls with h1 | h2
    · rw [h1]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA hstA_canon).symm ▸
        List.mem_cons_self
    · rw [h2]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA
        (congrArg (fun s => CompPrefixInvEnc.encSt tr₂ s cl) hstA_canon)).symm ▸
        List.mem_cons_of_mem _ List.mem_cons_self
  have hsends : ∀ t ∈ ((runVis r ms').filter (·.kind == .send)).flatMap (·.terms),
      t ∈ proxyRoots38 tr₁ tr₂ cl := by
    intro t ht
    obtain ⟨v, hv_f, htv⟩ := List.mem_flatMap.mp ht
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
    rcases CompRVariantFree38.send_terms_split38_mem hNe rfl hpre hmid hpost' hm₀
        hv_mem (beq_iff_eq.mp hv_k) htv with rfl | rfl | rfl
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · have henc_eq : CompPrefixInvEnc.encOut tr₂
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) =
        CompPrefixInvEnc.encOut tr₂ (canonicalStA tr₁) cl (tr₂.length + 2) :=
        congrArg (fun s => CompPrefixInvEnc.encOut tr₂ s cl (tr₂.length + 2)) hstA_canon
      rw [henc_eq]; dsimp only [proxyRoots38]; simp
  have hpts : plaintextTerms (runVis r ms') = [randTerm tr₂.length 32] := by
    unfold plaintextTerms
    have henc : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
        CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8)
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) :=
      CompRVariantFree38.encrypt_next_split38_eq _ hm₀ hmid rfl
    rw [CompRVariantFree38.runVis_split38_eq hNe hpre hmid hpost',
        CompRVariantFree38.aliceStart_vis_eq, CompRVariantFree38.encrypt_vis_eq, henc,
        List.filter_append]
    have hf0 : ((aliceVis tr₁ (m₀.next tr₁) hb).take shown).filter (·.kind == .pt) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [beq_iff_eq]
      rcases Symbolic.Swarm.CREF.xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;>
        (rw [hk]; decide)
    rw [hf0, List.nil_append]
    unfold encVis encSend
    rw [CompPrefixInvFresh.newRandoms_encNextTr, CompPrefixInvEnc.lastSent_encNextTr]
    have hcl_bne : (cl != 0) = true := bne_iff_ne.mpr hpins.hcl
    simp [encDraws, hcl_bne, rngEntry]; rfl
  exact not_memoCollisionOn_of_candHsBool_subset (newPts := [])
    hsts (fun _ hls => trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ cl hls) hsends
    (storedSecrets_sub_proxyRoots38 tr₁ tr₂ cl hNe hopk hA hB hns' hreach')
    hpts (by intro t ht; rcases List.mem_singleton.mp ht with rfl; dsimp only [proxyRoots38]; simp)
    (by simpa using listCovers_flatMap_of_forall hNew)
    (listCovers_proxyRoots38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    (anchors_mem_anchorSfxs38 hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    hb'

private theorem x25519TorsionVariant_dhPk_1_0 (s : DY.Bytes) :
    DY.X25519.x25519TorsionVariant (DY.DiffieHellman.dhPk s) 1 0 =
      ({ key := DY.DiffieHellman.dhPk s, variation := 1, torsion := 0 } :
        DY.X25519.Variant.SubF DY.Bytes).pack := by
  unfold DY.X25519.x25519TorsionVariant
  have h1 : ¬ ((1 : Fin 4) = 0) := by decide
  simp only [h1, false_and, ↓reduceIte,
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]

/-! ## 1. Real-Primitive Specification Half (`spec_half_real`) -/

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
/-- `Cheval26SmallSubgroupHighBitCli.trace` admits no valid symbolic explanation or
`CollisionAfterExplainedPrefix` excuse under `CliSetupMatchesRealPinned setup` and `RealSpqrMatch`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
      Witnesses.Cheval26SmallSubgroupHighBitCli.trace := by
  have hevs : cliEventsGen CompSmallSubgroupTrace.highBitWireBytes CliBridge.acceptMsg40 =
      Witnesses.Cheval26SmallSubgroupHighBitCli.trace := by
    change CliBridge.cliEvents CompSmallSubgroupTrace.highBitWireBytes = _
    rw [← CliBridge.recvMsg38_eq_ss_highBitWireBytes]
    exact CliBridge.cliEvents_eq
  rw [← hevs]
  obtain ⟨pHB, hpHB, hcanHB, hbk_ne, hbk_var, hver, hspkId, hkpkId, hik, hopk_p, hkct, hmsg_eo,
    hidx_p⟩ := highBitWireBytes_fields
  have hhead38 : CompSmallSubgroupTrace.highBitWireBytes.head? ≠
      some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :=
    ImplTrace.canonicalPreKey_head_ne_whisper ImplTrace.canonicalPreKey_highBitWireBytes
  refine spec_half_real3Call_of_gen Witnesses.Cheval26SmallSubgroupHighBitCli.setup
    CompSmallSubgroupTrace.highBitWireBytes CliBridge.acceptMsg40
    sameSetupAsHB_hb hhead38 hpHB ?_ ?_
  · -- Branch A (`hNoAccept`): honest `o.ek` has bit 255 clear (`pkEkFast`), contradicting `highBitWireBytes`
    intro _iw _r _S _g _pre _mid _post _hb _shown _cl _e _c' hfit _hSpqr
      tr₁ o _m₀ _tr₂ _ms
      _hpre _hmid _hpost _hm₀ _hns _hreach _hnb _hnoleak hpins
      _ _ _ _ _ _ _ _wb _hikA_eq hek_eq _hct_eq _hkeys_eq hpm
    obtain ⟨p', hp', hbk', _⟩ := hpm
    rw [hpHB] at hp'
    injection hp' with hp_eq
    subst hp_eq
    have ho_canon : o = canonicalOut tr₁ := canonicalOut_eq_iniAliceOut hfit.1.1.1.1 tr₁
    have hgek := (gamma_o_ek_ct_real hfit.1.2.2 hpins).1
    rw [hek_eq, ho_canon, hgek] at hbk'
    exact hbk_ne hbk'
  · -- Branch B (`hNoBsc`): witness `x₀` with `x25519TorsionVariant o.ek 1 0`
    intro iw r S g _blk₁ pre mid post hb shown cl e c' hfit hSpqr
      tr₁ o m₀ tr₂ stA _ms₀ ms'
      hpre hmid hpost hm₀ _hek₂ _hct₂ hekK hctK hencK _hsm hex_mv hpins
    have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
    have hB : r.bob = "bob" := hfit.2.2.2
    let x₀ : PreKeyRep :=
      ⟨DY.X25519.x25519TorsionVariant o.ek 1 0, o.ct,
       CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)⟩
    have ho_canon : o = canonicalOut tr₁ := canonicalOut_eq_iniAliceOut hNe tr₁
    have hstA_canon : stA = canonicalStA tr₁ := canonicalStA_eq_iniAliceStartState hNe hB tr₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, dPkEk, _, dKct, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, dEncOut, _, _, _, _⟩ :=
      inDag_core38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins
    have dVarCanon := inDag_variant0 (v := 1)
      (inDag_mono (List.subset_append_left _ hbExtraCs) dPkEk)
      variantBytes_pkEkFast_eq
      (List.mem_append_right _ List.mem_cons_self)
    have hx₀_ek_pack : x₀.ek =
        ({ key := (canonicalOut tr₁).ek, variation := 1, torsion := 0 } :
          DY.X25519.Variant.SubF DY.Bytes).pack := by
      dsimp only [x₀]
      rw [ho_canon]
      exact x25519TorsionVariant_dhPk_1_0 (randTerm tr₁.length 32)
    have dX0Ek := hx₀_ek_pack ▸ dVarCanon
    have hx₀_ekK : x₀.ek.AttackerKnows (runTraceMoves r
        (pre ++ m₀ :: mid ++
          .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)) := by
      have hnorm : DY.X25519.x25519Key o.ek = o.ek := by
        rw [ho_canon]
        exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq _
      exact CompRX0Split38.attackerKnows_torsionVariant 1 0 _ o.ek hnorm hekK
    have hx_msg_γ : pHB.message = gamma iw.1 S g x₀.msg := by
      dsimp only [x₀]
      rw [hstA_canon, dEncOut.1]
      exact hmsg_eo
    have hx₀_mem : x₀ ∈ preKeyRepresentations iw.1 r S g ms'
        CompSmallSubgroupTrace.highBitWireBytes := by
      refine swap_and_mem_real38 rfl hpHB
        (preKeyOuterMatches_of_sameSetupAsHB sameSetupAsHB_hb hfit hpHB
          hver hspkId hkpkId hik hopk_p)
        hx₀_ekK hctK hencK ?_ ?_ hx_msg_γ ?_
      · rw [dX0Ek.1]; exact hbk_var
      · dsimp only [x₀]; rw [ho_canon, dKct.1]; exact hkct
      · exact CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic
          iw.1 S g tr₂ stA cl (tr₂.length + 2) pHB rfl rfl hx_msg_γ.symm hcanHB
    refine ⟨x₀, hx₀_mem, ?_⟩
    have hpost' : MovesFrom InvisibleNoEffect
        ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
      CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
    have henc' : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
        CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2) :=
      CompRVariantFree38.encrypt_next_split38_eq
        (some (tr₁.length + 3, tr₁.length + 4)) hm₀ hmid rfl
    have hek_key : DY.X25519.x25519Key x₀.ek = o.ek :=
      CompRNoBSC.x25519Key_torsionVariant_aliceOut_ek tr₁
        (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none 1 0
    refine CompExcuse.not_bobStartCollision_of_parts
      (not_kyberMismatchOn_o_ct_real sameSetupAsHB_hb hfit hpins rfl) ?_ ?_
    · refine not_memoCollisionOn_ms'_of_candHsBool (extraCs := hbExtraCs)
        sameSetupAsHB_hb hfit hSpqr hex_mv.1.2.1.2.1 hex_mv.1.2.1.2.2.1.1
        hpre hmid hpost hm₀ hpins ?_ noCandHs_hb
      intro t ht
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | hbt
      · exact dX0Ek.2
      · dsimp only [x₀]
        rw [ho_canon]
        exact listCovers_mono (List.subset_append_left _ hbExtraCs) dKct.2
      · dsimp only [x₀]
        rw [hstA_canon]
        exact listCovers_mono (List.subset_append_left _ hbExtraCs) dEncOut.2
      · have hsalts := CompRNoBSC.honestSalts_split_eq rfl rfl hpre hmid hpost' henc'
        rw [hsalts] at hbt
        have hu14 := CompRNoBSC.mem_bobTerms_x0_iff hNe hopk_p hek_key rfl rfl t hbt
        rw [canonicalStA_eq_iniAliceStartState hNe hB tr₁,
            canonicalOut_eq_iniAliceOut hNe tr₁] at hu14
        exact listCovers_mono (List.subset_append_left _ hbExtraCs)
          (listCovers_bobTerms14 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins hu14)
    · exact CompRNoBSC.not_bobOwnKeyMacGuess_x0
        (CompRNoBSC.bobKeys_x0_eq_some hNe hopk_p hek_key rfl)
        (Or.inr hidx_p)
        (CompRNoBSC.spqrChainKey_mem_honestSalts_of_split rfl rfl hpre hmid hpost' henc')

/-! ## 2. Real-Primitive Direct-ELF `ImplHalf`, `CoinsFresh`, Non-Vacuity, and Security Bridge -/

/-- Direct-ELF 0-hook real-primitive `ImplHalf` for `Cheval26SmallSubgroupHighBitCli`. -/
theorem impl_half_real_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ImplTrace.ValidCall0Files files0 = true)
    (hRun0 : CryptoVerification.SignalSession.cliRunElf H addrs ImplTrace.hbInp0 =
      some (ImplTrace.hbOut0 files0))
    (hRun1 : CryptoVerification.SignalSession.cliRunElf H addrs (ImplTrace.hbInp1 files0) =
      some (ImplTrace.hbOut1 files1))
    (hRun2 : CryptoVerification.SignalSession.cliRunElf H addrs ImplTrace.hbInp2 =
      some (ImplTrace.hbOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
      H Witnesses.Cheval26SmallSubgroupHighBitCli.trace :=
  ss_impl_half_real_of_three_calls_elf
    hbSetup_plausible
    realPubKeysMatchTable_hb
    rfl rfl rfl
    ImplTrace.hbBundle_blob_eq
    (c2Msg := ImplTrace.hbC2Msg)
    (c2Out := ImplTrace.ssC2Out)
    (ev2 := CliBridge.evRecv ImplTrace.hbC2Msg)
    hbC2Msg_canon
    hbC2Msg_stdinBounded
    (fun q hq => CompSmallSubgroupTrace.highBit_pqFromHonest q
      (by rw [CompSmallSubgroupTrace.highBitWireBytes_eq]; exact hq))
    (by
      unfold runEventOf runInput ImplTrace.ssCall2 CliBridge.evRecv
      rw [ImplTrace.rngMsg39_eq_ssC2Coins, ImplTrace.acceptMsg40_eq_ssC2Out]
      rfl)
    (by
      change CliBridge.cliEvents CompSmallSubgroupTrace.highBitWireFast = _
      unfold CompSmallSubgroupTrace.highBitWireFast
      rw [← CompSmallSubgroupTrace.highBitWireBytes_eq,
          ← CliBridge.recvMsg38_eq_ss_highBitWireBytes]
      exact CliBridge.cliEvents_eq)
    H addrs files0 files1 files2 hValid0 hRun0 hRun1 hRun2

theorem coinsFresh_cheval26SmallSubgroupHighBitCli_real :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.Cheval26SmallSubgroupHighBitCli.setup iw r →
      CoinsFresh r Witnesses.Cheval26SmallSubgroupHighBitCli.trace := by
  intro _iw r hf
  obtain ⟨iw₀, r₀, hf₀⟩ :=
    Symbolic.BugInjection.cliSetupMatches_satisfiable
      Witnesses.Cheval26SmallSubgroupHighBitCli.setup hbSetup_plausible
  have h₀ := coinsFresh_unpinned_cheval26SmallSubgroupHighBitCli iw₀ r₀ hf₀
  unfold CoinsFresh at h₀ ⊢
  rwa [setupDHSecrets_of_compFits hf.1.1, ← setupDHSecrets_of_compFits hf₀.1]

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.Cheval26SmallSubgroupHighBitCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.Cheval26SmallSubgroupHighBitCli.setup hbSetup_plausible

theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage)
        (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.Cheval26SmallSubgroupHighBitCli.setup)
        elf Witnesses.Cheval26SmallSubgroupHighBitCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness
    spec_half_real hi coinsFresh_cheval26SmallSubgroupHighBitCli_real

end Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof
