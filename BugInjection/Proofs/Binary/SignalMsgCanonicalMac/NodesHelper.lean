/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.NodesShiftReady
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4
import DyLeanLemmas.DY.Bytes.Basic
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtRealRowOK
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Keygen Shift-Lift Helpers for `SignalMsgCanonicalMac` (`NodesHelper.lean`)

Provides:
1. `not_memoCollisionOn_send_pt`: generic real-primitive plaintext `.send` non-collision
   (`8 < pt.length < 32 ∧ pt.length % 16 ≠ 0` and not an infix of any prefix coin tape).
2. `clean2_extraLeavesAndM3` and `clean4_extraLeavesAndM3`: kernel-certified
   `ShiftLiftMemo.ExtraLeavesDisjoint` + 4-way M3 DH-public-key disjointness for Call 2 (`bobStart`)
   and Call 4 (non-canonical Whisper `recv`).
3. `bobTrials_clean2_m2_own_sub` and `smTermsReady`: `TrialCtxOk` and structural
   `ShiftTermReady IsDhSk7003` certificates for all Call-2 and Call-4 terms.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet
  (RecvChain TRState computeMac createChain kdfCk spqrA2B spqrB2A trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step TrialCtx
   VisEntry assumedInjective bobTrials concretizeDh concretizeDhPk concretizeKemEncap
   concretizeKemSS concretizeSym gDh gDhPk gKemEncap gKemSS gSym0 gamma gamma' node ofByteArray
   opaqueNode ownKeys plaintextTerms prefixTerms principalTerms randTerm runTrace setupPublic
   setupRandomsAt setupSecret setupTrace storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation RealPrimsMatch RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen (keygenLrKyberSeed keygenSpkSec)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (keygenSetup setup)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesShiftReady
  (ShiftTermReady shiftTermReady_agree_dhPk shiftTermReady_computeMac shiftTermReady_concat
   shiftTermReady_createChain_dhPk shiftTermReady_dhPk shiftTermReady_kdfCk shiftTermReady_kemEncap
   shiftTermReady_kemPk_16 shiftTermReady_lit shiftTermReady_pqxdhKdf shiftTermReady_rand
   shiftTermReady_rand_32 shiftTermReady_serializedIk shiftTermReady_spqrChainKey
   shiftTermReady_spqrInit shiftTermReady_spqrRecvSt shiftTermReady_spqrSend shiftTermReady_sym
   shiftTermReady_trMsgKeys shiftTermReady_trWire)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (setupPublic_0_bridge setupPublic_2_bridge)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval (withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (prefixTerms_termRandAt randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (RandAt gamma'_randTerm_32 gamma_randTerm_of_ne_zero memo_entry_inv pack_of_view_eq_some)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt (hooks_encaps_drop_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dh ms_pack_dhPk ms_pack_kdf ms_pack_kemEncap ms_pack_kemSS ms_pack_sym)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_randTerm_nz gamma'_trunc8 gamma_dhPk_real gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK
  (RealRowOK prefixTerms_realRowOK)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (bytesOf dhsBId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encMsg3Pure encSig1Pure encSig3Pure key0Pure
   key3Pure o1Pure pqMsg1Pure pqMsg3Pure stA0Pure stA1Pure stB1Pure stB1Pure_cks_eq stB1Pure_rk_eq
   stB1Pure_sid_eq stB2Pure tMut4M2Pure wire4MutPure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (bobTrials_clean2_exists p1Of plaintextTerms_visClean2 r0 sendTerms_visClean2 setupPublic_eq_r0
   setupSecret_eq_r0 storedSecrets_t6Clean storedStates_t6Clean t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac
  (plaintextTerms_visClean4 sendTerms_visClean4 storedSecrets_t8Clean storedStates_t8Clean
   t8Clean visClean4)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
  (body3M2Bytes body4M2Bytes ck0Bytes cksA0Bytes cksA1Bytes cksB0Bytes cksB1Bytes coins1Bytes
   coins2Bytes ct1M2Bytes ct3M2Bytes dhsA0Bytes ek0Bytes encKey1Bytes encKey3Bytes ent0Bytes
   iv1Bytes iv3Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes mac3M2Bytes macKey1Bytes macKey3Bytes
   msg1M2Bytes pqrBytes pqMsg1Bytes pqMsg3Bytes pt1M2Bytes pt3M2Bytes rk0Bytes rk1Bytes rk2Bytes
   salt1Bytes salt3Bytes seedA0Bytes seedB0Bytes wire1M2Bytes wire3M2Bytes wire4M2Bytes)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers
  (CandEntry EntryCovered ListCovers listCovers_append)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
  (coins_slice_props leBytes_eq_leBytesFast natBytes_eq_leBytesFast x25519_pub_facts)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2
  (CoversTerm aiTerms24 covers_concat covers_msgKeys covers_pqSecret covers_pts_nil covers_rand_nz
   covers_recvTailTerm_0_1 covers_recvTailTerm_1_2 decEqCandEntry encKeyZ1Bytes gClean
   gClean_σ_facts ivBlockZ1Bytes listCovers_flatMap_cons listCovers_flatMap_nil listCovers_of_eq
   listCovers_subset listCovers_trStateProxyRoots_oneRecv macKeyZ1Bytes macZ1Bytes
   mkHandshakeBundle prkZ1Bytes ptCand shapeFnOf shape_tRnd_eq u32SmallBytesList)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps
  (aiTerms4 ckBB0Pure covers_dedup covers_trial_group dedupCands listCovers_dedup mkCall4Bundle
   msgMut4Pure whisperTrials_clean4_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint extraLeavesDisjoint_of_bytesBool shiftExtraLeavesBytesDisjointBool
   shiftExtraLeavesKg shiftPqxdhSerNameBytes)

/-! ## 1. Generic Real-Primitive Plaintext `.send` Non-Collision -/

private theorem setupRandomsAt_size_ge_32 {r : ProtocolSetup} (hNe : r.alice ≠ r.bob) {p : Nat × Nat}
    (hp : p ∈ setupRandomsAt r) : 32 ≤ p.2 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk
      rcases hopk with rfl
      decide
    · cases hopk

private theorem flatMap_blockToBytesLE_length_mod_16 :
    ∀ (bs : List CryptoGames.CBC.Block),
      (bs.flatMap CryptoGames.CBC.blockToBytesLE).length % 16 = 0
  | [] => rfl
  | b :: rest => by
    simp only [List.flatMap_cons, List.length_append]
    have hb : (CryptoGames.CBC.blockToBytesLE b).length = 16 := rfl
    have ih := flatMap_blockToBytesLE_length_mod_16 rest
    omega

private theorem aesCbcEncrypt_length_mod_16
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (pt : HwBytes) :
    (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv pt).length % 16 = 0 :=
  flatMap_blockToBytesLE_length_mod_16 _

private theorem hooks_encaps_take_length (W : CryptoVerification.SignalSession.CliHooks)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList).take 1568).length = 1568 := by
  have h1 : (W.Q.encaps pk rand).1.toList.length = 1568 := List.Vector.toList_length _
  simp [h1]

private theorem nonRandom_assumedInjective_midLen
    {interp : ExternInterpretation}
    (hlaws : ExternCryptoLawsHold interp)
    (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u sh : DY.Bytes)
    (hinj : assumedInjective u = true)
    (hnot_known : ¬ u.AttackerKnows tr)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (hreal_row : RealRowOK interp S g tr (u, sh, gamma interp S g u))
    (hlen_gt8 : 8 < (gamma interp S g u).length)
    (hlen_lt32 : (gamma interp S g u).length < 32)
    (hlen_mod16 : (gamma interp S g u).length % 16 ≠ 0) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  have hhooks : HooksMatchInterpretation interp realCliHooks := hReal
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dhPk interp S g x]; dsimp only [gDhPk, concretizeDhPk, node]
      exact hlaws.x25519_public_key_length _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dh interp S g x]; dsimp only [gDh, concretizeDh, node]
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
    rcases hreal_row.1 x rfl with hkn | ⟨hk_len, hiv_len⟩
    · exact absurd hkn hnot_known
    · have hiv_take : ((gamma interp S g x.iv).take 16).length = 16 :=
        List.length_take_of_le hiv_len
      have haes := hhooks.2.1 (gamma interp S g x.msg) (gamma interp S g x.key)
        ((gamma interp S g x.iv).take 16) hk_len hiv_take
      have hmod : (gamma interp S g x.pack).length % 16 = 0 := by
        unfold gamma; rw [ms_pack_sym interp S g x]; dsimp only [gSym0, concretizeSym, node]
        change ((interp aesCbcEncryptSymbol
          [gamma interp S g x.msg, gamma interp S g x.key,
            (gamma interp S g x.iv).take 16]).getD []).length % 16 = 0
        rw [haes, Option.getD_some]
        exact aesCbcEncrypt_length_mod_16 _ _ _ _
      exact absurd hmod hlen_mod16
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length ≤ 8 := by
      change (gamma' interp S g (DY.Trunc.trunc8 x.input)).bytes.length ≤ 8
      rw [gamma'_trunc8]
      exact List.length_take_le 8 _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    rcases hreal_row.2.1 x rfl with hkn | hpk_len
    · exact absurd hkn hnot_known
    · unfold gamma at hlen_gt8 hlen_lt32
      rw [ms_pack_kemEncap interp S g x] at hlen_gt8 hlen_lt32
      dsimp only [gKemEncap, concretizeKemEncap] at hlen_gt8 hlen_lt32
      split at hlen_gt8
      · rename_i h32
        let pkVec : List.Vector (BitVec 8) 1568 := ⟨gamma interp S g x.pk, hpk_len⟩
        let eVec : List.Vector (BitVec 8) 32 := ⟨gamma interp S g x.entropy, h32⟩
        have hkyb : interp kyberEncapsSymbol
            [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes] =
            some ((realCliHooks.Q.encaps pkVec eVec).1.toList ++
              (realCliHooks.Q.encaps pkVec eVec).2.toList) :=
          hhooks.2.2.2.2.2.1 pkVec eVec
        simp only [h32, ↓reduceIte, node, hkyb, Option.getD_some,
          hooks_encaps_take_length] at hlen_lt32
        omega
      · dsimp only [opaqueNode] at hlen_gt8
        simp at hlen_gt8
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
        unfold gamma; rw [ms_pack_kemSS interp S g x]; dsimp only [gKemSS, concretizeKemSS]
        simp only [he32, ↓reduceIte, node, hkyb, Option.getD_some]
        exact hooks_encaps_drop_length realCliHooks pkVec eVec
      omega

/-- Generic real-primitive `.send` plaintext non-collision (`¬ MemoCollisionOn`) for any plaintext
`pt` satisfying `8 < pt.length < 32`, `pt.length % 16 ≠ 0`, and `pt` not an infix of any prefix
run event's coin tape. -/
theorem not_memoCollisionOn_send_pt
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} {pt : HwBytes}
    (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis evs₁)
    (hgt8 : 8 < pt.length) (hlt32 : pt.length < 32) (hmod16 : pt.length % 16 ≠ 0)
    (hno_infix : ∀ rEv, .run rEv ∈ evs₁ → ¬ (pt <:+: rEv.coins))
    (hg_pt : g.σ (runTrace r ss).length 32 = pt) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  let tr := runTrace r ss
  intro hmcol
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
  have hx₂_bytes : x₂.2.2 = pt := hbytes_eq.symm.trans hg_pt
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
  subst hx₂_bytes
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv interp S g t₀ u sh v hx₂_memo
  have hreal_row : RealRowOK interp S g tr (u, sh, gamma interp S g u) := by
    rw [← hgam_u]
    exact prefixTerms_realRowOK hwf hex ht₀ (u, sh, v) hx₂_memo
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_midLen hc.1 hReal S g tr u sh
      hx₂_inj hx₂_not_known hss32 hreal_row
      (hgam_u ▸ hgt8) (hgam_u ▸ hlt32) (hgam_u ▸ hmod16)
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero interp S g rnd hsz_ne
  have hb_eq_σ : v = g.σ rnd.timestamp rnd.size := by
    rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hNe : r.alice ≠ r.bob := hwf.1
  have hrnd : RandAt tr rnd.timestamp rnd.size :=
    prefixTerms_termRandAt hex ht₀ u sh v rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r).length
  · have hrnd_s : RandAt (setupTrace r) rnd.timestamp rnd.size :=
      randAt_of_le_of_lt (runSteps_le ss _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe hrnd_s
    have hfresh_eq : g.σ rnd.timestamp rnd.size = r.fresh rnd.timestamp rnd.size :=
      hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hfresh_len : (r.fresh rnd.timestamp rnd.size).length = rnd.size :=
      hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hge32 : 32 ≤ rnd.size := setupRandomsAt_size_ge_32 hNe hsetup_mem
    have hlen_eq : v.length = rnd.size := by
      rw [hb_eq_σ, hfresh_eq, hfresh_len]
    omega
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 : (g.σ rnd.timestamp rnd.size).length = rnd.size :=
        hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term
      have hlen_eq : v.length = rnd.size := by
        rw [hb_eq_σ, hlen32]
      omega
    · unfold DY.Libsignal.Composed.Refinement.BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      dsimp only [List.map] at hbme
      have hp_eq : gamma interp S g (randTerm rnd.timestamp rnd.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      have hb_eq_p : v = p := by
        rw [hgam_u, hu_eq_rand, hp_eq]
      exact hno_infix rEv hrEv_mem (hb_eq_p ▸ hp_infix)

/-! ## 2. `CandEntry` Extra-Leaves + M3 DH-Key Disjointness Bridge -/

@[expose] def IsDhSk7003 (b : DY.Bytes) : Prop :=
  b = tRnd 0 32 ∨ b = tRnd 5 32 ∨ b = tRnd 10 32 ∨
  b = tRnd 22 32 ∨ b = tRnd 24 32 ∨ b = tRnd 38 32

@[expose] def smPkPairs : List (Fin 6 × Nat) :=
  [(0, 12), (1, 13), (2, 14), (3, 15), (4, 16), (5, 17)]

@[expose] def compPubFast (i : Fin 6) : HwBytes :=
  match i.val with
  | 0 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32 0x6f70c3a23cdfd99e2f2fcd891a46c9b60277d75d5b9b32678f590412e87ce654
  | 1 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32 0x39db4be71a22438b40690e54576b0595cef2ba17dcb76b9bfdfcbbe5e3f0a46f
  | 2 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32 0x37fb2de762f64d0b08d8e5a2c0abbfe09c8485bbe6bf0d7eb2c4fb8e7d6043a9
  | 3 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32 0x4191d00ca5dd02c28c8762756784ce34df71893c8f43045b330e89b246e2d794
  | 4 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32 0x5f76647da8f9eff37b43185e2b9537442e866cbb05f716eb3c69e9038c94c31d
  | _ => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32 0x1cd39fadc085052bd43f40d71f98ea8e78c6aff64bac6e587f231e78128fb958

private theorem compPubOfIdx_eq_fast (i : Fin 6) : compPubOfIdx i = compPubFast i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    dsimp only [compPubOfIdx, compPubFast]
    exact leBytes_eq_leBytesFast _ _

@[expose] def smCheckAllAux (pkList : List (Fin 6 × Nat × HwBytes))
    (allC : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  let pkBytes := pkList.map (·.2.2)
  shiftExtraLeavesBytesDisjointBool
    (allC.map (·.bytes) ++ pkBytes)
    ((allC.filter (·.ai)).map (·.bytes) ++ pkBytes)
    anchorSfxs extraLeaves &&
  (pkList.all fun p =>
    allC.all fun c => (c.bytes != p.2.2) || (c.shapeTag == p.2.1)) &&
  (pkList.all fun p₁ => pkList.all fun p₂ =>
    (p₁.1 == p₂.1) || (p₁.2.2 != p₂.2.2))

@[expose] def smCheckAll (allC : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  smCheckAllAux (smPkPairs.map fun p => (p.1, p.2, compPubFast p.1)) allC anchorSfxs extraLeaves

private theorem suffix_drop_eq_helper {α : Type} {a b : List α} (h : a <:+ b) :
    a.length ≤ b.length ∧ b.drop (b.length - a.length) = a := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  rw [show (p ++ a).length - a.length = p.length by simp, List.drop_left]

private theorem shape_dhPk_tRnd {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (ts : Nat) :
    (gamma' interp S g (dhPk (tRnd ts 32))).shape = dhPk (tRnd ts 32) := by
  change (gamma' interp S g ({ sk := tRnd ts 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).shape =
    dhPk (tRnd ts 32)
  rw [ms_pack_dhPk interp S g { sk := tRnd ts 32 }]
  dsimp only [gDhPk, concretizeDhPk, node]
  change dhPk (gamma' interp S g (randTerm ts 32)).shape = dhPk (tRnd ts 32)
  rw [gamma'_randTerm_nz interp S g (by decide)]
  rfl

private theorem gamma_tRnd_nz {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts sz : Nat} (hsz : sz ≠ 0) :
    gamma interp S g (tRnd ts sz) = g.σ ts sz :=
  gamma_randTerm_nz interp S g hsz

private theorem sm_dhSk_info {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {aiList : List DY.Bytes} (hReal : RealPrimsMatch interp') (hai : aiTerms24.IsPrefix aiList)
    {b : DY.Bytes} (hb : IsDhSk7003 b) :
    ∃ p ∈ smPkPairs, p.2 ≠ 0 ∧
      shapeFnOf interp' S0 gClean aiList p.2 = dhPk b ∧
      gamma interp' S0 gClean (dhPk b) = compPubFast p.1 := by
  have hget : ∀ (k : Nat) (hk : k < aiTerms24.length),
      shapeFnOf interp' S0 gClean aiList (k + 1) = (gamma' interp' S0 gClean (aiTerms24[k]'hk)).shape := by
    intro k hk
    obtain ⟨rest, h_eq⟩ := hai
    unfold shapeFnOf
    rw [Nat.add_sub_cancel, ← h_eq, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(0, 12), by simp [smPkPairs], by decide,
      (hget 11 (by decide)).trans (shape_dhPk_tRnd 0), ?_⟩
    rw [gamma_dhPk_real S0 gClean hReal
        (by rw [gamma_tRnd_nz (by decide), gClean_σ_facts.1]; exact coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1),
      gamma_tRnd_nz (by decide), gClean_σ_facts.1, x25519_pub_facts.1, compPubOfIdx_eq_fast]
  · refine ⟨(1, 13), by simp [smPkPairs], by decide,
      (hget 12 (by decide)).trans (shape_dhPk_tRnd 5), ?_⟩
    rw [gamma_dhPk_real S0 gClean hReal
        (by rw [gamma_tRnd_nz (by decide), gClean_σ_facts.2.1]; exact coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.1),
      gamma_tRnd_nz (by decide), gClean_σ_facts.2.1, x25519_pub_facts.2.1, compPubOfIdx_eq_fast]
  · refine ⟨(2, 14), by simp [smPkPairs], by decide,
      (hget 13 (by decide)).trans (shape_dhPk_tRnd 10), ?_⟩
    rw [gamma_dhPk_real S0 gClean hReal
        (by rw [gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.1]; exact coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2),
      gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.1, x25519_pub_facts.2.2.1, compPubOfIdx_eq_fast]
  · refine ⟨(3, 15), by simp [smPkPairs], by decide,
      (hget 14 (by decide)).trans (shape_dhPk_tRnd 22), ?_⟩
    rw [gamma_dhPk_real S0 gClean hReal
        (by rw [gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.2.2.2.2.1]; exact coins_slice_props.2.2.2.2.2.2.2.2.1),
      gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.2.2.2.2.1, x25519_pub_facts.2.2.2.1, compPubOfIdx_eq_fast]
  · refine ⟨(4, 16), by simp [smPkPairs], by decide,
      (hget 15 (by decide)).trans (shape_dhPk_tRnd 24), ?_⟩
    rw [gamma_dhPk_real S0 gClean hReal
        (by rw [gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.1]; exact coins_slice_props.2.2.2.2.2.2.2.2.2.2.1),
      gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.1, x25519_pub_facts.2.2.2.2.1, compPubOfIdx_eq_fast]
  · refine ⟨(5, 17), by simp [smPkPairs], by decide,
      (hget 16 (by decide)).trans (shape_dhPk_tRnd 38), ?_⟩
    rw [gamma_dhPk_real S0 gClean hReal
        (by rw [gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.1]; exact coins_slice_props.2.2.2.2.2.1),
      gamma_tRnd_nz (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.1, x25519_pub_facts.2.2.2.2.2.1, compPubOfIdx_eq_fast]

section CandSection

attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local irreducible] ByteSpecs.hmacWith
attribute [local irreducible] DY.Libsignal.Composed.Refinement.leBytes
attribute [local irreducible] Symbolic.BugInjection.natBytes
attribute [local instance 2000] decEqCandEntry

private theorem extraLeavesAndM3_of_smCandHsBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {tr0 : ExecTrace} {vis0 : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends secrets visPts newTerms0 newPts0 aiList : List DY.Bytes}
    {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hReal : RealPrimsMatch interp')
    (hai : aiTerms24.IsPrefix aiList)
    (hsts : storedStates r0 tr0 = sts)
    (hsends : ((vis0.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr0 = secrets)
    (hpts : plaintextTerms vis0 = visPts)
    (hNew : ListCovers (visPts ++ newPts0) (shapeFnOf interp' S0 gClean aiList) newCs
      (newTerms0.flatMap fun t => (gamma' interp' S0 gClean t).memo))
    (hProxy : ListCovers (visPts ++ newPts0) (shapeFnOf interp' S0 gClean aiList) proxyCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts).flatMap
        fun t => (gamma' interp' S0 gClean t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp' S0 gClean (stateAnchorPair ls).1 ++
       gamma interp' S0 gClean (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : smCheckAll (dedupCands (newCs ++ proxyCs)) anchorSfxs extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 gClean tr0 vis0 newTerms0 extraLeaves ∧
    (∀ b, IsDhSk7003 b →
      ∀ y ∈ ((prefixTerms r0 tr0 vis0).flatMap (fun t => (gamma' interp' S0 gClean t).memo)) ++
            (newTerms0.flatMap (fun t => (gamma' interp' S0 gClean t).memo)),
        y.2.2 = gamma interp' S0 gClean (dhPk b) → y.2.1 = dhPk b) ∧
    (∀ b, IsDhSk7003 b → ∀ e ∈ extraLeaves,
      e.2.2 ≠ gamma interp' S0 gClean (dhPk b)) ∧
    (∀ b, IsDhSk7003 b →
      let bs := gamma interp' S0 gClean (dhPk b)
      (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates r0 tr0,
        ¬ List.IsSuffix
          (gamma interp' S0 gClean (stateAnchorPair ls).1 ++
           gamma interp' S0 gClean (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb)) ∧
    (∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
      gamma interp' S0 gClean (dhPk b₁) = gamma interp' S0 gClean (dhPk b₂) → b₁ = b₂) := by
  let allCs := dedupCands (newCs ++ proxyCs)
  let sf := shapeFnOf interp' S0 gClean aiList
  have hNewAll : ListCovers (visPts ++ newPts0) sf allCs
      (newTerms0.flatMap fun t => (gamma' interp' S0 gClean t).memo) :=
    listCovers_dedup (listCovers_subset (fun _ hc => List.mem_append_left _ hc) hNew)
  have hProxyAll : ListCovers (visPts ++ newPts0) sf allCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts).flatMap
        fun t => (gamma' interp' S0 gClean t).memo) :=
    listCovers_dedup (listCovers_subset (fun _ hc => List.mem_append_right _ hc) hProxy)
  unfold smCheckAll smCheckAllAux at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hDisj, hTagEq⟩, hPkInj⟩ := hb
  let pkList : List (Fin 6 × Nat × HwBytes) := smPkPairs.map fun p => (p.1, p.2, compPubFast p.1)
  have hmem_pk : ∀ {p}, p ∈ smPkPairs → (p.1, p.2, compPubFast p.1) ∈ pkList :=
    fun hp => List.mem_map.mpr ⟨_, hp, rfl⟩
  have hmem_pkB : ∀ {p}, p ∈ smPkPairs → compPubFast p.1 ∈ pkList.map (·.2.2) :=
    fun hp => List.mem_map.mpr ⟨_, hmem_pk hp, rfl⟩
  have hExDisj : ExtraLeavesDisjoint interp' r0 S0 gClean tr0 vis0 newTerms0 extraLeaves := by
    refine extraLeavesDisjoint_of_bytesBool ?_ ?_ ?_ ?_ ?_ hDisj
    · intro y hy
      obtain ⟨c, hc, hcov⟩ := hNewAll y hy
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩), fun hinj =>
        List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hcov.2.1 hinj⟩, hcov.1⟩)⟩
    · intro t ht y hy
      rw [hsends] at ht
      obtain ⟨c, hc, hcov⟩ := hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
    · intro ls hls
      rw [hsts] at hls
      refine ⟨fun p hp y hy => ?_, hAnchors ls hls⟩
      obtain ⟨c, hc, hcov⟩ := hProxyAll y (List.mem_flatMap.mpr ⟨p, by
        simp only [List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hy⟩)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
    · intro t ht y hy
      rw [hsec] at ht
      obtain ⟨c, hc, hcov⟩ := hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
      exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩))
    · intro t ht y hy
      rw [hpts] at ht
      obtain ⟨c, hc, hcov⟩ := hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
  unfold shiftExtraLeavesBytesDisjointBool at hDisj
  simp only [Bool.and_eq_true] at hDisj
  obtain ⟨⟨⟨⟨hExAll, _⟩, _⟩, _⟩, hInjEx⟩ := hDisj
  have hPkNoBad : ∀ p ∈ smPkPairs,
      (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 (compPubFast p.1)) ∧
      (∀ ls ∈ storedStates r0 tr0,
        ¬ List.IsSuffix
          (gamma interp' S0 gClean (stateAnchorPair ls).1 ++
           gamma interp' S0 gClean (stateAnchorPair ls).2) (compPubFast p.1)) ∧
      (compPubFast p.1).length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, compPubFast p.1 ≠ lb) := by
    intro p hp
    have hmem : compPubFast p.1 ∈ (allCs.filter (·.ai)).map (·.bytes) ++ pkList.map (·.2.2) :=
      List.mem_append_right _ (hmem_pkB hp)
    have h1 := List.all_eq_true.mp hInjEx _ hmem
    simp only [Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · rw [hsts] at hls
      have h2 := List.all_eq_true.mp h1.1.1.2 _ (hAnchors ls hls)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
  have hCovToShape : ∀ p ∈ smPkPairs, p.2 ≠ 0 → ∀ {b : DY.Bytes}, sf p.2 = dhPk b →
      ∀ {y : DY.Bytes × DY.Bytes × HwBytes}, (∃ c ∈ allCs, EntryCovered (visPts ++ newPts0) sf c y) →
      y.2.2 = compPubFast p.1 → y.2.1 = dhPk b := by
    intro p hp hp2 b hsf y ⟨c, hc, hcov⟩ hyb
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hTagEq _ (hmem_pk hp)) c hc
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hchk
    rcases hchk with hne | htag
    · exact absurd (hcov.1.trans hyb) hne
    · have hsh := hcov.2.2.1 (htag ▸ hp2)
      rw [htag, hsf] at hsh
      exact hsh
  refine ⟨hExDisj, ?_, ?_, ?_, ?_⟩
  · intro b hb y hy hyb
    obtain ⟨p, hp, hp2, hsf, hgam⟩ := sm_dhSk_info hReal hai hb
    rw [hgam] at hyb
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      rw [hsends, hsts, hsec, hpts] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
      · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [hsnd], hmy⟩)) hyb
      · rcases serialize_localTR_memo interp' S0 gClean ls hmy with ⟨q, hq, hmq⟩ | ⟨_, hsfx⟩
        · exact hCovToShape p hp hp2 hsf
            (hProxyAll y (List.mem_flatMap.mpr ⟨q, by
              simp only [List.mem_append, List.mem_flatMap]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hq⟩)), hmq⟩)) hyb
        · rw [hyb] at hsfx
          exact absurd hsfx ((hPkNoBad p hp).2.1 ls (hsts ▸ hls))
      · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [hsc], hmy⟩)) hyb
      · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [hpt], hmy⟩)) hyb
    · exact hCovToShape p hp hp2 hsf (hNewAll y hy_new) hyb
  · intro b hb e he
    obtain ⟨p, hp, _, _, hgam⟩ := sm_dhSk_info hReal hai hb
    rw [hgam]
    have hmem : compPubFast p.1 ∈ allCs.map (·.bytes) ++ pkList.map (·.2.2) :=
      List.mem_append_right _ (hmem_pkB hp)
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) _ hmem)
  · intro b hb
    obtain ⟨p, hp, _, _, hgam⟩ := sm_dhSk_info hReal hai hb
    dsimp only; rw [hgam]
    exact hPkNoBad p hp
  · intro b₁ b₂ hb₁ hb₂ hgam
    obtain ⟨p₁, hp₁, _, hsf₁, hgam₁⟩ := sm_dhSk_info hReal hai hb₁
    obtain ⟨p₂, hp₂, _, hsf₂, hgam₂⟩ := sm_dhSk_info hReal hai hb₂
    rw [hgam₁, hgam₂] at hgam
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hPkInj _ (hmem_pk hp₁)) _ (hmem_pk hp₂)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    rcases hchk with heq1 | hne
    · have hp_eq : p₁ = p₂ := by
        simp only [smPkPairs, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hp₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (simp at heq1)
      subst hp_eq
      have hdh : dhPk b₁ = dhPk b₂ := hsf₁.symm.trans hsf₂
      change ({ sk := b₁ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack =
        ({ sk := b₂ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack at hdh
      exact congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hdh)
    · exact absurd hgam hne

private theorem sm_extraLeaves_forced
    (allCs : List CandEntry) (anchorSfxs : List HwBytes)
    (h :
      (forceListBV8 keygenSetup.coinsA fun cA =>
       forceListBV8 keygenSetup.coinsB fun cB =>
       forceListBV8 (keygenLrKyberSeed cB) fun b0 =>
       forceListBV8 (keygenSpkSec cA) fun b1 =>
       forceListBV8 (keygenLrKyberSeed cA) fun b2 =>
       forceListBV8 (compPubFast 0) fun pk0 =>
       forceListBV8 (compPubFast 1) fun pk1 =>
       forceListBV8 (compPubFast 2) fun pk2 =>
       forceListBV8 (compPubFast 3) fun pk3 =>
       forceListBV8 (compPubFast 4) fun pk4 =>
       forceListBV8 (compPubFast 5) fun pk5 =>
       withForcedList allCs [] fun allC =>
       smCheckAllAux
         [(0, 12, pk0), (1, 13, pk1), (2, 14, pk2), (3, 15, pk3), (4, 16, pk4), (5, 17, pk5)]
         allC anchorSfxs [(16, 64, b0), (22, 32, b1), (28, 64, b2)]) = true) :
    smCheckAll allCs anchorSfxs (shiftExtraLeavesKg keygenSetup false) = true := by
  simp only [forceListBV8_eq, withForcedList_eq, List.reverse_nil, List.nil_append] at h
  exact h

/-! ## 3. Call-2 (`bobStart`) & Call-4 (Whisper) `ExtraLeavesDisjoint` + M3 Certificates -/

set_option maxHeartbeats 2000000 in
theorem clean2_extraLeavesAndM3 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    let newTerms :=
      [(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials r (t6Clean 64) (p1Of true) (xClean 64) (encSig1Pure 64).2).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2)
    ExtraLeavesDisjoint iw.1 r S gClean (t6Clean 64) (visClean2 64) newTerms
      (shiftExtraLeavesKg keygenSetup false) ∧
    (∀ b, IsDhSk7003 b →
      ∀ y ∈ ((prefixTerms r (t6Clean 64) (visClean2 64)).flatMap (fun t => (gamma' iw.1 S gClean t).memo)) ++
            (newTerms.flatMap (fun t => (gamma' iw.1 S gClean t).memo)),
        y.2.2 = gamma iw.1 S gClean (dhPk b) → y.2.1 = dhPk b) ∧
    (∀ b, IsDhSk7003 b → ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      e.2.2 ≠ gamma iw.1 S gClean (dhPk b)) ∧
    (∀ b, IsDhSk7003 b →
      let bs := gamma iw.1 S gClean (dhPk b)
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates r (t6Clean 64),
        ¬ List.IsSuffix
          (gamma iw.1 S gClean (stateAnchorPair ls).1 ++
           gamma iw.1 S gClean (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb)) ∧
    (∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
      gamma iw.1 S gClean (dhPk b₁) = gamma iw.1 S gClean (dhPk b₂) → b₁ = b₂) := by
  dsimp only
  let interp := iw.1
  have hc : ExternContractsHoldCli interp := hFits.1.2.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha hbob hopk (t6Clean 64) true 64
  rw [htrials]
  let pts := [tRnd 31 32]
  let sf := shapeFnOf interp S gClean aiTerms24
  let hb := mkHandshakeBundle hc hReal hSpqr hkpk (pts := pts) (aiList := aiTerms24)
    List.mem_cons_self ⟨[], List.append_nil _⟩
  let rPt := ptCand 8 pt1M2Bytes
  have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
      (k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1)) := by
    intro k hk _
    unfold sf shapeFnOf
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hk]
  have hcPt : CoversTerm interp S gClean pts sf pt1M2Bytes [rPt] (tRnd 31 32) :=
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
      (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 7 (by decide) (by decide)))
      (fun _ => List.mem_cons_self)
  have hr0_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 1) (isPt := false) (by decide) gClean_σ_facts.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 0 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr5_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 2) (isPt := false) (by decide) gClean_σ_facts.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 1 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr10_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 3) (isPt := false) (by decide) gClean_σ_facts.2.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 2 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr16_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 4) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 3 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hc_alice_str : ofByteArray "alice".toUTF8 = [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] := by
    simp [String.toUTF8_eq_toByteArray]; decide
  have hc_bob_str : ofByteArray "bob".toUTF8 = [0x62#8, 0x6f#8, 0x62#8] := by
    simp [String.toUTF8_eq_toByteArray]; decide
  have hsec0 := covers_pqSecret (pts := pts ++ [])
    (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] setup.aliceId _ hc_alice_str (by decide) hr0_c
  have hsec1 := covers_pqSecret (pts := pts ++ [])
    (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x62#8, 0x6f#8, 0x62#8] setup.bobId _ hc_bob_str (by decide) hr5_c
  have hsec2 := covers_pqSecret (pts := pts ++ [])
    (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x62#8, 0x6f#8, 0x62#8] setup.spk _ hc_bob_str (by decide) hr10_c
  have hsec3 := covers_pqSecret (pts := pts ++ [])
    (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x62#8, 0x6f#8, 0x62#8] (fillFresh 16 64) _ hc_bob_str (by decide) hr16_c
  have hsecs_cov :=
    listCovers_flatMap_cons hsec0 <| listCovers_flatMap_cons hsec1 <|
    listCovers_flatMap_cons hsec2 <| listCovers_flatMap_cons hsec3 <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hcSidA := covers_concat (pts := pts ++ [])
    (covers_pts_nil hb.cPk4) (covers_pts_nil hb.cRk0) rfl
  let cAInit : RecvChain :=
    { ratchetKey := dhPk (tRnd 10 32), chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }
  obtain ⟨htailA, uA, huA_mem, huA_gam⟩ := covers_recvTailTerm_0_1
    (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) cAInit rfl rfl
  have hstA0_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "alice" stA0Pure cAInit
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    (covers_pts_nil hb.cIk0s) (covers_pts_nil hb.cIk1s) (covers_pts_nil hb.cRk1)
    (covers_pts_nil hb.cDhsA) (covers_pts_nil hb.cCksA0) hcSidA
    (covers_pts_nil hb.cStA0Spqr) (covers_pts_nil hb.cPk2) (covers_pts_nil hb.cCk0) htailA
  have hstA1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "alice" (stA1Pure 64) cAInit
    (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) rfl
    (covers_pts_nil hb.cIk0s) (covers_pts_nil hb.cIk1s) (covers_pts_nil hb.cRk1)
    (covers_pts_nil hb.cDhsA) (covers_pts_nil hb.cCksA1) hcSidA
    (covers_pts_nil hb.cStA1Spqr) (covers_pts_nil hb.cPk2) (covers_pts_nil hb.cCk0) htailA
  let anchorSfxs2 : List HwBytes := u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8]))
  have hanc0 : gamma interp S gClean (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ++
      gamma interp S gClean (stateAnchorPair ⟨"alice", stA0Pure⟩).2 ∈ anchorSfxs2 := by
    change gamma interp S gClean cAInit.chainKey ++ gamma interp S gClean (recvTailTerm cAInit) ∈ anchorSfxs2
    rw [hb.cCk0.1, huA_gam]
    exact List.mem_map_of_mem huA_mem
  have hanc1 : gamma interp S gClean (stateAnchorPair ⟨"alice", stA1Pure 64⟩).1 ++
      gamma interp S gClean (stateAnchorPair ⟨"alice", stA1Pure 64⟩).2 ∈ anchorSfxs2 := hanc0
  let newCs2 : List CandEntry :=
    hb.csEk ++ hb.csCtKem ++ hb.csOut1 ++ hb.csRk0 ++ hb.csCk0 ++ hb.csPqr ++
    hb.csCksA0 ++ hb.csCksA1 ++ hb.csZCk1 ++ hb.csZMk1 ++ hb.csZIv1 ++ hb.csZMac1 ++
    hb.csCk1 ++ hb.csMk1 ++ hb.csIv1 ++ hb.csMac1 ++ [rPt]
  have hnew_cov : ListCovers (pts ++ []) sf newCs2
      (([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        ([{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
            extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr, stA0Pure.cks, (stA1Pure 64).cks],
            ownSalts := own, seed? := some (kdfCk stA0Pure.cks).2 }] : List TrialCtx).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2)).flatMap
        fun t => (gamma' interp S gClean t).memo) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cEk).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cCtKem).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cOut1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cRk0).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cCk0).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cPqr).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cCksA0).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cCksA1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cZCk1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cZMk1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cZIv1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cZMac1).2 x hxt
    · rw [symDec_symEnc_mem_eq hdec0] at hxt
      exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hcPt).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cCk1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cMk1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cIv1).2 x hxt
    · exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hb.cMac1).2 x hxt
    · rw [symDec_symEnc_mem_eq hdec1] at hxt
      exact listCovers_subset (fun _ hc => by simp [newCs2, hc]) (covers_pts_nil hcPt).2 x hxt
  have hsends_cov :=
    listCovers_flatMap_cons (covers_pts_nil hb.cEk) <|
    listCovers_flatMap_cons (covers_pts_nil hb.cCtKem) <|
    listCovers_flatMap_cons (covers_pts_nil hb.cOut1) <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hsts_cov := listCovers_of_eq
    (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap
      fun t => (gamma' interp S gClean t).memo)
    (listCovers_append hstA0_cov hstA1_cov)
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
  have hproxy_cov := listCovers_of_eq
    (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64] ++
        ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        ([DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
          DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
          DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
          DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)]) ++
        [tRnd 31 32]).flatMap fun t => (gamma' interp S gClean t).memo))
    (listCovers_append
      (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov)
      (listCovers_flatMap_cons (covers_pts_nil hcPt) (listCovers_flatMap_nil interp S gClean (pts ++ []) sf)))
    (by simp only [List.flatMap_append])
  refine extraLeavesAndM3_of_smCandHsBool hReal ⟨[], List.append_nil _⟩
    (storedStates_t6Clean ha hbob hopk 64)
    (sendTerms_visClean2 64)
    (storedSecrets_t6Clean 64)
    (plaintextTerms_visClean2 64)
    hnew_cov hproxy_cov
    (fun ls hls => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl
      · exact hanc0
      · exact hanc1)
    ?_
  refine sm_extraLeaves_forced _ _ ?_
  dsimp only [newCs2, anchorSfxs2, rPt, hb, mkHandshakeBundle, covers_msgKeys,
    prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes, ivBlockZ1Bytes, macZ1Bytes,
    keygenSetup, setup, compPubOfIdx, ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes, kyberSs0Bytes,
    rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes, cksA0Bytes, seedA0Bytes, cksA1Bytes,
    salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes, iv1Bytes, ct1M2Bytes, wire1M2Bytes,
    mac1M2Bytes, msg1M2Bytes, pt1M2Bytes, coins1Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem clean4_extraLeavesAndM3 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    let newTerms :=
      tMut4M2Pure 64 0 ::
        (whisperTrials iw.1 r S gClean (t8Clean 64 0) msgMut4Pure).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure)
    ExtraLeavesDisjoint iw.1 r S gClean (t8Clean 64 0) (visClean4 64 0) newTerms
      (shiftExtraLeavesKg keygenSetup false) ∧
    (∀ b, IsDhSk7003 b →
      ∀ y ∈ ((prefixTerms r (t8Clean 64 0) (visClean4 64 0)).flatMap (fun t => (gamma' iw.1 S gClean t).memo)) ++
            (newTerms.flatMap (fun t => (gamma' iw.1 S gClean t).memo)),
        y.2.2 = gamma iw.1 S gClean (dhPk b) → y.2.1 = dhPk b) ∧
    (∀ b, IsDhSk7003 b → ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      e.2.2 ≠ gamma iw.1 S gClean (dhPk b)) ∧
    (∀ b, IsDhSk7003 b →
      let bs := gamma iw.1 S gClean (dhPk b)
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates r (t8Clean 64 0),
        ¬ List.IsSuffix
          (gamma iw.1 S gClean (stateAnchorPair ls).1 ++
           gamma iw.1 S gClean (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb)) ∧
    (∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
      gamma iw.1 S gClean (dhPk b₁) = gamma iw.1 S gClean (dhPk b₂) → b₁ = b₂) := by
  dsimp only
  let interp := iw.1
  have hc : ExternContractsHoldCli interp := hFits.1.2.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  rw [whisperTrials_clean4_real hFits hSpqr hkpk]
  let pts := [tRnd 31 32, tRnd 47 32]
  let sf := shapeFnOf interp S gClean aiTerms4
  let b4 := mkCall4Bundle hc hReal hSpqr hkpk
  have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
      k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1) := by
    intro k hk _
    unfold sf shapeFnOf aiTerms4
    rw [Nat.add_sub_cancel, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hcPt1 : CoversTerm interp S gClean (pts ++ []) sf pt1M2Bytes [ptCand 8 pt1M2Bytes] (tRnd 31 32) :=
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 7 (by decide) (by decide)))
      (fun _ => List.mem_cons_self)
  have hcPt3 : CoversTerm interp S gClean (pts ++ []) sf pt3M2Bytes [ptCand 11 pt3M2Bytes] (tRnd 47 32) :=
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 11) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.2
      (fun _ => shape_tRnd_eq (by decide) (hget24 10 (by decide) (by decide)))
      (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
  let newCs : List CandEntry :=
    b4.csTMut4 ++ b4.csCksB0 ++ b4.csCksB1 ++ b4.csCkBB0 ++ b4.csCksBB1 ++
    b4.csCk3 ++ b4.csMk3 ++ b4.csIv3 ++ b4.csMac4K3A ++ [ptCand 11 pt3M2Bytes] ++ b4.csTrialsOther
  have hnew_cov : ListCovers (pts ++ []) sf newCs
      (((tMut4M2Pure 64 0) ::
        ([ { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
             extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
             ownSalts := ownKeys r (t8Clean 64 0) stA0Pure msgMut4Pure,
             seed? := some (kdfCk (stB1Pure 64).cks).2 },
           { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
             extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
             ownSalts := ownKeys r (t8Clean 64 0) (stA1Pure 64) msgMut4Pure,
             seed? := some (kdfCk (stB1Pure 64).cks).2 },
           { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
             extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
             ownSalts := ownKeys r (t8Clean 64 0) (stB1Pure 64) msgMut4Pure,
             seed? := some (kdfCk ckBB0Pure).2 },
           { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
             extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
             ownSalts := ownKeys r (t8Clean 64 0) (stB2Pure 64 0) msgMut4Pure,
             seed? := some (kdfCk ckBB0Pure).2 } ] : List TrialCtx).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure)).flatMap
        fun t => (gamma' interp S gClean t).memo) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have hsub_other : ∀ c ∈ b4.csTrialsOther, c ∈ newCs := fun _ hc => by simp [newCs, hc]
    have hpt3_sub : ∀ y ∈ (gamma' interp S gClean (tRnd 47 32)).memo,
        ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c y :=
      fun y hy => listCovers_subset
        (fun c hc => by rw [List.mem_singleton.mp hc]; simp [newCs]) hcPt3.2 y hy
    rcases List.mem_cons.mp ht with rfl | ht_trials
    · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cTMut4.2 x hxt
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ht_trials
      have htrialAB : ∀ {own : List DY.Bytes}
          (_ : t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
              extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
              ownSalts := own, seed? := some (kdfCk (stB1Pure 64).cks).2 }),
          ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := by
        intro _ h
        dsimp only [trialTerms, msgMut4Pure] at h
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 |
          rfl | rfl | rfl | rfl | hdec1 |
          rfl | rfl | rfl | rfl | hdec2
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksB0.2 x hxt
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksB1.2 x hxt
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · rw [symDec_symEnc_mem_eq hdec0] at hxt; exact hpt3_sub x hxt
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · rw [symDec_symEnc_mem_eq hdec1] at hxt; exact hpt3_sub x hxt
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCk3.2 x hxt
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cMk3.2 x hxt
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cIv3.2 x hxt
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cMac4K3A.2 x hxt
        · rw [symDec_symEnc_mem_eq hdec2] at hxt; exact hpt3_sub x hxt
      have htrialBB : ∀ {own : List DY.Bytes}
          (_ : t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
              extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
              ownSalts := own, seed? := some (kdfCk ckBB0Pure).2 }),
          ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := by
        intro _ h
        dsimp only [trialTerms, msgMut4Pure] at h
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 |
          rfl | rfl | rfl | rfl | hdec1 |
          rfl | rfl | rfl | rfl | hdec2
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCkBB0.2 x hxt
        · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksBB1.2 x hxt
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · rw [symDec_symEnc_mem_eq hdec0] at hxt; exact hpt3_sub x hxt
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · rw [symDec_symEnc_mem_eq hdec1] at hxt; exact hpt3_sub x hxt
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        · rw [symDec_symEnc_mem_eq hdec2] at hxt; exact hpt3_sub x hxt
      rcases List.mem_append.mp ht_trials with htA0 | ht_r1
      · exact htrialAB htA0
      · rcases List.mem_append.mp ht_r1 with htA1 | ht_r2
        · exact htrialAB htA1
        · rcases List.mem_append.mp ht_r2 with htB1 | htB2
          · exact htrialBB htB1
          · exact htrialBB htB2
  have hr0_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 1) (isPt := false) (by decide) gClean_σ_facts.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 0 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr5_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 2) (isPt := false) (by decide) gClean_σ_facts.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 1 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr10_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 3) (isPt := false) (by decide) gClean_σ_facts.2.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 2 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr16_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
    (tag := 4) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 3 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hc_alice_str : ofByteArray "alice".toUTF8 = [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] := by
    simp [String.toUTF8_eq_toByteArray]; decide
  have hc_bob_str : ofByteArray "bob".toUTF8 = [0x62#8, 0x6f#8, 0x62#8] := by
    simp [String.toUTF8_eq_toByteArray]; decide
  have hsec0 := covers_pqSecret (pts := pts ++ [])
    (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] setup.aliceId _ hc_alice_str (by decide) hr0_c
  have hsec1 := covers_pqSecret (pts := pts ++ [])
    (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x62#8, 0x6f#8, 0x62#8] setup.bobId _ hc_bob_str (by decide) hr5_c
  have hsec2 := covers_pqSecret (pts := pts ++ [])
    (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x62#8, 0x6f#8, 0x62#8] setup.spk _ hc_bob_str (by decide) hr10_c
  have hsec3 := covers_pqSecret (pts := pts ++ [])
    (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
    [0x62#8, 0x6f#8, 0x62#8] (fillFresh 16 64) _ hc_bob_str (by decide) hr16_c
  have hsecs_cov :=
    listCovers_flatMap_cons hsec0 <| listCovers_flatMap_cons hsec1 <|
    listCovers_flatMap_cons hsec2 <| listCovers_flatMap_cons hsec3 <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hcSidA : CoversTerm interp S gClean (pts ++ []) sf (compPubOfIdx 4 ++ rk0Bytes) _ stA0Pure.sid :=
    covers_concat (pts := pts ++ []) (covers_pts_nil b4.hb.cPk4) (covers_pts_nil b4.hb.cRk0) rfl
  have hcSidB1 := (stB1Pure_sid_eq (cl₁ := 64)).symm ▸ hcSidA
  have hcSidB2 := hcSidB1
  have hcCB'_ck := (cB'Pure_chainKey_eq 64).symm ▸ covers_pts_nil b4.hb.cCksA1
  let cAInit : RecvChain :=
    { ratchetKey := dhPk (tRnd 10 32), chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }
  obtain ⟨htailA, uA, huA_mem, huA_gam⟩ := covers_recvTailTerm_0_1
    (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) cAInit rfl rfl
  obtain ⟨htailB, uB, huB_mem, huB_gam⟩ := covers_recvTailTerm_1_2
    (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) (cB'Pure 64) rfl rfl
  have hstA0_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "alice" stA0Pure cAInit
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
    (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cRk1)
    (covers_pts_nil b4.hb.cDhsA) (covers_pts_nil b4.hb.cCksA0) hcSidA
    (covers_pts_nil b4.hb.cStA0Spqr) (covers_pts_nil b4.hb.cPk2) (covers_pts_nil b4.hb.cCk0) htailA
  have hstA1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "alice" (stA1Pure 64) cAInit
    (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) rfl
    (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cRk1)
    (covers_pts_nil b4.hb.cDhsA) (covers_pts_nil b4.hb.cCksA1) hcSidA
    (covers_pts_nil b4.hb.cStA1Spqr) (covers_pts_nil b4.hb.cPk2) (covers_pts_nil b4.hb.cCk0) htailA
  have hstB1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "bob" (stB1Pure 64) (cB'Pure 64)
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.cRk2)
    (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB0) hcSidB1
    (covers_pts_nil b4.cStB1Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
  have hstB2_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "bob" (stB2Pure 64 0) (cB'Pure 64)
    (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.cRk2)
    (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB1) hcSidB2
    (covers_pts_nil b4.cStB2Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
  have hsends_cov := listCovers_dedup <|
    listCovers_flatMap_cons (covers_pts_nil b4.hb.cEk) <|
    listCovers_flatMap_cons (covers_pts_nil b4.hb.cCtKem) <|
    listCovers_flatMap_cons (covers_dedup (covers_pts_nil b4.hb.cOut1)) <|
    listCovers_flatMap_cons (covers_pts_nil b4.cOut3) <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hsts_cov := listCovers_of_eq
    (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩,
          ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap
        fun t => (gamma' interp S gClean t).memo)
    (listCovers_append (listCovers_dedup hstA0_cov)
      (listCovers_append (listCovers_dedup hstA1_cov)
        (listCovers_append (listCovers_dedup hstB1_cov) (listCovers_dedup hstB2_cov))))
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
  have hpts_cov :=
    listCovers_flatMap_cons hcPt1 <| listCovers_flatMap_cons hcPt3 <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hproxy_cov := listCovers_of_eq
    (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64, encMsg3Pure 64 0] ++
        ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩,
          ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        ([DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
          DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
          DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
          DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)]) ++
        [tRnd 31 32, tRnd 47 32]).flatMap fun t => (gamma' interp S gClean t).memo))
    (listCovers_append
      (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov) hpts_cov)
    (by simp only [List.flatMap_append])
  let anchorSfxs4 : List HwBytes :=
    u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8])) ++
    u32SmallBytesList.map (fun u => cksA1Bytes ++ (u ++ [1#8, 1#8, 0#8]))
  have hancA : gamma interp S gClean cAInit.chainKey ++ gamma interp S gClean (recvTailTerm cAInit) ∈
      anchorSfxs4 := by
    rw [b4.hb.cCk0.1, huA_gam]
    exact List.mem_append_left _ (List.mem_map_of_mem huA_mem)
  have hancB : gamma interp S gClean (cB'Pure 64).chainKey ++
      gamma interp S gClean (recvTailTerm (cB'Pure 64)) ∈ anchorSfxs4 := by
    rw [hcCB'_ck.1, huB_gam]
    exact List.mem_append_right _ (List.mem_map_of_mem huB_mem)
  refine extraLeavesAndM3_of_smCandHsBool hReal ⟨_, rfl⟩
    (storedStates_t8Clean ha hbob hopk 64 0)
    (sendTerms_visClean4 64 0)
    (storedSecrets_t8Clean 64 0)
    (plaintextTerms_visClean4 64 0)
    (listCovers_dedup hnew_cov)
    (listCovers_dedup hproxy_cov)
    (fun ls hls => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl
      · exact hancA
      · exact hancA
      · exact hancB
      · exact hancB)
    ?_
  refine sm_extraLeaves_forced _ _ ?_
  dsimp only [newCs, anchorSfxs4, b4, mkCall4Bundle, mkHandshakeBundle,
    covers_trial_group, covers_msgKeys,
    prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes, ivBlockZ1Bytes, macZ1Bytes,
    keygenSetup, setup, compPubOfIdx, bytesOf, dhsBId, ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes,
    kyberSs0Bytes, rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes, cksA0Bytes, seedA0Bytes,
    cksA1Bytes, salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes, iv1Bytes, ct1M2Bytes,
    wire1M2Bytes, mac1M2Bytes, msg1M2Bytes, pt1M2Bytes, coins1Bytes, coins2Bytes,
    rk2Bytes, cksB0Bytes, cksB1Bytes, seedB0Bytes, salt3Bytes, encKey3Bytes, macKey3Bytes,
    iv3Bytes, pqMsg3Bytes, ct3M2Bytes, wire3M2Bytes, mac3M2Bytes, body3M2Bytes, wire4M2Bytes,
    body4M2Bytes, pt3M2Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
  decide +kernel

end CandSection

/-! ## 4. Call-2 `ownSalts` Extraction & Structural `ShiftTermReady IsDhSk7003` -/

theorem bobTrials_clean2_m2_own_sub {r : ProtocolSetup}
    (ha : r.alice = "alice") (hbob : r.bob = "bob") (hopk : r.withOpk = false)
    {own : List DY.Bytes}
    (htrials : bobTrials r (t6Clean 64) (p1Of true) (xClean 64) (encSig1Pure 64).2 =
      [{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
         extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr, stA0Pure.cks, (stA1Pure 64).cks],
         ownSalts := own, seed? := some (kdfCk stA0Pure.cks).2 }]) :
    ∀ u ∈ own, u = key0Pure := by
  have hbt := htrials.symm
  unfold bobTrials
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm at hbt
  have hp_opk : (p1Of true).preKeyId = none := by decide +kernel
  rw [hp_opk,
      setupSecret_eq_r0 ha hbob hopk 1,
      setupSecret_eq_r0 ha hbob hopk 2,
      setupSecret_eq_r0 ha hbob hopk 4,
      setupPublic_eq_r0 ha hbob hopk 0,
      setupPublic_eq_r0 ha hbob hopk 2] at hbt
  have hp0 : setupPublic r0 0 = dhPk (tRnd 0 32) :=
    setupPublic_0_bridge r0 (by show "alice" ≠ "bob"; decide)
  have hp2 : setupPublic r0 2 = dhPk (tRnd 5 32) :=
    setupPublic_2_bridge r0 (by show "alice" ≠ "bob"; decide)
  have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 (by show "alice" ≠ "bob"; decide)
  have hs1' : setupSecret r0 1 = tRnd 5 32 := by unfold setupSecret; rw [hsr]; rfl
  have hs2' : setupSecret r0 2 = tRnd 10 32 := by unfold setupSecret; rw [hsr]; rfl
  have hs4' : setupSecret r0 4 = tRnd 16 64 := by unfold setupSecret; rw [hsr]; rfl
  dsimp only at hbt
  rw [hp0, hp2, hs1', hs2', hs4'] at hbt
  have hss : (DY.Libsignal.PQXDH.errToOption
      (DY.PQKem.kemDecap (tRnd 16 64) (xClean 64).ct)).getD
      (DY.PQKem.kemRejKey (tRnd 16 64) (xClean 64).ct) =
      (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
    change (DY.Libsignal.PQXDH.errToOption
      (DY.PQKem.kemDecap (tRnd 16 64) (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).1)).getD _ = _
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.kemDecap_kemEncap]; rfl
  have hkeys : pqxdhKdf (pqxdhIkm
      (agree (dhPk (tRnd 0 32)) (tRnd 10 32))
      (agree (xClean 64).ek (tRnd 5 32))
      (agree (xClean 64).ek (tRnd 10 32))
      (Option.map (fun x => agree (xClean 64).ek x) none)
      (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2) = o1Pure.keys := by
    dsimp only [xClean, o1Pure, Option.map_none, DY.Libsignal.PQXDH.aliceAgreement]
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 0 32) (tRnd 10 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 5 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 10 32)]
  have hc' : (createChain o1Pure.keys.rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 =
      stA0Pure.cks :=
    congrArg Prod.snd
      (Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o1Pure.keys.rk (tRnd 24 32) (tRnd 10 32))
  rw [hss, hkeys, hc'] at hbt
  split at hbt
  · cases hbt
  · have hcnt : (encSig1Pure 64).2.counter = 0 := rfl
    have hcmk : DY.Libsignal.TripleRatchet.consumeMessageKey
        { ratchetKey := (encSig1Pure 64).2.ratchetKey, chainKey := stA0Pure.cks, index := 0, rIdx := 2 } 0 =
        some ((kdfCk stA0Pure.cks).2,
          { ratchetKey := (encSig1Pure 64).2.ratchetKey, chainKey := (stA1Pure 64).cks, index := 1, rIdx := 2 }) := rfl
    rw [hcnt, hcmk] at hbt; dsimp only at hbt
    injection hbt with hctx_eq
    have hown_eq := congrArg TrialCtx.ownSalts hctx_eq
    dsimp only at hown_eq
    subst hown_eq
    have hspqr_idx : DY.Libsignal.PQXDH.Refinement.preKeySpqrIndex (p1Of true) = 1 := by
      decide +kernel
    intro u hu
    rw [hspqr_idx] at hu
    dsimp only [DY.Spqr.spqrRecv, DY.Spqr.spqrInit] at hu
    split at hu
    · cases hu
    · rw [DY.BytesView.view_pack] at hu
      dsimp only [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams] at hu
      erw [DY.Literal.bytesToLiteral_literalToBytes] at hu
      dsimp only [DY.Spqr.Direction.toByte, DY.Spqr.Direction.flip, ↓reduceIte,
        Option.map, Option.toList] at hu
      have hk0_eq : key0Pure = DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B
          (DY.Spqr.encodeSpqrIndexTerm 1) := rfl
      rw [hk0_eq]
      exact List.mem_singleton.mp hu

structure SmTermsReady : Prop where
  ek : ShiftTermReady IsDhSk7003 o1Pure.ek
  ct : ShiftTermReady IsDhSk7003 o1Pure.ct
  rkInit : ShiftTermReady IsDhSk7003 o1Pure.keys.rk
  ckInit : ShiftTermReady IsDhSk7003 o1Pure.keys.ck
  pqrInit : ShiftTermReady IsDhSk7003 o1Pure.keys.pqr
  stA0MyIk : ShiftTermReady IsDhSk7003 stA0Pure.myIk
  stA0PeerIk : ShiftTermReady IsDhSk7003 stA0Pure.peerIk
  stA0Rk : ShiftTermReady IsDhSk7003 stA0Pure.rk
  stA0Dhs : ShiftTermReady IsDhSk7003 stA0Pure.dhs
  stA0Cks : ShiftTermReady IsDhSk7003 stA0Pure.cks
  stA0Sid : ShiftTermReady IsDhSk7003 stA0Pure.sid
  stA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr
  spk : ShiftTermReady IsDhSk7003 (dhPk (tRnd 10 32))
  pk4 : ShiftTermReady IsDhSk7003 (dhPk (tRnd 24 32))
  pk5 : ShiftTermReady IsDhSk7003 (dhPk dhsBPure)
  key0 : ShiftTermReady IsDhSk7003 key0Pure
  pqMsg1 : ShiftTermReady IsDhSk7003 (pqMsg1Pure 64)
  stA1Cks : ShiftTermReady IsDhSk7003 (stA1Pure 64).cks
  stA1Spqr : ShiftTermReady IsDhSk7003 (stA1Pure 64).spqr
  wire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire
  encMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64)
  seedA0 : ShiftTermReady IsDhSk7003 (kdfCk stA0Pure.cks).2
  stB1MyIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).myIk
  stB1PeerIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).peerIk
  stB1Rk : ShiftTermReady IsDhSk7003 (stB1Pure 64).rk
  stB1Dhs : ShiftTermReady IsDhSk7003 (stB1Pure 64).dhs
  stB1Cks : ShiftTermReady IsDhSk7003 (stB1Pure 64).cks
  stB1Sid : ShiftTermReady IsDhSk7003 (stB1Pure 64).sid
  stB1Spqr : ShiftTermReady IsDhSk7003 (stB1Pure 64).spqr
  cB'Ck : ShiftTermReady IsDhSk7003 (cB'Pure 64).chainKey
  key3 : ShiftTermReady IsDhSk7003 (key3Pure 64 0)
  pqMsg3 : ShiftTermReady IsDhSk7003 (pqMsg3Pure 64 0)
  stB2Cks : ShiftTermReady IsDhSk7003 (stB2Pure 64 0).cks
  stB2Spqr : ShiftTermReady IsDhSk7003 (stB2Pure 64 0).spqr
  seedB0 : ShiftTermReady IsDhSk7003 (kdfCk (stB1Pure 64).cks).2
  encMsg3 : ShiftTermReady IsDhSk7003 (encMsg3Pure 64 0)
  wire4Mut : ShiftTermReady IsDhSk7003 (wire4MutPure 64 0)
  tMut4 : ShiftTermReady IsDhSk7003 (tMut4M2Pure 64 0)
  ckBB0 : ShiftTermReady IsDhSk7003 ckBB0Pure
  ckBB1 : ShiftTermReady IsDhSk7003 (kdfCk ckBB0Pure).1
  seedBB0 : ShiftTermReady IsDhSk7003 (kdfCk ckBB0Pure).2

theorem smTermsReady : SmTermsReady := by
  have hr0 : ShiftTermReady IsDhSk7003 (tRnd 0 32) := shiftTermReady_rand_32 0
  have hr5 : ShiftTermReady IsDhSk7003 (tRnd 5 32) := shiftTermReady_rand_32 5
  have hr10 : ShiftTermReady IsDhSk7003 (tRnd 10 32) := shiftTermReady_rand_32 10
  have hr22 : ShiftTermReady IsDhSk7003 (tRnd 22 32) := shiftTermReady_rand_32 22
  have hr23 : ShiftTermReady IsDhSk7003 (tRnd 23 32) := shiftTermReady_rand_32 23
  have hr24 : ShiftTermReady IsDhSk7003 (tRnd 24 32) := shiftTermReady_rand_32 24
  have hr31 : ShiftTermReady IsDhSk7003 (tRnd 31 32) := shiftTermReady_rand_32 31
  have hr32 : ShiftTermReady IsDhSk7003 (tRnd 32 64) := shiftTermReady_rand (Or.inr (by omega)) (by omega)
  have hr38 : ShiftTermReady IsDhSk7003 (tRnd 38 32) := shiftTermReady_rand_32 38
  have hr47 : ShiftTermReady IsDhSk7003 (tRnd 47 32) := shiftTermReady_rand_32 47
  have hr48 : ShiftTermReady IsDhSk7003 (tRnd 48 0) := shiftTermReady_rand (Or.inl rfl) (by omega)
  have hP0 : IsDhSk7003 (tRnd 0 32) := Or.inl rfl
  have hP5 : IsDhSk7003 (tRnd 5 32) := Or.inr (Or.inl rfl)
  have hP10 : IsDhSk7003 (tRnd 10 32) := Or.inr (Or.inr (Or.inl rfl))
  have hP22 : IsDhSk7003 (tRnd 22 32) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hP24 : IsDhSk7003 (tRnd 24 32) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hP38 : IsDhSk7003 (tRnd 38 32) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hT0 := (transparent_randTerm 0 32).mpr (by decide)
  have hT5 := (transparent_randTerm 5 32).mpr (by decide)
  have hT10 := (transparent_randTerm 10 32).mpr (by decide)
  have hT22 := (transparent_randTerm 22 32).mpr (by decide)
  have hT24 := (transparent_randTerm 24 32).mpr (by decide)
  have hT38 := (transparent_randTerm 38 32).mpr (by decide)
  have hpk0 := shiftTermReady_dhPk hr0
  have hpk1 := shiftTermReady_dhPk hr5
  have hpk2 := shiftTermReady_dhPk hr10
  have hek := shiftTermReady_dhPk hr22
  have hpk4 := shiftTermReady_dhPk hr24
  have hpk5 := shiftTermReady_dhPk hr38
  have ⟨hct, hss⟩ := shiftTermReady_kemEncap (shiftTermReady_kemPk_16 (P := IsDhSk7003)) hr23
  have hdh1 := shiftTermReady_agree_dhPk hr10 hr0 hT10 hT0 hP10 hP0
  have hdh2 := shiftTermReady_agree_dhPk hr5 hr22 hT5 hT22 hP5 hP22
  have hdh3 := shiftTermReady_agree_dhPk hr10 hr22 hT10 hT22 hP10 hP22
  have hikm : ShiftTermReady IsDhSk7003
      (pqxdhIkm (agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2) := by
    unfold pqxdhIkm; dsimp only
    exact shiftTermReady_concat (shiftTermReady_lit _)
      (shiftTermReady_concat hdh1 (shiftTermReady_concat hdh2 (shiftTermReady_concat hdh3 hss)))
  have ⟨hrkI, hckI, hpqrI⟩ := shiftTermReady_pqxdhKdf hikm
  have hmyIkA := shiftTermReady_serializedIk hpk0
  have hpeerIkA := shiftTermReady_serializedIk hpk1
  have ⟨hstA0Rk, hstA0Cks⟩ := shiftTermReady_createChain_dhPk hrkI hr10 hr24 hT10 hT24 hP10 hP24
  have hstA0Sid := shiftTermReady_concat hpk4 hrkI
  have hstA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr :=
    shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)
  have hkey0 : ShiftTermReady IsDhSk7003 key0Pure :=
    shiftTermReady_spqrChainKey hpqrI (shiftTermReady_lit _) (shiftTermReady_lit _)
  have ⟨hstA1Spqr, _, hpqMsg1⟩ := shiftTermReady_spqrSend hstA0Spqr hr32
  have ⟨hstA1Cks, hseedA0⟩ := shiftTermReady_kdfCk hstA0Cks
  have ⟨ha0Ck, ha0Mk, ha0Iv⟩ := shiftTermReady_trMsgKeys hkey0 hseedA0
  have hwire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire :=
    shiftTermReady_trWire hpk4 (shiftTermReady_sym ha0Ck ha0Iv hr31) hpqMsg1
  have hencMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64) :=
    shiftTermReady_concat hwire1 (shiftTermReady_computeMac ha0Mk hmyIkA hpeerIkA hwire1)
  have ⟨hstB1Rk_raw, hstB1Cks_raw⟩ :=
    shiftTermReady_createChain_dhPk hstA0Rk hr24 hr38 hT24 hT38 hP24 hP38
  have hstB1Rk : ShiftTermReady IsDhSk7003 (stB1Pure 64).rk := by
    rw [stB1Pure_rk_eq 64]; exact hstB1Rk_raw
  have hstB1Cks : ShiftTermReady IsDhSk7003 (stB1Pure 64).cks := by
    rw [stB1Pure_cks_eq 64]; exact hstB1Cks_raw
  have hstB1Sid : ShiftTermReady IsDhSk7003 (stB1Pure 64).sid := by
    rw [stB1Pure_sid_eq 64]; exact hstA0Sid
  have hstB1Spqr : ShiftTermReady IsDhSk7003 (stB1Pure 64).spqr :=
    shiftTermReady_spqrRecvSt (shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)) hpqMsg1
  have hcB'Ck : ShiftTermReady IsDhSk7003 (cB'Pure 64).chainKey := by
    rw [cB'Pure_chainKey_eq 64]; exact hstA1Cks
  have ⟨hstB2Spqr, hkey3, hpqMsg3⟩ := shiftTermReady_spqrSend hstB1Spqr hr48
  have ⟨hstB2Cks, hseedB0⟩ := shiftTermReady_kdfCk hstB1Cks
  have ⟨hb0Ck, hb0Mk, hb0Iv⟩ := shiftTermReady_trMsgKeys hkey3 hseedB0
  have hct3 : ShiftTermReady IsDhSk7003 (encSig3Pure 64 0).ciphertext :=
    shiftTermReady_sym hb0Ck hb0Iv hr47
  have hwire3 : ShiftTermReady IsDhSk7003 (encSig3Pure 64 0).wire :=
    shiftTermReady_trWire hpk5 hct3 hpqMsg3
  have hmac3 : ShiftTermReady IsDhSk7003 (encSig3Pure 64 0).mac :=
    shiftTermReady_computeMac hb0Mk hpeerIkA hmyIkA hwire3
  have hencMsg3 : ShiftTermReady IsDhSk7003 (encMsg3Pure 64 0) :=
    shiftTermReady_concat hwire3 hmac3
  have hwire4Mut : ShiftTermReady IsDhSk7003 (wire4MutPure 64 0) :=
    shiftTermReady_trWire hpk5 hct3 hpqMsg3
  have htMut4 : ShiftTermReady IsDhSk7003 (tMut4M2Pure 64 0) :=
    shiftTermReady_concat hwire4Mut hmac3
  have ⟨_, hckBB0⟩ := shiftTermReady_createChain_dhPk hstB1Rk hr38 hr38 hT38 hT38 hP38 hP38
  have ⟨hckBB1, hseedBB0⟩ := shiftTermReady_kdfCk hckBB0
  exact {
    ek := hek
    ct := hct
    rkInit := hrkI
    ckInit := hckI
    pqrInit := hpqrI
    stA0MyIk := hmyIkA
    stA0PeerIk := hpeerIkA
    stA0Rk := hstA0Rk
    stA0Dhs := hr24
    stA0Cks := hstA0Cks
    stA0Sid := hstA0Sid
    stA0Spqr := hstA0Spqr
    spk := hpk2
    pk4 := hpk4
    pk5 := hpk5
    key0 := hkey0
    pqMsg1 := hpqMsg1
    stA1Cks := hstA1Cks
    stA1Spqr := hstA1Spqr
    wire1 := hwire1
    encMsg1 := hencMsg1
    seedA0 := hseedA0
    stB1MyIk := hpeerIkA
    stB1PeerIk := hmyIkA
    stB1Rk := hstB1Rk
    stB1Dhs := hr38
    stB1Cks := hstB1Cks
    stB1Sid := hstB1Sid
    stB1Spqr := hstB1Spqr
    cB'Ck := hcB'Ck
    key3 := hkey3
    pqMsg3 := hpqMsg3
    stB2Cks := hstB2Cks
    stB2Spqr := hstB2Spqr
    seedB0 := hseedB0
    encMsg3 := hencMsg3
    wire4Mut := hwire4Mut
    tMut4 := htMut4
    ckBB0 := hckBB0
    ckBB1 := hckBB1
    seedBB0 := hseedBB0
  }

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesHelper
