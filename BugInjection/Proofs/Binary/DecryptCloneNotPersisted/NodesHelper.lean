/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.NodesShiftReady
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import DyLeanLemmas.DY.Bytes.Basic
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtRealRowOK
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Shared Keygen Shift-Lift Helpers for `DecryptCloneNotPersisted` (`NodesHelper.lean`)

Provides:
1. `not_memoCollisionOn_send_pt`: generic real-primitive plaintext `.send` non-collision
   (`8 < pt.length < 32 ∧ pt.length % 16 ≠ 0` and not an infix of any prefix coin tape),
   using `PtRealRowOK.prefixTerms_realRowOK` and `PtCoins.matchesEvents_coinDrawn_infix`
   without `InterpLengthsAligned`.
2. `extraLeavesDisjoint_of_realSafeMemo` and kernel certificates discharging
   `ShiftLiftMemo.ExtraLeavesDisjoint` from `RealDag7003.RealSafeMemo`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit
   spqrA2B spqrB2A trHonestWireMsg trMsgKeys)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry
   assumedInjective concretizeDh concretizeDhPk concretizeKemEncap concretizeKemSS concretizeSym
   gDh gDhPk gKemEncap gKemSS gSym0 gamma gamma' node opaqueNode plaintextTerms prefixTerms
   principalTerms randTerm runTrace setupRandomsAt setupTrace storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation RealPrimsMatch realCliHooks)
open Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli (keygenSetup)
open Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesShiftReady
  (ShiftTermReady shiftTermReady_agree_dhPk shiftTermReady_computeMac shiftTermReady_concat
   shiftTermReady_createChain_dhPk shiftTermReady_dhPk shiftTermReady_kdfCk shiftTermReady_kemEncap
   shiftTermReady_kemPk_16 shiftTermReady_lit shiftTermReady_pqxdhKdf shiftTermReady_rand
   shiftTermReady_rand_32 shiftTermReady_serializedIk shiftTermReady_spqrChainKey
   shiftTermReady_spqrInit shiftTermReady_spqrRecvKey shiftTermReady_spqrRecvSt
   shiftTermReady_spqrSend shiftTermReady_sym shiftTermReady_trMsgKeys shiftTermReady_trWire)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair)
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
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma'_trunc8)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK
  (RealRowOK prefixTerms_realRowOK)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (pt1M1Bytes pt1M2Bytes pt3M2Bytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
  (ckInitId dhsAId dhsBId ekId ikAId ikBId opOf pk0Id pk1Id pk2Id pk4Id pk5Id pqskBId r22Id spkBId
   stA1CksId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Defs
  (dagPairwiseOkExcept_eq_of_ai dagShape)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encSig1Pure gClean7003 key0Pure o1Pure
   pqMsg1Pure stA0Pure stA1Pure stB1Pure stB1Pure_cks_eq stB1Pure_rk_eq stB1Pure_sid_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Memo7003TermAt (IsU32SmallBytes)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
  (RealCommonNodes RealNonAiSafeBytes RealSafeEntry RealSafeMemo gamma_of_realTermAt realBytesOf
   realDagPairwiseNoCollide realDagSize realNotAnyAiNodeBytes_ne)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (composedBytes_ind rec_eq_concretizeAll)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesBytesDisjointBool shiftExtraLeavesKg shiftPqxdhSerNameBytes)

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

/-! ## 2. `RealSafeMemo` → `ExtraLeavesDisjoint` Builder & Kernel Certificates -/

@[expose] def dcpU32SmallList : List HwBytes :=
  [ [0#8, 0#8, 0#8, 0#8], [0#8, 0#8, 0#8, 1#8], [1#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 2#8], [2#8, 0#8, 0#8, 0#8] ]

@[expose] def dcpAnchorSfxs : List HwBytes :=
  dcpU32SmallList.map (fun u => realBytesOf ckInitId ++ (u ++ [1#8, 0#8])) ++
  dcpU32SmallList.map (fun u => realBytesOf stA1CksId ++ (u ++ [1#8, 1#8, 0#8]))

@[expose] def dcpAllDagBytes : List HwBytes :=
  (List.range realDagSize).map realBytesOf ++ [pt1M1Bytes, pt1M2Bytes, pt3M2Bytes]

@[expose] def dcpInjDagBytes : List HwBytes :=
  ((List.range realDagSize).filter (fun i => i != 57 && (opOf i).isAI)).map realBytesOf ++
    [pt1M1Bytes, pt1M2Bytes, pt3M2Bytes]

/-! ### `noRandSize1Bool`: Excludes `randTerm 32 1` (`dagShape 57`) from `newTerms0` Memos -/

@[expose] def nrRand : DY.Bytes.PartialFunction DY.Random.Random Bool := fun x _ => x.size != 1
@[expose] def nrLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Bool := fun _ _ => true
@[expose] def nrConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Bool :=
  fun x r => r x.lhs && r x.rhs
@[expose] def nrDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Bool := fun x r => r x.sk
@[expose] def nrDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Bool :=
  fun x r => r x.pk && r x.sk
@[expose] def nrKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Bool :=
  fun x r => r x.salt && r x.ikm
@[expose] def nrSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Bool :=
  fun x r => r x.key && r x.iv && r x.msg
@[expose] def nrTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Bool := fun x r => r x.input
@[expose] def nrVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Bool := fun x r => r x.key
@[expose] def nrKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Bool := fun x r => r x.sk
@[expose] def nrKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Bool :=
  fun x r => r x.pk && r x.entropy
@[expose] def nrKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Bool :=
  fun x r => r x.pk && r x.entropy
@[expose] def nrKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Bool :=
  fun x r => r x.sk && r x.cipher
@[expose] def nrVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Bool := fun x r => r x.sk
@[expose] def nrSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Bool :=
  fun x r => r x.sk && r x.nonce && r x.msg
@[expose] def nrSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Bool :=
  fun x r => r x.authKey && r x.params
@[expose] def nrSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Bool :=
  fun x r => r x.st && r x.coins
@[expose] def nrSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Bool :=
  fun x r => r x.st && r x.coins
@[expose] def nrSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Bool :=
  fun x r => r x.st && r x.coins
@[expose] def nrSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Bool :=
  fun x r => r x.st && r x.msg
@[expose] def nrSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Bool :=
  fun x r => r x.st && r x.msg
@[expose] def nrSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Bool :=
  fun x r => r x.authKey && r x.params && r x.idx
@[expose] def nrTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Bool :=
  fun x r => r x.senderRatchetKey && r x.ciphertext && r x.pqRatchet

abbrev nrLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Bool
  | 0 => nrLit
abbrev nrConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Bool
  | 0 => nrConcat
abbrev nrDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Bool
  | 0 => nrDhPk
  | 1 => nrDh
abbrev nrKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Bool
  | 0 => nrKdf
abbrev nrSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Bool
  | 0 => nrSym
abbrev nrTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Bool
  | 0 => nrTrunc
abbrev nrVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Bool
  | 0 => nrVar
abbrev nrKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Bool
  | 0 => nrKemPk
  | 1 => nrKemEncap
  | 2 => nrKemSS
  | 3 => nrKemRej
abbrev nrSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Bool
  | 0 => nrVk
  | 1 => nrSign
abbrev nrSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Bool
  | 0 => nrSpqrInit
  | 1 => nrSpqrSendSt
  | 2 => nrSpqrSendKey
  | 3 => nrSpqrSendMsg
  | 4 => nrSpqrRecvSt
  | 5 => nrSpqrRecvKey
  | 6 => nrSpqrChainKey
abbrev nrTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Bool
  | 0 => nrTrWire

abbrev nrAllFuns : (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Bool
  | 0 => nrRand
  | 1 => DY.Bytes.PartialFunction.combine nrLitFuns
  | 2 => DY.Bytes.PartialFunction.combine nrConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine nrDhFuns
  | 4 => DY.Bytes.PartialFunction.combine nrKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine nrSymFuns
  | 6 => DY.Bytes.PartialFunction.combine nrTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine nrVarFuns
  | 8 => DY.Bytes.PartialFunction.combine nrKemFuns
  | 9 => DY.Bytes.PartialFunction.combine nrSigFuns
  | 10 => DY.Bytes.PartialFunction.combine nrSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine nrTrWireFuns

abbrev noRandSize1Fn : DY.Bytes.Function Bool :=
  DY.Bytes.PartialFunction.combine nrAllFuns

/-- Decidable check that `t` contains no `DY.Random.Random` leaf of size `1`. -/
@[expose] def noRandSize1Bool (t : DY.Bytes) : Bool :=
  t.rec noRandSize1Fn

section NoRandSize1Sound
unseal DY.Bytes

private theorem rec_eq_noRandSize1
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Bool) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf noRandSize1Fn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [noRandSize1Fn, nrAllFuns, nrLitFuns, nrConcatFuns, nrDhFuns,
        nrKdfFuns, nrSymFuns, nrTruncFuns, nrVarFuns, nrKemFuns, nrSigFuns, nrSpqrFuns,
        nrTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    noRandSize1Bool (DY.BytesView.pack x) = pf x (fun y _ => noRandSize1Bool y) := by
  unfold noRandSize1Bool
  exact @DY.Bytes.rec_eq _ F _ _ Bool pf noRandSize1Fn hsub x

private theorem pack_ne_randTerm {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (hnone : (DY.BytesView.pack x).view? DY.Random.Random = none)
    {ts sz : Nat} : DY.BytesView.pack x ≠ randTerm ts sz := by
  intro heq
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.Random.Random) heq
  rw [hnone] at hv
  dsimp only [randTerm] at hv
  rw [DY.BytesView.view_pack] at hv
  cases hv

private theorem noRandSize1_sound {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {t : DY.Bytes} (h : noRandSize1Bool t = true) :
    ∀ y ∈ (gamma' interp S g t).memo, y.2.1 ≠ randTerm 32 1 := by
  refine composedBytes_ind
    (P := fun u => noRandSize1Bool u = true → ∀ y ∈ (gamma' interp S g u).memo, y.2.1 ≠ randTerm 32 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  · intro x hx y hy
    rw [rec_eq_noRandSize1 nrRand x] at hx
    have hne1 : x.size ≠ 1 := bne_iff_ne.mp hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeRandom g) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom] at hy
    by_cases hz : x.size = 0
    · simp only [hz, ↓reduceIte] at hy; cases hy
    · simp only [hz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hy
      subst hy
      dsimp only
      intro heq
      have hv := congrArg (fun b : DY.Bytes => b.view? DY.Random.Random) heq
      dsimp only [randTerm] at hv
      rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
      injection hv with hv'
      exact hne1 (congrArg DY.Random.Random.size hv')
  · intro x _ y hy
    unfold gamma' at hy
    rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeLit, node] at hy
    simp only [List.flatMap_nil, List.mem_singleton] at hy
    subst hy
    exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
  · intro x ihl ihr hx y hy
    rw [rec_eq_noRandSize1 nrConcat x] at hx
    simp only [nrConcat, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeConcat x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeConcat, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihl hx.1 y hy
    · exact ihr hx.2 y hy
  · intro x ihs hx y hy
    rw [rec_eq_noRandSize1 nrDhPk x] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDhPk interp) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihs hx y hy
  · intro x ihp ihs hx y hy
    rw [rec_eq_noRandSize1 nrDh x] at hx
    simp only [nrDh, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDh interp) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDh, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihp hx.1 y hy
    · exact ihs hx.2 y hy
  · intro x iha ihb hx y hy
    rw [rec_eq_noRandSize1 nrKdf x] at hx
    simp only [nrKdf, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKdf interp) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKdf, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact iha hx.1 y hy
    · exact ihb hx.2 y hy
  · intro x ihk ihi ihm hx y hy
    rw [rec_eq_noRandSize1 nrSym x] at hx
    simp only [nrSym, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSym interp) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihk hx.1.1 y hy
    · exact ihi hx.1.2 y hy
    · exact ihm hx.2 y hy
  · intro x iha hx y hy
    rw [rec_eq_noRandSize1 nrTrunc x] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeTrunc x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrunc, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact iha hx y hy
  · intro x ihk hx y hy
    rw [rec_eq_noRandSize1 nrVar x] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVariant interp) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeVariant, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihk hx y hy
  · intro x ihs hx y hy
    rw [rec_eq_noRandSize1 nrKemPk x] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemPk S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    exact ihs hx y hy
  · intro x ihp ihe hx y hy
    rw [rec_eq_noRandSize1 nrKemEncap x] at hx
    simp only [nrKemEncap, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap] at hy
    split at hy
    · dsimp only [node] at hy
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
      · exact ihp hx.1 y hy
      · exact ihe hx.2 y hy
    · dsimp only [opaqueNode] at hy
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      rcases hy with hy | hy
      · exact ihp hx.1 y hy
      · exact ihe hx.2 y hy
  · intro x ihp ihe hx y hy
    rw [rec_eq_noRandSize1 nrKemSS x] at hx
    simp only [nrKemSS, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS] at hy
    split at hy
    · dsimp only [node] at hy
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
      · exact ihp hx.1 y hy
      · exact ihe hx.2 y hy
    · dsimp only [opaqueNode] at hy
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
      rcases hy with hy | hy
      · exact ihp hx.1 y hy
      · exact ihe hx.2 y hy
  · intro x ihs ihc hx y hy
    rw [rec_eq_noRandSize1 nrKemRej x] at hx
    simp only [nrKemRej, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemRej S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemRej, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihs hx.1 y hy
    · exact ihc hx.2 y hy
  · intro x ihs hx y hy
    rw [rec_eq_noRandSize1 nrVk x] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVk S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeVk, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    exact ihs hx y hy
  · intro x ihs ihn ihm hx y hy
    rw [rec_eq_noRandSize1 nrSign x] at hx
    simp only [nrSign, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSign S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSign, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact ihs hx.1.1 y hy
    · exact ihn hx.1.2 y hy
    · exact ihm hx.2 y hy
  · intro x iha ihp hx y hy
    rw [rec_eq_noRandSize1 nrSpqrInit x] at hx
    simp only [nrSpqrInit, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha hx.1 y hy
    · exact ihp hx.2 y hy
  · intro x iha ihb hx y hy
    rw [rec_eq_noRandSize1 nrSpqrSendSt x] at hx
    simp only [nrSpqrSendSt, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha hx.1 y hy
    · exact ihb hx.2 y hy
  · intro x iha ihb hx y hy
    rw [rec_eq_noRandSize1 nrSpqrSendKey x] at hx
    simp only [nrSpqrSendKey, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey,
      DY.Libsignal.Composed.Refinement.spqrKeyNode, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha hx.1 y hy
    · exact ihb hx.2 y hy
  · intro x iha ihb hx y hy
    rw [rec_eq_noRandSize1 nrSpqrSendMsg x] at hx
    simp only [nrSpqrSendMsg, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha hx.1 y hy
    · exact ihb hx.2 y hy
  · intro x iha ihb hx y hy
    rw [rec_eq_noRandSize1 nrSpqrRecvSt x] at hx
    simp only [nrSpqrRecvSt, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha hx.1 y hy
    · exact ihb hx.2 y hy
  · intro x iha ihb hx y hy
    rw [rec_eq_noRandSize1 nrSpqrRecvKey x] at hx
    simp only [nrSpqrRecvKey, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey,
      DY.Libsignal.Composed.Refinement.spqrKeyNode, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha hx.1 y hy
    · exact ihb hx.2 y hy
  · intro x iha ihp ihi hx y hy
    rw [rec_eq_noRandSize1 nrSpqrChainKey x] at hx
    simp only [nrSpqrChainKey, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey,
      DY.Libsignal.Composed.Refinement.spqrKeyNode, opaqueNode] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact iha hx.1.1 y hy
    · exact ihp hx.1.2 y hy
    · exact ihi hx.2 y hy
  · intro x ihr ihc ihp hx y hy
    rw [rec_eq_noRandSize1 nrTrWire x] at hx
    simp only [nrTrWire, Bool.and_eq_true] at hx
    unfold gamma' at hy
    rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeTrWire g) x] at hy
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrWire, node] at hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy | hy
    · exact pack_ne_randTerm _ (DY.BytesView.view?_pack_eq_none DY.Random.Random _)
    · exact ihr hx.1.1 y hy
    · exact ihc hx.1.2 y hy
    · exact ihp hx.2 y hy

theorem noRandSize1_rand {ts sz : Nat} (h : sz ≠ 1) :
    noRandSize1Bool (randTerm ts sz) = true := by
  change noRandSize1Bool (({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrRand]
  exact bne_iff_ne.mpr h

theorem noRandSize1_lit (ba : ByteArray) :
    noRandSize1Bool (DY.Literal.literalToBytes ba) = true := by
  change noRandSize1Bool (({ lit := ba } : DY.Literal.Literal.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrLit]; rfl

theorem noRandSize1_concat {a b : DY.Bytes}
    (ha : noRandSize1Bool a = true) (hb : noRandSize1Bool b = true) :
    noRandSize1Bool (DY.Concat.concat a b) = true := by
  change noRandSize1Bool (({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrConcat]; simp [nrConcat, ha, hb]

theorem noRandSize1_dhPk {s : DY.Bytes} (hs : noRandSize1Bool s = true) :
    noRandSize1Bool (dhPk s) = true := by
  change noRandSize1Bool (({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrDhPk]; exact hs

theorem noRandSize1_dh_dhPk {a b : DY.Bytes}
    (ha : noRandSize1Bool a = true) (hb : noRandSize1Bool b = true) :
    noRandSize1Bool (DY.DiffieHellman.dh (dhPk a) b) = true := by
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
    DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack]
  split
  · rw [rec_eq_noRandSize1 nrDh]; simp only [nrDh, Bool.and_eq_true]
    exact ⟨noRandSize1_dhPk ha, hb⟩
  · rw [rec_eq_noRandSize1 nrDh]; simp only [nrDh, Bool.and_eq_true]
    exact ⟨noRandSize1_dhPk hb, ha⟩

theorem noRandSize1_agree_dhPk {a b : DY.Bytes}
    (ha : noRandSize1Bool a = true) (hb : noRandSize1Bool b = true) :
    noRandSize1Bool (agree (dhPk a) b) = true := by
  have hnorm : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
    dsimp only [DY.X25519.normalizeX25519Key, dhPk, DY.DiffieHellman.CanDH.dhPk]
    rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes)]
  unfold agree; rw [hnorm]; exact noRandSize1_dh_dhPk ha hb

theorem noRandSize1_kdf {a b : DY.Bytes}
    (ha : noRandSize1Bool a = true) (hb : noRandSize1Bool b = true) :
    noRandSize1Bool (DY.KdfExtract.kdfExtract a b) = true := by
  change noRandSize1Bool (({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrKdf]; simp [nrKdf, ha, hb]

theorem noRandSize1_sym {k iv m : DY.Bytes}
    (hk : noRandSize1Bool k = true) (hiv : noRandSize1Bool iv = true)
    (hm : noRandSize1Bool m = true) :
    noRandSize1Bool (DY.SymEnc.symEnc k iv m) = true := by
  change noRandSize1Bool (({ key := k, iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrSym]; simp [nrSym, hk, hiv, hm]

theorem noRandSize1_trunc {a : DY.Bytes} (ha : noRandSize1Bool a = true) :
    noRandSize1Bool (DY.Trunc.trunc8 a) = true := by
  change noRandSize1Bool (({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrTrunc]; exact ha

theorem noRandSize1_kemPk {s : DY.Bytes} (hs : noRandSize1Bool s = true) :
    noRandSize1Bool (kemPk s) = true := by
  change noRandSize1Bool (({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrKemPk]; exact hs

theorem noRandSize1_kemEncap {pk e : DY.Bytes}
    (hpk : noRandSize1Bool pk = true) (he : noRandSize1Bool e = true) :
    noRandSize1Bool (kemEncap pk e).1 = true ∧ noRandSize1Bool (kemEncap pk e).2 = true := by
  refine ⟨?_, ?_⟩
  · change noRandSize1Bool (({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack) = true
    rw [rec_eq_noRandSize1 nrKemEncap]; simp [nrKemEncap, hpk, he]
  · change noRandSize1Bool (({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack) = true
    rw [rec_eq_noRandSize1 nrKemSS]; simp [nrKemSS, hpk, he]

theorem noRandSize1_spqrInit {ak params : DY.Bytes}
    (hak : noRandSize1Bool ak = true) (hp : noRandSize1Bool params = true) :
    noRandSize1Bool (spqrInit ak params) = true := by
  change noRandSize1Bool (({ authKey := ak, params } : DY.Spqr.InitState.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrSpqrInit]; simp [nrSpqrInit, hak, hp]

theorem noRandSize1_spqrChainKey {ak params idx : DY.Bytes}
    (hak : noRandSize1Bool ak = true) (hp : noRandSize1Bool params = true)
    (hi : noRandSize1Bool idx = true) :
    noRandSize1Bool (DY.Spqr.spqrChainKey ak params idx) = true := by
  change noRandSize1Bool (({ authKey := ak, params, idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack) = true
  rw [rec_eq_noRandSize1 nrSpqrChainKey]; simp [nrSpqrChainKey, hak, hp, hi]

theorem noRandSize1_spqrSend {st coins : DY.Bytes}
    (hst : noRandSize1Bool st = true) (hc : noRandSize1Bool coins = true) :
    noRandSize1Bool (spqrSend st coins).1 = true ∧
    noRandSize1Bool (spqrSend st coins).2.1 = true ∧
    noRandSize1Bool (spqrSend st coins).2.2 = true := by
  unfold DY.Spqr.spqrSend; dsimp only
  have h1 : noRandSize1Bool (({ st, coins } : DY.Spqr.SendState.SubF DY.Bytes).pack) = true := by
    rw [rec_eq_noRandSize1 nrSpqrSendSt]; simp [nrSpqrSendSt, hst, hc]
  have h3 : noRandSize1Bool (({ st, coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) = true := by
    rw [rec_eq_noRandSize1 nrSpqrSendMsg]; simp [nrSpqrSendMsg, hst, hc]
  split
  · next authKey params hview =>
    refine ⟨h1, ?_, h3⟩
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hview] at hp
    rw [← hp, rec_eq_noRandSize1 nrSpqrInit] at hst
    simp only [nrSpqrInit, Bool.and_eq_true] at hst
    refine noRandSize1_spqrChainKey hst.1 hst.2 ?_
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact noRandSize1_lit _
    | some d => cases d <;> exact noRandSize1_lit _
  · refine ⟨h1, ?_, h3⟩
    rw [rec_eq_noRandSize1 nrSpqrSendKey]; simp [nrSpqrSendKey, hst, hc]

theorem noRandSize1_trWire {v : UInt8} {rk : DY.Bytes} {c pc : UInt32}
    {ct pq : DY.Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : noRandSize1Bool rk = true) (hct : noRandSize1Bool ct = true)
    (hpq : noRandSize1Bool pq = true) :
    noRandSize1Bool (DY.TrWire.trWireMsg v rk c pc ct pq ev) = true := by
  let x : DY.TrWire.TrWireMsg.SubF DY.Bytes :=
    { version := v, senderRatchetKey := rk, counter := c,
      previousCounter := pc, ciphertext := ct, pqRatchet := pq, encodingVariation := ev }
  change noRandSize1Bool x.pack = true
  rw [rec_eq_noRandSize1 nrTrWire]; simp [nrTrWire, x, hrk, hct, hpq]

theorem noRandSize1_hmac {k m : DY.Bytes}
    (hk : noRandSize1Bool k = true) (hm : noRandSize1Bool m = true) :
    noRandSize1Bool (hmac k m) = true :=
  noRandSize1_kdf hk hm

theorem noRandSize1_hkdfBlock1 {prk info : DY.Bytes}
    (h1 : noRandSize1Bool prk = true) (h2 : noRandSize1Bool info = true) :
    noRandSize1Bool (hkdfBlock1 prk info) = true :=
  noRandSize1_hmac h1 (noRandSize1_concat h2 (noRandSize1_lit _))

theorem noRandSize1_hkdfBlock2 {prk info : DY.Bytes}
    (h1 : noRandSize1Bool prk = true) (h2 : noRandSize1Bool info = true) :
    noRandSize1Bool (hkdfBlock2 prk info) = true :=
  noRandSize1_hmac h1
    (noRandSize1_concat (noRandSize1_hkdfBlock1 h1 h2) (noRandSize1_concat h2 (noRandSize1_lit _)))

theorem noRandSize1_hkdfBlock3 {prk info : DY.Bytes}
    (h1 : noRandSize1Bool prk = true) (h2 : noRandSize1Bool info = true) :
    noRandSize1Bool (hkdfBlock3 prk info) = true :=
  noRandSize1_hmac h1
    (noRandSize1_concat (noRandSize1_hkdfBlock2 h1 h2) (noRandSize1_concat h2 (noRandSize1_lit _)))

theorem noRandSize1_kdfCk {ck : DY.Bytes} (h : noRandSize1Bool ck = true) :
    noRandSize1Bool (kdfCk ck).1 = true ∧ noRandSize1Bool (kdfCk ck).2 = true :=
  ⟨noRandSize1_hmac h (noRandSize1_lit _), noRandSize1_hmac h (noRandSize1_lit _)⟩

theorem noRandSize1_kdfRk {rk dhOut : DY.Bytes}
    (h1 : noRandSize1Bool rk = true) (h2 : noRandSize1Bool dhOut = true) :
    noRandSize1Bool (kdfRk rk dhOut).1 = true ∧ noRandSize1Bool (kdfRk rk dhOut).2 = true := by
  unfold kdfRk; dsimp only
  have hprk := noRandSize1_hmac h1 h2
  have hinfo : noRandSize1Bool (lit "WhisperRatchet") = true := noRandSize1_lit _
  exact ⟨noRandSize1_hkdfBlock1 hprk hinfo, noRandSize1_hkdfBlock2 hprk hinfo⟩

theorem noRandSize1_createChain_dhPk {rk a b : DY.Bytes}
    (hrk : noRandSize1Bool rk = true) (ha : noRandSize1Bool a = true)
    (hb : noRandSize1Bool b = true) :
    noRandSize1Bool (createChain rk (dhPk a) b).1 = true ∧
    noRandSize1Bool (createChain rk (dhPk a) b).2 = true :=
  noRandSize1_kdfRk hrk (noRandSize1_agree_dhPk ha hb)

theorem noRandSize1_trMsgKeys {spqrKey seed : DY.Bytes}
    (h1 : noRandSize1Bool spqrKey = true) (h2 : noRandSize1Bool seed = true) :
    noRandSize1Bool (trMsgKeys spqrKey seed).cipherKey = true ∧
    noRandSize1Bool (trMsgKeys spqrKey seed).macKey = true ∧
    noRandSize1Bool (trMsgKeys spqrKey seed).iv = true := by
  unfold trMsgKeys; dsimp only
  have hprk := noRandSize1_hmac h1 h2
  have hinfo : noRandSize1Bool (lit "WhisperMessageKeys") = true := noRandSize1_lit _
  exact ⟨noRandSize1_hkdfBlock1 hprk hinfo,
         noRandSize1_hkdfBlock2 hprk hinfo,
         noRandSize1_hkdfBlock3 hprk hinfo⟩

theorem noRandSize1_computeMac {mk ik1 ik2 w : DY.Bytes}
    (h1 : noRandSize1Bool mk = true) (h2 : noRandSize1Bool ik1 = true)
    (h3 : noRandSize1Bool ik2 = true) (h4 : noRandSize1Bool w = true) :
    noRandSize1Bool (computeMac mk ik1 ik2 w) = true :=
  noRandSize1_trunc (noRandSize1_hmac h1 (noRandSize1_concat h2 (noRandSize1_concat h3 h4)))

theorem noRandSize1_pqxdhKdf {ikm : DY.Bytes} (h : noRandSize1Bool ikm = true) :
    noRandSize1Bool (pqxdhKdf ikm).rk = true ∧
    noRandSize1Bool (pqxdhKdf ikm).ck = true ∧
    noRandSize1Bool (pqxdhKdf ikm).pqr = true := by
  unfold pqxdhKdf; dsimp only
  have hprk : noRandSize1Bool (hmac DY.Libsignal.TripleRatchet.zeroSalt ikm) = true :=
    noRandSize1_hmac (noRandSize1_lit _) h
  have hinfo : noRandSize1Bool DY.Libsignal.PQXDH.pqxdhLabel = true := noRandSize1_lit _
  exact ⟨noRandSize1_hkdfBlock1 hprk hinfo,
         noRandSize1_hkdfBlock2 hprk hinfo,
         noRandSize1_hkdfBlock3 hprk hinfo⟩

theorem noRandSize1_serializedIk {pk : DY.Bytes} (h : noRandSize1Bool pk = true) :
    noRandSize1Bool (serializedIk pk) = true :=
  noRandSize1_concat (noRandSize1_lit _) h

end NoRandSize1Sound

private theorem shapeOf_57_eq :
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf 57 = randTerm 32 1 := by
  unfold Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf dagShape
  rw [show opOf 57 = .rand 32 1 by decide]
  rfl

@[expose] def dcpExtraLeavesNonAiOk (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  extraLeaves.all fun e =>
    decide (8 ≤ e.2.2.length) &&
    ([ikAId, ikBId, spkBId, pqskBId].all fun id =>
      let sfx := realBytesOf id
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx)))

private theorem suffix_drop_eq_helper {α : Type} {a b : List α} (h : a <:+ b) :
    a.length ≤ b.length ∧ b.drop (b.length - a.length) = a := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  rw [show (p ++ a).length - a.length = p.length by simp, List.drop_left]

private theorem mem_dcpU32SmallList_of_isU32SmallBytes {u : HwBytes} (hu : IsU32SmallBytes u) :
    u ∈ dcpU32SmallList := by
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [dcpU32SmallList]

theorem extraLeavesDisjoint_of_realSafeMemo
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {pts newTerms0 : List DY.Bytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hpts : plaintextTerms vis0 = pts)
    (hsend : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), RealSafeMemo interp' S0 g0 pts t)
    (hsts : ∀ ls ∈ storedStates r0 tr0, RealSafeMemo interp' S0 g0 pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr0, RealSafeMemo interp' S0 g0 pts t)
    (hpt_safe : ∀ t ∈ pts, RealSafeMemo interp' S0 g0 pts t)
    (hnew : ∀ t ∈ newTerms0, RealSafeMemo interp' S0 g0 pts t)
    (hNo57 : ∀ t ∈ newTerms0, noRandSize1Bool t = true)
    (hAnc : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ dcpAnchorSfxs)
    (hb1 : shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs extraLeaves = true)
    (hb2 : dcpExtraLeavesNonAiOk extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves := by
  unfold shiftExtraLeavesBytesDisjointBool at hb1
  simp only [Bool.and_eq_true] at hb1
  obtain ⟨⟨⟨⟨hExAll, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hb1
  have h_ex_ne_b : ∀ e ∈ extraLeaves, ∀ b ∈ dcpAllDagBytes, e.2.2 ≠ b := fun e he b hb' =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) b hb')
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ dcpAnchorSfxs, ¬ List.IsSuffix sfx e.2.2 := by
    intro e he sfx hsfx hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1 hdrop
  have h_ex_nonAi : ∀ e ∈ extraLeaves, ∀ bs, RealNonAiSafeBytes bs → e.2.2 ≠ bs := by
    intro e he bs hnb heq
    subst heq
    have h1 := List.all_eq_true.mp hb2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases hnb with hlt8 | ⟨id, hid, hsfx⟩ | ⟨u, hu, hsfx | hsfx⟩
    · omega
    · have h2 := List.all_eq_true.mp h1.2 id hid
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsfx
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · exact h_ex_no_anc e he _
        (List.mem_append_left _ (List.mem_map_of_mem (mem_dcpU32SmallList_of_isU32SmallBytes hu))) hsfx
    · exact h_ex_no_anc e he _
        (List.mem_append_right _ (List.mem_map_of_mem (mem_dcpU32SmallList_of_isU32SmallBytes hu))) hsfx
  have h_safe_ne_ex : ∀ e ∈ extraLeaves, ∀ y, RealSafeEntry pts y → e.2.2 ≠ y.2.2 := by
    intro e he y hy
    rcases hy with ⟨_, hpt⟩ | ⟨_, _, hnb⟩ | ⟨id, hid, _, hb_eq, _⟩
    · refine h_ex_ne_b e he y.2.2 (List.mem_append_right _ ?_)
      rcases hpt with h | h | h <;> rw [h] <;> simp
    · exact h_ex_nonAi e he y.2.2 hnb
    · rw [hb_eq]
      exact h_ex_ne_b e he _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hid)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      rw [hpts] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
      · exact h_safe_ne_ex e he y (hsend t hsnd y hmy)
      · exact h_safe_ne_ex e he y (hsts ls hls y hmy)
      · exact h_safe_ne_ex e he y (hsec t hsc y hmy)
      · exact h_safe_ne_ex e he y (hpt_safe t hpt y hmy)
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
      exact h_safe_ne_ex e he y (hnew t ht y hmy)
  · intro e he ls hls
    exact h_ex_no_anc e he _ (hAnc ls hls)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
      exact absurd hdrop h
  · intro e he
    have h1 := List.all_eq_true.mp hExLit e he
    simp only [Bool.and_eq_true] at h1
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · intro y hy hinj
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    have hb_in : y.2.2 ∈ dcpInjDagBytes := by
      rcases hnew t ht y hmy with ⟨_, hpt⟩ | ⟨hn, _, _⟩ | ⟨id, hid, hsh_eq, hb_eq, hai⟩
      · refine List.mem_append_right _ ?_
        rcases hpt with h | h | h <;> rw [h] <;> simp
      · rw [hn] at hinj; cases hinj
      · have hne57 : id ≠ 57 := by
          rintro rfl
          rw [shapeOf_57_eq] at hsh_eq
          exact noRandSize1_sound (hNo57 t ht) y hmy hsh_eq
        rw [hb_eq]
        exact List.mem_append_left _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hid,
            Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne57, hai hinj⟩⟩))
    have h1 := List.all_eq_true.mp hInjEx y.2.2 hb_in
    simp only [Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · have h2 := List.all_eq_true.mp h1.1.1.2 _ (hAnc ls hls)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop

private theorem dcp_extraLeaves_disj_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed cB) fun b0 =>
     forceListBV8 (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec cA) fun b1 =>
     forceListBV8 (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed cA) fun b2 =>
      shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs
        [(16, 64, b0), (22, 32, b1), (28, 64, b2)] &&
      dcpExtraLeavesNonAiOk [(16, 64, b0), (22, 32, b1), (28, 64, b2)]) = true := by
  rfl_kernel

theorem dcp_extraLeaves_disj :
    shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs
      (shiftExtraLeavesKg keygenSetup false) = true ∧
    dcpExtraLeavesNonAiOk (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := dcp_extraLeaves_disj_forced
  simp only [forceListBV8_eq] at h
  exact Bool.and_eq_true _ _ |>.mp h

/-! ## 3. Seed-7003 DH Secret Key Predicate, M3 Hypotheses, & Structural `ShiftTermReady` -/

@[expose] def IsDhSk7003 (b : DY.Bytes) : Prop :=
  b = tRnd 0 32 ∨ b = tRnd 5 32 ∨ b = tRnd 10 32 ∨
  b = tRnd 22 32 ∨ b = tRnd 24 32 ∨ b = tRnd 38 32

private theorem shapeOf_pk_eq (pkId skId ts : Nat) (hlt : skId < pkId)
    (hopPk : opOf pkId = .dhPk skId) (hopSk : opOf skId = .rand ts 32) :
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf pkId =
      dhPk (tRnd ts 32) := by
  unfold Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf
  rw [dagShape, hopPk]
  simp only [hlt, ↓reduceIte]
  rw [dagShape, hopSk]
  rfl

private theorem dcp_dhSk_info {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (cn : RealCommonNodes interp' S0 pts 64)
    {b : DY.Bytes} (hb : IsDhSk7003 b) :
    ∃ id : Nat, id ∈ [pk0Id, pk1Id, pk2Id, ekId, pk4Id, pk5Id] ∧
      id < realDagSize ∧ (opOf id).isAI = true ∧ id ≠ 57 ∧
      Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf id = dhPk b ∧
      gamma interp' S0 (gClean7003 false 64 0) (dhPk b) = realBytesOf id := by
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pk0Id, by simp, cn.pk0.1, by decide, by decide,
      shapeOf_pk_eq pk0Id ikAId 0 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk0⟩
  · exact ⟨pk1Id, by simp, cn.pk1.1, by decide, by decide,
      shapeOf_pk_eq pk1Id ikBId 5 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk1⟩
  · exact ⟨pk2Id, by simp, cn.pk2.1, by decide, by decide,
      shapeOf_pk_eq pk2Id spkBId 10 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk2⟩
  · exact ⟨ekId, by simp, cn.ek.1, by decide, by decide,
      shapeOf_pk_eq ekId r22Id 22 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.ek⟩
  · exact ⟨pk4Id, by simp, cn.pk4.1, by decide, by decide,
      shapeOf_pk_eq pk4Id dhsAId 24 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk4⟩
  · exact ⟨pk5Id, by simp, cn.pk5.1, by decide, by decide,
      shapeOf_pk_eq pk5Id dhsBId 38 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk5⟩

private theorem dcp_pk_ne_pts :
    ([pk0Id, pk1Id, pk2Id, ekId, pk4Id, pk5Id].all fun id =>
      (realBytesOf id != pt1M1Bytes) &&
      (realBytesOf id != pt1M2Bytes) &&
      (realBytesOf id != pt3M2Bytes)) = true := by
  decide

private theorem dcp_pk_pairwise_ne :
    let ids := [pk0Id, pk1Id, pk2Id, ekId, pk4Id, pk5Id]
    (ids.all fun i => ids.all fun j => (i == j) || (realBytesOf i != realBytesOf j)) = true := by
  decide

/-- Bundles all 4 M3 hypotheses (`hM3_eq_shape`, `hM3_ne_extra`, `hM3_no_bad`, `hM3_inj`) for
`IsDhSk7003` from `RealCommonNodes`, `RealSafeMemo`, and `dcp_extraLeaves_disj`. -/
theorem dcp_m3_of_realSafeMemo
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {pts newTerms0 : List DY.Bytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (cn : RealCommonNodes interp' S0 pts 64)
    (hpts : plaintextTerms vis0 = pts)
    (hsend : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hsts : ∀ ls ∈ storedStates r0 tr0,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr0,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hpt_safe : ∀ t ∈ pts,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hnew : ∀ t ∈ newTerms0,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hAnc : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).1 ++
       gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).2) ∈ dcpAnchorSfxs)
    (hb1 : shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs extraLeaves = true) :
    (∀ b, IsDhSk7003 b →
      ∀ y ∈ ((prefixTerms r0 tr0 vis0).flatMap (fun t => (gamma' interp' S0 (gClean7003 false 64 0) t).memo)) ++
            (newTerms0.flatMap (fun t => (gamma' interp' S0 (gClean7003 false 64 0) t).memo)),
        y.2.2 = gamma interp' S0 (gClean7003 false 64 0) (dhPk b) → y.2.1 = dhPk b) ∧
    (∀ b, IsDhSk7003 b → ∀ e ∈ extraLeaves,
      e.2.2 ≠ gamma interp' S0 (gClean7003 false 64 0) (dhPk b)) ∧
    (∀ b, IsDhSk7003 b →
      let bs := gamma interp' S0 (gClean7003 false 64 0) (dhPk b)
      (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates r0 tr0,
        ¬ List.IsSuffix
          (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).1 ++
           gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb)) ∧
    (∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
      gamma interp' S0 (gClean7003 false 64 0) (dhPk b₁) =
      gamma interp' S0 (gClean7003 false 64 0) (dhPk b₂) → b₁ = b₂) := by
  unfold shiftExtraLeavesBytesDisjointBool at hb1
  simp only [Bool.and_eq_true] at hb1
  obtain ⟨⟨⟨⟨hExAll, _⟩, _⟩, _⟩, hInjEx⟩ := hb1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb y hy hyb
    obtain ⟨id, hid_mem, hid, hai, _, hsh_id, hgam_id⟩ := dcp_dhSk_info cn hb
    rw [hgam_id] at hyb
    have hsafe : RealSafeEntry pts y := by
      rcases List.mem_append.mp hy with hy_pref | hy_new
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
        dsimp only [prefixTerms, principalTerms] at ht
        rw [hpts] at ht
        simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
        · exact hsend t hsnd y hmy
        · exact hsts ls hls y hmy
        · exact hsec t hsc y hmy
        · exact hpt_safe t hpt y hmy
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
        exact hnew t ht y hmy
    rcases hsafe with ⟨_, hpt⟩ | ⟨_, hnotAi, _⟩ | ⟨id₂, hid₂, hsh₂, hb₂, _⟩
    · have hne := List.all_eq_true.mp dcp_pk_ne_pts id hid_mem
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      rcases hpt with h | h | h
      · exact absurd (hyb.symm.trans h) hne.1.1
      · exact absurd (hyb.symm.trans h) hne.1.2
      · exact absurd (hyb.symm.trans h) hne.2
    · exact absurd hyb (realNotAnyAiNodeBytes_ne hnotAi hid hai)
    · have hid_eq := dagPairwiseOkExcept_eq_of_ai realDagPairwiseNoCollide
        hid (by unfold realDagSize at hid; omega)
        hid₂ (by unfold realDagSize at hid₂; omega)
        (Or.inl hai) (hyb.symm.trans hb₂)
      rw [hsh₂, ← hid_eq, hsh_id]
  · intro b hb e he
    obtain ⟨id, _, hid, _, _, _, hgam_id⟩ := dcp_dhSk_info cn hb
    rw [hgam_id]
    have hmem : realBytesOf id ∈ dcpAllDagBytes :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hid))
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) _ hmem)
  · intro b hb
    obtain ⟨id, _, hid, hai, hne57, _, hgam_id⟩ := dcp_dhSk_info cn hb
    dsimp only
    rw [hgam_id]
    have hmem : realBytesOf id ∈ dcpInjDagBytes :=
      List.mem_append_left _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hid,
          Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne57, hai⟩⟩))
    have h1 := List.all_eq_true.mp hInjEx _ hmem
    simp only [Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · have h2 := List.all_eq_true.mp h1.1.1.2 _ (hAnc ls hls)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
  · intro b₁ b₂ hb₁ hb₂ hgam
    obtain ⟨id₁, hmem₁, _, _, _, hsh₁, hgam₁⟩ := dcp_dhSk_info cn hb₁
    obtain ⟨id₂, hmem₂, _, _, _, hsh₂, hgam₂⟩ := dcp_dhSk_info cn hb₂
    rw [hgam₁, hgam₂] at hgam
    have hcheck := List.all_eq_true.mp (List.all_eq_true.mp dcp_pk_pairwise_ne id₁ hmem₁) id₂ hmem₂
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcheck
    rcases hcheck with rfl | hne
    · have hdh : dhPk b₁ = dhPk b₂ := hsh₁.symm.trans hsh₂
      change ({ sk := b₁ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack =
        ({ sk := b₂ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack at hdh
      exact congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hdh)
    · exact absurd hgam hne

/-! ### Seed-7003 M1 `ShiftTermReady IsDhSk7003` & `noRandSize1Bool` Certificates -/

structure DcpTermsReady : Prop where
  ek : ShiftTermReady IsDhSk7003 o1Pure.ek ∧ noRandSize1Bool o1Pure.ek = true
  ct : ShiftTermReady IsDhSk7003 o1Pure.ct ∧ noRandSize1Bool o1Pure.ct = true
  rkInit : ShiftTermReady IsDhSk7003 o1Pure.keys.rk ∧ noRandSize1Bool o1Pure.keys.rk = true
  ckInit : ShiftTermReady IsDhSk7003 o1Pure.keys.ck ∧ noRandSize1Bool o1Pure.keys.ck = true
  pqrInit : ShiftTermReady IsDhSk7003 o1Pure.keys.pqr ∧ noRandSize1Bool o1Pure.keys.pqr = true
  stA0MyIk : ShiftTermReady IsDhSk7003 stA0Pure.myIk ∧ noRandSize1Bool stA0Pure.myIk = true
  stA0PeerIk : ShiftTermReady IsDhSk7003 stA0Pure.peerIk ∧ noRandSize1Bool stA0Pure.peerIk = true
  stA0Rk : ShiftTermReady IsDhSk7003 stA0Pure.rk ∧ noRandSize1Bool stA0Pure.rk = true
  stA0Dhs : ShiftTermReady IsDhSk7003 stA0Pure.dhs ∧ noRandSize1Bool stA0Pure.dhs = true
  stA0Cks : ShiftTermReady IsDhSk7003 stA0Pure.cks ∧ noRandSize1Bool stA0Pure.cks = true
  stA0Sid : ShiftTermReady IsDhSk7003 stA0Pure.sid ∧ noRandSize1Bool stA0Pure.sid = true
  stA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr ∧ noRandSize1Bool stA0Pure.spqr = true
  spk : ShiftTermReady IsDhSk7003 (dhPk (tRnd 10 32)) ∧ noRandSize1Bool (dhPk (tRnd 10 32)) = true
  pk4 : ShiftTermReady IsDhSk7003 (dhPk (tRnd 24 32)) ∧ noRandSize1Bool (dhPk (tRnd 24 32)) = true
  key0 : ShiftTermReady IsDhSk7003 key0Pure ∧ noRandSize1Bool key0Pure = true
  pqMsg1 : ShiftTermReady IsDhSk7003 (pqMsg1Pure 64) ∧ noRandSize1Bool (pqMsg1Pure 64) = true
  stA1Cks : ShiftTermReady IsDhSk7003 (stA1Pure 64).cks ∧ noRandSize1Bool (stA1Pure 64).cks = true
  stA1Spqr : ShiftTermReady IsDhSk7003 (stA1Pure 64).spqr ∧ noRandSize1Bool (stA1Pure 64).spqr = true
  wire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire ∧ noRandSize1Bool (encSig1Pure 64).2.wire = true
  encMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64) ∧ noRandSize1Bool (encMsg1Pure 64) = true
  seedA0 : ShiftTermReady IsDhSk7003 (kdfCk stA0Pure.cks).2 ∧ noRandSize1Bool (kdfCk stA0Pure.cks).2 = true
  stB1MyIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).myIk
  stB1PeerIk : ShiftTermReady IsDhSk7003 (stB1Pure 64).peerIk
  stB1Rk : ShiftTermReady IsDhSk7003 (stB1Pure 64).rk
  stB1Dhs : ShiftTermReady IsDhSk7003 (stB1Pure 64).dhs
  stB1Cks : ShiftTermReady IsDhSk7003 (stB1Pure 64).cks
  stB1Sid : ShiftTermReady IsDhSk7003 (stB1Pure 64).sid
  stB1Spqr : ShiftTermReady IsDhSk7003 (stB1Pure 64).spqr
  cB'Ck : ShiftTermReady IsDhSk7003 (cB'Pure 64).chainKey ∧ noRandSize1Bool (cB'Pure 64).chainKey = true
  ckAA0 : ShiftTermReady IsDhSk7003 (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2 ∧
    noRandSize1Bool (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2 = true
  ckAA1 : ShiftTermReady IsDhSk7003 (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1 ∧
    noRandSize1Bool (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1 = true
  seedAA0 : ShiftTermReady IsDhSk7003 (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 ∧
    noRandSize1Bool (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 = true

theorem dcpTermsReady : DcpTermsReady := by
  have hr0 : ShiftTermReady IsDhSk7003 (tRnd 0 32) := shiftTermReady_rand_32 0
  have hr5 : ShiftTermReady IsDhSk7003 (tRnd 5 32) := shiftTermReady_rand_32 5
  have hr10 : ShiftTermReady IsDhSk7003 (tRnd 10 32) := shiftTermReady_rand_32 10
  have hr22 : ShiftTermReady IsDhSk7003 (tRnd 22 32) := shiftTermReady_rand_32 22
  have hr23 : ShiftTermReady IsDhSk7003 (tRnd 23 32) := shiftTermReady_rand_32 23
  have hr24 : ShiftTermReady IsDhSk7003 (tRnd 24 32) := shiftTermReady_rand_32 24
  have hr31 : ShiftTermReady IsDhSk7003 (tRnd 31 32) := shiftTermReady_rand_32 31
  have hr32 : ShiftTermReady IsDhSk7003 (tRnd 32 64) := shiftTermReady_rand (Or.inr (by omega)) (by omega)
  have hr38 : ShiftTermReady IsDhSk7003 (tRnd 38 32) := shiftTermReady_rand_32 38
  have hn0 : noRandSize1Bool (tRnd 0 32) = true := noRandSize1_rand (by decide)
  have hn5 : noRandSize1Bool (tRnd 5 32) = true := noRandSize1_rand (by decide)
  have hn10 : noRandSize1Bool (tRnd 10 32) = true := noRandSize1_rand (by decide)
  have hn16 : noRandSize1Bool (tRnd 16 64) = true := noRandSize1_rand (by decide)
  have hn22 : noRandSize1Bool (tRnd 22 32) = true := noRandSize1_rand (by decide)
  have hn23 : noRandSize1Bool (tRnd 23 32) = true := noRandSize1_rand (by decide)
  have hn24 : noRandSize1Bool (tRnd 24 32) = true := noRandSize1_rand (by decide)
  have hn31 : noRandSize1Bool (tRnd 31 32) = true := noRandSize1_rand (by decide)
  have hn32 : noRandSize1Bool (tRnd 32 64) = true := noRandSize1_rand (by decide)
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
  have hnpk0 := noRandSize1_dhPk hn0
  have hnpk1 := noRandSize1_dhPk hn5
  have hnpk2 := noRandSize1_dhPk hn10
  have hnek := noRandSize1_dhPk hn22
  have hnpk4 := noRandSize1_dhPk hn24
  have ⟨hct, hss⟩ := shiftTermReady_kemEncap (shiftTermReady_kemPk_16 (P := IsDhSk7003)) hr23
  have ⟨hnct, hnss⟩ := noRandSize1_kemEncap (noRandSize1_kemPk hn16) hn23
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
  have hndh1 := noRandSize1_agree_dhPk hn10 hn0
  have hndh2 := noRandSize1_agree_dhPk hn5 hn22
  have hndh3 := noRandSize1_agree_dhPk hn10 hn22
  have hnikm : noRandSize1Bool
      (pqxdhIkm (agree (dhPk (tRnd 10 32)) (tRnd 0 32))
        (agree (dhPk (tRnd 5 32)) (tRnd 22 32))
        (agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
        (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2) = true := by
    unfold pqxdhIkm; dsimp only
    exact noRandSize1_concat (noRandSize1_lit _)
      (noRandSize1_concat hndh1 (noRandSize1_concat hndh2 (noRandSize1_concat hndh3 hnss)))
  have ⟨hnrkI, hnckI, hnpqrI⟩ := noRandSize1_pqxdhKdf hnikm
  have hmyIkA := shiftTermReady_serializedIk hpk0
  have hpeerIkA := shiftTermReady_serializedIk hpk1
  have hnmyIkA := noRandSize1_serializedIk hnpk0
  have hnpeerIkA := noRandSize1_serializedIk hnpk1
  have ⟨hstA0Rk, hstA0Cks⟩ := shiftTermReady_createChain_dhPk hrkI hr10 hr24 hT10 hT24 hP10 hP24
  have ⟨hnstA0Rk, hnstA0Cks⟩ := noRandSize1_createChain_dhPk hnrkI hn10 hn24
  have hstA0Sid := shiftTermReady_concat hpk4 hrkI
  have hnstA0Sid := noRandSize1_concat hnpk4 hnrkI
  have hstA0Spqr : ShiftTermReady IsDhSk7003 stA0Pure.spqr :=
    shiftTermReady_spqrInit hpqrI (shiftTermReady_lit _)
  have hnstA0Spqr : noRandSize1Bool stA0Pure.spqr = true :=
    noRandSize1_spqrInit hnpqrI (noRandSize1_lit _)
  have hkey0 : ShiftTermReady IsDhSk7003 key0Pure :=
    shiftTermReady_spqrChainKey hpqrI (shiftTermReady_lit _) (shiftTermReady_lit _)
  have hnkey0 : noRandSize1Bool key0Pure = true :=
    noRandSize1_spqrChainKey hnpqrI (noRandSize1_lit _) (noRandSize1_lit _)
  have ⟨hstA1Spqr, _, hpqMsg1⟩ := shiftTermReady_spqrSend hstA0Spqr hr32
  have ⟨hnstA1Spqr, _, hnpqMsg1⟩ := noRandSize1_spqrSend hnstA0Spqr hn32
  have ⟨hstA1Cks, hseedA0⟩ := shiftTermReady_kdfCk hstA0Cks
  have ⟨hnstA1Cks, hnseedA0⟩ := noRandSize1_kdfCk hnstA0Cks
  have ⟨ha0Ck, ha0Mk, ha0Iv⟩ := shiftTermReady_trMsgKeys hkey0 hseedA0
  have ⟨hna0Ck, hna0Mk, hna0Iv⟩ := noRandSize1_trMsgKeys hnkey0 hnseedA0
  have hwire1 : ShiftTermReady IsDhSk7003 (encSig1Pure 64).2.wire :=
    shiftTermReady_trWire hpk4 (shiftTermReady_sym ha0Ck ha0Iv hr31) hpqMsg1
  have hnwire1 : noRandSize1Bool (encSig1Pure 64).2.wire = true :=
    noRandSize1_trWire hnpk4 (noRandSize1_sym hna0Ck hna0Iv hn31) hnpqMsg1
  have hencMsg1 : ShiftTermReady IsDhSk7003 (encMsg1Pure 64) :=
    shiftTermReady_concat hwire1 (shiftTermReady_computeMac ha0Mk hmyIkA hpeerIkA hwire1)
  have hnencMsg1 : noRandSize1Bool (encMsg1Pure 64) = true :=
    noRandSize1_concat hnwire1 (noRandSize1_computeMac hna0Mk hnmyIkA hnpeerIkA hnwire1)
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
  have hncB'Ck : noRandSize1Bool (cB'Pure 64).chainKey = true := by
    rw [cB'Pure_chainKey_eq 64]; exact hnstA1Cks
  have ⟨_, hckAA0⟩ := shiftTermReady_createChain_dhPk hstA0Rk hr24 hr24 hT24 hT24 hP24 hP24
  have ⟨_, hnckAA0⟩ := noRandSize1_createChain_dhPk hnstA0Rk hn24 hn24
  have ⟨hckAA1, hseedAA0⟩ := shiftTermReady_kdfCk hckAA0
  have ⟨hnckAA1, hnseedAA0⟩ := noRandSize1_kdfCk hnckAA0
  exact {
    ek := ⟨hek, hnek⟩
    ct := ⟨hct, hnct⟩
    rkInit := ⟨hrkI, hnrkI⟩
    ckInit := ⟨hckI, hnckI⟩
    pqrInit := ⟨hpqrI, hnpqrI⟩
    stA0MyIk := ⟨hmyIkA, hnmyIkA⟩
    stA0PeerIk := ⟨hpeerIkA, hnpeerIkA⟩
    stA0Rk := ⟨hstA0Rk, hnstA0Rk⟩
    stA0Dhs := ⟨hr24, hn24⟩
    stA0Cks := ⟨hstA0Cks, hnstA0Cks⟩
    stA0Sid := ⟨hstA0Sid, hnstA0Sid⟩
    stA0Spqr := ⟨hstA0Spqr, hnstA0Spqr⟩
    spk := ⟨hpk2, hnpk2⟩
    pk4 := ⟨hpk4, hnpk4⟩
    key0 := ⟨hkey0, hnkey0⟩
    pqMsg1 := ⟨hpqMsg1, hnpqMsg1⟩
    stA1Cks := ⟨hstA1Cks, hnstA1Cks⟩
    stA1Spqr := ⟨hstA1Spqr, hnstA1Spqr⟩
    wire1 := ⟨hwire1, hnwire1⟩
    encMsg1 := ⟨hencMsg1, hnencMsg1⟩
    seedA0 := ⟨hseedA0, hnseedA0⟩
    stB1MyIk := hpeerIkA
    stB1PeerIk := hmyIkA
    stB1Rk := hstB1Rk
    stB1Dhs := hr38
    stB1Cks := hstB1Cks
    stB1Sid := hstB1Sid
    stB1Spqr := hstB1Spqr
    cB'Ck := ⟨hcB'Ck, hncB'Ck⟩
    ckAA0 := ⟨hckAA0, hnckAA0⟩
    ckAA1 := ⟨hckAA1, hnckAA1⟩
    seedAA0 := ⟨hseedAA0, hnseedAA0⟩
  }

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesHelper
