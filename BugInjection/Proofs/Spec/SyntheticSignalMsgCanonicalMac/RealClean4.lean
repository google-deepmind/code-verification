/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealNoExplains -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Clean4Explain -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalTrials4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4Steps -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.MacLaws7003

/-!
# Call-4 (`alice recv` Non-Canonical Whisper) Real-Primitive Non-Collision (`RealClean4.lean`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4

open scoped DY.Libsignal.Composed
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet (RecvChain TRState hmac kdfCk litByte)
open DY.Libsignal.Composed.Refinement (
  Explains Ghost OpaqueSymbolSemantics ProtocolSetup RecvCollisionOn Step TrialCtx VisEntry
  availableStates gamma gamma' honestSaltsOf ofByteArray ownKeys spqrKeyBytes trialTerms
)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides RealSpqrMatch)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision (not_nextEventCollides_accepted_recv)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003 (
  not_signalMsgAcceptedOnlyViaCollision_of_no_explains
)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_hmac_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (bytesOf dhsBId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes (
  cB'Pure cB'Pure_chainKey_eq encMsg1Pure encMsg3Pure encSig3Pure key0Pure key3Pure o1Pure
  pqMsg3Pure stA0Pure stA1Pure stB1Pure stB1Pure_sid_eq stB2Pure tMut4M2Pure wire4MutPure
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac (
  honestSaltsOf_ssClean4 plaintextTerms_visClean4 runTrace_ssClean4 sendTerms_visClean4
  storedSecrets_t8Clean storedStates_t8Clean t8Clean visClean4
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  body3M2Bytes body4M2Bytes ck0Bytes cksB0Bytes cksB1Bytes coins1Bytes coins2Bytes ct1M2Bytes
  ct3M2Bytes dhsA0Bytes ek0Bytes encKey1Bytes encKey3Bytes ent0Bytes ev0 ev1_m2 ev2_m2 ev3_m2
  ev4_m2 in4M2Raw_eq in4M2_split_eq iv1Bytes iv3Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes
  mac3M2Bytes macKey1Bytes macKey3Bytes pqrBytes pqMsg1Bytes pqMsg3Bytes pt1M2Bytes pt3M2Bytes
  rk0Bytes rk1Bytes rk2Bytes salt1Bytes salt3Bytes seedA0Bytes seedB0Bytes wire1M2Bytes
  wire3M2Bytes wire4M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers (
  CandEntry EntryCovered ListCovers gamma_computeMac_trMsgKeys_real gamma_litByte_eq
  gamma_spqrRecvKey_real listCovers_append not_macTagForgeryOrCollision_of_ne
  not_memoCollisionOn_of_candHsBool
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (
  leBytes_eq_leBytesFast natBytes_eq_leBytesFast ratchet_bb_facts_real seedBB0Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr (
  call4_mac_mismatches call4_ownKeys_facts ownKeyA0Bytes ownKeyB1Bytes ownKeyB2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2 (
  CoversTerm aiTerms24 covers_concat covers_msgKeys covers_pqSecret covers_pts_nil covers_rand_nz
  covers_recvTailTerm_0_1 covers_recvTailTerm_1_2 decEqCandEntry encKeyZ1Bytes gClean
  gClean_σ_facts ghostAndSemMatchSetup_gClean_real ivBlockZ1Bytes listCovers_flatMap_cons
  listCovers_flatMap_nil listCovers_of_eq listCovers_subset listCovers_trStateProxyRoots_oneRecv
  macKeyZ1Bytes macZ1Bytes mkHandshakeBundle prkZ1Bytes ptCand shapeFnOf shape_tRnd_eq
  u32SmallBytesList
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains (not_explains_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps (
  aiTerms4 ckBB0Pure covers_dedup covers_trial_group explains_clean4_real listCovers_dedup
  mkCall4Bundle msgMut4Pure not_readCollisionCli_clean4_real not_reselectCollisionOn_clean4_real
  parseTrSignalMsg_tMut4M2Pure tMut4M2Pure_mem_recvReps_real whisperTrials_clean4_real
)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

attribute [local irreducible] Symbolic.BugInjection.hexBytes ByteSpecs.hmacWith
  DY.Libsignal.Composed.Refinement.leBytes Symbolic.BugInjection.natBytes
set_option linter.unusedSimpArgs false
attribute [local instance 2000] decEqCandEntry

private theorem symDec_symEnc_mem {k' iv' k iv m x : DY.Bytes}
    (hx : x ∈ (DY.SymEnc.symDec k' iv' (DY.SymEnc.symEnc k iv m)).toList) : x = m := by
  dsimp [DY.SymEnc.symDec, DY.SymEnc.CanSymEnc.symDec, DY.SymEnc.symEnc, DY.SymEnc.CanSymEnc.symEnc] at hx
  erw [DY.BytesView.view_pack] at hx; dsimp only at hx; split at hx
  · exact List.mem_singleton.mp hx
  · simp at hx

set_option maxHeartbeats 2000000 in
theorem not_recvCollisionOn_clean4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S) (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    ¬ RecvCollisionOn iw.1 r S gClean (t8Clean 64 0) (visClean4 64 0)
      [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] (tMut4M2Pure 64 0) := by
  let interp := iw.1
  have hc := hFits.1.2.1; have hReal := hFits.1.2.2
  have ha := hFits.2.2.1; have hbob := hFits.2.2.2; have hopk := hFits.1.1.2.1
  let pts := [tRnd 31 32, tRnd 47 32]; let sf := shapeFnOf interp S gClean aiTerms4
  let b4 := mkCall4Bundle hc hReal hSpqr hkpk
  unfold RecvCollisionOn; dsimp only
  rw [parseTrSignalMsg_tMut4M2Pure]; dsimp only
  rw [whisperTrials_clean4_real hFits hSpqr hkpk]
  rintro (hmemo | hmacCol)
  · have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
        k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1) := fun k hk _ => by
      unfold sf shapeFnOf aiTerms4; rw [Nat.add_sub_cancel, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    have hcPt1 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 7 (by decide) (by decide))) (fun _ => List.mem_cons_self)
    have hcPt3 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 11) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.2
      (fun _ => shape_tRnd_eq (by decide) (hget24 10 (by decide) (by decide))) (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
    let newCs : List CandEntry :=
      b4.csTMut4 ++ b4.csCksB0 ++ b4.csCksB1 ++ b4.csCkBB0 ++ b4.csCksBB1 ++
      b4.csCk3 ++ b4.csMk3 ++ b4.csIv3 ++ b4.csMac4K3A ++ [ptCand 11 pt3M2Bytes] ++ b4.csTrialsOther
    have hnew_cov : ListCovers (pts ++ []) sf newCs
        (((tMut4M2Pure 64 0) ::
          ([ ⟨stA0Pure.peerIk, stA0Pure.myIk, [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1], ownKeys r (t8Clean 64 0) stA0Pure msgMut4Pure, some (kdfCk (stB1Pure 64).cks).2⟩,
             ⟨stA0Pure.peerIk, stA0Pure.myIk, [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1], ownKeys r (t8Clean 64 0) (stA1Pure 64) msgMut4Pure, some (kdfCk (stB1Pure 64).cks).2⟩,
             ⟨stA0Pure.myIk, stA0Pure.peerIk, [ckBB0Pure, (kdfCk ckBB0Pure).1], ownKeys r (t8Clean 64 0) (stB1Pure 64) msgMut4Pure, some (kdfCk ckBB0Pure).2⟩,
             ⟨stA0Pure.myIk, stA0Pure.peerIk, [ckBB0Pure, (kdfCk ckBB0Pure).1], ownKeys r (t8Clean 64 0) (stB2Pure 64 0) msgMut4Pure, some (kdfCk ckBB0Pure).2⟩ ] : List TrialCtx).flatMap
            (trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure)).flatMap fun t => (gamma' interp S gClean t).memo) := fun x hx => by
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      have hsub_other : ∀ c ∈ b4.csTrialsOther, c ∈ newCs := fun _ hc => by simp [newCs, hc]
      have hpt3_sub : ∀ y ∈ (gamma' interp S gClean (tRnd 47 32)).memo, ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c y :=
        fun y hy => listCovers_subset (fun c hc => by rw [List.mem_singleton.mp hc]; simp [newCs, ptCand]) hcPt3.2 y hy
      rcases List.mem_cons.mp ht with rfl | ht_trials
      · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cTMut4.2 x hxt
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ht_trials
        have htrialAB : ∀ {own} (_ : t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            ⟨stA0Pure.peerIk, stA0Pure.myIk, [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1], own, some (kdfCk (stB1Pure 64).cks).2⟩),
            ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := fun {_} h => by
          dsimp only [trialTerms, msgMut4Pure] at h
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | hdec | rfl | rfl | rfl | rfl | hdec | rfl | rfl | rfl | rfl | hdec <;>
            first
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksB0.2 x hxt
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksB1.2 x hxt
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCk3.2 x hxt
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cMk3.2 x hxt
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cIv3.2 x hxt
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cMac4K3A.2 x hxt
            | (rw [symDec_symEnc_mem hdec] at hxt; exact hpt3_sub x hxt)
            | exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        have htrialBB : ∀ {own} (_ : t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            ⟨stA0Pure.myIk, stA0Pure.peerIk, [ckBB0Pure, (kdfCk ckBB0Pure).1], own, some (kdfCk ckBB0Pure).2⟩),
            ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := fun {_} h => by
          dsimp only [trialTerms, msgMut4Pure] at h
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | hdec | rfl | rfl | rfl | rfl | hdec | rfl | rfl | rfl | rfl | hdec <;>
            first
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCkBB0.2 x hxt
            | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksBB1.2 x hxt
            | (rw [symDec_symEnc_mem hdec] at hxt; exact hpt3_sub x hxt)
            | exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
        rcases List.mem_append.mp ht_trials with h | h
        · exact htrialAB h
        · rcases List.mem_append.mp h with h | h
          · exact htrialAB h
          · exact (List.mem_append.mp h).elim htrialBB htrialBB
    have hr0_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 1) (isPt := false) (by decide) gClean_σ_facts.1 (fun _ => shape_tRnd_eq (by decide) (hget24 0 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hr5_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 2) (isPt := false) (by decide) gClean_σ_facts.2.1 (fun _ => shape_tRnd_eq (by decide) (hget24 1 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hr10_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 3) (isPt := false) (by decide) gClean_σ_facts.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget24 2 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hr16_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 4) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget24 3 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hc_alice : ofByteArray "alice".toUTF8 = [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] := by simp [String.toUTF8_eq_toByteArray]; decide
    have hc_bob : ofByteArray "bob".toUTF8 = [0x62#8, 0x6f#8, 0x62#8] := by simp [String.toUTF8_eq_toByteArray]; decide
    have hsecs_cov :=
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"alice", ⟨.identity, tRnd 0 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ setup.aliceId _ hc_alice (by decide) hr0_c) <|
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"bob", ⟨.identity, tRnd 5 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ setup.bobId _ hc_bob (by decide) hr5_c) <|
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"bob", ⟨.signedPrekey, tRnd 10 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ setup.spk _ hc_bob (by decide) hr10_c) <|
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"bob", ⟨.pqPrekey, tRnd 16 64⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ (fillFresh 16 64) _ hc_bob (by decide) hr16_c) <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hcSidA : CoversTerm interp S gClean (pts ++ []) sf (compPubOfIdx 4 ++ rk0Bytes) _ stA0Pure.sid :=
      covers_concat (pts := pts ++ []) (covers_pts_nil b4.hb.cPk4) (covers_pts_nil b4.hb.cRk0) rfl
    have hcSidB1 := (stB1Pure_sid_eq (cl₁ := 64)).symm ▸ hcSidA
    have hcCB'_ck := (cB'Pure_chainKey_eq 64).symm ▸ covers_pts_nil b4.hb.cCksA1
    let cAInit : RecvChain := ⟨dhPk (tRnd 10 32), o1Pure.keys.ck, 0, 1⟩
    obtain ⟨htailA, uA, huA_mem, huA_gam⟩ := covers_recvTailTerm_0_1 (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) cAInit rfl rfl
    obtain ⟨htailB, uB, huB_mem, huB_gam⟩ := covers_recvTailTerm_1_2 (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) (cB'Pure 64) rfl rfl
    have hstA0_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf) "alice" stA0Pure cAInit
      (.inl rfl) (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl) rfl (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.hb.cIk1s)
      (covers_pts_nil b4.hb.cRk1) (covers_pts_nil b4.hb.cDhsA) (covers_pts_nil b4.hb.cCksA0) hcSidA
      (covers_pts_nil b4.hb.cStA0Spqr) (covers_pts_nil b4.hb.cPk2) (covers_pts_nil b4.hb.cCk0) htailA
    have hstA1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf) "alice" (stA1Pure 64) cAInit
      (.inl rfl) (.inr rfl) (.inr (.inl rfl)) (.inl rfl) (.inl rfl) rfl (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.hb.cIk1s)
      (covers_pts_nil b4.hb.cRk1) (covers_pts_nil b4.hb.cDhsA) (covers_pts_nil b4.hb.cCksA1) hcSidA
      (covers_pts_nil b4.hb.cStA1Spqr) (covers_pts_nil b4.hb.cPk2) (covers_pts_nil b4.hb.cCk0) htailA
    have hstB1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf) "bob" (stB1Pure 64) (cB'Pure 64)
      (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl) (.inr (.inl rfl)) rfl (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s)
      (covers_pts_nil b4.cRk2) (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB0) hcSidB1
      (covers_pts_nil b4.cStB1Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
    have hstB2_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf) "bob" (stB2Pure 64 0) (cB'Pure 64)
      (.inr rfl) (.inl rfl) (.inr (.inl rfl)) (.inl rfl) (.inr (.inl rfl)) rfl (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s)
      (covers_pts_nil b4.cRk2) (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB1) hcSidB1
      (covers_pts_nil b4.cStB2Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
    have hsends_cov := listCovers_dedup <|
      listCovers_flatMap_cons (covers_pts_nil b4.hb.cEk) <| listCovers_flatMap_cons (covers_pts_nil b4.hb.cCtKem) <|
      listCovers_flatMap_cons (covers_dedup (covers_pts_nil b4.hb.cOut1)) <| listCovers_flatMap_cons (covers_pts_nil b4.cOut3) <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hsts_cov := listCovers_of_eq
      (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] : List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap fun t => (gamma' interp S gClean t).memo)
      (listCovers_append (listCovers_dedup hstA0_cov) (listCovers_append (listCovers_dedup hstA1_cov) (listCovers_append (listCovers_dedup hstB1_cov) (listCovers_dedup hstB2_cov))))
      (by dsimp only [interp]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
    have hproxy_cov := listCovers_of_eq
      (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64, encMsg3Pure 64 0] ++
          ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] : List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
          ([DY.Comparse.serialize (⟨"alice", ⟨.identity, tRnd 0 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", ⟨.identity, tRnd 5 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", ⟨.signedPrekey, tRnd 10 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", ⟨.pqPrekey, tRnd 16 64⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState)]) ++
          [tRnd 31 32, tRnd 47 32]).flatMap fun t => (gamma' interp S gClean t).memo))
      (listCovers_append (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov)
        (listCovers_flatMap_cons hcPt1 <| listCovers_flatMap_cons hcPt3 <| listCovers_flatMap_nil interp S gClean (pts ++ []) sf))
      (by dsimp only [interp, tRnd]; simp only [List.flatMap_append]; rfl)
    let anchorSfxs4 : List HwBytes :=
      u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8])) ++
      u32SmallBytesList.map (fun u => Defs.cksA1Bytes ++ (u ++ [1#8, 1#8, 0#8]))
    have hancA : gamma interp S gClean cAInit.chainKey ++ gamma interp S gClean (recvTailTerm cAInit) ∈ anchorSfxs4 := by
      rw [b4.hb.cCk0.1, huA_gam]; exact List.mem_append_left _ (List.mem_map_of_mem huA_mem)
    have hancB : gamma interp S gClean (cB'Pure 64).chainKey ++ gamma interp S gClean (recvTailTerm (cB'Pure 64)) ∈ anchorSfxs4 := by
      rw [hcCB'_ck.1, huB_gam]; exact List.mem_append_right _ (List.mem_map_of_mem huB_mem)
    refine not_memoCollisionOn_of_candHsBool (storedStates_t8Clean ha hbob hopk 64 0) (sendTerms_visClean4 64 0)
      (storedSecrets_t8Clean 64 0) (plaintextTerms_visClean4 64 0) (listCovers_dedup hnew_cov) (listCovers_dedup hproxy_cov)
      (fun ls hls => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hls; rcases hls with rfl | rfl | rfl | rfl <;> first | exact hancA | exact hancB) ?_ hmemo
    dsimp only [newCs, anchorSfxs4, b4, mkCall4Bundle, mkHandshakeBundle, covers_trial_group, covers_msgKeys,
      prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes, ivBlockZ1Bytes, macZ1Bytes, setup, compPubOfIdx, bytesOf, dhsBId,
      ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes, kyberSs0Bytes, rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes,
      Defs.cksA0Bytes, seedA0Bytes, Defs.cksA1Bytes, salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes,
      iv1Bytes, ct1M2Bytes, wire1M2Bytes, mac1M2Bytes, Defs.msg1M2Bytes, pt1M2Bytes, coins1Bytes, coins2Bytes,
      rk2Bytes, cksB0Bytes, cksB1Bytes, seedB0Bytes, salt3Bytes, encKey3Bytes, macKey3Bytes, iv3Bytes,
      pqMsg3Bytes, ct3M2Bytes, wire3M2Bytes, mac3M2Bytes, body3M2Bytes, wire4M2Bytes, body4M2Bytes, pt3M2Bytes]
    simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]; decide +kernel
  · refine not_macTagForgeryOrCollision_of_ne (fun ctx hctx seed hseed k hk => ?_) hmacCol
    have hav : availableStates r (t8Clean 64 0) = [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
      unfold availableStates; rw [storedStates_t8Clean ha hbob hopk]; rfl
    have hownA : ∀ st : TRState, st.initiator = true → ownKeys r (t8Clean 64 0) st msgMut4Pure =
        [({ st := stA0Pure.spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
         ({ st := (stA1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack] :=
      fun st hi => by unfold ownKeys; rw [hav, hi]; rfl
    have hownB : ∀ st : TRState, st.initiator = false → ownKeys r (t8Clean 64 0) st msgMut4Pure =
        [({ st := (stB1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
         ({ st := (stB2Pure 64 0).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack] :=
      fun st hi => by unfold ownKeys; rw [hav, hi]; rfl
    have hkA0 : gamma interp S gClean (({ st := stA0Pure.spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = spqrKeyBytes ownKeyA0Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr (by rw [b4.hb.cStA0Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.1), b4.hb.cStA0Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.1]
    have hkA1 : gamma interp S gClean (({ st := (stA1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = spqrKeyBytes salt3Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr (by rw [b4.hb.cStA1Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.2.1), b4.hb.cStA1Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.2.1]
    have hkB1 : gamma interp S gClean (({ st := (stB1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = spqrKeyBytes ownKeyB1Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr (by rw [b4.cStB1Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.2.2.1), b4.cStB1Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.2.2.1]
    have hkB2 : gamma interp S gClean (({ st := (stB2Pure 64 0).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = spqrKeyBytes ownKeyB2Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr (by rw [b4.cStB2Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.2.2.2.1), b4.cStB2Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.2.2.2]
    have hseedBB0_gam : gamma interp S gClean (kdfCk ckBB0Pure).2 = seedBB0Bytes := by
      change gamma interp S gClean (hmac ckBB0Pure (litByte 1)) = seedBB0Bytes
      rw [gamma_hmac_real S gClean hReal, b4.cCkBB0.1, gamma_litByte_eq interp S gClean 1]
      exact ratchet_bb_facts_real.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hctx
    rcases hctx with rfl | rfl | rfl | rfl
    all_goals (
      injection hseed with hs; subst hs
      first | rw [hownA _ rfl] at hk | rw [hownB _ rfl] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [gamma_computeMac_trMsgKeys_real S gClean hReal, show msgMut4Pure.wire = wire4MutPure 64 0 from rfl,
          b4.cWire4Mut.1, show msgMut4Pure.mac = (encSig3Pure 64 0).mac from rfl, b4.cMac3.1, b4.hb.cIk0s.1, b4.hb.cIk1s.1]
      first
        | (rw [b4.cSeedB0.1]; rcases hk with rfl | rfl <;> first | (rw [hkA0]; exact call4_mac_mismatches.2.1) | (rw [hkA1]; exact call4_mac_mismatches.1))
        | (rw [hseedBB0_gam]; rcases hk with rfl | rfl <;> first | (rw [hkB1]; exact call4_mac_mismatches.2.2.2.1) | (rw [hkB2]; exact call4_mac_mismatches.2.2.2.2)))

theorem not_nextEventCollides_ev4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r) (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2] ev4_m2 := by
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hFits hex.1
  have ha := hFits.2.2.1; have hbob := hFits.2.2.2; have hopk := hFits.1.1.2.1
  refine not_nextEventCollides_accepted_recv rfl (in4M2Raw_eq.trans in4M2_split_eq.1) (fun _ =>
    not_signalMsgAcceptedOnlyViaCollision_of_no_explains (explains_clean4_real hFits hSpqr hex)
      (not_readCollisionCli_clean4_real hFits)
      (by rw [runTrace_ssClean4 ha hbob hopk]; exact tMut4M2Pure_mem_recvReps_real hFits hSpqr hkpk)
      (fun _ _ _ hExp5 => not_explains_real hFits hExp5)
      (by rw [runTrace_ssClean4 ha hbob hopk, honestSaltsOf_ssClean4 ha hbob hopk]; exact not_recvCollisionOn_clean4_real hFits hSpqr hkpk)
      (by rw [runTrace_ssClean4 ha hbob hopk, honestSaltsOf_ssClean4 ha hbob hopk]; exact not_reselectCollisionOn_clean4_real hFits hSpqr hkpk))
    (fun p hp => by rw [← in4M2_split_eq.1, in4M2_split_eq.2.2.2.2.2] at hp; cases hp)

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4
