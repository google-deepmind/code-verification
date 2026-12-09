/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtRealRowOK
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Shared Keygen Disproof Utilities & Real-Primitive `.send` Non-Collision (`NodesCommon.lean`)

Lightweight shared helpers used across `BugInjection/Proofs/Binary/*/Nodes*.lean`:
1. Generic helpers: `pqxdhSerNameBytes_eq`, `storedRatchetKeys_of_noSkippedKeys`,
   `checkEventsCompatAt_prefix_noClear`, `hasInfix` + `hasInfix_of_isInfix`,
   `setupRandomsAt_size_ge_32`, `aesCbcEncrypt_length_mod_16`, `hooks_encaps_take_length`.
2. Unified real-primitive `.send` non-collision engine (`nonRandom_assumedInjective_of_bounds`,
   `nonRandom_assumedInjective_midLen`, `nonRandom_assumedInjective_lt8`,
   `not_memoCollisionOn_send_of_rand`, `not_memoCollisionOn_send_pt`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Binary.NodesCommon

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet (TREvent TRSignalMsg)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds Explains Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup
   ProtocolSetupWF Step VisEntry assumedInjective availableStates concretizeDh concretizeDhPk
   concretizeKemEncap concretizeKemSS concretizeSym gDh gDhPk gKemEncap gKemSS gSym0 gamma gamma'
   node opaqueNode plaintextTerms prefixTerms randTerm runTrace setupRandomsAt setupTrace
   storedRatchetKeys)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation RealPrimsMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen (BundlePreKeyIdsKg CliEventKg KeygenSetup)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt (hooks_encaps_drop_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dh ms_pack_dhPk ms_pack_kdf ms_pack_kemEncap ms_pack_kemSS ms_pack_sym)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma'_trunc8)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtRealRowOK
  (RealRowOK prefixTerms_realRowOK)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8 (Trunc8RowOK)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (gamma'_randTerm_32 gamma_randTerm_of_ne_zero memo_entry_inv pack_of_view_eq_some)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (prefixTerms_termRandAt randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (le_length_aesCbcEncrypt length_hmacWith_32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift (pqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (checkEventsCompatAt)

/-! ## 1. Generic Utilities -/

theorem pqxdhSerNameBytes_eq :
    pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

theorem storedRatchetKeys_of_noSkippedKeys {r : ProtocolSetup} {tr : ExecTrace}
    (hno : ∀ i s pk n seed rIdx child,
      tr.getEventAt TREvent i ≠ some (.SkippedKeyStored s pk n seed rIdx child))
    (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg =
      (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey) := by
  unfold storedRatchetKeys
  refine List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)
  rcases he : tr.getEventAt TREvent i with _ | e
  · rfl
  · cases e with
    | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
    | _ => rfl

theorem checkEventsCompatAt_prefix_noClear
    (ks : KeygenSetup) (w : PQXDHSpqrSetup) :
    ∀ (xs ys : List CliEventKg) (xs0 ys0 : List CliEvent)
      (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds),
      (∀ e ∈ xs, ∀ p, e ≠ .clear p) →
      xs.length = xs0.length →
      checkEventsCompatAt ks w idsKg ids0 (xs ++ ys) (xs0 ++ ys0) = true →
      checkEventsCompatAt ks w idsKg ids0 xs xs0 = true
  | [], _, [], _, _, _, _, _, _ => rfl
  | [], _, _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, _, _, _, hlen, _ => by simp at hlen
  | .clear p :: _, _, _ :: _, _, _, _, hnc, _, _ =>
      absurd rfl (hnc (.clear p) List.mem_cons_self p)
  | .env _ :: restKg, ys, .env _ :: rest0, ys0, idsKg, ids0, hnc, hlen, h => by
      simp only [List.cons_append, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkEventsCompatAt_prefix_noClear ks w restKg ys rest0 ys0 idsKg ids0
        (fun e he => hnc e (List.mem_cons_of_mem _ he)) (by simpa using hlen) h.2⟩
  | .env _ :: _, _, .run _ :: _, _, _, _, _, _, h => by simp [List.cons_append, checkEventsCompatAt] at h
  | .run _ :: _, _, .env _ :: _, _, _, _, _, _, h => by simp [List.cons_append, checkEventsCompatAt] at h
  | .run _ :: restKg, ys, .run _ :: rest0, ys0, idsKg, ids0, hnc, hlen, h => by
      simp only [List.cons_append, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkEventsCompatAt_prefix_noClear ks w restKg ys rest0 ys0 _ _
        (fun e he => hnc e (List.mem_cons_of_mem _ he)) (by simpa using hlen) h.2⟩

@[expose] def hasInfix (needle : HwBytes) : HwBytes → Bool
  | [] => needle.isEmpty
  | x :: xs => needle.isPrefixOf (x :: xs) || hasInfix needle xs

private theorem isPrefixOf_of_isPrefix :
    ∀ {a b : HwBytes}, a <+: b → a.isPrefixOf b = true
  | [], _, _ => rfl
  | _ :: _, _, ⟨t, rfl⟩ => by
    simp only [List.cons_append, List.isPrefixOf, beq_self_eq_true, Bool.true_and]
    exact isPrefixOf_of_isPrefix ⟨t, rfl⟩

theorem hasInfix_append_left {a : HwBytes} :
    ∀ (s : HwBytes) {b : HwBytes}, hasInfix a b = true → hasInfix a (s ++ b) = true
  | [], _, h => h
  | _ :: xs, _, h => by
    simp only [List.cons_append, hasInfix, Bool.or_eq_true]
    exact Or.inr (hasInfix_append_left xs h)

theorem hasInfix_of_isInfix {a c : HwBytes} (h : a <:+: c) : hasInfix a c = true := by
  obtain ⟨s, t, rfl⟩ := h
  rw [List.append_assoc]
  refine hasInfix_append_left s ?_
  cases hcons : a ++ t with
  | nil => cases (List.append_eq_nil_iff.mp hcons).1; rfl
  | cons _ _ =>
    simp only [hasInfix, Bool.or_eq_true]
    exact Or.inl (isPrefixOf_of_isPrefix ⟨t, hcons⟩)

theorem setupRandomsAt_size_ge_32 {r : ProtocolSetup} (hNe : r.alice ≠ r.bob) {p : Nat × Nat}
    (hp : p ∈ setupRandomsAt r) : 32 ≤ p.2 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk; rcases hopk with rfl; decide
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

theorem aesCbcEncrypt_length_mod_16
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (pt : HwBytes) :
    (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv pt).length % 16 = 0 :=
  flatMap_blockToBytesLE_length_mod_16 _

theorem hooks_encaps_take_length (W : CryptoVerification.SignalSession.CliHooks)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList).take 1568).length = 1568 := by
  have h1 : (W.Q.encaps pk rand).1.toList.length = 1568 := List.Vector.toList_length _
  simp [h1]

/-! ## 2. Unified Real-Primitive `.send` Plaintext Non-Collision -/

/-- Master length-exclusion lemma for non-random `assumedInjective` terms under real primitives. -/
theorem nonRandom_assumedInjective_of_bounds
    {interp : ExternInterpretation}
    (hlaws : ExternCryptoLawsHold interp)
    (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u : Bytes)
    (hinj : assumedInjective u = true)
    (hnot_known : ¬ u.AttackerKnows tr)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (hsym_ok : ∀ x : DY.SymEnc.Enc.SubF Bytes,
      u = x.pack → u.AttackerKnows tr ∨
        ((gamma interp S g x.key).length = 32 ∧ 16 ≤ (gamma interp S g x.iv).length))
    (hencap_ok : ∀ x : DY.PQKem.Encap.SubF Bytes,
      u = x.pack → u.AttackerKnows tr ∨ (gamma interp S g x.pk).length = 1568)
    (hss_ok : ∀ x : DY.PQKem.SharedSecret.SubF Bytes,
      u = x.pack → u.AttackerKnows tr ∨ (gamma interp S g x.pk).length = 1568)
    (htrunc_no : ∀ x : DY.Trunc.Trunc8.SubF Bytes,
      u = x.pack → (gamma interp S g x.pack).length ≤ 8 → False)
    (hpos : 0 < (gamma interp S g u).length)
    (hne32 : (gamma interp S g u).length ≠ 32)
    (hne1568 : (gamma interp S g u).length ≠ 1568)
    (hnot_sym : ¬ (16 ≤ (gamma interp S g u).length ∧ (gamma interp S g u).length % 16 = 0)) :
    ∃ rnd : DY.Random.Random Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  have hhooks : HooksMatchInterpretation interp realCliHooks := hReal
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dhPk interp S g x]; dsimp only [gDhPk, concretizeDhPk, node]
      exact hlaws.x25519_public_key_length _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dh interp S g x]; dsimp only [gDh, concretizeDh, node]
      exact hlaws.x25519_agreement_length _ _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kdf interp S g x]
      exact length_hmacWith_32 (sha256CompressFunction interp) _ _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    rcases hsym_ok x rfl with hkn | ⟨hk_len, hiv_len⟩
    · exact absurd hkn hnot_known
    · have hiv_take : ((gamma interp S g x.iv).take 16).length = 16 :=
        List.length_take_of_le hiv_len
      have haes := hhooks.2.1 (gamma interp S g x.msg) (gamma interp S g x.key)
        ((gamma interp S g x.iv).take 16) hk_len hiv_take
      have hsym_ok' : 16 ≤ (gamma interp S g x.pack).length ∧ (gamma interp S g x.pack).length % 16 = 0 := by
        unfold gamma; rw [ms_pack_sym interp S g x]; dsimp only [gSym0, concretizeSym, node]
        change 16 ≤ ((interp aesCbcEncryptSymbol
          [gamma interp S g x.msg, gamma interp S g x.key,
            (gamma interp S g x.iv).take 16]).getD []).length ∧
          ((interp aesCbcEncryptSymbol
          [gamma interp S g x.msg, gamma interp S g x.key,
            (gamma interp S g x.iv).take 16]).getD []).length % 16 = 0
        rw [haes, Option.getD_some]
        exact ⟨le_length_aesCbcEncrypt _ _ _ _, aesCbcEncrypt_length_mod_16 _ _ _ _⟩
      exact False.elim (hnot_sym hsym_ok')
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length ≤ 8 := by
      change (gamma' interp S g (DY.Trunc.trunc8 x.input)).bytes.length ≤ 8
      rw [gamma'_trunc8]; exact List.length_take_le 8 _
    exact False.elim (htrunc_no x rfl hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    rcases hencap_ok x rfl with hkn | hpk_len
    · exact absurd hkn hnot_known
    · unfold gamma at hpos hne1568
      rw [ms_pack_kemEncap interp S g x] at hpos hne1568
      dsimp only [gKemEncap, concretizeKemEncap] at hpos hne1568
      split at hpos
      · rename_i h32
        let pkVec : List.Vector (BitVec 8) 1568 := ⟨gamma interp S g x.pk, hpk_len⟩
        let eVec : List.Vector (BitVec 8) 32 := ⟨gamma interp S g x.entropy, h32⟩
        have hkyb : interp kyberEncapsSymbol
            [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes] =
            some ((realCliHooks.Q.encaps pkVec eVec).1.toList ++
              (realCliHooks.Q.encaps pkVec eVec).2.toList) :=
          hhooks.2.2.2.2.2.1 pkVec eVec
        simp only [h32, ↓reduceIte, node, hkyb, Option.getD_some,
          hooks_encaps_take_length] at hne1568
        exact False.elim (hne1568 rfl)
      · dsimp only [opaqueNode] at hpos; simp at hpos
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    rcases hss_ok x rfl with hkn | hpk_len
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
      exact False.elim (hne32 hg)

theorem nonRandom_assumedInjective_midLen
    {interp : ExternInterpretation}
    (hlaws : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u sh : Bytes)
    (hinj : assumedInjective u = true) (hnot_known : ¬ u.AttackerKnows tr)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (hreal_row : RealRowOK interp S g tr (u, sh, gamma interp S g u))
    (hlen_gt8 : 8 < (gamma interp S g u).length)
    (hlen_lt32 : (gamma interp S g u).length < 32)
    (hlen_mod16 : (gamma interp S g u).length % 16 ≠ 0) :
    ∃ rnd : DY.Random.Random Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 :=
  nonRandom_assumedInjective_of_bounds hlaws hReal S g tr u hinj hnot_known hss32
    hreal_row.1 hreal_row.2.1 hreal_row.2.2
    (fun _ hx hle => by rw [hx] at hlen_gt8; omega)
    (by omega) (by omega) (by omega) (fun ⟨_, hm⟩ => hlen_mod16 hm)

theorem nonRandom_assumedInjective_lt8
    {interp : ExternInterpretation}
    (hlaws : ExternCryptoLawsHold interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u sh : Bytes)
    (hinj : assumedInjective u = true) (hnot_known : ¬ u.AttackerKnows tr)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (htrunc8 : Trunc8RowOK tr (u, sh, gamma interp S g u))
    (hsym_ok : ∀ x : DY.SymEnc.Enc.SubF Bytes,
      u = x.pack → u.AttackerKnows tr ∨
        ((gamma interp S g x.key).length = 32 ∧ 16 ≤ (gamma interp S g x.iv).length))
    (hencap_ok : ∀ x : DY.PQKem.Encap.SubF Bytes,
      u = x.pack → u.AttackerKnows tr ∨ (gamma interp S g x.pk).length = 1568)
    (hss_ok : ∀ x : DY.PQKem.SharedSecret.SubF Bytes,
      u = x.pack → u.AttackerKnows tr ∨ (gamma interp S g x.pk).length = 1568)
    (hlen_pos : 0 < (gamma interp S g u).length)
    (hlen_lt8 : (gamma interp S g u).length < 8) :
    ∃ rnd : DY.Random.Random Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 :=
  nonRandom_assumedInjective_of_bounds hlaws hReal S g tr u hinj hnot_known hss32
    hsym_ok hencap_ok hss_ok
    (fun x hx _ => by
      rcases htrunc8 x hx with hkn | hge8
      · exact hnot_known hkn
      · dsimp only at hge8; omega)
    hlen_pos (by omega) (by omega) (fun ⟨h16, _⟩ => by omega)

/-- Generic `.send` plaintext non-collision given a non-random exclusion oracle on `pt`. -/
theorem not_memoCollisionOn_send_of_rand
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} {pt : HwBytes}
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis evs₁)
    (hlt32 : pt.length < 32)
    (hno_infix : ∀ rEv, .run rEv ∈ evs₁ → ¬ (pt <:+: rEv.coins))
    (hg_pt : g.σ (runTrace r ss).length 32 = pt)
    (hforce_rand : ∀ t₀ ∈ prefixTerms r (runTrace r ss) vis,
      ∀ u sh, (u, sh, pt) ∈ (gamma' interp S g t₀).memo →
      assumedInjective u = true → ¬ u.AttackerKnows (runTrace r ss) →
      gamma interp S g u = pt →
      (∀ x : DY.PQKem.SharedSecret.SubF Bytes,
        u = x.pack → (gamma interp S g x.entropy).length = 32) →
      ∃ rnd : DY.Random.Random Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0) :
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
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    hforce_rand t₀ ht₀ u sh hx₂_memo hx₂_inj hx₂_not_known hgam_u.symm hss32
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero interp S g rnd hsz_ne
  have hb_eq_σ : v = g.σ rnd.timestamp rnd.size := by rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hNe : r.alice ≠ r.bob := hwf.1
  have hrnd := prefixTerms_termRandAt hex ht₀ u sh v rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r).length
  · have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe
      (randAt_of_le_of_lt (runSteps_le ss _) hsetup hrnd)
    have hfresh_eq := hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hfresh_len := hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hge32 := setupRandomsAt_size_ge_32 hNe hsetup_mem
    have hlen_eq : v.length = rnd.size := by rw [hb_eq_σ, hfresh_eq, hfresh_len]
    omega
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 := hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term
      have hlen_eq : v.length = rnd.size := by rw [hb_eq_σ, hlen32]
      omega
    · unfold DY.Libsignal.Composed.Refinement.BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      have hp_eq : gamma interp S g (randTerm rnd.timestamp rnd.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      exact hno_infix rEv hrEv_mem ((by rw [hgam_u, hu_eq_rand, hp_eq] : v = p) ▸ hp_infix)

/-- Generic real-primitive `.send` plaintext non-collision (`8 < pt.length < 32 ∧ pt.length % 16 ≠ 0`). -/
theorem not_memoCollisionOn_send_pt
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} {pt : HwBytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis evs₁)
    (hgt8 : 8 < pt.length) (hlt32 : pt.length < 32) (hmod16 : pt.length % 16 ≠ 0)
    (hno_infix : ∀ rEv, .run rEv ∈ evs₁ → ¬ (pt <:+: rEv.coins))
    (hg_pt : g.σ (runTrace r ss).length 32 = pt) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] :=
  not_memoCollisionOn_send_of_rand hwf hex hlt32 hno_infix hg_pt fun _ ht₀ u sh hmemo hinj hnk hgam hss32 =>
    nonRandom_assumedInjective_midLen hc.1 hReal S g (runTrace r ss) u sh hinj hnk hss32
      (hgam ▸ prefixTerms_realRowOK hwf hex ht₀ (u, sh, pt) hmemo)
      (hgam ▸ hgt8) (hgam ▸ hlt32) (hgam ▸ hmod16)

end BugInjection.Proofs.Binary.NodesCommon
