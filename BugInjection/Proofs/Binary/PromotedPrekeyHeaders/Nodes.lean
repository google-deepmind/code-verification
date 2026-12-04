/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Files
import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Spec.Common443.CompI0Laws
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealClean
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphSendNoCollision
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`PromotedPrekeyHeadersCli` witness `traceKg` under `synthetic-promoted-prekey-headers`. The
companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Step honestSaltsOf plaintextTerms runTrace storedStates)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen NextEventCollidesKeygen
   activeBobBaseKeyKg keygenIkSec keygenLrKyberSeed realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files (pphKgFilesA pphKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
  (dhFlipKeysOk5_newTerms_ev3 dhFlipKeysOk5_proxyRoots_a dhFlipKeysOk5_pts_clean
   dhFlipKeysOk5_sends_clean dhKeysDisjoint_ev3_real extraLeavesDisjoint_ev3_real
   noPostPqSt_tr3Clean shiftTermOk_ct shiftTermOk_ek shiftTermOk_m2 shiftTermOk_newTerms_ev3
   shiftTermOk_proxyRoots_all shiftTermOk_pts_clean shiftTermOk_sends_clean)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
  (ev4Pph ev4PphFast ev4Pph_input_eq_fast not_explains_promoEvents_real p_mut p_mut_idKey_ne_alice
   pphRealPins_of_fits pphTrace_eq pph_setup_eq_skr prefixTerms_memoInjGt7Excl_ev0_ev1_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding setup
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy cliSetupMatchesRealPinned_of_keygen
   keygenCompatLegacy_of_check patchInterpForKeygen_pubBytes patchInterpForKeygen_realPrimsMatch
   realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_start
   specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent explainsKeygen_of_shift preKeyRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (isRecvReadStep not_readCollisionKeygen_of_no_recv_steps shiftPreKeyRep
   shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)

private def dummyEv : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def ev0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyEv
private def ev1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyEv
private def ev2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyEv
private def ev3Kg : RunEvent := match traceKg with | _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv
private def ev4Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv

private theorem traceKg_eq :
    traceKg = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `PromotedPrekeyHeadersCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem pph_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf pphKgFilesA) (filesOf pphKgFilesB) = true := by
  rfl_kernel

private theorem ev0_fast :
    ev0 = {
      party := ev0.party, cmd := ev0.cmd,
      input := ev0InFast, coins := ev0CoinsLit, exit := ev0.exit } := by
  rw [← ev0_input_eq_fast, ← ev0_coins_eq_lit]

private theorem ev1_fast :
    ev1 = {
      party := ev1.party, cmd := ev1.cmd,
      input := ev1.input, coins := ev1.coins, exit := some (0, c1Fast) } := by
  rw [← ev1_exit_eq_fast]

private theorem ev2_fast :
    ev2 = {
      party := ev2.party, cmd := ev2.cmd,
      input := ev2.input, coins := ev2.coins, exit := some (0, c2Fast) } := by
  rw [← ev2_exit_eq_fast]

private theorem ev3_fast :
    ev3 = {
      party := ev3.party, cmd := ev3.cmd,
      input := c2Fast, coins := ev3.coins, exit := ev3.exit } := by
  rw [← ev3_input_eq_fast]

private theorem ev4Pph_fast :
    ev4Pph = {
      party := ev4Pph.party, cmd := ev4Pph.cmd,
      input := ev4PphFast, coins := ev4Pph.coins, exit := ev4Pph.exit } := by
  rw [← ev4Pph_input_eq_fast]

private def ev0FastEv : RunEvent :=
  { party := ev0.party, cmd := ev0.cmd, input := ev0InFast, coins := ev0CoinsLit, exit := ev0.exit }
private def ev1FastEv : RunEvent :=
  { party := ev1.party, cmd := ev1.cmd, input := ev1.input, coins := ev1.coins, exit := some (0, c1Fast) }
private def ev2FastEv : RunEvent :=
  { party := ev2.party, cmd := ev2.cmd, input := ev2.input, coins := ev2.coins, exit := some (0, c2Fast) }
private def ev3FastEv : RunEvent :=
  { party := ev3.party, cmd := ev3.cmd, input := c2Fast, coins := ev3.coins, exit := ev3.exit }
private def ev4PphFastEv : RunEvent :=
  { party := ev4Pph.party, cmd := ev4Pph.cmd, input := ev4PphFast, coins := ev4Pph.coins, exit := ev4Pph.exit }

private theorem pph_events_compat_full_fast :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      [.run ev0FastEv, .run ev1FastEv, .run ev2FastEv, .run ev3FastEv, .run ev4PphFastEv] = true := by
  rfl_kernel

private theorem pph_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4Pph] = true := by
  rw [ev0_fast, ev1_fast, ev2_fast, ev3_fast, ev4Pph_fast]
  exact pph_events_compat_full_fast

private theorem pph_events_compat_2_fast :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg] [.run ev0FastEv, .run ev1FastEv] = true := by
  rfl_kernel

private theorem pph_events_compat_2 :
    checkEventsCompat keygenSetup setup [.run ev0Kg, .run ev1Kg] [.run ev0, .run ev1] = true := by
  rw [ev0_fast, ev1_fast]
  exact pph_events_compat_2_fast

private theorem pph_events_compat_3_fast :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg]
      [.run ev0FastEv, .run ev1FastEv, .run ev2FastEv] = true := by
  rfl_kernel

private theorem pph_events_compat_3 :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg] [.run ev0, .run ev1, .run ev2] = true := by
  rw [ev0_fast, ev1_fast, ev2_fast]
  exact pph_events_compat_3_fast

private theorem ev3Kg_inp_cons : ev3Kg.input = wirePrekeyTag :: ev3Kg.input.tail := by rfl_kernel
private theorem ev4Kg_inp_cons : ev4Kg.input = wirePrekeyTag :: ev4Kg.input.tail := by rfl_kernel

private theorem parse_ev3Kg_isSome : (parsePreKeyWire (wirePrekeyTag :: ev3Kg.input.tail)).isSome = true := by
  rfl_kernel
private theorem parse_ev4Kg_isSome : (parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail)).isSome = true := by
  rfl_kernel

private def p_c2Kg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: ev3Kg.input.tail)).get parse_ev3Kg_isSome
private def p_mutKg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail)).get parse_ev4Kg_isSome

private theorem parse_ev3Kg_cons :
    parsePreKeyWire (wirePrekeyTag :: ev3Kg.input.tail) = some p_c2Kg :=
  (Option.some_get parse_ev3Kg_isSome).symm

private theorem parse_ev4Kg_cons :
    parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail) = some p_mutKg :=
  (Option.some_get parse_ev4Kg_isSome).symm

private theorem p_c2Kg_compat_facts :
    p_c2Kg.baseKey = p_c2.baseKey ∧
    p_c2Kg.kyberCiphertext = p_c2.kyberCiphertext ∧
    p_c2Kg.message = p_c2.message ∧
    p_c2Kg.version = p_c2.version ∧
    p_c2Kg.identityKey = p_c2.identityKey ∧
    p_c2Kg.inner = p_c2.inner ∧
    p_c2Kg.signedPreKeyId = 1#32 ∧
    p_c2Kg.kyberPreKeyId = some 1#32 ∧
    p_c2Kg.preKeyId = none :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel,
   by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

private theorem p_mutKg_idKey_eq :
    p_mutKg.identityKey.take 33 = p_mut.identityKey.take 33 := by
  rfl_kernel

private theorem pph_bobBk_3 :
    checkBobBaseKeyConsistent keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] = true := by
  rfl_kernel

private theorem pph_notAct_3_bool :
    (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] ==
      some (p_c2Kg.baseKey.take 33)) = false := by
  rfl_kernel

private theorem pph_notAct_3 :
    ¬ ActiveBobBaseKeyMatchesKg
        (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg]) p_c2Kg := by
  intro ⟨heq, _⟩
  have h := pph_notAct_3_bool
  rw [heq, beq_self_eq_true] at h
  cases h

private theorem pph_act_4_bool :
    (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] ==
      some (p_mutKg.baseKey.take 33)) = true := by
  rfl_kernel

private theorem p_mutKg_ver : p_mutKg.version = 4 := by rfl_kernel

private theorem pph_act_4 :
    ActiveBobBaseKeyMatchesKg
      (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg]) p_mutKg :=
  ⟨beq_iff_eq.mp pph_act_4_bool, p_mutKg_ver⟩

private theorem ev2Kg_inp_eq : ev2Kg.input = ev2.input := by decide +kernel
private theorem ev2Kg_len32 : ev2Kg.input.length ≠ 32 := by decide +kernel
private theorem ev2Kg_len64 : ev2Kg.input.length ≠ 64 := by decide +kernel

private theorem ss3Clean_clean : ∀ s ∈ ss3Clean 64 64,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ss3Clean_netSafe : StepsNetSafe (ss3Clean 64 64) := by
  intro s hs msg hm
  simp only [ss3Clean, s0Clean, s1Clean, s2Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> cases hm

private theorem ss3Clean_no_recv : ∀ s ∈ ss3Clean 64 64, isRecvReadStep s = false := by
  intro s hs
  simp only [ss3Clean, s0Clean, s1Clean, s2Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

private theorem fitsPins_of_pphRealPins {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    (hp : Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.PphRealPins interp r) :
    FitsPins r :=
  { hwf := hp.hwf, ha := hp.ha, hb := hp.hb, hopk := hp.hopk,
    hregA := hp.hregA, hregB := hp.hregB, hspkId := hp.hspkId, hkpkId := hp.hkpkId,
    hsec0 := hp.hsec0, hsec1 := hp.hsec1, hsec2 := hp.hsec2,
    hsec3 := hp.hsec3, hsec4 := hp.hsec4, hsec5 := hp.hsec5,
    hspkSig := hp.hspkSig, hpqpkPub := hp.hpqpkPub, hpqpkSig := hp.hpqpkSig,
    hkyberSec := hp.hkyberSec,
    hkyberOk := Symbolic.BugInjection.Proofs.Common443.CompI0Laws.compI0_kyberCorrectOn r
      Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.setup.kyberCts }

private theorem not_memoCollisionOn_ev2_pph
    {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {g : DY.Libsignal.Composed.Refinement.Ghost}
    {ss : List Step} {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    (hf : Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned setup
      (interp, DY.Libsignal.Composed.Refinement.Cli.realCliHooks) r)
    (hex : DY.Libsignal.Composed.Refinement.Explains interp r S g ss vis [.run ev0, .run ev1])
    (hσ : g.σ (runTrace r ss).length 32 = ev2.input) :
    ¬ DY.Libsignal.Composed.Refinement.MemoCollisionOn interp r S g
        (fun u => u.AttackerKnows (runTrace r ss)) (runTrace r ss) vis
        [DY.Libsignal.Composed.Refinement.randTerm (runTrace r ss).length 32]
        [DY.Libsignal.Composed.Refinement.randTerm (runTrace r ss).length 32] := by
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  have hwf := hf.1.1.1
  set tr := runTrace r ss
  have hrand : DY.Libsignal.Composed.Refinement.gamma' interp S g
        (DY.Libsignal.Composed.Refinement.randTerm tr.length 32) =
      { bytes := g.σ tr.length 32,
        shape := DY.Libsignal.Composed.Refinement.randTerm tr.length 32,
        memo := [(DY.Libsignal.Composed.Refinement.randTerm tr.length 32,
                  DY.Libsignal.Composed.Refinement.randTerm tr.length 32,
                  g.σ tr.length 32)] } :=
    Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.gamma'_randTerm interp S g tr.length 32
      (by decide)
  rintro ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₁
  subst hx₁
  have hx₁_pts : DY.Libsignal.Composed.Refinement.randTerm tr.length 32 ∈
      plaintextTerms vis ++ [DY.Libsignal.Composed.Refinement.randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hnot_pts₂, hinj₂, _⟩ := hpts₁ hx₁_pts
  have hnot_vis₂ : x₂.1 ∉ plaintextTerms vis :=
    fun hm => hnot_pts₂ (List.mem_append_left _ hm)
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    have hgt : 7 < x₂.2.2.length :=
      prefixTerms_memoInjGt7Excl_ev0_ev1_real hc hReal hwf hex t ht_mem x₂ hx₂_mem hinj₂ hnot_vis₂
    have hlen6 : x₂.2.2.length = 6 := by
      rw [← hbytes_eq, hσ, ev2_input_len]
    omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₂_new
    subst hx₂_new
    exact hsh_ne rfl

/-! ## `spec_half_keygen` -/

/-- `PromotedPrekeyHeadersCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf pphKgFilesA) (filesOf pphKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf pphKgFilesA) (filesOf pphKgFilesB) elf)
      traceKg := by
  have hcompat0 := keygenCompatLegacy_of_check pph_compat
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation via `ForwardProj` + `not_explains_promoEvents_real`
    intro interp r hfit g ss vis hex
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ hcompat0
    refine not_explainsKeygen_of_legacy hc hreal hcompat
      (by rw [traceKg_eq, pphTrace_eq]; exact pph_events_compat_full)
      (fun _ _ _ _ _ _ hfit0 _ hex0 => not_explains_promoEvents_real hfit0 hex0)
      g ss vis hex
  · -- `NoCollisionFromKg` across all 5 calls
    intro interp r hfit
    obtain ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ hcompat0
    have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    have hp0 := fitsPins_of_pphRealPins (pphRealPins_of_fits hfit0)
    have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
    have hc0 := hfit0.1.2.1
    have hReal0 := hfit0.1.2.2
    rw [traceKg_eq]
    -- Call 0 (`ev0Kg`, `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Call 1 (`ev1Kg`, `.send` `"first"`, 5B, zero prior send/recv)
    refine noCollisionFromKg_run (fun g ss vis hex =>
      not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
        (evs₁Kg := [.run ev0Kg]) (ev := ev1Kg) (by decide) rfl (by decide) hex) ?_
    -- Call 2 (`ev2Kg`, `.send` `"second"`, 6B)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat pph_events_compat_2
      rfl ev2Kg_len32 ev2Kg_len64
      (fun interp' r0 S g0 ss0 vis0 hfit' _ hex0 hσ =>
        not_memoCollisionOn_ev2_pph hfit' hex0 (hσ.trans ev2Kg_inp_eq)) ?_
    -- Call 3 (`ev3Kg`, fresh PreKey `c2`, `bobStart`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hPub := hex.1
      obtain ⟨M3, hp_proj3⟩ := explainsKeygen_to_legacy hc hreal hcompat pph_events_compat_3 hex
      let g0_3 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.projGhost
        { interp := interp, ks := keygenSetup, w := setup, gN := g, M := M3 }
      have hex0_3 := hp_proj3.hExp0
      obtain ⟨hexClean3, hrep0_3⟩ := explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3
      obtain ⟨hr3, _, hsalts3, hsalts3_ok, hpref0_3, hprefN_3⟩ :=
        shift_context_of_explains hcompat ss3Clean_clean ss3Clean_netSafe hexClean3
      have hexKg3 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat pph_events_compat_3
        pph_bobBk_3 ss3Clean_netSafe hexClean3
      have hNoRead3 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
        (ks := keygenSetup) (S := realOpaqueSem interp)
        (g := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
          keygenSetup 22 12 (gClean g0_3))
        (L₀ := 22) (Δ := 12) (evsKg := [.run ev0Kg, .run ev1Kg, .run ev2Kg]) ss3Clean_no_recv
      have hfacts2 := p_c2Kg_compat_facts
      have hrepKg3 :
          shiftPreKeyRep 22 12 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ ∈
            DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp keygenSetup
              (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean g0_3))
              (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
                ((ss3Clean 64 64).map
                  (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12)))
              (wirePrekeyTag :: ev3Kg.input.tail) :=
        preKeyRep_mem_of_shift hc hcompat hexClean3.1 hr3
          shiftTermOk_ek.2.2.1 shiftTermOk_ct.2.2.1 shiftTermOk_m2.2.2.1
          (fun m hm => by
            rw [parse_m2Clean] at hm; injection hm with hm; subst hm
            exact macLenOk_computeMac _ _ _ _)
          (fun p0 hp0 _ => by
            have heq : p0 = p_c2 := Option.some.inj (hp0.symm.trans parsePreKeyWire_ev3)
            subst heq
            exact ⟨p_c2Kg, parse_ev3Kg_cons, hfacts2.1, hfacts2.2.1, hfacts2.2.2.1,
              hfacts2.2.2.2.1, hfacts2.2.2.2.2.1, hfacts2.2.2.2.2.2.1,
              hfacts2.2.2.2.2.2.2.1, hfacts2.2.2.2.2.2.2.2.1,
              Or.inl ⟨hfacts2.2.2.2.2.2.2.2.2, by decide⟩⟩)
          hrep0_3
      have hNoBob3 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd hc hreal hPub hcompat
        hexClean3.1 hpref0_3 hprefN_3 hr3
        (fun i hi => by rw [runTrace_ss3Clean hp0]; exact noPostPqSt_tr3Clean i hi)
        hfacts2.2.2.2.2.2.2.2.1 (Or.inl ⟨hfacts2.2.2.2.2.2.2.2.2, by decide⟩)
        (congrArg (List.take 33) hfacts2.1) hfacts2.2.1 hfacts2.2.2.2.2.2.1
        hsalts3_ok (parse_m2Clean 64 64) (macLenOk_computeMac _ _ _ _)
        (by
          rw [honestSaltsOf_ss3Clean hp0]
          exact shiftTermOk_newTerms_ev3 hp0)
        (by
          rw [honestSaltsOf_ss3Clean hp0]
          exact dhFlipKeysOk5_newTerms_ev3 hp0)
        (by rw [sendTerms_vis3Clean]; exact shiftTermOk_sends_clean)
        (by rw [sendTerms_vis3Clean]; exact dhFlipKeysOk5_sends_clean)
        (fun ls hls => by
          rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr3Clean_eq] at hls
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
          exact shiftTermOk_proxyRoots_all
            (by rcases hls with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))))
        (fun ls hls => by
          rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr3Clean_eq] at hls
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
          exact dhFlipKeysOk5_proxyRoots_a hls)
        (by rw [plaintextTerms_vis3Clean]; exact shiftTermOk_pts_clean)
        (by rw [plaintextTerms_vis3Clean]; exact dhFlipKeysOk5_pts_clean)
        (not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hex0_3.1)
        (by
          rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0]
          exact extraLeavesDisjoint_ev3_real hc0 hReal0 hSpqr0 hp0 hex0_3.1)
        (by
          rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0]
          exact dhKeysDisjoint_ev3_real hc0 hReal0 hSpqr0 hp0 hex0_3.1)
      rw [← hsalts3] at hNoBob3
      exact not_nextEventCollidesKeygen_prekey_start rfl ev3Kg_inp_cons (by decide)
        parse_ev3Kg_cons pph_notAct_3 hexKg3 hNoRead3 hrepKg3 hNoBob3
    -- Call 4 (`ev4Kg`, forged outer `identityKey` on promoted PreKey `p_mutKg`)
    refine noCollisionFromKg_run (fun g ss vis _ => ?_) noCollisionFromKg_nil
    · intro hcol
      unfold NextEventCollidesKeygen at hcol
      have hcmd4 : ev4Kg.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
      rw [hcmd4, ev4Kg_inp_cons] at hcol
      rcases hcol.2 with ⟨htag, _⟩ | ⟨p, hp_parse, hcases⟩
      · exact absurd htag (by decide)
      · have hp_eq : p = p_mutKg := Option.some.inj (hp_parse.symm.trans parse_ev4Kg_cons)
        subst hp_eq
        rcases hcases with ⟨_, _, hid_eq, _⟩ | ⟨hNotAct, _⟩
        · have hikA_eq : keygenIkSec keygenSetup.coinsA = setup.aliceId :=
            hcompat.2.2.2.2.2.2.2.2.1
          have hikA_pub :
              DY.Libsignal.Composed.Refinement.pubBytes interp (keygenIkSec keygenSetup.coinsA) =
                Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast setup.aliceId := by
            rw [hikA_eq,
              ← patchInterpForKeygen_pubBytes (w := setup)
                  (seedB := keygenLrKyberSeed keygenSetup.coinsB)]
            exact interp_x25519Pub_real
              (patchInterpForKeygen_realPrimsMatch (w := setup)
                (seedB := keygenLrKyberSeed keygenSetup.coinsB) hreal)
              (by decide)
          rw [p_mutKg_idKey_eq, hikA_pub] at hid_eq
          exact p_mut_idKey_ne_alice hid_eq
        · exact hNotAct pph_act_4

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Nodes
