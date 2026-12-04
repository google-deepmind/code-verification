/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Actions.Network
import DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import Symbolic.Proofs.Tests.CliNonvacuity.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Clean 2-Step & 5-Step Real-Primitive `Explains` on `(setup_seed = 23209, rng_seed = 41)`

Proves `xClean_mem_23209_real`, `explains_clean2_23209_real` (on `[.run evInit, .run evSend]`), and
`explains_clean5_23209_real` (on `[.run evInit, .run evSend, .run (evRecv sentWireBytes),
.env (.leak "alice" cksA1_23209), .env (.leak "alice" spqrA1_23209)]`) under
`CliSetupMatchesRealPinnedSpec`, `RealPrimsMatch`, and `RealSpqrSemantics`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real

unseal DY.Bytes
attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.TripleRatchet (messageVersion trHonestWireMsg)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds EnvMatches Explains Ghost GhostAndSemMatchSetup GhostWF MatchesEvents
   MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OutputsMatch ProtocolSetup RunMatches StepsWF
   VisEntry aliceDraws aliceVis ecKey exposures gamma getMessageSentAt_attackerKnows
   kyberCoinEntries kyberKey lastSent newRandoms parsePreKeyWire preKeyRepresentationsOn preKeyWire
   pubBytes randTerm received rngEntry secretBytes setupPublic setupTrace stepView)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend rngMsg39)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0Fast cliCoins0_eq_fast)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (cert_gClean_lens gClean23209 gClean23209_σ_length gamma_gClean23209_enc1 gamma_gClean23209_o1
   gamma_gClean23209_pks gamma_gClean23209_rands ghostAndSemMatchSetup_gClean23209 isVer4Wire_trWireMsg
   leakVis3 leakVis4 m3Leak m3Leak_props m4Leak m4Leak_props pqAddrFast_eq ssClean5 t8Clean t9Clean
   visClean5)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec acceptMsg40_eq_c1PtFast c1PtFast cert_cB_eq_mlkemSeed0
   cert_pSent23209_props cksA1_23209 ekAPub_23209 hbSetup ikAPub_23209 mac1_23209 pSent23209
   parse_sentWireBytes ptB_eq_c1PtFast pubBytes_of_realPrimsMatch_spec rngDhsFast rngEkFast
   spkBPub_23209 spqrA1_23209 wire1_23209)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (exposures_t4_t5 exposures_t5_t6Clean forall₂_append getMessageSentAt_le lastSent_t5_t6Clean
   m1Clean m1Clean_props modelRunWF_iff_r0 newRandoms_t4_t5 newRandoms_t5_t6Clean r0
   setupTrace_eq_t4 spqrHeaded_computeMac t6Clean visClean2 vis_m1Clean xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (bobDoneBaseKeys_t6Clean m2Clean m2Clean_next m2Clean_ok m2Clean_preCond ssClean3 t7Clean
   visClean3 vis_m2Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (encMsg1Pure encSig1Pure o1Pure pqMsg1Pure stA0Pure stA1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (at?_append_other_eq at?_append_same_eq at?_nil_eq if_neg' if_pos' length_append_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (getMessageSentAt_eq_at?)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of m0_next_false m0_ok_false modelRunWF_msPrefix2 setupTrace_false_eq visEncStep visStep
   vis_m0_false)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (bh1 dhsA t4 t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encSig parse_encMsg)
open Symbolic.Swarm.CREF
  (b1_EvE b1_NetE b1_RndE b1_StE b1_setupPublic_5 b1_setupPublic_6 b1_setupPublic_7
   b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4)

/-! ## 1. `GhostWF`, `ModelRunWF`, and `xClean_mem_23209_real` -/

theorem ghostWF_clean5 : GhostWF gClean23209 (visClean5 64) := by
  refine ⟨?_, fun t => by
    unfold gClean23209; dsimp only
    by_cases h : Clean5Trace23209Real.isVer4Wire t
    · rw [if_pos' h]; exact Or.inr pqAddrFast_eq.symm
    · rw [if_neg' h]; exact Or.inl rfl, ?_⟩
  · intro v hv hvk ts n _ hmem
    have hts : ts = 22 ∨ ts = 23 ∨ ts = 24 ∨ ts = 32 ∨ ts = 38 := by
      unfold visClean5 visClean3 visClean2 at hv
      rcases List.mem_append.mp hv with hv3 | hvlk
      · rcases List.mem_append.mp hv3 with hv2 | hvb
        · rcases List.mem_append.mp hv2 with hv0 | hv1
          · rw [vis_m0_false] at hv0; unfold visStep at hv0
            rw [exposures_t4_t5, List.append_nil] at hv0
            dsimp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis] at hv0
            have hnr0 : (newRandoms t4 t5).map (·.1) =
                [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by rw [newRandoms_t4_t5]; rfl
            rw [hnr0] at hv0
            dsimp only [aliceDraws, kyberCoinEntries, List.drop, List.take,
              List.cons_append, List.nil_append] at hv0
            simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv0
            rcases hv0 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩
            · cases hvk
            · simp only [rngEntry, List.mem_singleton] at hmem
              exact Or.inl (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1
            · simp only [List.mem_singleton] at hmem
              exact Or.inr (Or.inl (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1)
            · simp only [rngEntry, List.mem_singleton] at hmem
              exact Or.inr (Or.inr (Or.inl (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1))
          · rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
                exposures_t5_t6Clean, List.append_nil] at hv1
            rcases List.mem_append.mp hv1 with hdr | hsnd
            · unfold DY.Libsignal.Composed.Refinement.encDraws at hdr
              simp [rngEntry] at hdr
              rcases hdr with rfl | rfl
              · cases hvk
              · simp only [List.mem_singleton] at hmem
                exact Or.inr (Or.inr (Or.inr (Or.inl
                  (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1)))
            · simp only [List.mem_singleton] at hsnd; subst hsnd; cases hvk
        · rw [vis_m2Clean] at hvb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
          rcases hvb with rfl | rfl | rfl
          · cases hvk
          · simp only [rngEntry, List.mem_singleton] at hmem
            exact Or.inr (Or.inr (Or.inr (Or.inr
              (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1)))
          · cases hvk
      · simp only [leakVis3, leakVis4, List.mem_cons, List.not_mem_nil, or_false] at hvlk
        rcases hvlk with rfl | rfl <;> cases hvk
    exact gClean23209_σ_length (by omega)
  · intro v hv hvk
    have hv_eq : v = ⟨.send, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeySend, none⟩ := by
      unfold visClean5 visClean3 visClean2 at hv
      rcases List.mem_append.mp hv with hv3 | hvlk
      · rcases List.mem_append.mp hv3 with hv2 | hvb
        · rcases List.mem_append.mp hv2 with hv0 | hv1
          · rw [vis_m0_false] at hv0; unfold visStep at hv0
            rw [exposures_t4_t5, List.append_nil] at hv0
            dsimp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis] at hv0
            have hnr0 : (newRandoms t4 t5).map (·.1) =
                [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by rw [newRandoms_t4_t5]; rfl
            rw [hnr0] at hv0
            dsimp only [aliceDraws, kyberCoinEntries, List.drop, List.take,
              List.cons_append, List.nil_append] at hv0
            simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv0
            rcases hv0 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hvk
          · rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
                exposures_t5_t6Clean, List.append_nil] at hv1
            rcases List.mem_append.mp hv1 with hdr | hsnd
            · unfold DY.Libsignal.Composed.Refinement.encDraws at hdr
              simp [rngEntry] at hdr
              rcases hdr with rfl | rfl <;> cases hvk
            · exact List.mem_singleton.mp hsnd
        · rw [vis_m2Clean] at hvb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
          rcases hvb with rfl | rfl | rfl <;> cases hvk
      · simp only [leakVis3, leakVis4, List.mem_cons, List.not_mem_nil, or_false] at hvlk
        rcases hvlk with rfl | rfl <;> cases hvk
    subst hv_eq
    refine ⟨fun _ _ _ msg pm hterms hpm => ?_, fun hwh => nomatch hwh⟩
    simp only [List.cons.injEq, and_true] at hterms
    rcases hterms with ⟨_, _, rfl⟩
    unfold encMsg1Pure at hpm
    rw [parse_encMsg] at hpm; injection hpm with hpm; subst hpm
    dsimp only [gClean23209, encSig, trHonestWireMsg]
    rw [isVer4Wire_trWireMsg messageVersion, show (messageVersion == 4) = true from rfl]
    exact pqAddrFast_eq.symm

theorem ghostWF_clean2 : GhostWF gClean23209 (visClean2 64) := by
  have hw := ghostWF_clean5
  have hsub : ∀ v ∈ visClean2 64, v ∈ visClean5 64 := by
    intro v hv; exact List.mem_append_left _ (List.mem_append_left _ hv)
  exact ⟨fun v hv => hw.1 v (hsub v hv), hw.2.1, fun v hv => hw.2.2 v (hsub v hv)⟩

theorem modelRunWF_clean5 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    ModelRunWF r (ssClean5 64) := by
  rw [modelRunWF_iff_r0 ha hb hopk]
  obtain ⟨hiscur0, hdom0, ⟨hm0_ok, hm0_loc, _⟩, _⟩ := modelRunWF_msPrefix2 false
  refine ⟨hiscur0, hdom0, ?_, ?_⟩
  · dsimp only [ssClean5, ssClean3, List.cons_append, List.nil_append, StepsWF]
    refine ⟨hm0_ok, hm0_loc, ?_⟩
    rw [show setupTrace r0 = t4 from setupTrace_false_eq, m0_next_false]
    refine ⟨(m1Clean_props 64).1,
      ⟨Or.inr (Or.inr rfl),
       Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [t5_length])⟩,
      ?_⟩
    rw [(m1Clean_props 64).2.2.1]
    refine ⟨m2Clean_preCond 64, trivial, ?_⟩
    rw [m2Clean_next]
    refine ⟨(m3Leak_props 64).1, (m3Leak_props 64).2.1, ?_⟩
    rw [(m3Leak_props 64).2.2.2.1]
    exact ⟨(m4Leak_props 64).1, (m4Leak_props 64).2.1, trivial⟩
  · intro i j si sj p k b hij hmi hmj hli _ hlj
    rcases i with _ | _ | _ | _ | _ | i
    · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi; cases hli
    · rcases j with _ | _ | _ | _ | _ | j <;> try omega
      · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmj
        subst hmj; cases hlj
      · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmj
        subst hmj; cases hlj
      · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmj
        subst hmj; cases hlj
      · simp [ssClean5, ssClean3] at hmj
    · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi; cases hli
    · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi; cases hli
    · simp only [ssClean5, ssClean3, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi; cases hli
    · simp [ssClean5, ssClean3] at hmi

private theorem modelRunWF_clean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    ModelRunWF r (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.ssClean2 64) :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.modelRunWF_clean2
    ha hb hopk 64 (Or.inr (Or.inr rfl))

private def initCoinsPieces23209Bool : Bool :=
  let pcs := [rngEkFast] ++
    ((List.range 32).map fun j => (cliCoins0Fast.drop (32 + 4 * j)).take 4) ++
    [rngDhsFast]
  pcs.all (· != []) &&
  (pcs.flatten == cliCoins0Fast) &&
  ((List.range 32).all fun j =>
    let p := (cliCoins0Fast.drop (32 + 4 * j)).take 4
    (p.length == 4) && (p.head? == compKyberE0[j]?))

private theorem initCoinsPieces_23209_spec : initCoinsPieces23209Bool = true := by
  rfl_kernel

private theorem setupTr4_net_at_23209 (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i : Option DY.Network.ExecEntryT) =
    if i = 21 then some (b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))
    else if i = 20 then some (b1_NetE (DY.PQKem.kemPk (randTerm 16 64)))
    else if i = 15 then some (b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))))
    else if i = 14 then some (b1_NetE (DY.DiffieHellman.dhPk (randTerm 10 32)))
    else if i = 8 then some (b1_NetE (DY.Signature.vk (randTerm 5 32)))
    else if i = 7 then some (b1_NetE (DY.DiffieHellman.dhPk (randTerm 5 32)))
    else if i = 3 then some (b1_NetE (DY.Signature.vk (randTerm 0 32)))
    else if i = 2 then some (b1_NetE (DY.DiffieHellman.dhPk (randTerm 0 32)))
    else none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.Network.ExecEntryT) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  rw [at?_nil_eq]
  simp only [length_append_eq]
  have hnil : (DY.Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hnil]

private theorem cert_ev0_nextBundleIds_beq :
    (DY.Libsignal.Composed.Refinement.bundlePreKeyIds
      Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast ==
      ((none, 7#32, 9#32) : BundlePreKeyIds)) = true := by
  rfl_kernel

private theorem ev0_nextBundleIds_23209 :
    DY.Libsignal.Composed.Refinement.nextBundleIds none evInit =
      some ((none, 7#32, 9#32) : BundlePreKeyIds) := by
  unfold DY.Libsignal.Composed.Refinement.nextBundleIds evInit
  dsimp only
  rw [bunBytes_eq]
  exact congrArg some (beq_iff_eq.mp cert_ev0_nextBundleIds_beq)

private def certBundle23209Bool : Bool :=
  let b := Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast
  (b.length == DY.Libsignal.PQXDH.Refinement.preKeyBundleByteLength) &&
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub b == ecKey spkBPub_23209) &&
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig b == hbSetup.spkSig) &&
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub b == kyberKey hbSetup.kyberPk) &&
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig b == hbSetup.kyberPkSig) &&
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b == some 0#8)

private theorem cert_bundle_23209_ok : certBundle23209Bool = true := by
  rfl_kernel

private theorem hbSetup_regIdA_eq : hbSetup.regIdA = 1111#32 := rfl

private theorem cert_preKeyWire_23209_ok :
    (sentWireFast == preKeyWire none 7#32 9#32 1111#32
      (ecKey ikAPub_23209) ekAPub_23209 compKyberCt0 pSent23209.message) = true := by
  rfl_kernel

private theorem cert_xClean_aux_23209 :
    ((0x05#8 :: ekAPub_23209).take 33 == ecKey ekAPub_23209) &&
    ((0x05#8 :: ikAPub_23209).take 33 == ecKey ikAPub_23209) &&
    (mac1_23209.length == 8) = true := by
  rfl_kernel

private theorem runWrapped_evSend :
    DY.Libsignal.Composed.Refinement.runWrapped evSend = true := by
  unfold DY.Libsignal.Composed.Refinement.runWrapped evSend
  dsimp only
  rw [sentWireBytes_eq]
  rfl_kernel

private theorem rngMsg39_ne_nil : rngMsg39 ≠ [] := by
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  intro he; rw [he] at hl; simp at hl

theorem pubBytes_aliceId_23209 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    pubBytes interp hbSetup.aliceId = ikAPub_23209 := by
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rw [pubBytes_of_realPrimsMatch_spec hReal hl.1.1.1.1.1.1.1]
  have hbeq : (CryptoGames.RFC7748.x25519Pubkey
      (DY.Libsignal.Composed.Refinement.clamp hbSetup.aliceId) == ikAPub_23209) = true := by
    rfl_kernel
  exact beq_iff_eq.mp hbeq

theorem xClean_mem_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    xClean 64 ∈ preKeyRepresentationsOn interp r S gClean23209 (t6Clean 64) sentWireBytes := by
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  obtain ⟨_, _, _, hek0, hpk24, _⟩ := gamma_gClean23209_pks S hReal
  obtain ⟨hct0, _, _, _⟩ := gamma_gClean23209_o1 hc hReal hkpk
  obtain ⟨_, _, hpqMsg1, _, _, _, _, hct1, hwire1, hmac1, henc1⟩ :=
    gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  have haux := cert_xClean_aux_23209
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨htake_ek, htake_ik⟩, hm8⟩
  have hs25 := Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.t5_sent_25_26.1
  have hs26 := Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.t5_sent_25_26.2
  have hle56 : t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
  have hkek : o1Pure.ek.AttackerKnows (t6Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 hs25)
  have hkct : o1Pure.ct.AttackerKnows (t6Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 hs26)
  have hkmsg : (encMsg1Pure 64).AttackerKnows (t6Clean 64) := by
    have hls := lastSent_t5_t6Clean 64
    unfold lastSent at hls
    split at hls
    · exact getMessageSentAt_attackerKnows hls
    · cases hls
  have hp : parsePreKeyWire sentWireBytes = some pSent23209 := parse_sentWireBytes
  have hp_props := cert_pSent23209_props
  rcases hp_props with
    ⟨hp_ver, hp_opk, hp_spkId, hp_kpkId, hp_kybCt, hp_ikA, hp_bk, hp_srk, hp_cnt, _,
     hp_ct, hp_pq, hp_msg, _⟩
  have hspkId : r.spkId = hbSetup.spkId := hf.1.1.2.2.2.2.1
  have hkpkId : r.kpkId = hbSetup.kpkId := hf.1.1.2.2.2.2.2.1
  have hs0 : secretBytes r 0 = hbSetup.aliceId := hf.1.1.2.2.2.2.2.2.1
  have hpubA := pubBytes_aliceId_23209 hReal
  refine ⟨hkek, hkct, hkmsg,
    ⟨pSent23209, hp, ?_, ?_, ?_, hp_ver, ?_, ?_, ?_, ⟨false, pSent23209, hp, hp_opk⟩⟩,
    ⟨pSent23209, hp, ⟨(encSig1Pure 64).2, parse_encMsg _ _ _ _, ?_, ?_,
      spqrHeaded_computeMac _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · dsimp only [xClean]; rw [hek0, hp_bk]; exact htake_ek
  · dsimp only [xClean]; rw [hct0, hp_kybCt]; rfl
  · dsimp only [xClean]; rw [henc1, hp_msg]
  · rw [hspkId, hp_spkId]; rfl
  · rw [hkpkId, hp_kpkId]; rfl
  · unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
    rw [hs0, hpubA, hp_ikA]; exact htake_ik
  · rw [hwire1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.take_left]
  · rw [hmac1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.drop_left]
  · rw [hct1, hp_ct]
  · dsimp only [encSig1Pure, encSig, stA0Pure, aliceSt]
    rw [hpk24, hp_srk]
  · dsimp only [encSig1Pure, encSig]
    change gamma interp S gClean23209 (pqMsg1Pure 64) = _
    rw [hpqMsg1, hp_pq]
  · change (0 : UInt32).toNat = pSent23209.inner.counter.toNat
    rw [hp_cnt]; rfl
  · change (4 : UInt8).toNat = pSent23209.version
    rw [hp_ver]; rfl

/-! ## 2. Clean 2-Step & 5-Step `Explains` -/

private theorem runMatches_clean0_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgc : GhostAndSemMatchSetup interp r S gClean23209) :
    RunMatches interp r S gClean23209 (setupTrace r) (m0Of false) evInit
      (stepView (m0Of false) t4 false) none := by
  have hwf := hf.1.1.1
  have hReal := hf.1.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  obtain ⟨_, _, hpk10, _, _, _⟩ := gamma_gClean23209_pks S hReal
  have hst_eq := setupTrace_eq_t4 ha hb hopk
  have ht4_b1 : t4 = b1_setupTr4 "alice" "bob" :=
    setupTrace_false_eq.symm.trans
      (Symbolic.Swarm.CREF.b1_setupTrace_eq r0 (by show "alice" ≠ "bob"; decide))
  have hrec_eq : received t4 [14, 15, 20, 21] =
      [dhPk (tRnd 10 32), setupPublic r 5, setupPublic r 6, setupPublic r 7] := by
    rw [ht4_b1, b1_setupPublic_5 r hwf.1, b1_setupPublic_6 r hwf.1, b1_setupPublic_7 r hwf.1]
    simp only [received, List.filterMap_cons, List.filterMap_nil, getMessageSentAt_eq_at?,
      setupTr4_net_at_23209, b1_NetE, tRnd, randTerm]
    rfl
  let inp0 : VisEntry :=
    ⟨.recv, [dhPk (tRnd 10 32), setupPublic r 5, setupPublic r 6, setupPublic r 7], .bundle, none⟩
  let done0 := DY.Libsignal.Composed.Refinement.eventIdx
    DY.Libsignal.Composed.Refinement.isAliceDone t4 t5
  let drs0 : List VisEntry :=
    [rngEntry (randTerm 22 32)] ++ kyberCoinEntries (randTerm 23 32) ++
      [{ rngEntry dhsA with anchor := done0 }]
  have hvis0 : stepView (m0Of false) t4 false = inp0 :: (drs0 ++ []) := by
    rw [vis_m0_false, List.append_nil]; unfold visStep; rw [exposures_t4_t5, List.append_nil]
    simp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis, bh1, Option.toList, List.append_nil]
    have hnr0 : (newRandoms t4 t5).map (·.1) =
        [randTerm 22 32, randTerm 23 32, dhsA] := by rw [newRandoms_t4_t5]; rfl
    rw [hrec_eq, hnr0]; rfl
  refine ⟨rfl, rfl, trivial, hb.symm, by rw [hst_eq]; exact m0_ok_false, ⟨[], rfl⟩,
    by rw [hst_eq, vis_m0_false (DY.Libsignal.Composed.Refinement.runWrapped evInit), vis_m0_false false],
    inp0, drs0, [], hvis0, ?_, ?_, rfl, trivial, fun _ _ => trivial⟩
  · have hg5 : gamma interp S gClean23209 (setupPublic r 5) = hbSetup.spkSig :=
      (hgc.2.1 r.spkSigTerm (by simp)).trans hf.1.1.2.2.2.2.2.2.2.2.2.1
    have hg6 : gamma interp S gClean23209 (setupPublic r 6) = hbSetup.kyberPk :=
      (hgc.2.1 r.pqpkPubTerm (by simp)).trans hf.1.1.2.2.2.2.2.2.2.2.2.2.1
    have hg7 : gamma interp S gClean23209 (setupPublic r 7) = hbSetup.kyberPkSig :=
      (hgc.2.1 r.pqpkSigTerm (by simp)).trans hf.1.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hbok := cert_bundle_23209_ok
    unfold certBundle23209Bool at hbok
    simp only [Bool.and_eq_true, beq_iff_eq] at hbok
    rcases hbok with ⟨⟨⟨⟨⟨hb_len, hb_spk⟩, hb_ss⟩, hb_kk⟩, hb_ks⟩, hb_opk⟩
    dsimp only [evInit, inp0]
    rw [bunBytes_eq]
    refine ⟨rfl, ⟨hb_len, ?_, ?_, ?_, ?_⟩, hb_opk⟩
    · rw [hpk10]; exact hb_spk
    · rw [hg5]; exact hb_ss
    · rw [hg6]; exact hb_kk
    · rw [hg7]; exact hb_ks
  · let pcs := [rngEkFast] ++
      ((List.range 32).map fun j => (cliCoins0Fast.drop (32 + 4 * j)).take 4) ++
      [rngDhsFast]
    have hspec := initCoinsPieces_23209_spec
    unfold initCoinsPieces23209Bool at hspec
    simp only [Bool.and_eq_true, beq_iff_eq] at hspec
    rcases hspec with ⟨⟨hspec1, hspec2⟩, hspec3⟩
    refine ⟨pcs,
      fun p hp => bne_iff_ne.mp (List.all_eq_true.mp hspec1 p hp),
      by dsimp only [evInit]; rw [cliCoins0_eq_fast, hspec2], ?_⟩
    dsimp only [pcs, drs0]
    refine forall₂_append (forall₂_append ?_ ?_) ?_
    · refine .cons ⟨rfl, ?_⟩ .nil
      dsimp only [rngEntry, List.map]
      rw [gamma_randTerm_nz interp S gClean23209 (by decide)]; rfl
    · have hr23 : gamma interp S gClean23209 (randTerm 23 32) = compKyberE0 := by
        rw [gamma_randTerm_nz interp S gClean23209 (by decide)]; rfl
      have hl := cert_gClean_lens
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
      unfold kyberCoinEntries
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j hj
      have hok := List.all_eq_true.mp hspec3 j hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨rfl, hok.1, randTerm 23 32, rfl, by rw [hr23]; exact hl.1.1.1.2, by rw [hr23]; exact hok.2⟩
    · refine .cons ⟨rfl, ?_⟩ .nil
      change [gamma interp S gClean23209 (randTerm 24 32)] = [rngDhsFast]
      rw [gamma_randTerm_nz interp S gClean23209 (by decide)]; rfl

private theorem runMatches_clean1_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    RunMatches interp r S gClean23209 ((m0Of false).next (setupTrace r)) (m1Clean 64) evSend
      (stepView (m1Clean 64) t5 true) (some (none, 7#32, 9#32)) := by
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  obtain ⟨_, _, _, _, _, _, _, h31, h32, _⟩ := gamma_gClean23209_rands interp S
  obtain ⟨_, _, _, hek0, _, _⟩ := gamma_gClean23209_pks S hReal
  obtain ⟨hct0, _, _, _⟩ := gamma_gClean23209_o1 hc hReal hkpk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, henc1⟩ := gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  have htr1 : (m0Of false).next (setupTrace r) = t5 := by
    rw [setupTrace_eq_t4 ha hb hopk, m0_next_false]
  have hw1 : DY.Libsignal.Composed.Refinement.runWrapped evSend = true := runWrapped_evSend
  let inp1 : VisEntry := ⟨.pt, [tRnd 31 32], .single, none⟩
  let drs1 : List VisEntry := [rngEntry (randTerm 32 64)]
  let out1 : VisEntry := ⟨.send, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeySend, none⟩
  have hvis1 : stepView (m1Clean 64) t5 true = inp1 :: (drs1 ++ [out1]) := by
    rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
        exposures_t5_t6Clean, List.append_nil]
    unfold DY.Libsignal.Composed.Refinement.encDraws
    simp [inp1, drs1, out1, tRnd, randTerm]
  refine ⟨rfl, rfl, trivial, trivial, by rw [htr1]; exact (m1Clean_props 64).2.1,
    ⟨sentWireBytes, rfl⟩, by rw [htr1, hw1], inp1, drs1, [out1], hvis1,
    ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨rfl, ?_⟩
    dsimp only [inp1, List.map, evSend]
    rw [ptB_eq_c1PtFast]
    exact congrArg (· :: []) h31
  · have hc_eq : evSend.coins = mlkemSeed0 := cert_cB_eq_mlkemSeed0
    have hm_ne : mlkemSeed0 ≠ [] := by
      have hl := cert_gClean_lens
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
      intro he; rw [he] at hl; simp at hl
    refine ⟨[mlkemSeed0], fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hm_ne,
      by rw [hc_eq, List.flatten_singleton], .cons ⟨rfl, ?_⟩ .nil⟩
    dsimp only [rngEntry, List.map]
    exact congrArg (· :: []) h32
  · refine ⟨out1, rfl, rfl, none, 7#32, 9#32, rfl, ?_⟩
    rw [sentWireBytes_eq, hf.1.1.2.2.1, hbSetup_regIdA_eq,
        show r.ikASecBytes = hbSetup.aliceId from hf.1.1.2.2.2.2.2.2.1,
        pubBytes_aliceId_23209 hReal]
    rw [hek0, hct0, henc1, ← cert_pSent23209_props.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact beq_iff_eq.mp cert_preKeyWire_23209_ok

theorem explains_clean2_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₀ : Ghost}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hgs₀ : GhostAndSemMatchSetup interp r S g₀) :
    Explains interp r S gClean23209
      (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.ssClean2 64)
      (visClean2 64) [.run evInit, .run evSend] := by
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf hgs₀
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  refine ⟨hgc, ghostWF_clean2, modelRunWF_clean2 ha hb hopk, ?_⟩
  have hnil : MatchesEventsAt interp r S gClean23209
      (DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) evSend)
      ((m1Clean 64).next ((m0Of false).next (setupTrace r))) [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have h1 := matchesEvents_run1 (runMatches_clean1_23209_real hf hSpqr hkpk) hnil
  rw [List.append_nil, ← ev0_nextBundleIds_23209] at h1
  exact matchesEvents_run1 (runMatches_clean0_23209_real hf hgc) h1

/-- Clean 5-event `(23209, 41)` prefix (`[init, send, recv, leak cksA1, leak spqrA1]`). -/
@[expose] def prefix5Events23209 : List CliEvent :=
  [.run evInit, .run evSend, .run (evRecv sentWireBytes),
   .env (.leak "alice" cksA1_23209), .env (.leak "alice" spqrA1_23209)]

theorem explains_clean5_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₀ : Ghost}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hgs₀ : GhostAndSemMatchSetup interp r S g₀) :
    Explains interp r S gClean23209 (ssClean5 64) (visClean5 64) prefix5Events23209 := by
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf hgs₀
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  have hst_eq := setupTrace_eq_t4 ha hb hopk
  obtain ⟨_, _, _, _, _, _, _, h31, _, h38⟩ := gamma_gClean23209_rands interp S
  obtain ⟨_, _, _, hspqr1, _, _, hcks1, _, _, _, _⟩ := gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  refine ⟨hgc, ghostWF_clean5, modelRunWF_clean5 ha hb hopk, ?_⟩
  have hrm0 := runMatches_clean0_23209_real hf hgc
  have hrm1 := runMatches_clean1_23209_real hf hSpqr hkpk
  have hx := xClean_mem_23209_real hf hSpqr hkpk
  have hrm2 : RunMatches interp r S gClean23209
      ((m1Clean 64).next ((m0Of false).next (setupTrace r))) m2Clean (evRecv sentWireBytes)
      (stepView m2Clean (t6Clean 64) true) (some (none, 7#32, 9#32)) := by
    have htr2 : (m1Clean 64).next ((m0Of false).next (setupTrace r)) = t6Clean 64 := by
      rw [hst_eq, m0_next_false, (m1Clean_props 64).2.2.1]
    let inp2 : VisEntry := ⟨.recv, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeyRecv, none⟩
    let drs2 : List VisEntry := [rngEntry (randTerm 38 32)]
    let out2 : VisEntry :=
      ⟨.accept, [tRnd 31 32], .single,
        DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone
          (t6Clean 64) (t7Clean 64)⟩
    refine ⟨rfl, rfl, trivial, ha.symm,
      by rw [htr2]; exact m2Clean_ok 64,
      ⟨_, rfl⟩,
      by rw [htr2, vis_m2Clean 64 (DY.Libsignal.Composed.Refinement.runWrapped (evRecv sentWireBytes)),
             vis_m2Clean 64 true],
      inp2, drs2, [out2], by rw [vis_m2Clean]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, hx.2.2.2.1, pSent23209, ?_, ?_⟩
      · exact parse_sentWireBytes
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact cert_pSent23209_props.2.1
    · refine ⟨[rngMsg39], fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact rngMsg39_ne_nil,
        by rw [List.flatten_singleton]; exact List.prefix_rfl, .cons ⟨rfl, ?_⟩ .nil⟩
      dsimp only [rngEntry, List.map]
      exact congrArg (· :: []) h38
    · dsimp only [OutputsMatch, evRecv]
      rw [acceptMsg40_eq_c1PtFast]
      refine ⟨out2, rfl, rfl, ?_⟩
      dsimp only [out2, List.map]
      exact congrArg (· :: []) h31
    · rw [htr2]; exact hx
    · rw [htr2]; dsimp only [DY.Libsignal.Composed.Refinement.PathFaithfulAt, m2Clean]
      intro p _ ⟨ek, hek, _⟩; rw [bobDoneBaseKeys_t6Clean] at hek; cases hek
  have htr3 : m2Clean.next ((m1Clean 64).next ((m0Of false).next (setupTrace r))) = t7Clean 64 := by
    rw [hst_eq, m0_next_false, (m1Clean_props 64).2.2.1, m2Clean_next]
  have hem3 : EnvMatches interp r S gClean23209 (t7Clean 64) m3Leak
      (.leak "alice" cksA1_23209) [leakVis3 64] :=
    ⟨rfl, trivial, (fun _ hq => Option.some.inj hq.symm), ((m3Leak_props 64).2.2.2.2).symm,
      leakVis3 64, rfl, rfl, (stA1Pure 64).cks, rfl, Or.inl hcks1.symm⟩
  have hem4 : EnvMatches interp r S gClean23209 (t8Clean 64) m4Leak
      (.leak "alice" spqrA1_23209) [leakVis4 64] :=
    ⟨rfl, trivial, (fun _ hq => Option.some.inj hq.symm), ((m4Leak_props 64).2.2.2.2).symm,
      leakVis4 64, rfl, rfl, (stA1Pure 64).spqr, rfl, Or.inl hspqr1.symm⟩
  unfold MatchesEvents ssClean5 ssClean3 prefix5Events23209
  dsimp only [List.cons_append, List.nil_append]
  have hnil : MatchesEventsAt interp r S gClean23209 (some (none, 7#32, 9#32)) (t9Clean 64) [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have he4 : MatchesEventsAt interp r S gClean23209 (some (none, 7#32, 9#32)) (t8Clean 64) [m4Leak]
      [.env (.leak "alice" spqrA1_23209)] [leakVis4 64] :=
    MatchesEventsAt.env (pre := []) (fun _ h => nomatch h) hem4
      (by change MatchesEventsAt interp r S gClean23209 (some (none, 7#32, 9#32))
            (m4Leak.next (t8Clean 64)) [] [] []
          rw [(m4Leak_props 64).2.2.2.1]; exact hnil)
  have he3 : MatchesEventsAt interp r S gClean23209 (some (none, 7#32, 9#32)) (t7Clean 64)
      [m3Leak, m4Leak]
      [.env (.leak "alice" cksA1_23209), .env (.leak "alice" spqrA1_23209)]
      [leakVis3 64, leakVis4 64] :=
    MatchesEventsAt.env (pre := []) (fun _ h => nomatch h) hem3
      (by change MatchesEventsAt interp r S gClean23209 (some (none, 7#32, 9#32))
            (m3Leak.next (t7Clean 64)) [m4Leak] [.env (.leak "alice" spqrA1_23209)] [leakVis4 64]
          rw [(m3Leak_props 64).2.2.2.1]; exact he4)
  have hnb1 : DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) evSend =
      some (none, 7#32, 9#32) := rfl
  have hnb2 : DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32))
      (evRecv sentWireBytes) = some (none, 7#32, 9#32) := rfl
  have hm2 := matchesEvents_run1 hrm2 (by rw [hnb2, htr3]; exact he3)
  rw [← hnb1] at hm2
  have hm1 := matchesEvents_run1 hrm1 hm2
  rw [← ev0_nextBundleIds_23209] at hm1
  simpa [visClean5, visClean3, visClean2, List.append_assoc] using matchesEvents_run1 hrm0 hm1

end Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
