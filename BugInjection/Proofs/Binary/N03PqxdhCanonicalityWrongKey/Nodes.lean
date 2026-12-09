/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug03.Witness
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.Files
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompRX0Split38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproof
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N03PqxdhCanonicalityWrongKeyCli` witness `traceKg` under `natural-03-pqxdh-canonicality-wrong-key`.
The companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (ecKey gamma kyberKey randTerm)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen PreKeyRepKg bobPqskTerm? bobTrialsKeygen realOpaqueSem runTraceN
   setupTraceN)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N03PqxdhCanonicalityWrongKeyCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Files
  (n03KgFilesA n03KgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq)
open BugInjection.Proofs.Binary.NodesClean38Common
  (checkNoCollision38Kg_elim gamma_clean38_encMsg_fields noBareRand16_clean38_core
   not_memoCollisionOnKeygen_clean38_swap16 x25519TorsionVariant_dhPk_1_0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberE0)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc (encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
  (InnerWireCanonical encParsedMsg faithfulInner_of_gamma_encOut_generic parseTrSignalMsg_encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (checkInnerWireCanonicalAt innerWireCanonical_of_check sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq bunFast cB ptB)
open Symbolic.BugInjection.Proofs.Common443.CompRX0Split38 (attackerKnows_torsionVariant)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (highBitWireBytes_eq highBitWireFast)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (allDagCands38 buildDagAndAnchor38Fast_eq canonicalOut canonicalStA inDag_core38 inDag_mono
   inDag_variant0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 cliEvents cliEvents_eq evInit evRecv evSend recvMsg38_eq_ss_highBitWireBytes rngMsg39)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (hbExtraCs pkEkVar1Lit sameSetupAsHB_hb variantBytes_pkEkFast_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (x25519Key_dhPk_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy checkNoCollision38Kg
   cleanGhost38Kg cleanPrefix38EventsKg_of_check encOutVal38 keygenCompatLegacy_of_check pk0Val38
   specHalfKeygen_of_preKey3Call ssClean38 step0Clean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (cmdEq cmdEq_eq_true_iff)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq
   not_kyberMismatchOnKeygen_compKyberRow0 realSpqrSemantics_swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 setupTraceN_length_34 step1Clean38_ok_and_next)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def n03Ev0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyRunEvent
private def n03Ev1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent
private def n03Ev2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem n03TraceKg_eq :
    traceKg = [.run n03Ev0Kg, .run n03Ev1Kg, .run n03Ev2Kg] := rfl

private theorem n03Trace_eq_hb :
    trace = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace := rfl

private def n03Ev0Fast : RunEvent :=
  { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
    input := bunFast, coins := cliCoins0, exit := some (0, []) }
private def n03Ev1Fast : RunEvent :=
  { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
    input := ptB, coins := cB, exit := some (0, sentWireFast) }
private def n03Ev2Fast : RunEvent :=
  { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
    input := highBitWireFast, coins := rngMsg39, exit := some (0, acceptMsg40) }

private theorem n03Trace_eq_fast :
    trace = [.run n03Ev0Fast, .run n03Ev1Fast, .run n03Ev2Fast] := by
  rw [n03Trace_eq_hb, ← cliEvents_eq, recvMsg38_eq_ss_highBitWireBytes]
  unfold cliEvents evInit evSend evRecv n03Ev0Fast n03Ev1Fast n03Ev2Fast
  rw [bunBytes_eq, sentWireBytes_eq, highBitWireBytes_eq]; rfl

private def checkN03Recv38Kg (ev : RunEvent) : Bool :=
  cmdEq ev.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (ev.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire ev.input with
  | none => false
  | some p =>
    (p.version == 4) && (p.signedPreKeyId == 1#32) && (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) && (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVar1Lit) &&
    !decide (DY.X25519.leValue (((p.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) && (p.message == encOutVal38)

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N03PqxdhCanonicalityWrongKeyCli.keygenSetup` and
`N03PqxdhCanonicalityWrongKeyCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem n03_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n03KgFilesA) (filesOf n03KgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_events_compat :
    checkEventsCompat keygenSetup setup [.run n03Ev0Kg, .run n03Ev1Kg, .run n03Ev2Kg] trace = true := by
  rw [n03Trace_eq_fast]; rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_clean_prefix :
    checkCleanPrefix38EventsKg keygenSetup setup n03Ev0Kg n03Ev1Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_recv_check : checkN03Recv38Kg n03Ev2Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_inner_canon_check : checkInnerWireCanonicalAt 0 n03Ev2Kg.input = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_nocol_extra :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++
         hbExtraCs)
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool; rw [pqxdhSerNameBytes_eq]; rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_nocol_check : checkNoCollision38Kg hbExtraCs keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts.noCandHs_hb, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq]
  have h := n03_nocol_extra
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

/-- `N03PqxdhCanonicalityWrongKeyCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf n03KgFilesA) (filesOf n03KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n03KgFilesA) (filesOf n03KgFilesB) elf)
      traceKg := by
  rw [n03TraceKg_eq]
  have hrecv := n03_recv_check
  unfold checkN03Recv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire n03Ev2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rw [hp] at hmatch
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hnotLtP⟩, hkc⟩, hpm⟩ := hmatch
  have hcan : InnerWireCanonical p := by
    obtain ⟨p', hp', hcan'⟩ := (innerWireCanonical_of_check n03_inner_canon_check).1
    rw [hp] at hp'; injection hp' with hpeq; subst hpeq; exact hcan'
  have hcompat := keygenCompatLegacy_of_check n03_compat
  refine specHalfKeygen_of_preKey3Call hcompat sameSetupAsHB_hb n03_events_compat
    (cleanPrefix38EventsKg_of_check n03_clean_prefix) hRecvCmd hRecvHead hp
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.spec_half_real ?_
  intro interp hc hreal hBob hPinsSwap
  let tr₁ := setupTraceN keygenSetup
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg keygenSetup
  let S := realOpaqueSem interp
  have hA : keygenSetup.alice = "alice" := rfl
  have hB : keygenSetup.bob = "bob" := rfl
  have hnA : keygenSetup.nA = 0 := rfl
  have hnB : keygenSetup.nB = 0 := rfl
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed keygenSetup.coinsB := by
    simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal (realSpqrSemantics_swap16Sem interp keygenSetup) hPinsSwap
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim n03_nocol_check
  let xEk : DY.Bytes := DY.X25519.x25519TorsionVariant o.ek 1 0
  let x₀ : PreKeyRepKg := ⟨xEk, o.ct, encOut tr₂ stA 64 45⟩
  have hxEk_pack : xEk = ({ key := o.ek, variation := 1, torsion := 0 } : DY.X25519.Variant.SubF DY.Bytes).pack :=
    x25519TorsionVariant_dhPk_1_0 (randTerm tr₁.length 32)
  have hNB_xEk : NoBareRand16 interp keygenSetup g xEk := by rw [hxEk_pack]; exact .variant 1 0 hNBs.1
  have hNB_out : NoBareRand16 interp keygenSetup g (encOut tr₂ stA 64 45) := by
    rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : allDagCands38 ⊆ allDagCands38 ++ hbExtraCs := List.subset_append_left _ _
  have dPkEk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.1
  have dKct := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncOut := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dXEk := hxEk_pack ▸ inDag_variant0 (v := 1) (inDag_mono hsub dPkEk)
    variantBytes_pkEkFast_eq (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, hγ_ct, _, _, hγ_out, hpubA, _, _, _⟩ :=
    gamma_clean38_encMsg_fields hc hreal hcompat sameSetupAsHB_hb hPinsSwap
  have hγ_xEk : gamma interp S g xEk = pkEkVar1Lit := by rw [gamma_swap16_eq h16 hNB_xEk]; exact dXEk.1
  refine ⟨x₀, ?_, ?_⟩
  · obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
    refine ⟨attackerKnows_torsionVariant 1 0 _ o.ek (x25519Key_dhPk_eq _) hk_ek, hk_ct, hk_encOut,
      ?_, p, hp, ?_⟩
    · refine ⟨p, hp, hbk.trans (congrArg ecKey hγ_xEk.symm),
        hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
        hpm.trans hγ_out.symm, hver, hspkId, ⟨1#32, hkpkId, by decide, by decide⟩,
        hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
    · exact faithfulInner_of_gamma_encOut_generic interp S g tr₂ stA 64 45 p rfl rfl
        (hγ_out.trans hpm.symm) hcan
  · rintro (hkm | hbody)
    · have hge0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
        rw [hlen1, gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
      exact not_kyberMismatchOnKeygen_compKyberRow0 hreal hkpkId rfl
        (hBob.hkemPk.trans sameSetupAsHB_hb.hkyberPk)
        (hBob.hkyberSk.trans sameSetupAsHB_hb.hkyberSk) hge0 hkm
    · dsimp only [x₀] at hbody
      have hparse_enc : DY.Libsignal.TripleRatchet.parseTrSignalMsg (encOut tr₂ stA 64 45) =
          some (encParsedMsg tr₂ stA 64 45) := parseTrSignalMsg_encOut tr₂ stA 64 45
      rw [hparse_enc] at hbody; dsimp only at hbody
      unfold bobTrialsKeygen at hbody; rw [hopk, hkpkId] at hbody
      have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by unfold bobPqskTerm?; simp
      dsimp only [Option.bind] at hbody; rw [hpqsk1] at hbody; dsimp only at hbody
      rw [decide_eq_false hnotLtP] at hbody
      simp only [Bool.false_and, Bool.not_false, ↓reduceIte] at hbody
      rcases hbody with hmemo | hmac
      · simp only [List.flatMap_nil, List.append_nil] at hmemo
        exact not_memoCollisionOnKeygen_clean38_swap16 hc hreal hA hB hnA hnB hPinsSwap
          (fun _ _ _ => rfl)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact hNB_xEk
            · exact hNBs.2.1
            · exact hNB_out)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact by simpa using dXEk.2
            · exact by simpa using listCovers_mono hsub dKct.2
            · rw [h45]; exact by simpa using listCovers_mono hsub dEncOut.2)
          hb_nc hextra hmemo
      · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'

end Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Nodes
