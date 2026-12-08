/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Historical.SmallSubgroup.Witness
public import BugInjection.Proofs.Binary.SmallSubgroup.Files
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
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
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproof
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`Cheval26SmallSubgroupHighBitCli` witness `traceKg` under `cheval26-small-subgroup`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Nodes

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
open Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Files (ssKgFilesA ssKgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq)
open BugInjection.Proofs.Binary.NodesClean38Common
  (checkNoCollision38Kg_elim clean38_mem_preKeyReps gamma_clean38_encMsg_fields
   noBareRand16_clean38_core not_memoCollisionOnKeygen_clean38_swap16
   x25519TorsionVariant_dhPk_1_0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberE0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc (encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
  (encParsedMsg parseTrSignalMsg_encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompRX0Split38 (attackerKnows_torsionVariant)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (highBitWireBytes highBitWireBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (allDagCands38 buildDagAndAnchor38Fast_eq canonicalOut canonicalStA encMacFast inDag_core38
   inDag_mono inDag_variant0 sentWireInnerBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (cliEvents cliEvents_eq evInit evRecv evSend recvMsg38_eq_ss_highBitWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt
   rngMsg39_eq_ssC2Coins sentWirePlant_eq_ssC1Out)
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
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38_eq sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 setupTraceN_length_34 step1Clean38_ok_and_next)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def ssEv0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyRunEvent
private def ssEv1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent
private def ssEv2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run ssEv0Kg, .run ssEv1Kg, .run ssEv2Kg] := rfl

private def checkHighBitRecv38Kg (evRecvKg : RunEvent) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input,
        parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) && (p.signedPreKeyId == 1#32) && (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) && (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVar1Lit) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == q₀.inner.ciphertext) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == q₀.inner.counter) && (p.inner.messageVersion == q₀.inner.messageVersion) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) && (p.message == encOutVal38)
  | _, _ => false

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `Cheval26SmallSubgroupHighBitCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem ss_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf ssKgFilesA) (filesOf ssKgFilesB) = true := by
  rfl_kernel

private theorem ss_cliEvents_eq : cliEvents highBitWireBytes = trace := by
  rw [← recvMsg38_eq_ss_highBitWireBytes]; exact cliEvents_eq

set_option maxRecDepth 400000 in
private theorem ss_events_compat :
    checkEventsCompat keygenSetup setup [CliEventKg.run ssEv0Kg, .run ssEv1Kg, .run ssEv2Kg] trace =
      true := by
  rw [← ss_cliEvents_eq]
  unfold cliEvents evInit evSend evRecv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, highBitWireBytes_eq, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ss_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup ssEv0Kg ssEv1Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem ss_recv_check : checkHighBitRecv38Kg ssEv2Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem ss_col_extra :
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
private theorem ss_col_check : checkNoCollision38Kg hbExtraCs keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts.noCandHs_hb, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq]
  have h := ss_col_extra
  rw [forceListBV8_eq, forceListBV8_eq] at h; exact h

private theorem not_leValue_pkEkVar1Lit_lt :
    decide (DY.X25519.leValue (pkEkVar1Lit.map BitVec.toNat) < DY.X25519.p25519) = false := by
  decide +kernel

/-- `Cheval26SmallSubgroupHighBitCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf ssKgFilesA) (filesOf ssKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf ssKgFilesA) (filesOf ssKgFilesB) elf)
      traceKg := by
  rw [traceKg_eq]
  have hrecv := ss_recv_check
  unfold checkHighBitRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire ssEv2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with _ | q₀
  · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hpm⟩ := hmatch
  obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
  have hcompat := keygenCompatLegacy_of_check ss_compat
  refine specHalfKeygen_of_preKey3Call hcompat sameSetupAsHB_hb ss_events_compat
    (cleanPrefix38EventsKg_of_check ss_pre_check) hRecvCmd hRecvHead hp
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.spec_half_real ?_
  intro interp hc hreal hBob hPinsSwap
  let tr₁ := setupTraceN keygenSetup
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg keygenSetup
  let S := realOpaqueSem interp
  have hA : keygenSetup.alice = "alice" := hcompat.1
  have hB : keygenSetup.bob = "bob" := hcompat.2.1
  have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
  have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_hb.hopk]; rfl
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed keygenSetup.coinsB := by
    simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal (realSpqrSemantics_swap16Sem interp keygenSetup) hPinsSwap
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim ss_col_check
  have hsub : allDagCands38 ⊆ allDagCands38 ++ hbExtraCs := List.subset_append_left _ _
  let x₀ : PreKeyRepKg := ⟨DY.X25519.x25519TorsionVariant o.ek 1 0, o.ct, encOut tr₂ stA 64 45⟩
  have hx₀_ek_pack : x₀.ek = ({ key := o.ek, variation := 1, torsion := 0 } : DY.X25519.Variant.SubF DY.Bytes).pack :=
    x25519TorsionVariant_dhPk_1_0 (randTerm tr₁.length 32)
  have hNB_x0Ek : NoBareRand16 interp keygenSetup g x₀.ek := by rw [hx₀_ek_pack]; exact .variant 1 0 hNBs.1
  have hNB_out : NoBareRand16 interp keygenSetup g (encOut tr₂ stA 64 45) := by
    rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dPkEk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.1
  have dKct := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncOut := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dX0Ek := hx₀_ek_pack ▸ inDag_variant0 (v := 1) (inDag_mono hsub dPkEk)
    variantBytes_pkEkFast_eq (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, hγ_ct, _⟩ := gamma_clean38_encMsg_fields hc hreal hcompat sameSetupAsHB_hb hPinsSwap
  have hγ_x0Ek : gamma interp S g x₀.ek = pkEkVar1Lit := by rw [gamma_swap16_eq h16 hNB_x0Ek]; exact dX0Ek.1
  refine ⟨x₀, ?_, ?_⟩
  · obtain ⟨hk_ek, hk_ct, _⟩ := attackerKnows_clean38 hA hB hnA hnB
    have hk_x0Ek := attackerKnows_torsionVariant 1 0 _ o.ek (x25519Key_dhPk_eq _) hk_ek
    exact clean38_mem_preKeyReps hc hreal hcompat sameSetupAsHB_hb hPinsSwap hk_x0Ek hk_ct hp
      hver hspkId hkpkId hopk hik hbk hkc (hct_i.trans hq_ct) (by rw [hrk_i, hq_rk])
      (by rw [hcnt_i, hq_cnt]) (by rw [hver_i, hq_ver]) (hpq_i.trans hq_pq) hpm hγ_x0Ek hγ_ct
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
      have hbt_nil : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ssClean38) p x₀
          (encParsedMsg tr₂ stA 64 45) = [] := by
        unfold bobTrialsKeygen; rw [hopk, hkpkId]
        have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by unfold bobPqskTerm?; simp
        dsimp only [Option.bind]; rw [hpqsk1]; dsimp only
        rw [hbk, show (ecKey pkEkVar1Lit).drop 1 = pkEkVar1Lit from rfl, not_leValue_pkEkVar1Lit_lt]; rfl
      rw [hbt_nil] at hbody
      rcases hbody with hmemo | hmac
      · simp only [List.flatMap_nil, List.append_nil] at hmemo
        exact not_memoCollisionOnKeygen_clean38_swap16 hc hreal hA hB hnA hnB hPinsSwap
          (fun _ _ _ => rfl)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact hNB_x0Ek
            · exact hNBs.2.1
            · exact hNB_out)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact by simpa using dX0Ek.2
            · exact by simpa using listCovers_mono hsub dKct.2
            · rw [h45]; exact by simpa using listCovers_mono hsub dEncOut.2)
          hb_nc hextra hmemo
      · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'

end Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Nodes
