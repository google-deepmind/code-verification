/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug09.Witness
public import BugInjection.Proofs.Binary.ZeroBaseKeyPqxdh.Files
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRI0Census
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Defs
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Memo
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Top
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`ZeroBaseKeyPqxdhCli` witness `traceKg` under `synthetic-zero-base-key-pqxdh`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (ecKey gamma kyberKey litOf randTerm)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen PreKeyRepKg bobPqskTerm? bobTrialsKeygen realOpaqueSem runTraceN
   setupTraceN spqrHeadedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Files (zbkKgFilesA zbkKgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq)
open BugInjection.Proofs.Binary.NodesClean38Common
  (checkNoCollision38Kg_elim gamma_clean38_encMsg_fields noBareRand16_clean38_core
   not_memoCollisionOnKeygen_clean38_swap16)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0 compKyberE0)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner (gamma_trWire_eq)
open Symbolic.BugInjection.Proofs.Common443.CompRI0Census (zeroDh)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC (encPqMsg)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_concat gamma_litOf_eq gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (InDag SameSetupAsHB allDagCands38 buildDagAndAnchor38Fast_eq canonicalOut canonicalStA
   inDag_concat inDag_core38 inDag_litOf inDag_mono inDag_trWireKnown shapeFn38)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (zbkExtraCands zbkExtraCands_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs
  (cliEventsZbk cliEventsZbk_eq ctZbk16 drop_sub_eight_append evRecvZbk macZbk8 msg38_zbk_eq_fast)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Memo
  (attackerKnows_xZbkMsg macZbk8_len msgZbk parseTrSignalMsg_xZbkMsg take_sub_eight_append
   trWireBytes_zbkVariation wireZbk wireZbkBytes wireZbkBytesOf xZbkMsg)
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (view_pack_none)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy checkNoCollision38Kg
   cleanGhost38Kg cleanPrefix38EventsKg_of_check keygenCompatLegacy_of_check pk0Val38
   specHalfKeygen_of_preKey3Call ssClean38 step0Clean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (cmdEq cmdEq_eq_true_iff)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq noBareRand16_litOf
   not_kyberMismatchOnKeygen_compKyberRow0 realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts (sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 setupTraceN_length_34 step1Clean38_ok_and_next)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def zbkEv0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyRunEvent
private def zbkEv1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent
private def zbkEv2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run zbkEv0Kg, .run zbkEv1Kg, .run zbkEv2Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_zbk : SameSetupAsHB setup :=
  setup_eq_hb.symm ▸ sameSetupAsHB_hb

private theorem spqrHeadedKg_litOf (bs : HwBytes) : spqrHeadedKg (litOf bs) = false := by
  unfold spqrHeadedKg litOf
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

private def checkZbkRecv38Kg (evRecvKg : RunEvent) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input,
        parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) && (p.signedPreKeyId == 1#32) && (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) && (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey zeroDh) && (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == ctZbk16) && (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == 0) && (p.inner.messageVersion == 4) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) &&
    (wireZbkBytesOf q₀.inner.senderRatchetKey.bytes.toList q₀.inner.pqRatchet == wireZbkBytes) &&
    (p.message == wireZbkBytes ++ macZbk8)
  | _, _ => false

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `ZeroBaseKeyPqxdhCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem zbk_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_events_compat :
    checkEventsCompat keygenSetup setup [CliEventKg.run zbkEv0Kg, .run zbkEv1Kg, .run zbkEv2Kg] trace =
      true := by
  rw [← cliEventsZbk_eq]
  unfold cliEventsZbk evInit evSend evRecvZbk
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, msg38_zbk_eq_fast, rngMsg39_eq_ssC2Coins]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup zbkEv0Kg zbkEv1Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_recv_check : checkZbkRecv38Kg zbkEv2Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_col_extra :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.coreSingleCands38Lit ++
          Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.tailDagCands38Lit) ++
         Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.zbkExtraCandsLit)
        (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.anchorSfxs38Of
          Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA.ck0Lit)
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool; rw [pqxdhSerNameBytes_eq]; rfl_kernel

set_option maxRecDepth 400000 in
private theorem zbk_col_check : checkNoCollision38Kg zbkExtraCands keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨(Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.noCandCollision38Bool_eq
    zbkExtraCands).symm.trans
    Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision.zbk_noCandCollision, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.anchorSfxs38_eq,
      zbkExtraCands_eq]
  have h := zbk_col_extra
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

private theorem isLowOrderKey_zeroDh :
    DY.X25519.isLowOrderKey (zeroDh.map BitVec.toNat) = true := by decide

/-- `ZeroBaseKeyPqxdhCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) elf)
      traceKg := by
  rw [traceKg_eq]
  have hrecv := zbk_recv_check
  unfold checkZbkRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire zbkEv2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with _ | q₀
  · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hwire_of⟩, hpm⟩ := hmatch
  obtain ⟨_, hq_rk, _, _, hq_pq⟩ := sentWireFast_inner_eq hq₀
  have hcompat := keygenCompatLegacy_of_check zbk_compat
  refine specHalfKeygen_of_preKey3Call hcompat sameSetupAsHB_zbk zbk_events_compat
    (cleanPrefix38EventsKg_of_check zbk_pre_check) hRecvCmd hRecvHead hp
    Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Top.spec_half_real ?_
  intro interp hc hreal hBob hPinsSwap
  let tr₁ := setupTraceN keygenSetup
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg keygenSetup
  let S := realOpaqueSem interp
  let Ssw := swap16Sem interp keygenSetup
  let gsw := swap16Ghost g
  have hA : keygenSetup.alice = "alice" := hcompat.1
  have hB : keygenSetup.bob = "bob" := hcompat.2.1
  have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
  have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_zbk.hopk]; rfl
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h16 : g.σ 16 64 = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed keygenSetup.coinsB := by
    simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal (realSpqrSemantics_swap16Sem interp keygenSetup) hPinsSwap
  have hNBs := noBareRand16_clean38_core (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim zbk_col_check
  have hsub_dag : allDagCands38 ⊆ allDagCands38 ++ zbkExtraCands := List.subset_append_left _ _
  have hsub_ext : zbkExtraCands ⊆ allDagCands38 ++ zbkExtraCands := List.subset_append_right _ _
  let x₀ : PreKeyRepKg := ⟨litOf zeroDh, o.ct, xZbkMsg tr₂ stA 64⟩
  have hNB_pq : NoBareRand16 interp keygenSetup g (encPqMsg tr₂ stA 64) :=
    .spqrSendMsg hNBs.2.2.2.2.2.2.2.2.2.2.2.1 (.rand _ 64 (by omega))
  have hNB_wireZbk : NoBareRand16 interp keygenSetup g (wireZbk tr₂ stA 64) :=
    .trWire _ _ _ _ (.dhPk hNBs.2.2.2.2.2.2.2.2.1) (noBareRand16_litOf ctZbk16) hNB_pq
  have hNB_xZbkMsg : NoBareRand16 interp keygenSetup g (xZbkMsg tr₂ stA 64) :=
    .concat hNB_wireZbk (noBareRand16_litOf macZbk8)
  have dPkDhs := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1
  have dKct := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcovPqMsg0 := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hγ_ct, _, _, _, hpubA, _, hγ_rk, hγ_pq⟩ :=
    gamma_clean38_encMsg_fields hc hreal hcompat sameSetupAsHB_zbk hPinsSwap
  have hγ_wireZbk : gamma interp S g (wireZbk tr₂ stA 64) = wireZbkBytes := by
    unfold wireZbk
    rw [gamma_trWire_eq, trWireBytes_zbkVariation, hγ_rk, gamma_litOf_eq, hγ_pq, ← hq_rk, ← hq_pq]
    exact hwire_of
  have hγ_wireZbk_sw : gamma interp Ssw gsw (wireZbk tr₂ stA 64) = wireZbkBytes := by
    rw [← gamma_swap16_eq h16 hNB_wireZbk]; exact hγ_wireZbk
  refine ⟨x₀, ?_, ?_⟩
  · obtain ⟨_, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
    have hγ_xZbkMsg : gamma interp S g (xZbkMsg tr₂ stA 64) = wireZbkBytes ++ macZbk8 := by
      unfold xZbkMsg; rw [gamma_concat, hγ_wireZbk, gamma_litOf_eq]
    refine ⟨knows_litOf zeroDh _, hk_ct, attackerKnows_xZbkMsg hk_encOut, ?_, p, hp,
      msgZbk tr₂ stA 64, parseTrSignalMsg_xZbkMsg tr₂ stA 64, ?_, ?_, spqrHeadedKg_litOf macZbk8,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨p, hp, hbk.trans (congrArg ecKey (gamma_litOf_eq interp S g zeroDh).symm),
        hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
        hpm.trans hγ_xZbkMsg.symm, hver, hspkId,
        ⟨1#32, hkpkId, by decide, by change 1 ≤ keygenSetup.nB + 1; omega⟩,
        hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
    · rw [hpm, take_sub_eight_append macZbk8_len]; exact hγ_wireZbk
    · rw [hpm, drop_sub_eight_append macZbk8_len]; exact gamma_litOf_eq interp S g macZbk8
    · change gamma interp S g (litOf ctZbk16) = _; rw [gamma_litOf_eq, hct_i]
    · change gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) = _; rw [hrk_i, hγ_rk, hq_rk]
    · change gamma interp S g (encPqMsg tr₂ stA 64) = _; rw [hpq_i, hγ_pq, hq_pq]
    · change (0 : UInt32).toNat = p.inner.counter.toNat; rw [hcnt_i]; rfl
    · change (4 : UInt8).toNat = p.inner.messageVersion.toNat; rw [hver_i]; rfl
  · rintro (hkm | hbody)
    · have hge0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
        rw [hlen1, gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
      exact not_kyberMismatchOnKeygen_compKyberRow0 hreal hkpkId rfl
        (hBob.hkemPk.trans sameSetupAsHB_zbk.hkyberPk)
        (hBob.hkyberSk.trans sameSetupAsHB_zbk.hkyberSk) hge0 hkm
    · dsimp only [x₀] at hbody
      rw [parseTrSignalMsg_xZbkMsg tr₂ stA 64] at hbody; dsimp only at hbody
      have hbt_nil : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ssClean38) p x₀
          (msgZbk tr₂ stA 64) = [] := by
        unfold bobTrialsKeygen; rw [hopk, hkpkId]
        have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by unfold bobPqskTerm?; simp
        dsimp only [Option.bind]; rw [hpqsk1]; dsimp only
        rw [hbk, show (ecKey zeroDh).drop 1 = zeroDh from rfl, isLowOrderKey_zeroDh]; simp
      rw [hbt_nil] at hbody
      rcases hbody with hmemo | hmac
      · simp only [List.flatMap_nil, List.append_nil] at hmemo
        exact not_memoCollisionOnKeygen_clean38_swap16 hc hreal hA hB hnA hnB hPinsSwap
          (fun _ _ _ => rfl)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact noBareRand16_litOf zeroDh
            · exact hNBs.2.1
            · exact hNB_xZbkMsg)
          (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact (inDag_litOf (hsub_ext List.mem_cons_self)).2
            · exact listCovers_mono hsub_dag dKct.2
            · have dRk := inDag_mono hsub_dag dPkDhs
              have dPq : InDag interp Ssw gsw ([randTerm tr₂.length 32] ++ [])
                  (shapeFn38 interp Ssw gsw tr₁ tr₂ 64) (allDagCands38 ++ zbkExtraCands)
                  (encPqMsg tr₂ stA 64) (gamma interp Ssw gsw (encPqMsg tr₂ stA 64)) :=
                ⟨rfl, listCovers_mono hsub_dag hcovPqMsg0⟩
              have dWire := inDag_trWireKnown hγ_wireZbk_sw dRk
                (inDag_litOf (hsub_ext (List.mem_cons_of_mem _ List.mem_cons_self))) dPq
                (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              exact (inDag_concat dWire
                (inDag_litOf (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
                (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2)
          hb_nc hextra hmemo
      · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'

end Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Nodes
