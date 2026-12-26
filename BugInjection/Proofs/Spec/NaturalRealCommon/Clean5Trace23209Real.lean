/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003 -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompFreshDistinct
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Clean 5-Step Symbolic Trace & Real-Primitive `gamma` Equations on `(setup_seed = 23209, rng_seed = 41)`

Constructs `gClean23209` (`cl₁ = 64`), proves `ghostAndSemMatchSetup_gClean23209` and closed-form
`gamma interp S gClean23209` equations under `ExternContractsHoldCli interp`, `RealPrimsMatch interp`,
and `RealSpqrSemantics S`, and extends `Clean3BobStart7003` with Alice's two `KeyInRecord` leaks
(`ssClean5`, `t8Clean`, `t9Clean`, `visClean5`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real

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
open DY.Libsignal.PQXDH (PQXDHEvent aliceAgreement pqxdhIkm pqxdhKdf)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.TripleRatchet
  (TREvent TRState getStoredLocalStateAt? isCurrentSnapshot kdfCk messageVersion spqrA2B trMsgKeys)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup Step VisEntry concretizeAll
   exposures gamma gamma' honestKeysOf honestSaltsOf node ofByteArray plaintextTerms pqExposureAt
   randTerm runSteps runTrace secretBytes setupPublic setupRandomsAt setupTrace storedSecrets
   storedStates stepView trExposureAt trWireBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch aliceUuid bobUuid serializeAddresses)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (rngMsg39)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0)
open Symbolic.BugInjection.Proofs.Common443.CompFreshDistinct (fillFresh64_length)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec c1PtFast cert_pSent23209_props cipherKey0_23209 ck0_23209
   cksA0_23209 cksA1_23209 ct0_23209 dhsAPub_23209 dhsBPub_23209 discontinuityBytes ekAPub_23209
   gamma_spqrSendMsg_23209 gamma_spqrSendState_23209 hbSetup ikAPub_23209 ikBPub_23209 iv0_23209
   localWhisperMessageKeysBytes mac1_23209 pqr_23209 pqMsg1_23209 pqxdhLabelBytes prk0_23209
   rk0_23209 rkA0_23209 rngDhsFast rngEkFast salt1_23209 seed0_23209 spkBPub_23209 spqrA0_23209
   spqrA1_23209 spqrA2BBytes spqrIdx1Bytes utf8HwBytes whisperRatchetBytes wire1_23209
   zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_kemPk gamma'_trWireMsg gamma_agree_dhPk_real gamma_concat gamma_dhPk_real
   gamma_hmac_real gamma_randTerm_nz gamma_symEnc_real)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (gamma_computeMac_trMsgKeys_real gamma_hkdfBlock1_real gamma_hkdfBlock2_real
   gamma_hkdfBlock3_real gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma_spqrChainKey_real gamma_spqrInit_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (at?_append_eq_self at?_append_of_lt m1Clean m1Clean_props setupTrace_eq_t4 storedSecrets_append
   storedStates_append stepIn_preCond_iff t6Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (honestSaltsOf_ssClean3 m2Clean m2Clean_next noSkippedKeys_t7Clean plaintextTerms_visClean3
   sendTerms_visClean3 ssClean3 storedSecrets_t7Clean storedStates_t7Clean t6Clean_le_t7Clean
   t7Clean t7Clean_length visClean3)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (encMsg1Pure encSig1Pure key0Pure o1Pure pqMsg1Pure stA0Pure stA1Pure stB1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (pqSecrets7003)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (at?_append_other_eq at?_append_same_eq encTrCl getMessageSentAt_of_at?_net if_neg'
   length_append_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (bobTr0)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (NoSkippedKeys)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (getEventAt_eq_at? length_append_entry_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of m0_next_false)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (EvT NetE Runs StT aliceSt encSig encSt)
open Symbolic.Swarm.CREF (b1_setupPublic_6 b1_setupRandomsAt_eq)

/-! ## 1. Clean Ghost `gClean23209` and `GhostAndSemMatchSetup` -/

@[expose] def pqAddrFast : HwBytes :=
  [0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
   0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8,
   0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8,
   0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]

private theorem pqAddrFast_beq :
    (serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ == pqAddrFast) = true := by
  rfl_kernel

theorem pqAddrFast_eq : serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ = pqAddrFast :=
  beq_iff_eq.mp pqAddrFast_beq

@[expose] def isVer4Wire (tw : DY.Bytes) : Bool :=
  match tw.view? DY.TrWire.TrWireMsg.SubF with
  | some f => f.version == 4
  | none => false

theorem isVer4Wire_trWireMsg (ver : UInt8) (rk : DY.Bytes) (cnt pcnt : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    isVer4Wire (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) = (ver == 4) := by
  simp only [isVer4Wire, DY.TrWire.trWireMsg, DY.BytesView.view_pack]

@[expose] def gClean23209 : Ghost where
  σ ts sz :=
    if ts == 0 && sz == 32 then hbSetup.aliceId
    else if ts == 5 && sz == 32 then hbSetup.bobId
    else if ts == 10 && sz == 32 then hbSetup.spk
    else if ts == 11 && sz == 64 then fillFresh 11 64
    else if ts == 16 && sz == 64 then fillFresh 16 64
    else if ts == 17 && sz == 64 then fillFresh 17 64
    else if ts == 22 && sz == 32 then rngEkFast
    else if ts == 23 && sz == 32 then compKyberE0
    else if ts == 24 && sz == 32 then rngDhsFast
    else if ts == 31 && sz == 32 then c1PtFast
    else if ts == 32 && sz == 64 then mlkemSeed0
    else if ts == 38 && sz == 32 then rngMsg39
    else List.replicate sz 0#8
  addr tw := if isVer4Wire tw then pqAddrFast else []

private theorem ite_len {c : Bool} {a b : HwBytes} {sz : Nat}
    (ha : c = true → a.length = sz) (hb : b.length = sz) :
    (if c then a else b).length = sz := by
  cases c <;> simp_all

theorem cert_gClean_lens :
    (hbSetup.aliceId.length == 32) &&
    (hbSetup.bobId.length == 32) &&
    (hbSetup.spk.length == 32) &&
    (rngEkFast.length == 32) &&
    (compKyberE0.length == 32) &&
    (rngDhsFast.length == 32) &&
    (mlkemSeed0.length == 64) &&
    (rngMsg39.length == 32) = true := by
  rfl_kernel

theorem gClean23209_σ_length {ts sz : Nat} (h31 : ts ≠ 31) :
    (gClean23209.σ ts sz).length = sz := by
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨⟨ha0, hb0⟩, hs0⟩, h22⟩, h23⟩, h24⟩, h32⟩, h38⟩
  unfold gClean23209; dsimp only
  have h31b : (ts == 31 && sz == 32) = false := by simp [beq_eq_false_iff_ne.mpr h31]
  rw [h31b]
  refine ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact ha0)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact hb0)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact hs0)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact fillFresh64_length 11)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact fillFresh64_length 16)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact fillFresh64_length 17)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact h22)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact h23)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact h24)
    (ite_len (fun h => nomatch h)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact h32)
    (ite_len (fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨_, rfl⟩; exact h38)
      List.length_replicate)))))))))))

private theorem cert_hbSetup_kyberPk_beq : (hbSetup.kyberPk == compKyberPk) = true := by
  rfl_kernel

theorem ghostAndSemMatchSetup_gClean23209 {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgs₀ : GhostAndSemMatchSetup interp r S g₀) :
    GhostAndSemMatchSetup interp r S gClean23209 ∧
      S.kemPk (fillFresh 16 64) = compKyberPk := by
  obtain ⟨hσ₀, hopq₀, hdec₀⟩ := hgs₀
  have hwf := hf.1.1.1
  have hopk : r.withOpk = false := hf.1.1.2.1
  have hrat : setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [b1_setupRandomsAt_eq r hwf.1, hopk]; rfl
  have hf0 : r.fresh 0 32 = hbSetup.aliceId := by
    simpa [secretBytes, hrat] using hf.1.1.2.2.2.2.2.2.1
  have hf5 : r.fresh 5 32 = hbSetup.bobId := by
    simpa [secretBytes, hrat] using hf.1.1.2.2.2.2.2.2.2.1
  have hf10 : r.fresh 10 32 = hbSetup.spk := by
    simpa [secretBytes, hrat] using hf.1.1.2.2.2.2.2.2.2.2.1
  have hf11 : r.fresh 11 64 = fillFresh 11 64 := by
    simpa [secretBytes, hrat] using hf.2.1.1
  have hf16 : r.fresh 16 64 = fillFresh 16 64 := by
    simpa [secretBytes, hrat] using hf.2.1.2.1
  have hf17 : r.fresh 17 64 = fillFresh 17 64 := by
    simpa [secretBytes, hrat] using hf.2.1.2.2
  have hσ_clean : ∀ p ∈ setupRandomsAt r, gClean23209.σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hrat]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0]; rfl
    · rw [hf5]; rfl
    · rw [hf10]; rfl
    · rw [hf11]; rfl
    · rw [hf16]; rfl
    · rw [hf17]; rfl
  have hpub := Symbolic.BugInjection.Proofs.Common443.CliEventBridge.gamma_setupPublic_eq_of_sigma_eq
    interp r S gClean23209 g₀ hwf hσ_clean hσ₀
  have hgs : GhostAndSemMatchSetup interp r S gClean23209 :=
    ⟨hσ_clean, fun k hk => (hpub k hk).trans (hopq₀ k hk), hdec₀⟩
  have hkpk : S.kemPk (fillFresh 16 64) = compKyberPk := by
    have h6_eq : setupPublic r 6 = DY.PQKem.kemPk (randTerm 16 64) := b1_setupPublic_6 r hwf.1
    have hg6 : gamma interp S gClean23209 (setupPublic r 6) = hbSetup.kyberPk :=
      (hgs.2.1 r.pqpkPubTerm (by simp)).trans hf.1.1.2.2.2.2.2.2.2.2.2.2.1
    rw [h6_eq] at hg6
    have hk_gam : gamma interp S gClean23209 (DY.PQKem.kemPk (randTerm 16 64)) =
        S.kemPk (gamma interp S gClean23209 (randTerm 16 64)) := by
      unfold gamma; rw [gamma'_kemPk]; rfl
    have hr16 : gamma interp S gClean23209 (randTerm 16 64) = fillFresh 16 64 := by
      rw [gamma_randTerm_nz interp S gClean23209 (by decide)]; rfl
    have hkp_eq : hbSetup.kyberPk = compKyberPk := beq_iff_eq.mp cert_hbSetup_kyberPk_beq
    rw [hk_gam, hr16, hkp_eq] at hg6
    exact hg6
  exact ⟨hgs, hkpk⟩

/-! ## 2. Closed-Form Real-Primitive `gamma interp S gClean23209` Equations -/

private theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode_eq_toByteArray,
    List.toList_data_toByteArray]

theorem gamma_gClean23209_rands (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    gamma interp S gClean23209 (tRnd 0 32) = hbSetup.aliceId ∧
    gamma interp S gClean23209 (tRnd 5 32) = hbSetup.bobId ∧
    gamma interp S gClean23209 (tRnd 10 32) = hbSetup.spk ∧
    gamma interp S gClean23209 (tRnd 16 64) = fillFresh 16 64 ∧
    gamma interp S gClean23209 (tRnd 22 32) = rngEkFast ∧
    gamma interp S gClean23209 (tRnd 23 32) = compKyberE0 ∧
    gamma interp S gClean23209 (tRnd 24 32) = rngDhsFast ∧
    gamma interp S gClean23209 (tRnd 31 32) = c1PtFast ∧
    gamma interp S gClean23209 (tRnd 32 64) = mlkemSeed0 ∧
    gamma interp S gClean23209 (tRnd 38 32) = rngMsg39 := by
  have hr : ∀ t n, tRnd t n = randTerm t n := fun _ _ => rfl
  simp only [hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [gamma_randTerm_nz interp S gClean23209 (by decide)]; rfl)

theorem gamma_gClean23209_pks {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (hReal : RealPrimsMatch interp) :
    gamma interp S gClean23209 (dhPk (tRnd 0 32)) = ikAPub_23209 ∧
    gamma interp S gClean23209 (dhPk (tRnd 5 32)) = ikBPub_23209 ∧
    gamma interp S gClean23209 (dhPk (tRnd 10 32)) = spkBPub_23209 ∧
    gamma interp S gClean23209 o1Pure.ek = ekAPub_23209 ∧
    gamma interp S gClean23209 (dhPk (tRnd 24 32)) = dhsAPub_23209 ∧
    gamma interp S gClean23209 (dhPk (tRnd 38 32)) = dhsBPub_23209 := by
  obtain ⟨h0, h5, h10, _, h22, _, h24, _, _, h38⟩ := gamma_gClean23209_rands interp S
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨⟨hl0, hl5⟩, hl10⟩, hl22⟩, _⟩, hl24⟩, _⟩, hl38⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gamma_dhPk_real S gClean23209 hReal (h0.symm ▸ hl0), h0]; rfl
  · rw [gamma_dhPk_real S gClean23209 hReal (h5.symm ▸ hl5), h5]; rfl
  · rw [gamma_dhPk_real S gClean23209 hReal (h10.symm ▸ hl10), h10]; rfl
  · show gamma interp S gClean23209 (dhPk (tRnd 22 32)) = ekAPub_23209
    rw [gamma_dhPk_real S gClean23209 hReal (h22.symm ▸ hl22), h22]; rfl
  · rw [gamma_dhPk_real S gClean23209 hReal (h24.symm ▸ hl24), h24]; rfl
  · rw [gamma_dhPk_real S gClean23209 hReal (h38.symm ▸ hl38), h38]; rfl

theorem gamma_kemEncap_fst_row0 {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) {pk e : DY.Bytes}
    (hpk : gamma interp S g pk = compKyberPk)
    (he : gamma interp S g e = compKyberE0) :
    gamma interp S g (DY.PQKem.kemEncap pk e).1 = compKyberCt0 := by
  have hpk_len : compKyberPk.length = 1568 :=
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk_length
  have he_len : compKyberE0.length = 32 :=
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length 32 _
  have hct_len : compKyberCt0.length = 1568 :=
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0_length
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, he_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.fst compKyberRow0_encaps_decaps.1
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.snd compKyberRow0_encaps_decaps.1
  rw [h1, h2] at henc
  unfold gamma gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp)
    (concretizeAll interp S g)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap]
  have he32 : (gamma interp S g e).length = 32 := he ▸ he_len
  change DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
    (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he32, ↓reduceIte, node]
  change ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).take 1568 = _
  rw [hpk, he, henc, Option.getD_some, List.take_left' hct_len]

theorem gamma_kemEncap_snd_row0 {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) {pk e : DY.Bytes}
    (hpk : gamma interp S g pk = compKyberPk)
    (he : gamma interp S g e = compKyberE0) :
    gamma interp S g (DY.PQKem.kemEncap pk e).2 = compKyberSs0 := by
  have hpk_len : compKyberPk.length = 1568 :=
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk_length
  have he_len : compKyberE0.length = 32 :=
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length 32 _
  have hct_len : compKyberCt0.length = 1568 :=
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0_length
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, he_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.fst compKyberRow0_encaps_decaps.1
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.snd compKyberRow0_encaps_decaps.1
  rw [h1, h2] at henc
  unfold gamma gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S)
    (concretizeAll interp S g)]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS]
  have he32 : (gamma interp S g e).length = 32 := he ▸ he_len
  change DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
    (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he32, ↓reduceIte, node]
  change ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568 = _
  rw [hpk, he, henc, Option.getD_some, List.drop_left' hct_len]

theorem gamma_gClean23209_o1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    gamma interp S gClean23209 o1Pure.ct = compKyberCt0 ∧
    gamma interp S gClean23209 o1Pure.keys.rk = rk0_23209 ∧
    gamma interp S gClean23209 o1Pure.keys.ck = ck0_23209 ∧
    gamma interp S gClean23209 o1Pure.keys.pqr = pqr_23209 := by
  obtain ⟨h0, h5, h10, h16, h22, h23, _, _, _, _⟩ := gamma_gClean23209_rands interp S
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨⟨hl0, hl5⟩, hl10⟩, hl22⟩, _⟩, _⟩, _⟩, _⟩
  have hpk16 : gamma interp S gClean23209 (DY.PQKem.kemPk (tRnd 16 64)) = compKyberPk := by
    unfold gamma; rw [gamma'_kemPk]; change S.kemPk (gamma interp S gClean23209 (tRnd 16 64)) = _
    rw [h16, hkpk]
  have hct : gamma interp S gClean23209 o1Pure.ct = compKyberCt0 :=
    gamma_kemEncap_fst_row0 S gClean23209 hReal hpk16 h23
  have hss : gamma interp S gClean23209
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 = compKyberSs0 :=
    gamma_kemEncap_snd_row0 S gClean23209 hReal hpk16 h23
  have hdh1 := gamma_agree_dhPk_real S gClean23209 hc hReal (h0.symm ▸ hl0) (h10.symm ▸ hl10)
  have hdh2 := gamma_agree_dhPk_real S gClean23209 hc hReal (h22.symm ▸ hl22) (h5.symm ▸ hl5)
  have hdh3 := gamma_agree_dhPk_real S gClean23209 hc hReal (h22.symm ▸ hl22) (h10.symm ▸ hl10)
  rw [h0, h10] at hdh1
  rw [h22, h5] at hdh2
  rw [h22, h10] at hdh3
  have hdisc : gamma interp S gClean23209 DY.Libsignal.PQXDH.discontinuity = discontinuityBytes :=
    gamma_literalToBytes_eq interp S gClean23209 _
  have hzero : gamma interp S gClean23209 DY.Libsignal.TripleRatchet.zeroSalt = zeroSaltBytes :=
    gamma_literalToBytes_eq interp S gClean23209 _
  have hinfo : gamma interp S gClean23209 DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLabelBytes := by
    unfold DY.Libsignal.PQXDH.pqxdhLabel DY.Libsignal.TripleRatchet.lit
    rw [gamma_literalToBytes_eq]; exact ofByteArray_toUTF8_eq _
  have hprk : gamma interp S gClean23209
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
        (pqxdhIkm (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
          (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32))
          (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
          (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2)) = prk0_23209 := by
    unfold pqxdhIkm
    rw [gamma_hmac_real S gClean23209 hReal, hzero,
        gamma_concat, gamma_concat, gamma_concat, gamma_concat,
        hdisc, hdh1, hdh2, hdh3, hss]
    rfl
  have hrk : gamma interp S gClean23209 o1Pure.keys.rk = rk0_23209 := by
    dsimp only [o1Pure, aliceAgreement, Option.map, pqxdhKdf]
    rw [gamma_hkdfBlock1_real S gClean23209 hReal, hprk, hinfo]; rfl
  have hck : gamma interp S gClean23209 o1Pure.keys.ck = ck0_23209 := by
    dsimp only [o1Pure, aliceAgreement, Option.map, pqxdhKdf]
    rw [gamma_hkdfBlock2_real S gClean23209 hReal, hprk, hinfo]; rfl
  have hpqr : gamma interp S gClean23209 o1Pure.keys.pqr = pqr_23209 := by
    dsimp only [o1Pure, aliceAgreement, Option.map, pqxdhKdf]
    rw [gamma_hkdfBlock3_real S gClean23209 hReal, hprk, hinfo]; rfl
  exact ⟨hct, hrk, hck, hpqr⟩

private theorem cert_trWire_23209_beq :
    (trWireBytes pqAddrFast canonicalVariation
      { version := (4 : UInt8).toNat
        ratchetKey := Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.pSent23209.inner.senderRatchetKey.bytes.toList
        counter := (0 : UInt32).toNat
        previousCounter := (0 : UInt32).toNat
        ciphertext := Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.pSent23209.inner.ciphertext }
      Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.pSent23209.inner.pqRatchet == wire1_23209) = true := by
  rfl_kernel

theorem trWireBytes_23209_eq :
    trWireBytes pqAddrFast canonicalVariation
      { version := (4 : UInt8).toNat
        ratchetKey := dhsAPub_23209
        counter := (0 : UInt32).toNat
        previousCounter := (0 : UInt32).toNat
        ciphertext := ct0_23209 }
      pqMsg1_23209 = wire1_23209 := by
  obtain ⟨_, _, _, _, _, _, _, hrk, _, _, hct, hpq, _, _⟩ := cert_pSent23209_props
  rw [← hrk, ← hct, ← hpq]
  exact beq_iff_eq.mp cert_trWire_23209_beq

private theorem cert_cipher_iv_lens :
    (cipherKey0_23209.length == 32) && decide (16 ≤ iv0_23209.length) = true := by
  have hck : cipherKey0_23209.length = 32 := by
    unfold cipherKey0_23209
      Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.candCipherKey
      Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock1Fast
    exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hmacSha256Fast_length _ _
  have hiv : iv0_23209.length = 32 := by
    unfold iv0_23209
      Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real.candIv
      Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast
    simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq]
    exact Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hmacSha256Fast_length _ _
  rw [hck, hiv]
  rfl

theorem gamma_gClean23209_enc1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    gamma interp S gClean23209 key0Pure = salt1_23209 ∧
    gamma interp S gClean23209 stA0Pure.spqr = spqrA0_23209 ∧
    gamma interp S gClean23209 (pqMsg1Pure 64) = pqMsg1_23209 ∧
    gamma interp S gClean23209 (stA1Pure 64).spqr = spqrA1_23209 ∧
    gamma interp S gClean23209 stA0Pure.rk = rkA0_23209 ∧
    gamma interp S gClean23209 stA0Pure.cks = cksA0_23209 ∧
    gamma interp S gClean23209 (stA1Pure 64).cks = cksA1_23209 ∧
    gamma interp S gClean23209 (encSig1Pure 64).2.ciphertext = ct0_23209 ∧
    gamma interp S gClean23209 (encSig1Pure 64).2.wire = wire1_23209 ∧
    gamma interp S gClean23209 (encSig1Pure 64).2.mac = mac1_23209 ∧
    gamma interp S gClean23209 (encMsg1Pure 64) = wire1_23209 ++ mac1_23209 := by
  obtain ⟨_, _, h10, _, _, _, h24, h31, h32, _⟩ := gamma_gClean23209_rands interp S
  obtain ⟨hpk0, hpk5, _, _, hpk24, _⟩ := gamma_gClean23209_pks S hReal
  obtain ⟨_, hrk0, _, hpqr0⟩ := gamma_gClean23209_o1 hc hReal hkpk
  have hl := cert_gClean_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨_, hl10⟩, _⟩, _⟩, hl24⟩, _⟩, _⟩
  have ha2b : gamma interp S gClean23209 spqrA2B = [0#8] := by
    unfold spqrA2B DY.Spqr.encodeSpqrDirectionParams
    rw [gamma_literalToBytes_eq]; rfl
  have ha2b_eq : ([0#8] : HwBytes) = spqrA2BBytes := rfl
  have hidx1 : gamma interp S gClean23209 (DY.Spqr.encodeSpqrIndexTerm 1) = spqrIdx1Bytes := by
    unfold DY.Spqr.encodeSpqrIndexTerm
    rw [gamma_literalToBytes_eq]; rfl
  have hkey0 : gamma interp S gClean23209 key0Pure = salt1_23209 := by
    unfold key0Pure
    rw [gamma_spqrChainKey_real interp gClean23209 hSpqr, hpqr0, ha2b, ha2b_eq, hidx1]; rfl
  have hinitA : gamma interp S gClean23209 stA0Pure.spqr = spqrA0_23209 := by
    dsimp only [stA0Pure, aliceSt]
    rw [gamma_spqrInit_real interp gClean23209 hSpqr, hpqr0, ha2b]; rfl
  have hpqMsg1 : gamma interp S gClean23209 (pqMsg1Pure 64) = pqMsg1_23209 := by
    unfold pqMsg1Pure
    exact gamma_spqrSendMsg_23209 interp gClean23209 hSpqr hinitA h32
  have hspqr1 : gamma interp S gClean23209 (stA1Pure 64).spqr = spqrA1_23209 := by
    dsimp only [stA1Pure, encSt]
    exact gamma_spqrSendState_23209 interp gClean23209 hSpqr hinitA h32
  have hwr : gamma interp S gClean23209 (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") =
      whisperRatchetBytes := by
    unfold DY.Libsignal.TripleRatchet.lit
    rw [gamma_literalToBytes_eq]; exact ofByteArray_toUTF8_eq _
  have hwmk : gamma interp S gClean23209 (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") =
      localWhisperMessageKeysBytes := by
    unfold DY.Libsignal.TripleRatchet.lit
    rw [gamma_literalToBytes_eq]; exact ofByteArray_toUTF8_eq _
  have hdhA := gamma_agree_dhPk_real S gClean23209 hc hReal (h24.symm ▸ hl24) (h10.symm ▸ hl10)
  rw [h24, h10] at hdhA
  have hstA0_rk : gamma interp S gClean23209 stA0Pure.rk = rkA0_23209 := by
    have heq : stA0Pure.rk = DY.Libsignal.TripleRatchet.hkdfBlock1
        (DY.Libsignal.TripleRatchet.hmac o1Pure.keys.rk
          (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)))
        (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") := rfl
    rw [heq, gamma_hkdfBlock1_real S gClean23209 hReal, gamma_hmac_real S gClean23209 hReal,
        hrk0, hdhA, hwr]; rfl
  have hstA0_cks : gamma interp S gClean23209 stA0Pure.cks = cksA0_23209 := by
    have heq : stA0Pure.cks = DY.Libsignal.TripleRatchet.hkdfBlock2
        (DY.Libsignal.TripleRatchet.hmac o1Pure.keys.rk
          (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)))
        (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") := rfl
    rw [heq, gamma_hkdfBlock2_real S gClean23209 hReal, gamma_hmac_real S gClean23209 hReal,
        hrk0, hdhA, hwr]; rfl
  have hstA1_cks : gamma interp S gClean23209 (stA1Pure 64).cks = cksA1_23209 := by
    dsimp only [stA1Pure, encSt, kdfCk]
    rw [gamma_hmac_real S gClean23209 hReal, hstA0_cks, gamma_litByte_eq]; rfl
  have hseed0 : gamma interp S gClean23209 (kdfCk stA0Pure.cks).2 = seed0_23209 := by
    dsimp only [kdfCk]
    rw [gamma_hmac_real S gClean23209 hReal, hstA0_cks, gamma_litByte_eq]; rfl
  have hck0 : gamma interp S gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey =
      cipherKey0_23209 := by
    dsimp only [trMsgKeys]
    rw [gamma_hkdfBlock1_real S gClean23209 hReal, gamma_hmac_real S gClean23209 hReal,
        hkey0, hseed0, hwmk]; rfl
  have hiv0 : gamma interp S gClean23209 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv =
      iv0_23209 := by
    dsimp only [trMsgKeys]
    rw [gamma_hkdfBlock3_real S gClean23209 hReal, gamma_hmac_real S gClean23209 hReal,
        hkey0, hseed0, hwmk]; rfl
  have hcil := cert_cipher_iv_lens
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcil
  have hct1 : gamma interp S gClean23209 (encSig1Pure 64).2.ciphertext = ct0_23209 := by
    dsimp only [encSig1Pure, encSig]
    rw [gamma_symEnc_real S gClean23209 hReal (hck0.symm ▸ hcil.1) (hiv0.symm ▸ hcil.2),
        hck0, hiv0, h31]; rfl
  have hwire1 : gamma interp S gClean23209 (encSig1Pure 64).2.wire = wire1_23209 := by
    have heq : (encSig1Pure 64).2.wire = DY.TrWire.trWireMsg messageVersion (dhPk (tRnd 24 32))
        0 0 (encSig1Pure 64).2.ciphertext (pqMsg1Pure 64) DY.TrWire.canonicalVariation := rfl
    have haddr : gClean23209.addr (DY.TrWire.trWireMsg messageVersion (dhPk (tRnd 24 32))
        0 0 (encSig1Pure 64).2.ciphertext (pqMsg1Pure 64) DY.TrWire.canonicalVariation) =
        pqAddrFast := by
      dsimp only [gClean23209]; rw [isVer4Wire_trWireMsg]; rfl
    rw [heq]; unfold gamma
    rw [gamma'_trWireMsg interp S gClean23209]
    dsimp only [node]
    change trWireBytes (gClean23209.addr _) DY.TrWire.canonicalVariation
      { version := messageVersion.toNat
        ratchetKey := gamma interp S gClean23209 (dhPk (tRnd 24 32))
        counter := (0 : UInt32).toNat
        previousCounter := (0 : UInt32).toNat
        ciphertext := gamma interp S gClean23209 (encSig1Pure 64).2.ciphertext }
      (gamma interp S gClean23209 (pqMsg1Pure 64)) = wire1_23209
    rw [haddr, hpk24, hct1, hpqMsg1]
    exact trWireBytes_23209_eq
  have hserA : gamma interp S gClean23209 stA0Pure.myIk = 0x05#8 :: ikAPub_23209 := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk,
      DY.Libsignal.PQXDH.encodeEC]
    rw [gamma_concat, gamma_litByte_eq, hpk0]; rfl
  have hserB : gamma interp S gClean23209 stA0Pure.peerIk = 0x05#8 :: ikBPub_23209 := by
    dsimp only [stA0Pure, aliceSt, o1Pure, DY.Libsignal.PQXDH.serializedIk,
      DY.Libsignal.PQXDH.encodeEC]
    rw [gamma_concat, gamma_litByte_eq, hpk5]; rfl
  have hmac1 : gamma interp S gClean23209 (encSig1Pure 64).2.mac = mac1_23209 := by
    change gamma interp S gClean23209
      (DY.Libsignal.TripleRatchet.computeMac
        (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
        stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire) = mac1_23209
    rw [gamma_computeMac_trMsgKeys_real S gClean23209 hReal, hkey0, hseed0, hserA, hserB, hwire1]
    exact cert_pSent23209_props.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  have henc1 : gamma interp S gClean23209 (encMsg1Pure 64) = wire1_23209 ++ mac1_23209 := by
    show gamma interp S gClean23209
      (DY.Concat.concat (encSig1Pure 64).2.wire (encSig1Pure 64).2.mac) = _
    rw [gamma_concat, hwire1, hmac1]
  exact ⟨hkey0, hinitA, hpqMsg1, hspqr1, hstA0_rk, hstA0_cks, hstA1_cks,
         hct1, hwire1, hmac1, henc1⟩

/-! ## 3. Clean 5-Step Symbolic Prefix (`ssClean5`, `t8Clean`, `t9Clean`, `visClean5`) -/

@[expose] def m3Leak : Step := .exposeKey "alice" 36 .cks
@[expose] def m4Leak : Step := .exposeSpqr "alice" 36
@[expose] def ssClean5 (cl₁ : Nat) : List Step := ssClean3 cl₁ ++ [m3Leak, m4Leak]

@[expose] def t8Clean (cl₁ : Nat) : ExecTrace :=
  ((t7Clean cl₁).append
    (EvT (.ExposedCKs ((stA1Pure cl₁).sessionInfo "alice")
      (stA1Pure cl₁).cks (stA1Pure cl₁).ns (stA1Pure cl₁).rIdx))).append
    (NetE (stA1Pure cl₁).cks)

@[expose] def t9Clean (cl₁ : Nat) : ExecTrace :=
  ((t8Clean cl₁).append
    (EvT (.ExposedSpqr ((stA1Pure cl₁).sessionInfo "alice")
      (stA1Pure cl₁).spqr (stA1Pure cl₁).rIdx))).append
    (NetE (stA1Pure cl₁).spqr)

@[expose] def leakVis3 (cl₁ : Nat) : VisEntry := ⟨.leak, [(stA1Pure cl₁).cks], .leakRecord, some 47⟩
@[expose] def leakVis4 (cl₁ : Nat) : VisEntry := ⟨.leak, [(stA1Pure cl₁).spqr], .leakRecord, some 49⟩
@[expose] def visClean5 (cl₁ : Nat) : List VisEntry := visClean3 cl₁ ++ [leakVis3 cl₁, leakVis4 cl₁]

theorem t8Clean_length (cl₁ : Nat) : (t8Clean cl₁).length = 49 := by
  simp only [t8Clean, length_append_entry_eq, t7Clean_length]

theorem t9Clean_length (cl₁ : Nat) : (t9Clean cl₁).length = 51 := by
  simp only [t9Clean, length_append_entry_eq, t8Clean_length]

theorem t7Clean_le_t8Clean (cl₁ : Nat) : t7Clean cl₁ ≤ t8Clean cl₁ :=
  DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)

theorem t8Clean_le_t9Clean (cl₁ : Nat) : t8Clean cl₁ ≤ t9Clean cl₁ :=
  DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)

theorem t6Clean_at_36_stA1 (cl₁ : Nat) :
    (t6Clean cl₁).at? 36 = some (StT "alice" (stA1Pure cl₁)) := by
  unfold t6Clean encTrCl; dsimp only
  rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, t5_length])]
  rw [at?_append_eq_self _ _ (by simp [length_append_entry_eq, t5_length])]
  have hr : ∀ t n, randTerm t n = tRnd t n := fun _ _ => rfl
  have h32 : t5.length + 1 = 32 := by rw [t5_length]
  rw [h32, hr]; rfl

theorem t7Clean_at_36_stA1 (cl₁ : Nat) :
    (t7Clean cl₁).at? 36 = some (StT "alice" (stA1Pure cl₁)) :=
  Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some (t6Clean_le_t7Clean cl₁) (t6Clean_at_36_stA1 cl₁)

theorem t8Clean_at_36_stA1 (cl₁ : Nat) :
    (t8Clean cl₁).at? 36 = some (StT "alice" (stA1Pure cl₁)) :=
  Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some (t7Clean_le_t8Clean cl₁) (t7Clean_at_36_stA1 cl₁)

private theorem t8Clean_trState_above_36 (cl₁ : Nat) (j : Nat) (hj : 37 ≤ j) :
    ((t8Clean cl₁).at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) =
    if j = 46 then some (StT "bob" (stB1Pure cl₁)) else none := by
  unfold t8Clean t7Clean bobTr0 t6Clean encTrCl
  repeat first
    | rw [at?_append_other_eq
        (E₂ := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, t5_length, Nat.add_assoc]
  have hnone : (t5.at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) = none :=
    Symbolic.Swarm.CREF.at?_ge_length t5 (by rw [t5_length]; omega)
  rw [hnone]
  have h36 : j ≠ 36 := by omega
  by_cases h46 : j = 46 <;> simp [h46, h36]

theorem isCurrentSnapshot_t7Clean_36 (cl₁ : Nat) :
    isCurrentSnapshot (t7Clean cl₁) 36 = true := by
  unfold isCurrentSnapshot getStoredLocalStateAt?
  rw [t7Clean_at_36_stA1, t7Clean_length]
  dsimp only [Option.map, StT]
  change (List.range' 37 10).all _ = true
  rw [List.all_eq_true]
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  have hat : ((t7Clean cl₁).at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) =
      ((t8Clean cl₁).at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) := by
    unfold t8Clean
    rw [at?_append_of_lt _ _ (by rw [length_append_entry_eq, t7Clean_length]; omega),
        at?_append_of_lt _ _ (by rw [t7Clean_length]; omega)]
  rw [hat, t8Clean_trState_above_36 cl₁ j (by omega)]
  by_cases h46 : j = 46 <;> simp [h46, StT]

theorem isCurrentSnapshot_t8Clean_36 (cl₁ : Nat) :
    isCurrentSnapshot (t8Clean cl₁) 36 = true := by
  unfold isCurrentSnapshot getStoredLocalStateAt?
  rw [t8Clean_at_36_stA1, t8Clean_length]
  dsimp only [Option.map, StT]
  change (List.range' 37 12).all _ = true
  rw [List.all_eq_true]
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  rw [t8Clean_trState_above_36 cl₁ j (by omega)]
  by_cases h46 : j = 46 <;> simp [h46, StT]

theorem m3Leak_props (cl₁ : Nat) :
    m3Leak.PreCond (t7Clean cl₁) ∧
    m3Leak.LocalOk (t7Clean cl₁) ∧
    m3Leak.ok (t7Clean cl₁) = true ∧
    m3Leak.next (t7Clean cl₁) = t8Clean cl₁ ∧
    stepView m3Leak (t7Clean cl₁) false = [leakVis3 cl₁] := by
  have hpre : m3Leak.PreCond (t7Clean cl₁) := by
    unfold m3Leak Step.PreCond Step.toInput
    exact (stepIn_preCond_iff DY.Libsignal.TripleRatchet.exposeKey.reachability
      ("alice", 36, .cks) (t7Clean cl₁)).mpr trivial
  have hloc : m3Leak.LocalOk (t7Clean cl₁) := isCurrentSnapshot_t7Clean_36 cl₁
  have hruns : Runs (DY.Libsignal.TripleRatchet.exposeKey "alice" 36 .cks)
      (t7Clean cl₁) 48 (t8Clean cl₁) := by
    unfold DY.Libsignal.TripleRatchet.exposeKey
    refine Runs.bind (Runs.getLocalState (t7Clean_at_36_stA1 cl₁)) ?_
    dsimp only
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine ⟨?_, (Runs.sendMessage _ _).2⟩
    rw [(Runs.sendMessage _ _).1]
    simp [length_append_entry_eq, t7Clean_length]
  have hok : m3Leak.ok (t7Clean cl₁) = true := by
    unfold m3Leak Step.ok Step.toInput; erw [stepIn_ok, hruns.1]; rfl
  have hnext : m3Leak.next (t7Clean cl₁) = t8Clean cl₁ := by
    unfold m3Leak Step.next Step.toInput; erw [stepIn_next]; exact hruns.2
  refine ⟨hpre, hloc, hok, hnext, ?_⟩
  unfold stepView
  rw [hok]
  dsimp only [m3Leak, ↓reduceIte]
  change ([] : List VisEntry) ++ exposures (t7Clean cl₁) (m3Leak.next (t7Clean cl₁)) = [leakVis3 cl₁]
  rw [hnext, List.nil_append]
  unfold exposures DY.Libsignal.Composed.Refinement.newIndices
  rw [t7Clean_length, t8Clean_length]
  change ((List.range' 47 2).filterMap (pqExposureAt (t8Clean cl₁))) ++
      ((List.range' 47 2).filterMap (trExposureAt (t8Clean cl₁))) = _
  dsimp only [List.range', List.filterMap]
  have hpq47 : pqExposureAt (t8Clean cl₁) 47 = none := by
    unfold pqExposureAt; rw [getEventAt_eq_at? PQXDHEvent]
    unfold t8Clean
    rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        Symbolic.Swarm.CREF.at?_ge_length (t7Clean cl₁) (by rw [t7Clean_length])]
  have hpq48 : pqExposureAt (t8Clean cl₁) 48 = none := by
    unfold pqExposureAt; rw [getEventAt_eq_at? PQXDHEvent]
    unfold t8Clean
    rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        Symbolic.Swarm.CREF.at?_ge_length (t7Clean cl₁) (by rw [t7Clean_length]; omega)]
  have htr47 : trExposureAt (t8Clean cl₁) 47 = some (leakVis3 cl₁) := by
    unfold trExposureAt
    have hs48 : (t8Clean cl₁).getMessageSentAt 48 = some (stA1Pure cl₁).cks := by
      apply getMessageSentAt_of_at?_net
      unfold t8Clean
      exact at?_append_eq_self _ _ (by simp [length_append_entry_eq, t7Clean_length])
    have he47 : (t8Clean cl₁).getEventAt TREvent 47 =
        some (.ExposedCKs ((stA1Pure cl₁).sessionInfo "alice")
          (stA1Pure cl₁).cks (stA1Pure cl₁).ns (stA1Pure cl₁).rIdx) := by
      rw [getEventAt_eq_at? TREvent]; unfold t8Clean
      rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl,
          at?_append_eq_self _ _ (by rw [t7Clean_length])]; rfl
    rw [hs48, he47]; rfl
  have htr48 : trExposureAt (t8Clean cl₁) 48 = none := by
    unfold trExposureAt; rw [getEventAt_eq_at? TREvent]; unfold t8Clean
    rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl,
        at?_append_same_eq (fun _ => rfl), t7Clean_length, if_neg' (by decide),
        Symbolic.Swarm.CREF.at?_ge_length (t7Clean cl₁) (by rw [t7Clean_length]; omega)]
  rw [hpq47, hpq48, htr47, htr48]; rfl

theorem m4Leak_props (cl₁ : Nat) :
    m4Leak.PreCond (t8Clean cl₁) ∧
    m4Leak.LocalOk (t8Clean cl₁) ∧
    m4Leak.ok (t8Clean cl₁) = true ∧
    m4Leak.next (t8Clean cl₁) = t9Clean cl₁ ∧
    stepView m4Leak (t8Clean cl₁) false = [leakVis4 cl₁] := by
  have hpre : m4Leak.PreCond (t8Clean cl₁) := by
    unfold m4Leak Step.PreCond Step.toInput
    exact (stepIn_preCond_iff DY.Libsignal.TripleRatchet.exposeSpqr.reachability
      ("alice", 36) (t8Clean cl₁)).mpr trivial
  have hloc : m4Leak.LocalOk (t8Clean cl₁) := isCurrentSnapshot_t8Clean_36 cl₁
  have hruns : Runs (DY.Libsignal.TripleRatchet.exposeSpqr "alice" 36)
      (t8Clean cl₁) 50 (t9Clean cl₁) := by
    unfold DY.Libsignal.TripleRatchet.exposeSpqr
    refine Runs.bind (Runs.getLocalState (t8Clean_at_36_stA1 cl₁)) ?_
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine ⟨?_, (Runs.sendMessage _ _).2⟩
    rw [(Runs.sendMessage _ _).1]
    simp [length_append_entry_eq, t8Clean_length]
  have hok : m4Leak.ok (t8Clean cl₁) = true := by
    unfold m4Leak Step.ok Step.toInput; erw [stepIn_ok, hruns.1]; rfl
  have hnext : m4Leak.next (t8Clean cl₁) = t9Clean cl₁ := by
    unfold m4Leak Step.next Step.toInput; erw [stepIn_next]; exact hruns.2
  refine ⟨hpre, hloc, hok, hnext, ?_⟩
  unfold stepView
  rw [hok]
  dsimp only [m4Leak, ↓reduceIte]
  change ([] : List VisEntry) ++ exposures (t8Clean cl₁) (m4Leak.next (t8Clean cl₁)) = [leakVis4 cl₁]
  rw [hnext, List.nil_append]
  unfold exposures DY.Libsignal.Composed.Refinement.newIndices
  rw [t8Clean_length, t9Clean_length]
  change ((List.range' 49 2).filterMap (pqExposureAt (t9Clean cl₁))) ++
      ((List.range' 49 2).filterMap (trExposureAt (t9Clean cl₁))) = _
  dsimp only [List.range', List.filterMap]
  have hpq49 : pqExposureAt (t9Clean cl₁) 49 = none := by
    unfold pqExposureAt; rw [getEventAt_eq_at? PQXDHEvent]; unfold t9Clean
    rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        Symbolic.Swarm.CREF.at?_ge_length (t8Clean cl₁) (by rw [t8Clean_length])]
  have hpq50 : pqExposureAt (t9Clean cl₁) 50 = none := by
    unfold pqExposureAt; rw [getEventAt_eq_at? PQXDHEvent]; unfold t9Clean
    rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
        Symbolic.Swarm.CREF.at?_ge_length (t8Clean cl₁) (by rw [t8Clean_length]; omega)]
  have htr49 : trExposureAt (t9Clean cl₁) 49 = some (leakVis4 cl₁) := by
    unfold trExposureAt
    have hs50 : (t9Clean cl₁).getMessageSentAt 50 = some (stA1Pure cl₁).spqr := by
      apply getMessageSentAt_of_at?_net
      unfold t9Clean
      exact at?_append_eq_self _ _ (by simp [length_append_entry_eq, t8Clean_length])
    have he49 : (t9Clean cl₁).getEventAt TREvent 49 =
        some (.ExposedSpqr ((stA1Pure cl₁).sessionInfo "alice")
          (stA1Pure cl₁).spqr (stA1Pure cl₁).rIdx) := by
      rw [getEventAt_eq_at? TREvent]; unfold t9Clean
      rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl,
          at?_append_eq_self _ _ (by rw [t8Clean_length])]; rfl
    rw [hs50, he49]; rfl
  have htr50 : trExposureAt (t9Clean cl₁) 50 = none := by
    unfold trExposureAt; rw [getEventAt_eq_at? TREvent]; unfold t9Clean
    rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl,
        at?_append_same_eq (fun _ => rfl), t8Clean_length, if_neg' (by decide),
        Symbolic.Swarm.CREF.at?_ge_length (t8Clean cl₁) (by rw [t8Clean_length]; omega)]
  rw [hpq49, hpq50, htr49, htr50]; rfl

theorem runTrace_ssClean5 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat) :
    runTrace r (ssClean5 cl₁) = t9Clean cl₁ := by
  unfold runTrace ssClean5 ssClean3
  rw [setupTrace_eq_t4 ha hb hopk]
  dsimp only [List.cons_append, List.nil_append, runSteps]
  rw [m0_next_false, (m1Clean_props cl₁).2.2.1, m2Clean_next,
      (m3Leak_props cl₁).2.2.2.1, (m4Leak_props cl₁).2.2.2.1]

theorem storedSecrets_t9Clean (cl₁ : Nat) : storedSecrets (t9Clean cl₁) = pqSecrets7003 := by
  have hc : storedSecrets (t9Clean cl₁) = storedSecrets (t7Clean cl₁) := by
    unfold t9Clean t8Clean; simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact hc.trans (storedSecrets_t7Clean cl₁)

theorem storedStates_t9Clean {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat) :
    storedStates r (t9Clean cl₁) =
      [⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure cl₁⟩, ⟨"bob", stB1Pure cl₁⟩] := by
  have ht4 : (setupTrace r).length = 22 := by
    rw [setupTrace_eq_t4 ha hb hopk, t4_length]
  unfold t9Clean t8Clean
  repeat rw [storedStates_append _ _ _
    (by simp -failIfUnchanged only [length_append_entry_eq, ht4, t7Clean_length]; omega)]
  rw [storedStates_t7Clean ha hb hopk]
  rfl

theorem honestSaltsOf_ssClean5 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat) :
    honestSaltsOf r (ssClean5 cl₁) = [DY.Spqr.zeroKey, key0Pure] := by
  have h3 := honestSaltsOf_ssClean3 ha hb hopk cl₁
  have htail : ∀ tr, honestKeysOf tr [m3Leak, m4Leak] = [] := fun _ => rfl
  have happ : ∀ (a b : List Step) (tr : ExecTrace),
      honestKeysOf tr (a ++ b) = honestKeysOf tr a ++ honestKeysOf (runSteps a tr) b := by
    intro a b tr
    induction a generalizing tr with
    | nil => rfl
    | cons s a ih => simp only [List.cons_append, honestKeysOf, runSteps, ih, List.append_assoc]
  unfold honestSaltsOf ssClean5
  rw [happ, htail, List.append_nil]
  exact h3

theorem plaintextTerms_visClean5 (cl₁ : Nat) :
    plaintextTerms (visClean5 cl₁) = [tRnd 31 32] := by
  unfold plaintextTerms visClean5
  rw [List.filter_append, List.flatMap_append]
  have hnil : ([leakVis3 cl₁, leakVis4 cl₁].filter (·.kind == .pt)) = [] := rfl
  rw [hnil, List.flatMap_nil, List.append_nil]
  exact plaintextTerms_visClean3 cl₁

theorem sendTerms_visClean5 (cl₁ : Nat) :
    (((visClean5 cl₁).filter (·.kind == .send)).flatMap (·.terms)) =
      [o1Pure.ek, o1Pure.ct, encMsg1Pure cl₁] := by
  unfold visClean5
  rw [List.filter_append, List.flatMap_append]
  have hnil : ([leakVis3 cl₁, leakVis4 cl₁].filter (·.kind == .send)) = [] := rfl
  rw [hnil, List.flatMap_nil, List.append_nil]
  exact sendTerms_visClean3 cl₁

theorem noSkippedKeys_t9Clean (cl₁ : Nat) : NoSkippedKeys (t9Clean cl₁) := by
  intro i s pk n seed rIdx child hev
  rw [getEventAt_eq_at? TREvent] at hev
  unfold t9Clean t8Clean at hev
  rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl,
      at?_append_same_eq (fun _ => rfl),
      at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl,
      at?_append_same_eq (fun _ => rfl)] at hev
  simp only [length_append_entry_eq, t7Clean_length] at hev
  by_cases h49 : i = 47 + 1 + 1
  · simp [h49, EvT] at hev
  · by_cases h47 : i = 47
    · simp [h47, EvT] at hev
    · simp only [h49, h47, ↓reduceIte] at hev
      rw [← getEventAt_eq_at? TREvent] at hev
      exact noSkippedKeys_t7Clean cl₁ i s pk n seed rIdx child hev

end Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
