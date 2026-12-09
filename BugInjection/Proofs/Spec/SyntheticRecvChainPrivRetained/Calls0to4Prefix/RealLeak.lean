/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Inv0to2
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealShaNat
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519
import BugInjection.Proofs.Spec.Common443.CompRNbscTable
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.Nonvacuity
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Real-Primitive Calls `0..4` Prefix Inversion (`Calls0to4Prefix/RealLeak.lean`)

Generalizes the post-Call-4 (`rcprTrace.take 5`) invariants (`no_skippedKeyStored_take5_real` and
`alice_unique_snapshot_take5_real`) to any `ExternInterpretation` satisfying
`CliSetupMatchesRealPinned rcprSetup iw r`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Participant ExecTrace Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet
  (TRState TREvent RecvChain findRecvChain setRecvChain consumeMessageKey kdfCk
   createChain maxReceiverChains isCurrentSnapshot receiveSignalMsg
   messageDecrypt messageDecryptSkipped u32Max)
open DY.Libsignal.Refinement (x25519PublicKeySymbol x25519AgreementSymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds Move
   gamma clamp slice ecKey kyberKey leBytes randTerm rngEntry kyberCoinEntries
   setupTrace setupRandoms setupRandomsAt setupPublic secretBytes
   runTrace runSteps stepView bobVis decVis bobOpkPk received receivedPlaintext
   exposures GhostAndSemMatchSetup GhostWF StepsWF ModelRunWF
   BytesMatchEntry DrawsMatch OutputsMatch ReadsFaithfully
   PreKeyRecvMatches PreKeyRecvOpkMatches RunMatches MatchesEventsAt Explains
   runWrapped nextBundleIds)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.Swarm.COMPOSED.CompTrace
  (TRStEntry TRStE TREvE at?_append_cases proj_inj_eq at?_le_some run_bind_fst)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState rpkT_bobStart_inv bobStartTr
   rpkT_getMessageSentAt_of_at? rpkT_receiveSignalMsg_some)
open Symbolic.Swarm.CREF.CliPure (newRandoms_bobStartTr receivedPlaintext_bobStartTr)
open Symbolic.Swarm.CREF.TR
  (gamma_rand gamma_litByte gamma_concat gamma_hmac gamma_dhPk gamma_kemEncap_snd
   gamma_agree gamma_pqxdhIkm gamma_pqxdhKdf gamma_kdfCk_fst
   gamma_hkdfBlock1 gamma_hkdfBlock2 gamma_whisperRatchet)
open Symbolic.Swarm.CREF.TR.RecvDec
  (getLocalState_snd at?_eq_none_of_le at?_append_non_entry at?_stEntry_logSkippedKeysTr
   trDhRatchetState decRatchetPreTr decRatchetPreTr_length decTailTr decrypt_next_ratchet_eq
   newRandoms_decRatchet receivedPlaintext_decTailTr receivedPlaintext_decRatchetPreTr)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (Runs rnd encSt aliceOut RndE NetE StT)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB spkB pqskB t4 t4_reach)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (iniAliceStartTr iniAliceStartState aliceVis_iniAliceStartTr at?_trSt_iniAliceStartTr
   getMessageSentAt_of_netMsgAt)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519
  (x25519PubFast x25519PubFast_eq_ref x25519DhFast x25519DhFast_eq_ref)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealShaNat
  (hmacPureFast hmacPureFast_eq_byteSpecs hkdfBlock1PureFast hkdfBlock2PureFast)
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable (leBytes_bytesToNat)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberPk compKyberPk_length compKyberSk compKyberE0 compKyberE1
   compKyberCt0 compKyberCt1 compKyberCt1_length compKyberSs1 compKyberSs1_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber
  (kyberEncapsHybrid kyberEncapsHybrid_eq kyberDecapsHybrid kyberDecapsHybrid_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (sha256CompressFunction_real_eq interp_x25519Pub_real interp_x25519Dh_real
   x25519PubBytesFast x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprTrace rcprPubOfIdx rcprSecretIdx rcprDhByIdx CliSetupMatchesRealPinned)

attribute [local irreducible] ev

private theorem alice_pin_current_snapshot_here {tr : ExecTrace} {idxP stateIdx : Nat}
    {stP st : TRState}
    (hatP : (tr.at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩)
    (hmaxP : ∀ j s, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"alice", s⟩⟩)
    (hrole : ∀ i s, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", s⟩⟩ → s.initiator = true)
    (hst : ((DY.PersistentLocalState.getLocalState "alice" stateIdx : Traceful TRState).run tr).1 = some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) : stateIdx = idxP ∧ st = stP := by
  have hat := bks_stored_of_getLocalState hst
  have hle : stateIdx ≤ idxP := by by_contra hgt; exact hmaxP stateIdx st (by omega) hat
  by_cases hlt : stateIdx < idxP
  · have hf := Symbolic.Swarm.CREF.isCurrentSnapshot_false_of_later hat hatP hlt
      (by rw [hrole _ _ hatP, hrole _ _ hat])
    rw [hf] at hcur; cases hcur
  · obtain rfl : stateIdx = idxP := by omega
    rw [hatP] at hat; cases hat; exact ⟨rfl, rfl⟩

/-! ## 1. `CliSetupMatchesRealPinned` Setup Projections & Clean ModelRunWF -/

theorem r_names_of_realFit {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    r.alice = "alice" ∧ r.bob = "bob" := hfit.2.2

theorem setupTrace_eq_t4_real {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    setupTrace r = t4 := by
  have ⟨ha, hb⟩ := hfit.2.2
  unfold setupTrace; rw [ha, hb, hfit.1.1.2.1]; exact Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

theorem setupRandomsAt_of_realFit
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r (by rw [hfit.2.2.1, hfit.2.2.2]; decide)
  rw [hfit.1.1.2.1] at h; simpa using h

theorem setupRandoms_len_eq_real
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    (setupRandoms r).length = (if r.withOpk then 7 else 6) :=
  Symbolic.Swarm.CREF.TR.setupRandoms_length r (by rw [hfit.2.2.1, hfit.2.2.2]; decide)

theorem ghostAndSemMatchSetup_gClean_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} (cls : Nat → Nat)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean r cls) := by
  have hNe : r.alice ≠ r.bob := by rw [hfit.2.2.1, hfit.2.2.2]; decide
  have hrandAt := setupRandomsAt_of_realFit hfit
  have hc1 : ∀ p ∈ setupRandomsAt r, (gClean r cls).σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hrandAt]; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gClean_sigma_lt22 r cls (by decide)
  have hsig_eq : ∀ ts n, (ts, n) ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] →
      n ≠ 0 → gamma interp S (gClean r cls) (randTerm ts n) = gamma interp S g (randTerm ts n) := by
    intro ts n hm hn; have hm' : (ts, n) ∈ setupRandomsAt r := hrandAt ▸ hm
    unfold randTerm; rw [gamma_rand, gamma_rand]; simp only [hn, ↓reduceIte]
    exact (hc1 (ts, n) hm').trans (hCompat.1 (ts, n) hm').symm
  refine ⟨hc1, fun t ht => ?_, hCompat.2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [← hCompat.2.1 r.spkSigTerm (by simp)]; dsimp only [ProtocolSetup.spkSigTerm]
    rw [Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]; unfold DY.Libsignal.PQXDH.encodeEC
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat, gamma_litByte, gamma_litByte,
        gamma_dhPk, gamma_dhPk, hsig_eq 5 32 (by decide) (by decide),
        hsig_eq 11 64 (by decide) (by decide), hsig_eq 10 32 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkPubTerm (by simp)]; dsimp only [ProtocolSetup.pqpkPubTerm]
    rw [Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe,
        gamma_KemPk, gamma_KemPk, hsig_eq 16 64 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkSigTerm (by simp)]; dsimp only [ProtocolSetup.pqpkSigTerm]
    rw [Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]; unfold DY.Libsignal.PQXDH.encodeKEM
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat, gamma_litByte, gamma_litByte,
        gamma_KemPk, gamma_KemPk, hsig_eq 5 32 (by decide) (by decide),
        hsig_eq 17 64 (by decide) (by decide), hsig_eq 16 64 (by decide) (by decide)]

theorem gamma_kemPk_pqskB_gClean_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} (cls : Nat → Nat)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S g) :
    gamma interp S (gClean r cls) (DY.PQKem.kemPk pqskB) = rcprSetup.kyberPk := by
  have h6' := (ghostAndSemMatchSetup_gClean_real cls hfit hCompat).2.1 r.pqpkPubTerm (by simp)
  dsimp only [ProtocolSetup.pqpkPubTerm] at h6'
  have h6 := h6'.trans hfit.1.1.2.2.2.2.2.2.2.2.2.2.1
  rwa [Symbolic.Swarm.CREF.b1_setupPublic_6 r (by rw [hfit.2.2.1, hfit.2.2.2]; decide)] at h6

/-! ## 2. Fast Precompiled Real Kyber-1024 (`CompHooks0RealKyber` Row 1) & Real X25519 (`Fin 7`) -/

theorem rcprKyberPk_eq : rcprSetup.kyberPk = compKyberPk := beq_iff_eq.mp (by rfl_kernel)
theorem rcprKyberSk_eq : rcprSetup.kyberSec.drop 1 = compKyberSk := beq_iff_eq.mp (by rfl_kernel)
theorem ev0KyberEnt_eq_e1 : ev0KyberEnt = compKyberE1 := by rw [ev0KyberEnt_eq]; exact beq_iff_eq.mp (by rfl_kernel)
theorem rcprKyberCt0_eq_ct1 : rcprSetup.kyberCts.headD [] = compKyberCt1 := beq_iff_eq.mp (by rfl_kernel)

private theorem compKyberSk_len : compKyberSk.length = 3168 := by
  unfold compKyberSk
  rw [List.length_drop, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length]
private theorem compKyberE1_len : compKyberE1.length = 32 :=
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length 32 _

theorem interp_kyberEncaps_rcpr {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [rcprSetup.kyberPk, ev0KyberEnt] = some (compKyberCt1 ++ compKyberSs1) := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE1, compKyberE1_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyberPk, compKyberE1] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  rw [← kyberEncapsHybrid_eq] at henc
  have hhyb : kyberEncapsHybrid pkV eV =
      (⟨compKyberCt1, compKyberCt1_length⟩, ⟨compKyberSs1, compKyberSs1_length⟩) := by
    unfold kyberEncapsHybrid
    have hpk : (pkV.toList == compKyberPk) = true := beq_self_eq_true _
    have he0 : (eV.toList == compKyberE0) = false := by change (compKyberE1 == compKyberE0) = false; rfl_kernel
    have he1 : (eV.toList == compKyberE1) = true := beq_self_eq_true _
    simp only [hpk, he0, he1, ↓reduceIte, Bool.false_eq_true]
  rw [rcprKyberPk_eq, ev0KyberEnt_eq_e1, henc, hhyb]; rfl

theorem interp_kyberDecaps_rcpr {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberDecapsSymbol [rcprSetup.kyberSec.drop 1, compKyberCt1] = some compKyberSs1 := by
  let skV : List.Vector (BitVec 8) 3168 := ⟨compKyberSk, compKyberSk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨compKyberCt1, compKyberCt1_length⟩
  have hdec := hReal.2.2.2.2.2.2 skV ctV
  change interp kyberDecapsSymbol [compKyberSk, compKyberCt1] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec
  rw [← kyberDecapsHybrid_eq] at hdec
  have hhyb : kyberDecapsHybrid skV ctV = ⟨compKyberSs1, compKyberSs1_length⟩ := by
    unfold kyberDecapsHybrid
    have hsk : (skV.toList == compKyberSk) = true := beq_self_eq_true _
    have hc0 : (ctV.toList == compKyberCt0) = false := by change (compKyberCt1 == compKyberCt0) = false; rfl_kernel
    have hc1 : (ctV.toList == compKyberCt1) = true := beq_self_eq_true _
    simp only [hsk, hc0, hc1, ↓reduceIte, Bool.false_eq_true]; rfl
  rw [rcprKyberSk_eq, hdec, hhyb]; rfl

/-- Clamped 32-byte X25519 scalars indexed by `Fin 7` (matching `DefsI0.rcprSecretIdx`). -/
def rcprClampedOfIdx (i : Fin 7) : HwBytes :=
  match i.val with
  | 0 => leBytes 32 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318
  | 1 => leBytes 32 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00
  | 2 => leBytes 32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080
  | 3 => leBytes 32 0x549ffe504bfdab7f6ec624aa856858679cde98852e60034bba69ec90eb4fef88
  | 4 => leBytes 32 0x52461536c4ec47f2f627d8acad21a894997606a9f69e103e2b90d87b87062920
  | 5 => leBytes 32 0x6bc2db31b837085ac90af993ad2b2fbc7357b25cdbbcecb5fc2f976ba2f56960
  | _ => leBytes 32 0x7f62e60296fdfd995c0ef0e79e17027f62ee6dbfe35320b65c29f2075b719610

theorem rcprClampedOfIdx_length (i : Fin 7) : (rcprClampedOfIdx i).length = 32 := by revert i; decide

theorem rcprClampedOfIdx_clamp (i : Fin 7) : clamp (rcprClampedOfIdx i) = rcprClampedOfIdx i :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (show ((List.finRange 7).all fun k => clamp (rcprClampedOfIdx k) == rcprClampedOfIdx k) = true by rfl_kernel)
    i (List.mem_finRange i))

theorem eq_rcprClampedOfIdx_of_secretIdx {s : HwBytes} {i : Fin 7}
    (hs : rcprSecretIdx s = some i) : s = rcprClampedOfIdx i := by
  unfold rcprSecretIdx at hs
  by_cases hlen : (s.length == 32) = true
  · simp only [hlen, ↓reduceIte] at hs
    have hleb : leBytes 32 (Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.bytesToNat s) = s := by
      rw [← beq_iff_eq.mp hlen]; exact leBytes_bytesToNat s
    split_ifs at hs with h0 h1 h2 h3 h4 h5 h6 <;> cases hs <;> dsimp only [rcprClampedOfIdx]
    · rw [← beq_iff_eq.mp h0]; exact hleb.symm
    · rw [← beq_iff_eq.mp h1]; exact hleb.symm
    · rw [← beq_iff_eq.mp h2]; exact hleb.symm
    · rw [← beq_iff_eq.mp h3]; exact hleb.symm
    · rw [← beq_iff_eq.mp h4]; exact hleb.symm
    · rw [← beq_iff_eq.mp h5]; exact hleb.symm
    · rw [← beq_iff_eq.mp h6]; exact hleb.symm
  · simp only [Bool.not_eq_true] at hlen; simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hs; cases hs

private theorem rcprPub_cert :
    ((List.finRange 7).all fun i =>
      (x25519PubFast ⟨rcprClampedOfIdx i, rcprClampedOfIdx_length i⟩).toList == rcprPubOfIdx i) = true := by
  rfl_kernel

/-- The 7 unordered `(secretIdx, pubIdx)` X25519 DH pairs exercised by `rcpr`. -/
def rcprDhHitPair (i j : Fin 7) : Bool :=
  let lo := min i.val j.val; let hi := max i.val j.val
  (lo == 0 && hi == 2) || (lo == 1 && hi == 3) || (lo == 2 && hi == 3) ||
  (lo == 2 && hi == 4) || (lo == 4 && hi == 5) || (lo == 5 && hi == 6) || (lo == 5 && hi == 5)

private def rcprDhCertCheck (i j : Fin 7) : Bool :=
  !(rcprDhHitPair i j) ||
  ((x25519DhFast ⟨rcprClampedOfIdx i, rcprClampedOfIdx_length i⟩
    ⟨rcprPubOfIdx j, DefsI0.rcprPubOfIdx_length j⟩).toList == rcprDhByIdx i j)

private theorem rcprDhHitPair_cert :
    ((List.finRange 7).all fun i => (List.finRange 7).all fun j => rcprDhCertCheck i j) = true := by
  rfl_kernel

theorem real_pub_of_secretIdx {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {sk : HwBytes} {i : Fin 7}
    (hs : rcprSecretIdx (clamp sk) = some i) :
    (interp x25519PublicKeySymbol [clamp sk]).getD [] = rcprPubOfIdx i := by
  rw [eq_rcprClampedOfIdx_of_secretIdx hs]
  let secV : List.Vector (BitVec 8) 32 := ⟨rcprClampedOfIdx i, rcprClampedOfIdx_length i⟩
  have hpub := hReal.2.2.2.2.1 secV
  change interp x25519PublicKeySymbol [rcprClampedOfIdx i] =
    some (CryptoGames.RFC7748.x25519PubFromSecretRef secV).toList at hpub
  rw [hpub, Option.getD_some, ← x25519PubFast_eq_ref]
  exact beq_iff_eq.mp (List.all_eq_true.mp rcprPub_cert i (List.mem_finRange i))

theorem real_dh_of_idx {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {sk pk : HwBytes} {i j : Fin 7}
    (hs : rcprSecretIdx (clamp sk) = some i) (hp : pk = rcprPubOfIdx j)
    (hhit : rcprDhHitPair i j = true) :
    (interp x25519AgreementSymbol [clamp sk, pk]).getD [] = rcprDhByIdx i j := by
  subst hp; rw [eq_rcprClampedOfIdx_of_secretIdx hs]
  let secV : List.Vector (BitVec 8) 32 := ⟨rcprClampedOfIdx i, rcprClampedOfIdx_length i⟩
  let pubV : List.Vector (BitVec 8) 32 := ⟨rcprPubOfIdx j, DefsI0.rcprPubOfIdx_length j⟩
  have hdh := hReal.2.2.2.1 secV pubV
  change interp x25519AgreementSymbol [rcprClampedOfIdx i, rcprPubOfIdx j] =
    some (CryptoGames.RFC7748.x25519Ref secV pubV).toList at hdh
  rw [hdh, Option.getD_some, ← x25519DhFast_eq_ref]
  have hij := List.all_eq_true.mp (List.all_eq_true.mp rcprDhHitPair_cert i (List.mem_finRange i)) j (List.mem_finRange j)
  unfold rcprDhCertCheck at hij; rw [hhit] at hij; exact beq_iff_eq.mp hij

/-! ## 3. Real SHA-256 / HKDF Key Evaluation for Alice's Ratchet States -/

noncomputable section

private def wrLabelFastR : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "WhisperRatchet".toList.utf8Encode
private def pqLabelFastR : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toList.utf8Encode

private theorem str_toUTF8_eqR (s : String) : s.toUTF8 = s.toList.utf8Encode := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]

private def hkdfRootFast (rk dh : HwBytes) : HwBytes :=
  Symbolic.Swarm.CREF.TR.hkdfBlock1Bytes sha256CompressFast (ByteSpecs.hmacWith sha256CompressFast rk dh) wrLabelFastR
private def hkdfChainFast (rk dh : HwBytes) : HwBytes :=
  Symbolic.Swarm.CREF.TR.hkdfBlock2Bytes sha256CompressFast (ByteSpecs.hmacWith sha256CompressFast rk dh) wrLabelFastR

private theorem gamma_createChain_idx_real {interp : ExternInterpretation}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} {g : Ghost} {rk theirPk ourSk : Bytes} {i j : Fin 7}
    (hs : rcprSecretIdx (clamp (gamma interp S g ourSk)) = some i)
    (hp : gamma interp S g theirPk = rcprPubOfIdx j) (hhit : rcprDhHitPair i j = true) :
    gamma interp S g (createChain rk theirPk ourSk).1 = hkdfRootFast (gamma interp S g rk) (rcprDhByIdx i j) ∧
    gamma interp S g (createChain rk theirPk ourSk).2 = hkdfChainFast (gamma interp S g rk) (rcprDhByIdx i j) := by
  have hwr : Symbolic.Swarm.CREF.TR.whisperRatchetBytes = wrLabelFastR := by
    unfold Symbolic.Swarm.CREF.TR.whisperRatchetBytes wrLabelFastR; rw [str_toUTF8_eqR]
  change gamma interp S g (DY.Libsignal.TripleRatchet.hkdfBlock1
      (DY.Libsignal.TripleRatchet.hmac rk (agree theirPk ourSk)) (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")) = _ ∧
    gamma interp S g (DY.Libsignal.TripleRatchet.hkdfBlock2
      (DY.Libsignal.TripleRatchet.hmac rk (agree theirPk ourSk)) (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")) = _
  rw [gamma_hkdfBlock1, gamma_hkdfBlock2, gamma_hmac, gamma_agree interp hc.1, gamma_whisperRatchet, hwr,
      sha256CompressFunction_real_eq hReal, real_dh_of_idx hReal hs hp hhit]
  exact ⟨rfl, rfl⟩

private theorem ikASec_idxR : rcprSecretIdx (clamp rcprSetup.aliceId) = some ⟨0, by decide⟩ := beq_iff_eq.mp (by rfl_kernel)
private theorem ikBSec_idxR : rcprSecretIdx (clamp rcprSetup.bobId) = some ⟨1, by decide⟩ := beq_iff_eq.mp (by rfl_kernel)

private def cleanIkmBytesFast : HwBytes :=
  Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
    (rcprDhByIdx ⟨0, by decide⟩ ⟨2, by decide⟩) (rcprDhByIdx ⟨3, by decide⟩ ⟨1, by decide⟩)
    (rcprDhByIdx ⟨3, by decide⟩ ⟨2, by decide⟩) none compKyberSs1
private def cleanPrk0BytesFast : HwBytes := ByteSpecs.hmacWith sha256CompressFast (List.replicate 32 0#8) cleanIkmBytesFast
private def cleanRk0BytesFast : HwBytes := Symbolic.Swarm.CREF.TR.hkdfBlock1Bytes sha256CompressFast cleanPrk0BytesFast pqLabelFastR
private def cleanCk0BytesFast : HwBytes := Symbolic.Swarm.CREF.TR.hkdfBlock2Bytes sha256CompressFast cleanPrk0BytesFast pqLabelFastR
private def cleanRkA0BytesFast : HwBytes := hkdfRootFast cleanRk0BytesFast (rcprDhByIdx ⟨4, by decide⟩ ⟨2, by decide⟩)
private def cleanRkA1BytesFast : HwBytes := hkdfRootFast cleanRkA0BytesFast (rcprDhByIdx ⟨4, by decide⟩ ⟨5, by decide⟩)
private def cleanCkA1RawBytesFast : HwBytes := hkdfChainFast cleanRkA0BytesFast (rcprDhByIdx ⟨4, by decide⟩ ⟨5, by decide⟩)
private def cleanRkA2BytesFast : HwBytes := hkdfRootFast cleanRkA1BytesFast (rcprDhByIdx ⟨6, by decide⟩ ⟨5, by decide⟩)
private def cleanCksA2BytesFast : HwBytes := hkdfChainFast cleanRkA1BytesFast (rcprDhByIdx ⟨6, by decide⟩ ⟨5, by decide⟩)
private def cleanCkA1BytesFast : HwBytes := ByteSpecs.hmacWith sha256CompressFast cleanCkA1RawBytesFast [0x02#8]

private theorem hkdfBlock1PureFast_eq (prk info : HwBytes) :
    hkdfBlock1PureFast prk info = Symbolic.Swarm.CREF.TR.hkdfBlock1Bytes sha256CompressFast prk info :=
  hmacPureFast_eq_byteSpecs prk (info ++ [1#8])

private theorem hkdfBlock2PureFast_eq (prk info : HwBytes) :
    hkdfBlock2PureFast prk info = Symbolic.Swarm.CREF.TR.hkdfBlock2Bytes sha256CompressFast prk info := by
  unfold hkdfBlock2PureFast Symbolic.Swarm.CREF.TR.hkdfBlock2Bytes Symbolic.Swarm.CREF.TR.hkdfBlock1Bytes
  simp [forceListBV8_eq, hmacPureFast_eq_byteSpecs]

private theorem cleanBytesFast_eval_all :
    cleanRkA2BytesFast = rcprAliceRk4 ∧ ev4CoinsFast.take 32 = rcprAliceDhs4 ∧
    cleanCksA2BytesFast = rcprAliceCks4 ∧ cleanCk0BytesFast = rcprAliceCk0 ∧
    cleanCkA1BytesFast = rcprAliceCk1 := by
  have hCheck :
      (forceListBV8 (hmacPureFast (List.replicate 32 0#8) cleanIkmBytesFast) fun prk0 =>
       forceListBV8 (hkdfBlock1PureFast prk0 pqLabelFastR) fun rk0 =>
       forceListBV8 (hkdfBlock2PureFast prk0 pqLabelFastR) fun ck0 =>
       forceListBV8 (hkdfBlock1PureFast (hmacPureFast rk0 (rcprDhByIdx ⟨4, by decide⟩ ⟨2, by decide⟩)) wrLabelFastR) fun rkA0 =>
       forceListBV8 (hkdfBlock1PureFast (hmacPureFast rkA0 (rcprDhByIdx ⟨4, by decide⟩ ⟨5, by decide⟩)) wrLabelFastR) fun rkA1 =>
       forceListBV8 (hkdfBlock2PureFast (hmacPureFast rkA0 (rcprDhByIdx ⟨4, by decide⟩ ⟨5, by decide⟩)) wrLabelFastR) fun ckA1Raw =>
       forceListBV8 (hkdfBlock1PureFast (hmacPureFast rkA1 (rcprDhByIdx ⟨6, by decide⟩ ⟨5, by decide⟩)) wrLabelFastR) fun rkA2 =>
       forceListBV8 (hkdfBlock2PureFast (hmacPureFast rkA1 (rcprDhByIdx ⟨6, by decide⟩ ⟨5, by decide⟩)) wrLabelFastR) fun cksA2 =>
       forceListBV8 (hmacPureFast ckA1Raw [0x02#8]) fun ckA1 =>
       (rkA2 == rcprAliceRk4) && (ev4CoinsFast.take 32 == rcprAliceDhs4) &&
       (cksA2 == rcprAliceCks4) && (ck0 == rcprAliceCk0) && (ckA1 == rcprAliceCk1)) = true := by rfl_kernel
  simp only [forceListBV8_eq, hmacPureFast_eq_byteSpecs, hkdfBlock1PureFast_eq,
    hkdfBlock2PureFast_eq, Bool.and_eq_true, beq_iff_eq] at hCheck
  exact ⟨hCheck.1.1.1.1, hCheck.1.1.1.2, hCheck.1.1.2, hCheck.1.2, hCheck.2⟩

end

/-! ## 4. Interpretation-Parametric Peeling & Draw/Receive Helpers -/

inductive PeeledValidG (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (visAll : List VisEntry) :
    Nat → Option BundlePreKeyIds → ExecTrace → List PeeledCall → List Step → Prop where
  | nil {j initIds tr tail} : (∀ x ∈ tail, ∃ msg, x = .network msg) →
      PeeledValidG interp r S g visAll j initIds tr [] tail
  | cons {j initIds tr c cs rest} :
      (∀ x ∈ c.pre, ∃ msg, x = .network msg) →
      c.s.PreCond (runSteps c.pre tr) → c.s.LocalOk (runSteps c.pre tr) →
      RunMatches interp r S g (runSteps c.pre tr) c.s (ev j) c.v initIds →
      (∀ w ∈ c.v, w ∈ visAll) →
      PeeledValidG interp r S g visAll (j + 1) (nextBundleIds initIds (ev j))
        (c.s.next (runSteps c.pre tr)) cs rest →
      PeeledValidG interp r S g visAll j initIds tr (c :: cs) (c.pre ++ c.s :: rest)

theorem peel_evsRangeG {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry} :
    ∀ (n j : Nat) {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      j + n ≤ 5 → StepsWF ss tr →
      MatchesEventsAt interp r S g initIds tr ss (evsRange j (j + n)) vis →
      (∀ w ∈ vis, w ∈ visAll) →
      ∃ cs : List PeeledCall, cs.length = n ∧ PeeledValidG interp r S g visAll j initIds tr cs ss
  | 0, j, _, _, _, _, _, _, hm, _ => by
    rw [Nat.add_zero, evsRange_self] at hm
    cases hm with | nil hinv => exact ⟨[], rfl, .nil fun x hx => step_invisible_eq_network (hinv x hx)⟩
  | n + 1, j, _, _, _, _, hjn, hwf, hm, hsub => by
    rw [evsRange_lt (by omega)] at hm
    cases hm with
    | run0 _ hrej _ => exact False.elim (ev_not_rejected j (by omega) hrej)
    | @run1 _ _ pre s _ _ _ v vs hinv hrm hrest =>
      obtain ⟨hpre, hlok, hwf_tail⟩ := stepsWF_append_right pre hwf
      rw [show j + (n + 1) = (j + 1) + n by omega] at hrest
      obtain ⟨cs, hlen, hpv⟩ := peel_evsRangeG n (j + 1) (by omega) hwf_tail hrest
        (fun w hw => hsub w (List.mem_append_right _ hw))
      exact ⟨⟨pre, s, v⟩ :: cs, by simp [hlen], .cons (fun x hx => step_invisible_eq_network (hinv x hx))
        hpre hlok hrm (fun w hw => hsub w (List.mem_append_left _ hw)) hpv⟩

private theorem drawsMatch_single_pinG {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll rest : List VisEntry} {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll) (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch interp r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma interp S g (randTerm ts 32) = coins.take 32 := by
  obtain ⟨_, _, ⟨tail, hcoins⟩, hfa⟩ := hdr
  obtain ⟨p, ps, hbm, _, rfl⟩ := List.forall₂_cons_right_iff.mp hfa
  have hp_eq : gamma interp S g (randTerm ts 32) = p := List.singleton_inj.mp hbm.2
  have hp_len : p.length = 32 := by
    rw [← hp_eq, Symbolic.Proofs.Swarm.UA.XlateSteps.gamma_randTerm_eq _ _ _ _ _ (by decide)]
    exact hgwf.1 _ hmem rfl ts 32 (by decide) (by simp [rngEntry])
  change p ++ ps.flatten ++ tail = coins at hcoins
  rw [hp_eq, ← hcoins, List.append_assoc, ← hp_len, List.take_left]

private theorem forall₂_append_invG {α β : Type} {R : α → β → Prop} {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    xs.take ys₁.length ++ xs.drop ys₁.length = xs ∧
    List.Forall₂ R (xs.take ys₁.length) ys₁ ∧ List.Forall₂ R (xs.drop ys₁.length) ys₂ := by
  refine ⟨List.take_append_drop _ _, ?_⟩
  induction ys₁ generalizing xs with
  | nil => exact ⟨.nil, by simpa using h⟩
  | cons y ys₁ ih =>
    cases xs with | nil => cases h | cons x xs =>
      cases h with | cons hx hxs => obtain ⟨h1, h2⟩ := ih hxs; exact ⟨.cons hx h1, h2⟩

private theorem flatten_len_of_all_4G :
    ∀ {xs : List HwBytes}, (∀ x ∈ xs, x.length = 4) → xs.flatten.length = 4 * xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := flatten_len_of_all_4G (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hx, hxs]; omega

private theorem flatten_drop_4mul_head?G {xs : List HwBytes} (h4 : ∀ x ∈ xs, x.length = 4) :
    ∀ {j : Nat} (hj : j < xs.length), (xs.flatten.drop (4 * j)).head? = xs[j].head? := by
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    have hx4 : x.length = 4 := h4 x List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      cases x with | nil => simp at hx4 | cons _ _ => rfl
    | succ j' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show 4 * (j' + 1) = x.length + 4 * j' by omega,
          List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
      exact ih (fun y hy => h4 y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hj)

private theorem ev0_draws_pinG {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry} {ts0 : Nat} {anc : Option Nat}
    (hgwf : GhostWF g visAll)
    (hsub : ∀ w ∈ (rngEntry (randTerm ts0 32) :: kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]), w ∈ visAll)
    (hdr : DrawsMatch interp r S g
      (rngEntry (randTerm ts0 32) :: kyberCoinEntries (randTerm (ts0 + 1) 32) ++
        [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]) (ev 0).coins) :
    gamma interp S g (randTerm ts0 32) = slice (ev 0).coins 0 32 ∧
    gamma interp S g (randTerm (ts0 + 1) 32) = ev0KyberEnt ∧
    gamma interp S g (randTerm (ts0 + 2) 32) = slice (ev 0).coins 160 32 := by
  obtain ⟨pieces, _, ⟨tail_rem, hcoins_eq⟩, hrel⟩ := hdr
  simp only [List.cons_append] at hrel hsub
  rcases pieces with _ | ⟨p0, ps1⟩; · cases hrel
  cases hrel with | cons h0 hrel1 =>
  have hp0_eq : gamma interp S g (randTerm ts0 32) = p0 := by simpa [rngEntry] using h0.2
  have hp0_len : p0.length = 32 := by
    rw [← hp0_eq]; unfold randTerm; rw [gamma_rand]
    simpa using hgwf.1 _ (hsub _ List.mem_cons_self) rfl ts0 32 (by decide) (by simp [rngEntry])
  obtain ⟨hps1_split, hrel_kem, hrel_last⟩ := forall₂_append_invG hrel1
  have hkem_len : (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = 32 := by simp [kyberCoinEntries]
  rw [hkem_len] at hrel_kem hrel_last hps1_split
  set ps_kem := ps1.take 32
  rcases hdrop : ps1.drop 32 with _ | ⟨p33, _ | _⟩
  · rw [hdrop] at hrel_last; cases hrel_last
  · rw [hdrop] at hrel_last hps1_split
    cases hrel_last with | cons hlast _ =>
    have hp33_eq : gamma interp S g (randTerm (ts0 + 2) 32) = p33 := by simpa [rngEntry] using hlast.2
    have hp33_len : p33.length = 32 := by
      have hmem33 := hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
      rw [← hp33_eq]; unfold randTerm; rw [gamma_rand]
      simpa using hgwf.1 _ hmem33 rfl (ts0 + 2) 32 (by decide) (by simp [rngEntry])
    have hps_kem_len : ps_kem.length = 32 := hrel_kem.length_eq.trans hkem_len
    have hkem_item : ∀ (j : Nat) (hj : j < 32), (ps_kem[j]'(by omega)).length = 4 ∧
        (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 ∧
        (ps_kem[j]'(by omega)).head? = (gamma interp S g (randTerm (ts0 + 1) 32))[j]? := by
      intro j hj
      have hget := (List.forall₂_iff_get.mp hrel_kem).2 j (by omega) (by rw [hkem_len]; exact hj)
      simp only [List.get_eq_getElem, kyberCoinEntries, List.getElem_map, List.getElem_range] at hget
      obtain ⟨_, hlen4, t, ht_eq, hlen32, hhead⟩ := hget
      simp only [List.cons.injEq, and_true] at ht_eq; subst ht_eq; exact ⟨hlen4, hlen32, hhead⟩
    have hall4 : ∀ q ∈ ps_kem, q.length = 4 := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq; exact (hkem_item j (by omega)).1
    have hflat_kem_len : ps_kem.flatten.length = 128 := by rw [flatten_len_of_all_4G hall4, hps_kem_len]
    have hflat_eq : (p0 :: ps1).flatten = p0 ++ (ps_kem.flatten ++ p33) := by
      rw [← hps1_split]; simp [List.flatten_cons, List.flatten_append]
    obtain ⟨coins_Fact_len, _, _, hent_len, _, hent_idx⟩ := ev0_coins_facts
    rw [hflat_eq] at hcoins_eq
    have htail_nil : tail_rem = [] := List.eq_nil_of_length_eq_zero (by
      have hlen := congrArg List.length hcoins_eq
      simp only [List.length_append, hp0_len, hflat_kem_len, hp33_len, coins_Fact_len] at hlen; omega)
    rw [htail_nil, List.append_nil] at hcoins_eq
    refine ⟨hp0_eq.trans (by rw [← hcoins_eq]; unfold slice; simp only [List.drop_zero]; exact (List.take_left' hp0_len).symm),
      ?_, hp33_eq.trans (by
        rw [← hcoins_eq, ← List.append_assoc]; unfold slice
        rw [List.drop_left' (show (p0 ++ ps_kem.flatten).length = 160 by simp [hp0_len, hflat_kem_len]),
            List.take_of_length_le (by omega)])⟩
    have hlen_e1 := (hkem_item 0 (by decide)).2.1
    apply List.ext_getElem?; intro j
    by_cases hj : j < 32
    · have hcoins_drop : ((ev 0).coins.drop (32 + 4 * j)).head? = (ps_kem.flatten.drop (4 * j)).head? := by
        rw [← hcoins_eq, show 32 + 4 * j = p0.length + 4 * j by omega,
            List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
            Nat.add_sub_cancel_left, List.drop_append]
        cases hdk : ps_kem.flatten.drop (4 * j) with
        | nil => have h := congrArg List.length hdk; simp [hflat_kem_len] at h; omega
        | cons _ _ => rfl
      rw [← (hkem_item j hj).2.2, ← flatten_drop_4mul_head?G hall4 (j := j) (by omega), ← hcoins_drop, hent_idx j hj]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [hdrop] at hrel_last; cases hrel_last with | cons _ hrem => cases hrem

private theorem recv_outputs_acceptG {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out)) (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch interp r S g e outs initIds) : ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept := by
  obtain ⟨out, he⟩ := hexit; obtain ⟨peer, hc⟩ := hcmd
  unfold OutputsMatch at hout; rw [he, hc] at hout
  obtain ⟨w_out, rfl, hbm⟩ := hout; exact ⟨w_out, rfl, hbm.1.symm⟩

private theorem findRecvChain_none_of_not_memG {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recv : List RecvChain} {recvIdxs : List (Fin 7)}
    {pk : Bytes} {pkIdx : Fin 7}
    (hrecv : recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map rcprPubOfIdx)
    (hpk : gamma interp S g pk = rcprPubOfIdx pkIdx) (hnotMem : pkIdx ∉ recvIdxs) :
    findRecvChain recv pk = none := by
  unfold findRecvChain
  cases hf : recv.find? (fun x => x.ratchetKey == pk) with
  | none => rfl
  | some c =>
    exfalso
    have heq : c.ratchetKey = pk := beq_iff_eq.mp (List.find?_some (p := fun (x : RecvChain) => x.ratchetKey == pk) hf)
    have hmem_map : gamma interp S g c.ratchetKey ∈ recv.map (fun x => gamma interp S g x.ratchetKey) :=
      List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
    rw [heq, hpk, hrecv, List.mem_map] at hmem_map
    obtain ⟨idx, hidx_mem, hidx_eq⟩ := hmem_map
    exact hnotMem (rcprPubOfIdx_inj hidx_eq ▸ hidx_mem)

/-! ## 5. Alice Pre-Call-4 State Invariant & Step Inversion Across Calls `0..4` -/

private def AlicePre4Inv (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
  ∃ idxP stP c0,
    (tr.at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩ ∧
    (∀ j st, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"alice", st⟩⟩) ∧
    gamma interp S g stP.rk = cleanRkA0BytesFast ∧
    rcprSecretIdx (clamp (gamma interp S g stP.dhs)) = some ⟨4, by decide⟩ ∧
    stP.recv = [c0] ∧
    gamma interp S g c0.ratchetKey = rcprPubOfIdx ⟨2, by decide⟩ ∧
    gamma interp S g c0.chainKey = rcprAliceCk0

private theorem alicePre4Inv_of_noNew {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr tr' : ExecTrace}
    (hnew : NoNewPartyState "alice" tr tr') (hinv : AlicePre4Inv interp S g tr) :
    AlicePre4Inv interp S g tr' := by
  obtain ⟨hrole, idxP, stP, c0, hatP, hmaxP, hrk, hdhs, hrecv, hc0rk, hc0ck⟩ := hinv
  refine ⟨fun i st hat => ?_, idxP, stP, c0, at?_le_some hnew.1 hatP, fun j st hj hat => ?_, hrk, hdhs, hrecv, hc0rk, hc0ck⟩
  · by_cases hlt : i < tr.length
    · rw [at?_of_le_lt hnew.1 hlt] at hat; exact hrole i st hat
    · exact False.elim (hnew.2 i st (Nat.le_of_not_lt hlt) hat)
  · by_cases hlt : j < tr.length
    · rw [at?_of_le_lt hnew.1 hlt] at hat; exact hmaxP j st hj hat
    · exact hnew.2 j st (Nat.le_of_not_lt hlt) hat

private theorem step_messageEncrypt_inv {tr : ExecTrace} {me : Participant} {stateIdx cl pq : Nat}
    (hlok : (Step.messageEncrypt me stateIdx cl pq).LocalOk tr)
    (hok : (Step.messageEncrypt me stateIdx cl pq).ok tr = true) :
    pq = tr.length + 2 ∧ ∃ st,
      ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      (Step.messageEncrypt me stateIdx cl (tr.length + 2)).next tr =
        encTrGen tr me stateIdx cl st (DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1 := by
  have hpq_eq : pq = tr.length + 2 := by
    rcases hlok.2 with hpq2 | hpq3
    · exact hpq2
    · rw [hpq3] at hok; unfold DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx at hok
      rw [Symbolic.Proofs.Swarm.UA.XlateSteps.messageEncrypt_fail_not_ok] at hok; cases hok
  subst hpq_eq
  have hok_run : ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl (tr.length + 2)).run tr).1.isSome = true := by
    rwa [step_ok_encrypt] at hok
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_run; rw [run_bind_fst] at hok_run
  rcases hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · simp [hst] at hok_run
  · have hat_st : tr.at? stateIdx = some (StT me st) := bks_stored_of_getLocalState hst
    rw [hst, Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at hok_run; dsimp only at hok_run
    have hns : st.ns ≠ u32Max := fun hmax => by
      rw [run_bind_fst] at hok_run
      simp only [_root_.guard, hmax, ne_eq, not_true_eq_false, ↓reduceIte, DY.Traceful.run_failure] at hok_run
      cases hok_run
    let pqSalt := (DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1
    have hpq_at : (((tr.append (RndE 32)).append (RndE cl)).append (NetE pqSalt)).at? (tr.length + 2) =
        some (NetE pqSalt) := at?_append_at _ _ (by simp only [append_len])
    exact ⟨rfl, st, rfl, (step_next_encrypt ..).trans (Runs.messageEncryptGen hat_st hns hpq_at).2⟩

private theorem alice_call0_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} {c0 : PeeledCall}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S g) (hgwf : GhostWF g visAll)
    (hnet : ∀ x ∈ c0.pre, ∃ msg, x = .network msg)
    (hrm : RunMatches interp r S g (runSteps c0.pre (setupTrace r)) c0.s (ev 0) c0.v none)
    (hsub : ∀ w ∈ c0.v, w ∈ visAll) :
    let tr₁ := c0.s.next (runSteps c0.pre (setupTrace r))
    PkiUnchanged tr₁ ∧ NoSkippedKeyStored tr₁ ∧ AlicePre4Inv interp S g tr₁ ∧
    NoPartyState "bob" tr₁ ∧ nextBundleIds none (ev 0) = some (none, 7#32, 9#32) := by
  set tr₀ := runSteps c0.pre (setupTrace r)
  have hrandAt := setupRandomsAt_of_realFit hfit
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hpki₀ : PkiUnchanged tr₀ := pkiUnchanged_runSteps_network c0.pre hnet (setupTrace_eq_t4_real hfit ▸ pkiUnchanged_t4)
  have hnskip₀ : NoSkippedKeyStored tr₀ := noSkippedKeyStored_runSteps_network c0.pre hnet (setupTrace_eq_t4_real hfit ▸ noSkippedKeyStored_t4)
  have hnoA₀ : NoPartyState "alice" tr₀ := noPartyState_of_noNew (noNewPartyState_runSteps_network c0.pre _ hnet) (noPartyState_setupTrace "alice" r)
  have hnoB₀ : NoPartyState "bob" tr₀ := noPartyState_of_noNew (noNewPartyState_runSteps_network c0.pre _ hnet) (noPartyState_setupTrace "bob" r)
  obtain ⟨hparty_ev0, hcmd_ev0, hexit_ev0, _⟩ := ev0_cmd_and_exit
  obtain ⟨_, hparty, hfits, hpeer, hok, _, hvis_eq, inp, drs, outs, hv_split, hbm_in, hdr, hout, _, _⟩ := hrm
  rw [hparty_ev0] at hparty; rw [hcmd_ev0] at hfits
  cases hs : c0.s with
  | aliceStart a b idS regB bh =>
    rw [hs] at hparty hpeer hok hvis_eq
    rcases Option.some.inj hparty.symm with rfl
    have hb_eq : b = "bob" := by simpa [Step.MatchesSetupPeer, hfit.2.2.2] using hpeer
    subst hb_eq
    have hnext_mv : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ =
        (Move.aliceStart "alice" "bob" idS regB bh 35).next tr₀ := by
      rw [Symbolic.Swarm.CREF.b5_aliceStart_next]; dsimp only [Step.next, Step.toInput]
      erw [Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next]
    obtain ⟨o0_ok, ho0_ok⟩ := Symbolic.Proofs.Swarm.UA.XlateSteps.aliceStart_ok_trOfOut hok
    have hlen_o0 := Symbolic.Swarm.CREF.length_iniAliceStartTr tr₀ "alice" "bob" o0_ok
    rcases Symbolic.Swarm.CREF.aliceStart_next_cases "alice" "bob" idS regB bh 35 tr₀ with
      h0 | h1 | ⟨ik_a, ik_b, vk_b, spk, spkSig, pqpk, pqpkSig, opk, honest,
        hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, h3⟩
    · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
    · have := (append_len tr₀ (RndE 32)).symm.trans ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
    · have hikA_pin : ik_a = ikA := by
        rcases pki_pin_st hpki₀ hstA with ⟨_, h⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
        · cases h; rfl
        all_goals exact absurd hf (by decide)
      subst hikA_pin
      have hregB_at : (tr₀.at? regB : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
          some ⟨.IdentityRegistered "bob" ik_b vk_b honest⟩ := by rwa [DY.Trace.EventLoggedAt_eq_1] at hregB
      have hikB_pin : ik_b = dhPk ikB := by
        rcases pki_pin_reg hpki₀ hregB_at with ⟨hf, _⟩ | ⟨_, hpk, _⟩
        · exact absurd hf (by decide)
        · exact hpk
      subst hikB_pin
      have hout_nil : outs = [] := by unfold OutputsMatch at hout; rw [hexit_ev0, hcmd_ev0] at hout; exact hout
      rw [hout_nil, List.append_nil] at hv_split
      let o_gen := Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr₀ ikA (dhPk ikB) spk pqpk opk
      have htr'_ofOut : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ =
          Symbolic.Swarm.CREF.aliceStartTrOfOut tr₀ "alice" "bob" o_gen := hnext_mv.trans h3
      have hvis_full : c0.v =
          { kind := .recv, terms := received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
            layout := .bundle, anchor := none } :: rngEntry (randTerm tr₀.length 32) ::
          (kyberCoinEntries (randTerm (tr₀.length + 1) 32) ++
            [{ rngEntry (randTerm (tr₀.length + 2) 32) with anchor := some (tr₀.length + 5) }]) := by
        rw [hvis_eq]; unfold stepView; simp only [hok, ↓reduceIte, htr'_ofOut]
        rw [Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut, List.append_nil]
        exact aliceVis_iniAliceStartTr tr₀ "alice" "bob" o_gen bh
      injection hv_split.symm.trans hvis_full with hinp_eq hdrs_eq
      obtain ⟨_, hbun_b4, hnext_ids, hbun_spk, _, hbun_pq, _, _⟩ := ev0_bundle_slices
      have hopk_none : bh.opk = none ∧ opk = none := by
        rcases hopk with ⟨h1, h2⟩ | ⟨idx, u, h1, _, hu⟩
        · exact ⟨h1, h2⟩
        · exfalso
          have hrec : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
              [spk, spkSig, pqpk, pqpkSig, u] := by
            rw [h1]; change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig, idx] = _
            simp only [received, List.filterMap_cons, List.filterMap_nil,
              getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
              getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig, getMessageSentAt_of_netMsgAt hu]
          rw [hinp_eq] at hbm_in; have hplm := hbm_in.2; dsimp only at hplm; rw [hrec] at hplm
          dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
            DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte] at hplm
          rw [hbun_b4] at hplm; cases hplm.2.1
      rcases hopk_none with ⟨hbh_opk, rfl⟩
      have hrec4 : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
          [spk, spkSig, pqpk, pqpkSig] := by
        rw [hbh_opk]; change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] = _
        simp only [received, List.filterMap_cons, List.filterMap_nil,
          getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
          getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig]
      rw [hinp_eq] at hbm_in; have hplm := hbm_in.2; dsimp only at hplm; rw [hrec4] at hplm
      obtain ⟨⟨_, hspk_sl, _, hpq_sl, _⟩, _⟩ := hplm
      have hspk_val : gamma interp S g spk = rcprPubOfIdx ⟨2, by decide⟩ := (List.cons.inj (hspk_sl.symm.trans hbun_spk)).2
      have hpq_val : gamma interp S g pqpk = rcprSetup.kyberPk := (List.cons.inj (hpq_sl.symm.trans hbun_pq)).2
      have hsub_drs : ∀ w ∈ drs, w ∈ visAll := fun w hw => hsub w (hv_split ▸ List.mem_cons_of_mem _ hw)
      rw [hdrs_eq] at hdr hsub_drs
      obtain ⟨hek_coins, he_coins, hdhs_coins⟩ := ev0_draws_pinG hgwf hsub_drs hdr
      have hikA_val : gamma interp S g ikA = rcprSetup.aliceId := by
        unfold ikA rnd; rw [gamma_rand]; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact (hCompat.1 (0, 32) (by rw [hrandAt]; decide)).trans
          ((show secretBytes r 0 = r.fresh 0 32 by unfold secretBytes; rw [hrandAt]; rfl).symm.trans hfit.1.1.2.2.2.2.2.2.1)
      have hikB_val : gamma interp S g ikB = rcprSetup.bobId := by
        unfold ikB rnd; rw [gamma_rand]; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact (hCompat.1 (5, 32) (by rw [hrandAt]; decide)).trans
          ((show secretBytes r 1 = r.fresh 5 32 by unfold secretBytes; rw [hrandAt]; rfl).symm.trans hfit.1.1.2.2.2.2.2.2.2.1)
      have hpkIkB_val : gamma interp S g (dhPk ikB) = rcprPubOfIdx ⟨1, by decide⟩ := by
        rw [gamma_dhPk, hikB_val]; exact real_pub_of_secretIdx hReal ikBSec_idxR
      have hikA_idx : rcprSecretIdx (clamp (gamma interp S g ikA)) = some ⟨0, by decide⟩ := hikA_val ▸ ikASec_idxR
      have hek_idx : rcprSecretIdx (clamp (gamma interp S g (rnd tr₀.length 32))) = some ⟨3, by decide⟩ := by
        change rcprSecretIdx (clamp (gamma interp S g (randTerm tr₀.length 32))) = _
        rw [hek_coins]; exact ev0_coins_facts.2.1
      have hdhs_idx : rcprSecretIdx (clamp (gamma interp S g (randTerm (tr₀.length + 2) 32))) = some ⟨4, by decide⟩ :=
        hdhs_coins ▸ ev0_coins_facts.2.2.1
      have hss_val : gamma interp S g (DY.PQKem.kemEncap pqpk (rnd (tr₀.length + 1) 32)).2 = compKyberSs1 := by
        simp only [gamma_kemEncap_snd, hpq_val, show gamma interp S g (rnd (tr₀.length + 1) 32) = ev0KyberEnt from he_coins,
          ev0_coins_facts.2.2.2.1, ↓reduceIte, interp_kyberEncaps_rcpr hReal, Option.getD_some,
          List.drop_left' compKyberCt1_length]
      let ikm0 := pqxdhIkm (agree spk ikA) (agree (dhPk ikB) (rnd tr₀.length 32))
        (agree spk (rnd tr₀.length 32)) none (DY.PQKem.kemEncap pqpk (rnd (tr₀.length + 1) 32)).2
      have hikm_val : gamma interp S g ikm0 = cleanIkmBytesFast := by
        dsimp only [ikm0]
        rw [gamma_pqxdhIkm, gamma_agree interp hc.1, gamma_agree interp hc.1, gamma_agree interp hc.1,
            real_dh_of_idx hReal hikA_idx hspk_val (by decide),
            real_dh_of_idx hReal hek_idx hpkIkB_val (by decide),
            real_dh_of_idx hReal hek_idx hspk_val (by decide), hss_val]; rfl
      have hkdf := gamma_pqxdhKdf interp S g ikm0
      have hpql : Symbolic.Swarm.CREF.TR.pqxdhLabelBytes = pqLabelFastR := by
        unfold Symbolic.Swarm.CREF.TR.pqxdhLabelBytes pqLabelFastR; rw [str_toUTF8_eqR]
      rw [hikm_val, sha256CompressFunction_real_eq hReal] at hkdf
      let o_ss := aliceOut tr₀ ikA (dhPk ikB) spk pqpk
      have ho_keys : o_ss.keys = pqxdhKdf ikm0 := rfl
      have hrk0 : gamma interp S g o_ss.keys.rk = cleanRk0BytesFast := by
        unfold cleanRk0BytesFast cleanPrk0BytesFast; rw [ho_keys]
        simpa only [Symbolic.Swarm.CREF.TR.pqxdhKdfBytes, hpql] using hkdf.1
      have hck0 : gamma interp S g o_ss.keys.ck = rcprAliceCk0 :=
        (by unfold cleanCk0BytesFast cleanPrk0BytesFast; rw [ho_keys]
            simpa only [Symbolic.Swarm.CREF.TR.pqxdhKdfBytes, hpql] using hkdf.2.1 :
          gamma interp S g o_ss.keys.ck = cleanCk0BytesFast).trans cleanBytesFast_eval_all.2.2.2.1
      let stA_ss := iniAliceStartState tr₀ "bob" o_ss
      have hrkA0 : gamma interp S g stA_ss.rk = cleanRkA0BytesFast := by
        show gamma interp S g (createChain o_ss.keys.rk spk (randTerm (tr₀.length + 2) 32)).1 = _
        rw [(gamma_createChain_idx_real hc hReal hdhs_idx hspk_val (by decide)).1, hrk0]; rfl
      have htr₁_eq : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ = iniAliceStartTr tr₀ "alice" "bob" o_ss := htr'_ofOut
      have hat_stA : (((Step.aliceStart "alice" "bob" idS regB bh).next tr₀).at? (tr₀.length + 8) : Option TRStEntry) =
          some ⟨⟨"alice", stA_ss⟩⟩ := by rw [htr₁_eq, at?_trSt_iniAliceStartTr]; simp only [↓reduceIte]; rfl
      have huniq : ∀ j st, (((Step.aliceStart "alice" "bob" idS regB bh).next tr₀).at? j : Option TRStEntry) =
          some ⟨⟨"alice", st⟩⟩ → j = tr₀.length + 8 ∧ st = stA_ss := by
        intro j st hat_j; rw [htr₁_eq, at?_trSt_iniAliceStartTr] at hat_j
        by_cases hjeq : j = tr₀.length + 8
        · subst hjeq; simp only [↓reduceIte, TRStE, Option.some.injEq] at hat_j
          injection hat_j with h1; injection h1 with _ h2; exact ⟨rfl, h2.symm⟩
        · simp only [hjeq, ↓reduceIte] at hat_j; exact False.elim (hnoA₀ j st hat_j)
      exact ⟨pkiUnchanged_step_party rfl hpki₀, htr₁_eq ▸ noSkippedKeyStored_iniAliceStartTr hnskip₀,
        ⟨fun i st hat_i => by obtain ⟨_, rfl⟩ := huniq i st hat_i; rfl,
          tr₀.length + 8, stA_ss, { ratchetKey := spk, chainKey := o_ss.keys.ck, index := 0, rIdx := 1 },
          hat_stA, fun j st hj hat_j => by obtain ⟨hjeq, _⟩ := huniq j st hat_j; omega,
          hrkA0, hdhs_idx, rfl, hspk_val, hck0⟩,
        noPartyState_of_noNew (noNewPartyState_step_other tr₀ rfl (by simp [Step.party?])) hnoB₀, hnext_ids⟩
  | _ => rw [hs] at hfits; cases hfits

private theorem alice_call1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {c1 : PeeledCall}
    (hpki : PkiUnchanged tr) (hnskip : NoSkippedKeyStored tr)
    (hA : AlicePre4Inv interp S g tr) (hnoBob : NoPartyState "bob" tr)
    (hnet : ∀ x ∈ c1.pre, ∃ msg, x = .network msg)
    (hpre : c1.s.PreCond (runSteps c1.pre tr)) (hlok : c1.s.LocalOk (runSteps c1.pre tr))
    (hrm : RunMatches interp r S g (runSteps c1.pre tr) c1.s (ev 1) c1.v (some (none, 7#32, 9#32))) :
    let tr' := c1.s.next (runSteps c1.pre tr)
    PkiUnchanged tr' ∧ NoSkippedKeyStored tr' ∧ AlicePre4Inv interp S g tr' ∧ NoPartyState "bob" tr' := by
  set tr₁ := runSteps c1.pre tr
  have hpki₁ := pkiUnchanged_runSteps_network c1.pre hnet hpki
  have hnskip₁ := noSkippedKeyStored_runSteps_network c1.pre hnet hnskip
  have hA₁ := alicePre4Inv_of_noNew (noNewPartyState_runSteps_network c1.pre tr hnet) hA
  have hnoBob₁ := noPartyState_of_noNew (noNewPartyState_runSteps_network c1.pre tr hnet) hnoBob
  obtain ⟨_, hparty, hfits, _, hok, _⟩ := hrm
  rw [ev1_party_cmd.1] at hparty; rw [ev1_party_cmd.2] at hfits
  cases hs : c1.s with
  | messageEncryptAbort _ _ => rw [hs, step_ok_encryptAbort_false] at hok; cases hok
  | messageEncrypt me stateIdx cl pq =>
    rw [hs] at hparty hpre hlok hok; rcases Option.some.inj hparty.symm with rfl
    obtain ⟨rfl, st, hst, hnext_eq⟩ := step_messageEncrypt_inv hlok hok
    obtain ⟨hrole, idxP, stP, c0, hatP, hmaxP, hrk, hdhs, hrecv, hc0rk, hc0ck⟩ := hA₁
    obtain ⟨rfl, rfl⟩ := alice_pin_current_snapshot_here hatP hmaxP hrole hst (preCond_messageEncrypt hpre)
    let pqSalt := (DY.Spqr.spqrSend st.spqr (rnd (tr₁.length + 1) cl)).2.1
    let st' := encSt st (rnd (tr₁.length + 1) cl)
    have hle_enc := encTrGen_le tr₁ "alice" stateIdx cl st pqSalt
    have hat_new : ((encTrGen tr₁ "alice" stateIdx cl st pqSalt).at? (tr₁.length + 5) : Option TRStEntry) =
        some ⟨⟨"alice", st'⟩⟩ := by
      dsimp only [encTrGen, st']; rw [at?_append_of_lt _ _ (by simp only [append_len]; omega)]
      exact at?_append_at _ _ (by simp only [append_len])
    have huniq_new : ∀ j s0, tr₁.length ≤ j →
        ((encTrGen tr₁ "alice" stateIdx cl st pqSalt).at? j : Option TRStEntry) = some ⟨⟨"alice", s0⟩⟩ →
        j = tr₁.length + 5 ∧ s0 = st' := by
      intro j s0 hj hat_j; dsimp only [encTrGen] at hat_j
      rcases at?_append_cases hat_j with ⟨_, h6⟩ | ⟨_, hp⟩; swap; · cases hp
      rcases at?_append_cases h6 with ⟨_, h5⟩ | ⟨heq5, hp5⟩
      · rcases at?_append_cases h5 with ⟨_, h4⟩ | ⟨_, hp⟩; swap; · cases hp
        rcases at?_append_cases h4 with ⟨_, h3⟩ | ⟨_, hp⟩; swap; · cases hp
        rcases at?_append_cases h3 with ⟨_, h2⟩ | ⟨_, hp⟩; swap; · cases hp
        rcases at?_append_cases h2 with ⟨_, h1⟩ | ⟨_, hp⟩; swap; · cases hp
        rcases at?_append_cases h1 with ⟨_, _⟩ | ⟨_, hp⟩; · omega
        · cases hp
      · obtain rfl : j = tr₁.length + 5 := by simp only [append_len] at heq5; omega
        simp only [StT, proj_inj_eq, Option.some.injEq] at hp5
        injection hp5 with h1; injection h1 with _ hs0; exact ⟨rfl, hs0.symm⟩
    refine ⟨pkiUnchanged_step_party rfl hpki₁, hnext_eq ▸ noSkippedKeyStored_encTrGen hnskip₁,
      hnext_eq ▸ ⟨fun i s0 hat_i => ?_, tr₁.length + 5, st', c0, hat_new,
        fun j s0 hj hat_j => by obtain ⟨hjeq, _⟩ := huniq_new j s0 (by omega) hat_j; omega,
        hrk, hdhs, hrecv, hc0rk, hc0ck⟩,
      noPartyState_of_noNew (noNewPartyState_step_other tr₁ rfl (by simp [Step.party?])) hnoBob₁⟩
    by_cases hlt : i < tr₁.length
    · rw [at?_of_le_lt hle_enc hlt] at hat_i; exact hrole i s0 hat_i
    · obtain ⟨_, rfl⟩ := huniq_new i s0 (Nat.le_of_not_lt hlt) hat_i; exact hrole stateIdx st hatP
  | _ => rw [hs] at hfits; cases hfits

private theorem bob_call2_real {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {c2 : PeeledCall}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hpki : PkiUnchanged tr) (hnskip : NoSkippedKeyStored tr)
    (hA : AlicePre4Inv interp S g tr) (hnoBob : NoPartyState "bob" tr)
    (hnet : ∀ x ∈ c2.pre, ∃ msg, x = .network msg)
    (hrm : RunMatches interp r S g (runSteps c2.pre tr) c2.s (ev 2) c2.v (some (none, 7#32, 9#32))) :
    let tr' := c2.s.next (runSteps c2.pre tr)
    PkiUnchanged tr' ∧ NoSkippedKeyStored tr' ∧ AlicePre4Inv interp S g tr' := by
  set tr₂ := runSteps c2.pre tr
  have hpki₂ := pkiUnchanged_runSteps_network c2.pre hnet hpki
  have hnskip₂ := noSkippedKeyStored_runSteps_network c2.pre hnet hnskip
  have hA₂ := alicePre4Inv_of_noNew (noNewPartyState_runSteps_network c2.pre tr hnet) hA
  have hnoBob₂ := noPartyState_of_noNew (noNewPartyState_runSteps_network c2.pre tr hnet) hnoBob
  obtain ⟨_, hparty, hfits, hpeer, hok, hexit, hvis_eq, inp, drs, outs, hv_split, _, _, hout, hrf, _⟩ := hrm
  rw [ev2_party_cmd.1] at hparty; rw [ev2_party_cmd.2] at hfits
  obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_acceptG hexit ⟨_, ev2_party_cmd.2⟩ hout
  cases hs : c2.s with
  | messageDecrypt me stateIdx _ _ _ | messageDecryptSkipped me stateIdx _ _ _ _ =>
    exfalso; rw [hs] at hparty hok
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    first | (rw [step_ok_decrypt] at hok; unfold messageDecrypt at hok)
          | (rw [step_ok_decryptSkipped] at hok; unfold messageDecryptSkipped at hok)
    rw [run_bind_fst] at hok
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr₂).1 with _ | st
    · rw [hst] at hok; cases hok
    · exact hnoBob₂ stateIdx st (bks_stored_of_getLocalState hst)
  | bobStart b a kh regA mh pqIdx spqr =>
    rw [hs] at hparty hpeer hok hvis_eq
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have ha : a = "alice" := by simpa [Step.MatchesSetupPeer, hfit.2.2.1] using hpeer
    subst ha
    have hnext_mv := step_next_bobStart "bob" "alice" kh regA mh pqIdx spqr tr₂
    have hview : stepView (.bobStart "bob" "alice" kh regA mh pqIdx spqr) tr₂ (runWrapped (ev 2)) =
        bobVis tr₂ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) mh (bobOpkPk "bob" kh tr₂) ++
        exposures tr₂ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) := by
      unfold stepView; simp only [hok, ↓reduceIte]; rw [hnext_mv]
    have hpt_some : ∃ pt, receivedPlaintext tr₂ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) = some pt := by
      rcases hpt : receivedPlaintext tr₂ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) with _ | pt
      · exfalso
        have hw_mem : w_out ∈ c2.v := by rw [hv_split]; simp
        rw [hvis_eq, hview, List.mem_append] at hw_mem
        rcases hw_mem with hw_bob | hw_exp
        · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil, List.mem_cons, List.mem_map] at hw_bob
          rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry] at hw_accept
        · have := exposures_kind_leak hw_exp; rw [hw_accept] at this; cases this
      · exact ⟨pt, rfl⟩
    obtain ⟨pt, hpt⟩ := hpt_some; obtain ⟨w⟩ := rpkT_bobStart_inv hpt
    have htr' := hnext_mv.trans (w.next_eq 0)
    have hrec_terms : received tr₂ [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
      simp only [received, List.filterMap_cons, List.filterMap_nil,
        rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct, rpkT_getMessageSentAt_of_at? w.hmsg]
    have hvis_full : c2.v =
        ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk "bob" kh tr₂).toList, .preKeyRecv, none⟩ ::
        rngEntry (randTerm tr₂.length 32) ::
        ⟨.accept, [w.m], .single, DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone tr₂
          (bobStartTr tr₂ "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)⟩ ::
        exposures tr₂ (bobStartTr tr₂ "bob" "alice" w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
      rw [hvis_eq, hview, w.next_eq 0]; unfold bobVis
      rw [hrec_terms, newRandoms_bobStartTr, receivedPlaintext_bobStartTr]; rfl
    obtain ⟨hinp_eq, _, _⟩ := split_vis_recv_rng (hv_split.symm.trans hvis_full) hw_accept
    obtain ⟨p₂, hp₂⟩ := ev2_has_preKey
    rw [hinp_eq] at hrf; dsimp only [ReadsFaithfully, List.cons_append] at hrf
    rcases hrf with ⟨_, _, _, _, p₂', hp₂', msg_f, hparse_f, _, _, _, _, _, _, hctr_w_p, _⟩
    cases hp₂.symm.trans hp₂'; rw [w.hparse] at hparse_f; injection hparse_f with hmsg_eq; subst hmsg_eq
    exact ⟨pkiUnchanged_step_party rfl hpki₂,
      htr' ▸ noSkippedKeyStored_bobStartTr hnskip₂ (hctr_w_p.trans (ev2_full_fields hp₂).2.2.2.2.2.2.2.2.1),
      alicePre4Inv_of_noNew (noNewPartyState_step_other tr₂ rfl (by simp [Step.party?])) hA₂⟩
  | _ => rw [hs] at hfits; cases hfits

private theorem bob_call3_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {c3 : PeeledCall}
    (hpki : PkiUnchanged tr) (hnskip : NoSkippedKeyStored tr) (hA : AlicePre4Inv interp S g tr)
    (hnet : ∀ x ∈ c3.pre, ∃ msg, x = .network msg) (hlok : c3.s.LocalOk (runSteps c3.pre tr))
    (hrm : RunMatches interp r S g (runSteps c3.pre tr) c3.s (ev 3) c3.v (some (none, 7#32, 9#32))) :
    let tr' := c3.s.next (runSteps c3.pre tr)
    PkiUnchanged tr' ∧ NoSkippedKeyStored tr' ∧ AlicePre4Inv interp S g tr' := by
  set tr₃ := runSteps c3.pre tr
  have hpki₃ := pkiUnchanged_runSteps_network c3.pre hnet hpki
  have hnskip₃ := noSkippedKeyStored_runSteps_network c3.pre hnet hnskip
  have hA₃ := alicePre4Inv_of_noNew (noNewPartyState_runSteps_network c3.pre tr hnet) hA
  obtain ⟨_, hparty, hfits, _, hok, _⟩ := hrm
  rw [ev3_party_cmd.1] at hparty; rw [ev3_party_cmd.2] at hfits
  cases hs : c3.s with
  | messageEncryptAbort _ _ => rw [hs, step_ok_encryptAbort_false] at hok; cases hok
  | messageEncrypt me stateIdx cl pq =>
    rw [hs] at hparty hlok hok; rcases Option.some.inj hparty.symm with rfl
    obtain ⟨rfl, _, _, hnext_eq⟩ := step_messageEncrypt_inv hlok hok
    exact ⟨pkiUnchanged_step_party rfl hpki₃, hnext_eq ▸ noSkippedKeyStored_encTrGen hnskip₃,
      alicePre4Inv_of_noNew (noNewPartyState_step_other tr₃ rfl (by simp [Step.party?])) hA₃⟩
  | _ => rw [hs] at hfits; cases hfits

private theorem consumeMessageKey_zero_of_index_zeroR {c c' : RecvChain} {cnt : UInt32} {seed : Bytes}
    (hc0 : c.index = 0) (hcnt0 : cnt.toNat = 0) (hcons : consumeMessageKey c cnt = some (seed, c')) :
    c' = { c with chainKey := (kdfCk c.chainKey).1, index := 1 } ∧ cnt.toNat - c.index.toNat = 0 := by
  have hsub : cnt.toNat - c.index.toNat = 0 := by rw [hcnt0, hc0]; rfl
  have hcnt_eq : cnt = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcnt0)
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  dsimp only at hcons; rw [hsub, hcnt_eq, DY.Libsignal.TripleRatchet.chainKeyAt] at hcons
  exact ⟨(Prod.mk.inj (Option.some.inj hcons)).2.symm, hsub⟩

private theorem alice_call4_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} {tr : ExecTrace} {c4 : PeeledCall} {tail : List Step}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hgwf : GhostWF g visAll)
    (hnskip : NoSkippedKeyStored tr) (hA : AlicePre4Inv interp S g tr)
    (hnet4 : ∀ x ∈ c4.pre, ∃ msg, x = .network msg) (hpre4 : c4.s.PreCond (runSteps c4.pre tr))
    (hrm4 : RunMatches interp r S g (runSteps c4.pre tr) c4.s (ev 4) c4.v (some (none, 7#32, 9#32)))
    (hsub4 : ∀ w ∈ c4.v, w ∈ visAll) (htail : ∀ x ∈ tail, ∃ msg, x = .network msg) :
    let trFinal := runSteps tail (c4.s.next (runSteps c4.pre tr))
    NoSkippedKeyStored trFinal ∧ ∃ idxP stP,
      (trFinal.at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩ ∧
      (∀ j st, idxP < j → (trFinal.at? j : Option TRStEntry) ≠ some ⟨⟨"alice", st⟩⟩) ∧
      (∀ i st, (trFinal.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
      gamma interp S g stP.rk = rcprAliceRk4 ∧ gamma interp S g stP.dhs = rcprAliceDhs4 ∧
      gamma interp S g stP.cks = rcprAliceCks4 ∧
      (∀ c ∈ stP.recv, gamma interp S g c.chainKey = rcprAliceCk0 ∨ gamma interp S g c.chainKey = rcprAliceCk1) := by
  have hc := hfit.1.2.1; have hReal := hfit.1.2.2
  set tr₄ := runSteps c4.pre tr
  have hnskip₄ := noSkippedKeyStored_runSteps_network c4.pre hnet4 hnskip
  have hA₄ := alicePre4Inv_of_noNew (noNewPartyState_runSteps_network c4.pre tr hnet4) hA
  obtain ⟨_, hparty, hfits, _, hok, hexit, hvis_eq, inp, drs, outs, hv_split, hbm_in, hdr, hout, hrf, _⟩ := hrm4
  obtain ⟨hparty4, hcmd4⟩ := ev4_party_cmd
  obtain ⟨hwrap, hnpk, body, m_wire, hin_eq, htry, hm_rk, hm_cnt⟩ := ev4_whisper
  rw [hparty4] at hparty; rw [hcmd4] at hfits
  obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_acceptG hexit ⟨_, hcmd4⟩ hout
  have hnotMem : (⟨5, by decide⟩ : Fin 7) ∉ ([⟨2, by decide⟩] : List (Fin 7)) := by decide
  cases hs : c4.s with
  | bobStart b a kh regA mh pqIdx spqr =>
    exfalso; rw [hs] at hok hvis_eq
    have hinp : inp = ⟨.recv, received tr₄ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₄).toList, .preKeyRecv, none⟩ := by
      have hv0 := hv_split.symm.trans hvis_eq; unfold stepView bobVis at hv0
      simp only [hok, ↓reduceIte, List.cons_append] at hv0; injection hv0
    rw [hinp] at hbm_in
    have hpk_opk : PreKeyRecvOpkMatches interp r S g (ev 4).input
        (received tr₄ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₄).toList) := hbm_in.2
    have hpk_rec : ∃ x y z, PreKeyRecvMatches interp r S g (ev 4).input [x, y, z] := by
      unfold PreKeyRecvOpkMatches at hpk_opk
      rcases hts : received tr₄ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₄).toList with
        _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [hts] at hpk_opk
      · exact False.elim hpk_opk
      · exact False.elim hpk_opk
      · exact False.elim hpk_opk
      · exact ⟨x, y, z, hpk_opk.1⟩
      · exact ⟨x, y, z, hpk_opk.1⟩
      · exact False.elim hpk_opk
    obtain ⟨_, _, _, p, hp, _⟩ := hpk_rec; rw [hnpk] at hp; cases hp
  | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
    exfalso; rw [hs] at hparty hpre4 hok hvis_eq
    simp only [Step.party?, Option.some.injEq] at hparty; subst me
    have hok_copy := hok; rw [step_ok_decryptSkipped] at hok_copy
    unfold messageDecryptSkipped at hok_copy; rw [run_bind_fst] at hok_copy
    rcases hst : ((DY.PersistentLocalState.getLocalState "alice" stateIdx : Traceful TRState).run tr₄).1 with _ | st
    · simp [hst] at hok_copy
    · rw [hst, getLocalState_snd] at hok_copy; dsimp only at hok_copy; rw [run_bind_fst] at hok_copy
      rcases hmsg_run : ((receiveSignalMsg msgIdx).run tr₄).1 with _ | msg
      · simp [hmsg_run] at hok_copy
      · obtain ⟨hrole, idxP, stP, c0, hatP, hmaxP, _, _, hrecv_stP, hc0rk, _⟩ := hA₄
        obtain ⟨rfl, rfl⟩ := alice_pin_current_snapshot_here hatP hmaxP hrole hst (preCond_messageDecryptSkipped hpre4)
        obtain ⟨t, hat, hparse, _⟩ := rpkT_receiveSignalMsg_some hmsg_run
        have hinp : inp = ⟨.recv, [t], .whisper, none⟩ := by
          have hv0 := hv_split.symm.trans hvis_eq; unfold stepView decVis at hv0
          simp only [hok, ↓reduceIte, hwrap, Bool.false_eq_true, rpkT_getMessageSentAt_of_at? hat,
            Option.map_some, Option.toList_some, List.cons_append] at hv0; injection hv0
        rw [hinp, hin_eq] at hrf; dsimp only [ReadsFaithfully] at hrf
        have hfind := findRecvChain_none_of_not_memG (by rw [hrecv_stP]; simp [hc0rk] :
            st.recv.map (fun c => gamma interp S g c.ratchetKey) = ([⟨2, by decide⟩] : List (Fin 7)).map rcprPubOfIdx)
          (((hrf.2.2.2 msg hparse).2.2.2 m_wire htry).2.1.trans hm_rk) hnotMem
        rw [not_decryptSkipped_of_find_none hst hmsg_run hfind] at hok; cases hok
  | messageDecrypt me stateIdx msgIdx pq spqr =>
    rw [hs] at hparty hpre4 hok hvis_eq
    simp only [Step.party?, Option.some.injEq] at hparty; subst me
    have hle_next := step_le_next (.messageDecrypt "alice" stateIdx msgIdx pq spqr) tr₄
    have hok_copy := hok; rw [step_ok_decrypt] at hok_copy
    unfold messageDecrypt at hok_copy; rw [run_bind_fst] at hok_copy
    rcases hst : ((DY.PersistentLocalState.getLocalState "alice" stateIdx : Traceful TRState).run tr₄).1 with _ | st
    · simp [hst] at hok_copy
    · rw [hst, getLocalState_snd] at hok_copy; dsimp only at hok_copy; rw [run_bind_fst] at hok_copy
      rcases hmsg_run : ((receiveSignalMsg msgIdx).run tr₄).1 with _ | msg
      · simp [hmsg_run] at hok_copy
      · obtain ⟨hrole, idxP, stP, c0, hatP, hmaxP, hrk_stP, hdhs_stP, hrecv_stP, hc0rk, hc0ck⟩ := hA₄
        obtain ⟨rfl, rfl⟩ := alice_pin_current_snapshot_here hatP hmaxP hrole hst (preCond_messageDecrypt hpre4)
        obtain ⟨t₀, hat₀, hparse₀, _⟩ := rpkT_receiveSignalMsg_some hmsg_run
        have hinp : inp = ⟨.recv, [t₀], .whisper, none⟩ := by
          have hv0 := hv_split.symm.trans hvis_eq; unfold stepView decVis at hv0
          simp only [hok, ↓reduceIte, hwrap, Bool.false_eq_true, rpkT_getMessageSentAt_of_at? hat₀,
            Option.map_some, Option.toList_some, List.cons_append] at hv0; injection hv0
        rw [hinp, hin_eq] at hrf; dsimp only [ReadsFaithfully] at hrf
        have hrf_fields := (hrf.2.2.2 msg hparse₀).2.2.2 m_wire htry
        have hrk_eq : gamma interp S g msg.ratchetKey = rcprPubOfIdx ⟨5, by decide⟩ := hrf_fields.2.1.trans hm_rk
        have hfind := findRecvChain_none_of_not_memG (by rw [hrecv_stP]; simp [hc0rk] :
            st.recv.map (fun c => gamma interp S g c.ratchetKey) = ([⟨2, by decide⟩] : List (Fin 7)).map rcprPubOfIdx)
          hrk_eq hnotMem
        obtain ⟨w, hw_msg⟩ := decrypt_ratchet_inv hok hst hmsg_run hfind
        have hrk_w : gamma interp S g w.msg.ratchetKey = rcprPubOfIdx ⟨5, by decide⟩ := hw_msg ▸ hrk_eq
        have hcnt_w : w.msg.counter.toNat = 0 := hw_msg ▸ hrf_fields.2.2.2.1.trans hm_cnt
        have hfind_w : findRecvChain st.recv w.msg.ratchetKey = none := hw_msg ▸ hfind
        let st1 := (trDhRatchetState st w.msg.ratchetKey tr₄.length).1
        let cChain := (trDhRatchetState st w.msg.ratchetKey tr₄.length).2
        let tr_pre := decRatchetPreTr tr₄ "alice" st1 w.msg.ratchetKey w.key
        have htr' : (Step.messageDecrypt "alice" stateIdx msgIdx pq spqr).next tr₄ =
            decTailTr tr_pre "alice" stateIdx st1 cChain w.c' w.msg.ratchetKey w.seed
              w.pqSalt w.ptTerm w.spqr' w.msg.counter :=
          (step_next_decrypt "alice" stateIdx msgIdx pq spqr tr₄).trans
            (decrypt_next_ratchet_eq hst w.hmsg w.hparse w.hver hfind_w w.hlow
              w.hcons w.hspqr w.hpqSalt w.hmac_eq w.hdec)
        obtain ⟨hwc', hskip0⟩ := consumeMessageKey_zero_of_index_zeroR rfl hcnt_w w.hcons
        have hnskip5 : NoSkippedKeyStored ((Step.messageDecrypt "alice" stateIdx msgIdx pq spqr).next tr₄) :=
          htr' ▸ noSkippedKeyStored_decRatchet hnskip₄ hskip0
        have hvis_full : c4.v = ⟨.recv, [w.t], .whisper, none⟩ :: rngEntry (randTerm tr₄.length 32) ::
            ⟨.accept, [w.ptTerm], .single, none⟩ ::
            exposures tr₄ (decTailTr tr_pre "alice" stateIdx st1 cChain w.c' w.msg.ratchetKey
              w.seed w.pqSalt w.ptTerm w.spqr' w.msg.counter) := by
          rw [hvis_eq]; unfold stepView decVis
          simp only [hok, ↓reduceIte, hwrap, Bool.false_eq_true, w.hmsg, htr']; dsimp only [tr_pre]
          rw [newRandoms_decRatchet, receivedPlaintext_decTailTr (by rw [decRatchetPreTr_length]; omega)
            (receivedPlaintext_decRatchetPreTr ..)]; rfl
        obtain ⟨_, _, hdrs_eq⟩ := split_vis_recv_rng (hv_split.symm.trans hvis_full) hw_accept
        rw [hdrs_eq] at hdr
        have hdhs_bytes := drawsMatch_single_pinG hgwf (hsub4 _ (by rw [hv_split, hdrs_eq]; simp)) hdr
        have hdhs_idx : rcprSecretIdx (clamp (gamma interp S g (randTerm tr₄.length 32))) = some ⟨6, by decide⟩ :=
          hdhs_bytes ▸ ev4_coins_idx
        obtain ⟨eRk, eDhs, eCks, _, eCk1⟩ := cleanBytesFast_eval_all
        let stOut : TRState := { st1 with recv := setRecvChain st1.recv w.c', spqr := w.spqr' }
        have hcc1 := gamma_createChain_idx_real hc hReal (rk := st.rk) hdhs_stP hrk_w (by decide)
        rw [hrk_stP] at hcc1
        have hcc2 := gamma_createChain_idx_real hc hReal (rk := (createChain st.rk w.msg.ratchetKey st.dhs).1) hdhs_idx hrk_w (by decide)
        rw [hcc1.1] at hcc2
        have hwc'_ck : gamma interp S g w.c'.chainKey = rcprAliceCk1 := by
          rw [hwc']; change gamma interp S g (kdfCk (createChain st.rk w.msg.ratchetKey st.dhs).2).1 = _
          rw [gamma_kdfCk_fst, sha256CompressFunction_real_eq hReal, hcc1.2]; exact eCk1
        have hset_recv : stOut.recv = [c0, w.c'] := by
          have hne_c0 : c0.ratchetKey ≠ w.msg.ratchetKey := fun heq => by simp [findRecvChain, hrecv_stP, heq] at hfind_w
          dsimp only [stOut, st1, trDhRatchetState]
          simp [setRecvChain, hrecv_stP, show w.c'.ratchetKey = w.msg.ratchetKey by rw [hwc']; rfl, hne_c0, maxReceiverChains]
        let tr₅ := (Step.messageDecrypt "alice" stateIdx msgIdx pq spqr).next tr₄
        let tr_sk := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
          (st1.sessionInfo "alice") w.msg.ratchetKey cChain.rIdx stateIdx cChain.chainKey
          cChain.index (w.msg.counter.toNat - cChain.index.toNat) tr_pre
        let tr_rec := tr_sk.append (TREvE (TREvent.Received "alice" st1.peer w.msg.ratchetKey w.msg.counter w.ptTerm))
        let tr_mk := tr_rec.append (TREvE (TREvent.MessageKey (st1.sessionInfo "alice") .receiver
            w.seed w.pqSalt w.msg.counter cChain.rIdx stateIdx))
        have htr₅_eq : tr₅ = tr_mk.append (⟨⟨"alice", stOut⟩⟩ : TRStEntry) := htr'
        have hmk_none : ∀ j, tr₄.length ≤ j → (tr_mk.at? j : Option TRStEntry) = none := fun j hj => by
          dsimp only [tr_mk, tr_rec, tr_sk, tr_pre]
          rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_stEntry_logSkippedKeysTr]
          unfold decRatchetPreTr
          rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
              at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_eq_none_of_le tr₄ hj]
        have hge : tr₄.length ≤ tr_mk.length := by
          dsimp only [tr_mk, tr_rec, tr_sk]
          rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.append_eq_1, DY.Trace.length_eq_2,
              Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr_length, decRatchetPreTr_length]; omega
        have hat5 : (tr₅.at? tr_mk.length : Option TRStEntry) = some ⟨⟨"alice", stOut⟩⟩ := by
          rw [htr₅_eq, Symbolic.Swarm.CREF.at?_append_length]; rfl
        have huniq5 : ∀ j s0, tr₄.length ≤ j → (tr₅.at? j : Option TRStEntry) = some ⟨⟨"alice", s0⟩⟩ →
            j = tr_mk.length ∧ s0 = stOut := by
          intro j s0 hj hat_j; rw [htr₅_eq] at hat_j
          by_cases hlt : j < tr_mk.length
          · rw [at?_append_of_lt _ _ hlt, hmk_none j hj] at hat_j; cases hat_j
          · by_cases heq : j = tr_mk.length
            · subst heq; rw [Symbolic.Swarm.CREF.at?_append_length] at hat_j
              injection hat_j with h1; injection h1 with h2; injection h2 with _ hs0; exact ⟨rfl, hs0.symm⟩
            · rw [at?_eq_none_of_le (tr_mk.append (⟨⟨"alice", stOut⟩⟩ : TRStEntry))
                  (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat_j; cases hat_j
        have hnoNewTail := noNewPartyState_runSteps_network (party := "alice") tail tr₅ htail
        refine ⟨noSkippedKeyStored_runSteps_network tail htail hnskip5,
          tr_mk.length, stOut, at?_le_some hnoNewTail.1 hat5, fun j s0 hj hat_j => ?_, fun i s0 hat_i => ?_,
          hcc2.1.trans eRk,
          by change gamma interp S g (randTerm tr₄.length 32) = rcprAliceDhs4; rw [hdhs_bytes, ev4Coins_eq]; exact eDhs,
          hcc2.2.trans eCks, fun c hc_mem => by
            rw [hset_recv, List.mem_cons, List.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl; exacts [Or.inl hc0ck, Or.inr hwc'_ck]⟩
        · by_cases hlt : j < tr₅.length
          · rw [at?_of_le_lt hnoNewTail.1 hlt] at hat_j; obtain ⟨hjeq, _⟩ := huniq5 j s0 (by omega) hat_j; omega
          · exact hnoNewTail.2 j s0 (Nat.le_of_not_lt hlt) hat_j
        · by_cases hlt5 : i < tr₅.length
          · rw [at?_of_le_lt hnoNewTail.1 hlt5] at hat_i
            by_cases hlt4 : i < tr₄.length
            · rw [at?_of_le_lt hle_next hlt4] at hat_i; exact hrole i s0 hat_i
            · obtain ⟨_, rfl⟩ := huniq5 i s0 (Nat.le_of_not_lt hlt4) hat_i; exact hrole stateIdx st hatP
          · exact False.elim (hnoNewTail.2 i s0 (Nat.le_of_not_lt hlt5) hat_i)
  | _ => rw [hs] at hfits; cases hfits

/-! ## 6. Public Post-Call-4 Theorems (`no_skippedKeyStored_take5_real`, `alice_unique_snapshot_take5_real`) -/

private theorem take5_inv_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hex : Explains interp r S g ss vis (rcprTrace.take 5)) :
    NoSkippedKeyStored (runTrace r ss) ∧ ∃ idxP stP,
      ((runTrace r ss).at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩ ∧
      (∀ j st, idxP < j → ((runTrace r ss).at? j : Option TRStEntry) ≠ some ⟨⟨"alice", st⟩⟩) ∧
      (∀ i st, ((runTrace r ss).at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
      gamma interp S g stP.rk = rcprAliceRk4 ∧ gamma interp S g stP.dhs = rcprAliceDhs4 ∧
      gamma interp S g stP.cks = rcprAliceCks4 ∧
      (∀ c ∈ stP.recv, gamma interp S g c.chainKey = rcprAliceCk0 ∨ gamma interp S g c.chainKey = rcprAliceCk1) := by
  obtain ⟨hCompat, hgwf, hmr, hm⟩ := hex
  rw [rcprTrace_take_eq_evsRange (by decide)] at hm
  obtain ⟨cs, hlen, hpv⟩ := peel_evsRangeG 5 0 (visAll := vis) (by decide) hmr.2.2.1 hm (fun _ h => h)
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hlen)
  cases hpv with | cons hnet0 _ _ hrm0 hsub0 hpv1 =>
  obtain ⟨hpki0, hnskip0, hA0, hnoB0, hids0⟩ := alice_call0_real hfit hCompat hgwf hnet0 hrm0 hsub0
  rw [hids0] at hpv1
  cases hpv1 with | cons hnet1 hpre1 hlok1 hrm1 _ hpv2 =>
  rw [nextBundleIds_non_init (by decide) (by decide)] at hpv2
  obtain ⟨hpki1, hnskip1, hA1, hnoB1⟩ := alice_call1_real hpki0 hnskip0 hA0 hnoB0 hnet1 hpre1 hlok1 hrm1
  cases hpv2 with | cons hnet2 _ _ hrm2 _ hpv3 =>
  rw [nextBundleIds_non_init (by decide) (by decide)] at hpv3
  obtain ⟨hpki2, hnskip2, hA2⟩ := bob_call2_real hfit hpki1 hnskip1 hA1 hnoB1 hnet2 hrm2
  cases hpv3 with | cons hnet3 _ hlok3 hrm3 _ hpv4 =>
  rw [nextBundleIds_non_init (by decide) (by decide)] at hpv4
  obtain ⟨_, hnskip3, hA3⟩ := bob_call3_real hpki2 hnskip2 hA2 hnet3 hlok3 hrm3
  cases hpv4 with | @cons _ _ _ _ _ tail_rem hnet4 hpre4 _ hrm4 hsub4 hpv5 =>
  cases hpv5 with | nil htail =>
  unfold runTrace; simp only [runSteps_append, runSteps]
  exact alice_call4_real hfit hgwf hnskip3 hA3 hnet4 hpre4 hrm4 hsub4 htail

theorem no_skippedKeyStored_take5_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hex : Explains interp r S g ss vis (rcprTrace.take 5)) :
    ∀ idx s pk n seed rIdx src,
      (runTrace r ss).getEventAt TREvent idx ≠ some (.SkippedKeyStored s pk n seed rIdx src) :=
  (take5_inv_real hfit hex).1

theorem alice_unique_snapshot_take5_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hex : Explains interp r S g ss vis (rcprTrace.take 5)) :
    ∃ idxP stP,
      ((runTrace r ss).at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩ ∧
      (∀ j st, idxP < j → ((runTrace r ss).at? j : Option TRStEntry) ≠ some ⟨⟨"alice", st⟩⟩) ∧
      (∀ i st, ((runTrace r ss).at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
      gamma interp S g stP.rk = rcprAliceRk4 ∧ gamma interp S g stP.dhs = rcprAliceDhs4 ∧
      gamma interp S g stP.cks = rcprAliceCks4 ∧
      (∀ c ∈ stP.recv, gamma interp S g c.chainKey = rcprAliceCk0 ∨ gamma interp S g c.chainKey = rcprAliceCk1) :=
  (take5_inv_real hfit hex).2

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
