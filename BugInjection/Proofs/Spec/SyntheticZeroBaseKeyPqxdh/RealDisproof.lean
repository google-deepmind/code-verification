/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug09.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.ImplTrace
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Defs
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Memo

/-!
# Real-Primitives `(S)` and `(I)` Disproof Bridge for `synthetic-zero-base-key-pqxdh`

Proves `impl_half_real_of_three_calls_elf`, `spec_half_real`,
`coinsFresh_zeroBaseKeyPqxdhCli_real`, `cliSetupMatchesRealPinned_satisfiable`, and
`not_signalSessionSecureReal_of_implHalf` for `Witnesses.ZeroBaseKeyPqxdhCli` under
`CliSetupMatchesRealPinned`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeRealSpec not_signalSessionSecureForReal_of_realSpec_witness
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (leBytesFast withForcedNat withForcedNat_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned realPubKeysMatchTable_hb)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_concat gamma_litOf_eq)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry listCovers_mono not_macTagForgeryOrCollision_nil)
open Symbolic.BugInjection.Proofs.RealPrims
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (ValidCall0Files)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs
  (cliEventsZbk_eq ctZbk16 drop_sub_eight_append evRecvZbk forgedPt9 macZbk8 msg38ZbkFast
   msg38_zbk msg38_zbk_eq_fast msg38_zbk_props)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Memo
  (attackerKnows_xZbkMsg bobTrials_zeroDh_nil macZbk8_len msgZbk parseTrSignalMsg_xZbkMsg
   spqrHeaded_litOf take_sub_eight_append trWireBytes_zbkVariation wirePairZbk_spec wireZbk
   wireZbkBytes wireZbkBytesOf xZbk xZbkMsg)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.ImplTrace
  (zbkBundle_blob_eq zbkC2Msg zbkC2Out zbkInp0 zbkInp1 zbkInp2 zbkOut0 zbkOut1 zbkOut2
   zbk_ev2_eq zbk_pqFromHonest)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

private theorem leBytes_eq_leBytesFast :
    ∀ (n w : Nat), DY.Libsignal.Composed.Refinement.leBytes n w = leBytesFast n w
  | 0, _ => rfl
  | n + 1, w => by
    unfold DY.Libsignal.Composed.Refinement.leBytes leBytesFast
    rw [withForcedNat_eq, withForcedNat_eq, leBytes_eq_leBytesFast n]
    have hmod : BitVec.ofNat 8 (w % 256) = BitVec.ofNat 8 w := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_mod_of_dvd]
    change BitVec.ofNat 8 w :: leBytesFast n (w / 256) =
      BitVec.ofNat 8 (w % 256) :: leBytesFast n (w / 256)
    rw [hmod]

private theorem zbkSetup_plausible :
    Witnesses.ZeroBaseKeyPqxdhCli.setup.Plausible := by
  dsimp only [Witnesses.ZeroBaseKeyPqxdhCli.setup, Symbolic.BugInjection.natBytes]
  simp only [leBytes_eq_leBytesFast]
  decide +kernel

/-- Direct-ELF real-primitives `ImplHalf` for `ZeroBaseKeyPqxdhCli` from three concrete CLI runs. -/
theorem impl_half_real_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs zbkInp0 = some (zbkOut0 files0))
    (hRun1 : cliRunElf H addrs (zbkInp1 files0) = some (zbkOut1 files1))
    (hRun2 : cliRunElf H addrs zbkInp2 = some (zbkOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup)
      H Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  PreKey3CallSpec.ss_impl_half_real_of_three_calls_elf
    (w := Witnesses.ZeroBaseKeyPqxdhCli.setup)
    zbkSetup_plausible realPubKeysMatchTable_hb rfl rfl rfl zbkBundle_blob_eq
    (c2Msg := zbkC2Msg) (c2Out := zbkC2Out) (ev2 := evRecvZbk)
    (by decide +kernel) (by decide +kernel) zbk_pqFromHonest zbk_ev2_eq cliEventsZbk_eq
    H addrs files0 files1 files2 hValid0 hRun0 hRun1 hRun2

private theorem sameSetupAsHB_zbk :
    PreKey3CallSpec.SameSetupAsHB Witnesses.ZeroBaseKeyPqxdhCli.setup where
  hopk := rfl
  haliceId := rfl
  hbobId := rfl
  hspk := rfl
  hkyberPk := leBytes_eq_leBytesFast 1568 _
  hkyberSk := congrArg (List.drop 1) (leBytes_eq_leBytesFast 3169 _)
  hregIdA := rfl
  hspkId := rfl
  hkpkId := rfl

private theorem zeroDh_take33_ne_pkEkFast :
    (0x05#8 :: CompRI0Census.zeroDh).take 33 ≠ ecKey PreKey3CallSpec.pkEkFast := by
  rw [Dag38X25519Lits.pkEkFast_eq]
  decide +kernel

private theorem zeroDh_take33_eq_ecKey :
    (0x05#8 :: CompRI0Census.zeroDh).take 33 = ecKey CompRI0Census.zeroDh := by
  decide +kernel

private def checkZbkOuterFast (b : HwBytes) : Bool :=
  match parsePreKeyWire b with
  | some p =>
    decide (p.version = 4) &&
    decide (p.signedPreKeyId =
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId) &&
    decide (p.kyberPreKeyId =
      some Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId) &&
    decide (p.identityKey.take 33 = ecKey Dag38X25519Lits.pk0Lit) &&
    decide (p.preKeyId = none) &&
    decide (p.kyberCiphertext = some (kyberKey Dag38X25519Lits.compKyberCt0Lit))
  | none => false

private theorem checkZbkOuterFast_ok : checkZbkOuterFast msg38ZbkFast = true := by
  decide +kernel

private theorem zbk_outer_and_kc {p : PreKeyFields}
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup iw r)
    (hp : parsePreKeyWire msg38_zbk = some p) :
    Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire.PreKeyOuterMatches
      iw.1 r msg38_zbk p ∧
    p.kyberCiphertext = some (kyberKey compKyberCt0) := by
  have hok := checkZbkOuterFast_ok
  have hp_fast : parsePreKeyWire msg38ZbkFast = some p := msg38_zbk_eq_fast ▸ hp
  unfold checkZbkOuterFast at hok
  rw [hp_fast] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hver, hspk⟩, hkpk⟩, hik⟩, hopk⟩, hkc⟩
  rw [← Dag38X25519Lits.pk0Fast_eq] at hik
  rw [← Dag38X25519Lits.compKyberCt0_eq] at hkc
  exact ⟨PreKey3CallSpec.preKeyOuterMatches_of_sameSetupAsHB
    sameSetupAsHB_zbk hfit hp hver hspk hkpk hik hopk, hkc⟩

private theorem faithfulInner_xZbkMsg_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr₂ : ExecTrace}
    {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {q₀ p : PreKeyFields}
    (hfi₀ : FaithfulInner interp S g (CompPrefixInvEnc.encOut tr₂ stA cl pq) q₀)
    (hct_p : p.inner.ciphertext = ctZbk16)
    (hrk_p : p.inner.senderRatchetKey = q₀.inner.senderRatchetKey)
    (hcnt_p : p.inner.counter = 0) (hver_p : p.inner.messageVersion = 4)
    (hpq_p : p.inner.pqRatchet = q₀.inner.pqRatchet)
    (hwire_of :
      wireZbkBytesOf q₀.inner.senderRatchetKey.bytes.toList q₀.inner.pqRatchet = wireZbkBytes)
    (hpm : p.message = wireZbkBytes ++ macZbk8) :
    FaithfulInner interp S g (xZbkMsg tr₂ stA cl) p ∧
      p.message = gamma interp S g (xZbkMsg tr₂ stA cl) ∧
      gamma interp S g (wireZbk tr₂ stA cl) = wireZbkBytes := by
  obtain ⟨m₀, hp₀, _, _, _, _, hrk₀, hpq₀, _, _⟩ := hfi₀
  change DY.Libsignal.TripleRatchet.parseTrSignalMsg
    (Census443Defs.encOut tr₂ stA cl pq) = some m₀ at hp₀
  rw [CompRFaithfulInner.parseTrSignalMsg_encOut] at hp₀
  injection hp₀ with hm₀_eq; subst hm₀_eq
  have hrk_γ : gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) =
      q₀.inner.senderRatchetKey.bytes.toList := hrk₀
  have hpq_γ : gamma interp S g (CompRNoBSC.encPqMsg tr₂ stA cl) = q₀.inner.pqRatchet := hpq₀
  have hγwire : gamma interp S g (wireZbk tr₂ stA cl) = wireZbkBytes := by
    unfold wireZbk
    rw [CompRFaithfulInner.gamma_trWire_eq, trWireBytes_zbkVariation,
        hrk_γ, gamma_litOf_eq, hpq_γ]
    exact hwire_of
  have htake : p.message.take (p.message.length - 8) = wireZbkBytes := by
    rw [hpm, take_sub_eight_append macZbk8_len]
  have hdrop : p.message.drop (p.message.length - 8) = macZbk8 := by
    rw [hpm, drop_sub_eight_append macZbk8_len]
  have hγmsg : p.message = gamma interp S g (xZbkMsg tr₂ stA cl) := by
    rw [xZbkMsg, gamma_concat, hγwire, gamma_litOf_eq, hpm]
  refine ⟨⟨msgZbk tr₂ stA cl, parseTrSignalMsg_xZbkMsg tr₂ stA cl, ?_⟩, hγmsg, hγwire⟩
  refine ⟨?_, ?_, spqrHeaded_litOf macZbk8, ?_, ?_, ?_, ?_, ?_⟩
  · change gamma interp S g (wireZbk tr₂ stA cl) = _; rw [htake]; exact hγwire
  · change gamma interp S g (litOf macZbk8) = _; rw [gamma_litOf_eq, hdrop]
  · change gamma interp S g (litOf ctZbk16) = _; rw [gamma_litOf_eq, hct_p]
  · change gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) = _; rw [hrk_p]; exact hrk_γ
  · change gamma interp S g (CompRNoBSC.encPqMsg tr₂ stA cl) = _; rw [hpq_p]; exact hpq_γ
  · change (0 : UInt32).toNat = p.inner.counter.toNat; rw [hcnt_p]; rfl
  · change (4 : UInt8).toNat = p.inner.messageVersion.toNat; rw [hver_p]; rfl

private abbrev zbkExtraCands : List CandEntry := Dag38NoCollision.zbkExtraCands

private theorem zbk_noCandCollision :
    PreKey3CallSpec.noCandCollision38Bool zbkExtraCands = true :=
  Dag38NoCollision.zbk_noCandCollision

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
/-- Real-primitives specification half `(S)` for `ZeroBaseKeyPqxdhCli` under
`CliSetupMatchesRealPinned`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup)
      Witnesses.ZeroBaseKeyPqxdhCli.trace := by
  rw [← cliEventsZbk_eq]
  change cliCompShapeRealSpec.SpecHalf
    (CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup)
    (PreKey3CallSpec.cliEventsGen msg38_zbk forgedPt9)
  have ⟨hhead38, hq38, _, _⟩ := msg38_zbk_props
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hq38
  obtain ⟨q₀, hq₀, hcan₀⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
  obtain ⟨hpbk, _, hct_p, hrk_p, hcnt_p, hver_p, hpq_p, hwire_of, hpm_p, hopk_p⟩ :=
    wirePairZbk_spec hq₀ hp
  refine PreKey3CallSpec.spec_half_real3Call_of_gen
    Witnesses.ZeroBaseKeyPqxdhCli.setup msg38_zbk forgedPt9 sameSetupAsHB_zbk hhead38 hp
    (fun iw r S g pre mid post hb shown cl e c' hfit _hSpqr
      _hpre _hmid _hpost _hm₀ _hns _hreach _hnb _hnoleak hpins
      _ _ _ _ _ _ _ wb _hikA hek_eq _hct_eq _hkeys_eq hpm => ?_)
    (fun iw r S g blk₁ pre mid post hb shown cl e c' hfit hSpqr
      hpre hmid hpost hm₀ _hek₂ _hct₂ _hekK hctK hencK hsm hex_mv hpins => ?_)
  · obtain ⟨p', hp', hbk_m, _⟩ := hpm
    rw [hp] at hp'
    injection hp' with hp_eq; subst hp_eq
    have ho_canon := PreKey3CallSpec.canonicalOut_eq_iniAliceOut hfit.1.1.1.1
      (runMoves pre (setupTrace r)).1
    have hek_γ : gamma iw.1 S g wb.ek = PreKey3CallSpec.pkEkFast := by
      rw [hek_eq, ho_canon]
      exact (PreKey3CallSpec.gamma_o_ek_ct_real hfit.1.2.2 hpins).1
    rw [hpbk, hek_γ] at hbk_m
    exact zeroDh_take33_ne_pkEkFast hbk_m
  · let tr₁ := (runMoves pre (setupTrace r)).1
    let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
    let ms' := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post
    have ho_canon : o = PreKey3CallSpec.canonicalOut tr₁ :=
      PreKey3CallSpec.canonicalOut_eq_iniAliceOut hfit.1.1.1.1 tr₁
    have hstA_canon : stA = PreKey3CallSpec.canonicalStA tr₁ :=
      PreKey3CallSpec.canonicalStA_eq_iniAliceStartState hfit.1.1.1.1 hfit.2.2.2 tr₁
    obtain ⟨_, _, _, _, _, hmsg₀⟩ :=
      CompRX0Mem.sendMatches_append_inv hsm CompRX0SS38.sentWireBytes_len hq₀
    have hfi₀ := CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic
      iw.1 S g tr₂ stA cl (tr₂.length + 2) q₀ rfl rfl hmsg₀.symm hcan₀
    obtain ⟨hfi, hγmsg, hγwire⟩ :=
      faithfulInner_xZbkMsg_real hfi₀ hct_p hrk_p hcnt_p hver_p hpq_p hwire_of hpm_p
    obtain ⟨hout, hkc_ct0⟩ := zbk_outer_and_kc hfit hp
    have hbk_take :
        p.baseKey.take 33 = ecKey (gamma iw.1 S g (litOf CompRI0Census.zeroDh)) := by
      rw [gamma_litOf_eq, hpbk]
      exact zeroDh_take33_eq_ecKey
    have hkc_o : p.kyberCiphertext = some (kyberKey (gamma iw.1 S g o.ct)) := by
      rw [ho_canon, (PreKey3CallSpec.gamma_o_ek_ct_real hfit.1.2.2 hpins).2]
      exact hkc_ct0
    have hx_mem : xZbk r tr₁ tr₂ cl ∈ preKeyRepresentations iw.1 r S g ms' msg38_zbk :=
      PreKey3CallSpec.swap_and_mem_real38 (x := xZbk r tr₁ tr₂ cl) rfl hp hout
        (knows_litOf CompRI0Census.zeroDh _) hctK (attackerKnows_xZbkMsg hencK)
        hbk_take hkc_o hγmsg hfi
    refine ⟨xZbk r tr₁ tr₂ cl, hx_mem, ?_⟩
    unfold BobStartCollision BobSessionStartCollidesOrImplicitRejects
    dsimp only
    have hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg (xZbk r tr₁ tr₂ cl).msg =
        some (msgZbk tr₂ stA cl) := parseTrSignalMsg_xZbkMsg tr₂ stA cl
    have hbt_nil : bobTrials r (runTraceMoves r ms') p (xZbk r tr₁ tr₂ cl)
        (msgZbk tr₂ stA cl) = [] :=
      bobTrials_zeroDh_nil r (runTraceMoves r ms') p (xZbk r tr₁ tr₂ cl)
        (msgZbk tr₂ stA cl) hopk_p hpbk
    rw [hparse]; dsimp only; rw [hbt_nil]
    rintro (hkm | hmc | hmac)
    · exact PreKey3CallSpec.not_kyberMismatchOn_o_ct_real sameSetupAsHB_zbk hfit hpins rfl hkm
    · rw [List.flatMap_nil, List.append_nil] at hmc
      refine PreKey3CallSpec.not_memoCollisionOn_ms'_of_extraCands
        (extraCs := zbkExtraCands)
        (newTerms := [(xZbk r tr₁ tr₂ cl).ek, (xZbk r tr₁ tr₂ cl).ct, (xZbk r tr₁ tr₂ cl).msg])
        sameSetupAsHB_zbk hfit hSpqr hex_mv.1.2.1.2.1 hex_mv.1.2.1.2.2.1.1
        hpre hmid hpost hm₀ hpins ?_ zbk_noCandCollision hmc
      have hsub_dag : PreKey3CallSpec.allDagCands38 ⊆
          PreKey3CallSpec.allDagCands38 ++ zbkExtraCands :=
        fun _ hc => List.mem_append_left _ hc
      have hsub_ext : zbkExtraCands ⊆
          PreKey3CallSpec.allDagCands38 ++ zbkExtraCands :=
        fun _ hc => List.mem_append_right _ hc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, dPkDhs, dKct,
        _, _, _, _, _, _, _, _, _, _, _, _, hcovPqMsg0, _⟩ :=
        PreKey3CallSpec.inDag_core38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact (PreKey3CallSpec.inDag_litOf (hsub_ext List.mem_cons_self)).2
      · change NoCollision.ListCovers _ _ _ (gamma' iw.1 S g o.ct).memo
        rw [ho_canon]
        exact listCovers_mono hsub_dag dKct.2
      · change NoCollision.ListCovers _ _ _ (gamma' iw.1 S g (xZbkMsg tr₂ stA cl)).memo
        rw [hstA_canon]
        have hγwire' : gamma iw.1 S g (wireZbk tr₂ (PreKey3CallSpec.canonicalStA tr₁) cl) =
            wireZbkBytes := hstA_canon ▸ hγwire
        have dRk := PreKey3CallSpec.inDag_mono hsub_dag dPkDhs
        have dPq : PreKey3CallSpec.InDag iw.1 S g ([randTerm tr₂.length 32] ++ [])
            (PreKey3CallSpec.shapeFn38 iw.1 S g tr₁ tr₂ cl)
            (PreKey3CallSpec.allDagCands38 ++ zbkExtraCands)
            (CompRNoBSC.encPqMsg tr₂ (PreKey3CallSpec.canonicalStA tr₁) cl)
            (gamma iw.1 S g (CompRNoBSC.encPqMsg tr₂ (PreKey3CallSpec.canonicalStA tr₁) cl)) :=
          ⟨rfl, listCovers_mono hsub_dag hcovPqMsg0⟩
        have dWire := PreKey3CallSpec.inDag_trWireKnown hγwire' dRk
          (PreKey3CallSpec.inDag_litOf
            (hsub_ext (List.mem_cons_of_mem _ List.mem_cons_self)))
          dPq
          (hsub_ext (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        exact (PreKey3CallSpec.inDag_concat dWire
          (PreKey3CallSpec.inDag_litOf
            (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          rfl
          (hsub_ext (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
    · exact not_macTagForgeryOrCollision_nil hmac

/-- Coin freshness for `ZeroBaseKeyPqxdhCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_zeroBaseKeyPqxdhCli_real :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup iw r →
      CoinsFresh r Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits
      hf.1.1 (by decide +kernel)

/-- Non-vacuity of `CliSetupMatchesRealPinned` on `ZeroBaseKeyPqxdhCli.setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.ZeroBaseKeyPqxdhCli.setup zbkSetup_plausible

/-- Refutes `SignalSessionSecureForLegacy` at `elfRel elf` from a real-primitives
`ImplHalf` on `ZeroBaseKeyPqxdhCli`. -/
theorem not_signalSessionSecureForReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup) elf
        Witnesses.ZeroBaseKeyPqxdhCli.trace) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy
          (DY.Libsignal.Composed.Refinement.Cli.elfRel elf) :=
  not_signalSessionSecureForReal_of_realSpec_witness
    spec_half_real hi coinsFresh_zeroBaseKeyPqxdhCli_real

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitives `ImplHalf` on
`ZeroBaseKeyPqxdhCli`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.ZeroBaseKeyPqxdhCli.setup) elf
        Witnesses.ZeroBaseKeyPqxdhCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness
    spec_half_real hi coinsFresh_zeroBaseKeyPqxdhCli_real

end

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof
