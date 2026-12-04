/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.Blobs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import BugInjection.Proofs.Spec.SyntheticRecvCommon.MacLaws7003
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision

/-!
# Real-Primitive `(S)` Disproof for `natural-39-signal-message-version-low-nibble-mask`

Proves `not_explains_n39_real`, `not_collisionAfterExplainedPrefix_n39_real`, and
`spec_half_real_spec` under `CliSetupMatchesRealPinnedSpec` and `RealSpqrSemantics` with zero `(I)`
binary-refinement imports:

1. Call 3 (`ev3`) is an exit-`0` `Whisper` (`0x02`) receive whose inner `SignalMessage` leading byte
   is `0x04` (high nibble `0`, low nibble `4`). Any matching party step on a `0x02` frame must run
   `receiveSignalMsg`, which enforces `msg.version = 4` (`x.version.toNat % 16 = 4`), forcing byte 0
   of `gamma interp S g msg.wire` to lie in `64..79` (`≠ 4`), refuting `Explains` on any prefix
   followed by `ev3`.
2. On the 5-event clean prefix (`[evInit, evSend, evRecv sentWireBytes, leak cksA1, leak spqrA1]`),
   `explains_clean5_23209_real` + `RecvNoCollision23209Real` (`tMut3_mem_recvReps_clean5_23209_real`,
   `not_recvCollisionOn_tMut3_clean5_23209_real`, `not_reselectCollisionOn_tMut3_clean5_23209_real`)
   discharge `¬ NextEventCollides` at Call 3, while Calls 1 and 2 reuse
   `not_nextEventCollides_ev1_23209_real` and `not_nextEventCollides_ev2_23209_real`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.RealDisproof

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg TRState messageDecrypt messageDecryptSkipped messageVersion parseTrSignalMsg
   receiveSignalMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MatchesEventsAt OpaqueSymbolSemantics PreKeyRecvMatches PreKeyRecvOpkMatches
   ProtocolSetup ReadsFaithfully RunMatches Step VisEntry bobOpkPk bobVis concretizeAll
   concretizeTrWire decVis gamma parsePreKeyWire received runSteps runWrapped stepView)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix NextEventCollides)
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShapeSpqr hexBytes)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireBytes)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs
  (coins3Fast coins3HexStr coins3Hex_eq in3Fast in3HexStr in3Hex_eq leakCk1Fast leakCk1HexStr
   leakCk1Hex_eq leakSpqr1Fast leakSpqr1HexStr leakSpqr1Hex_eq n39WitnessTrace out3Fast out3HexStr
   out3Hex_eq)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
  (explains_clean5_23209_real prefix5Events23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (ghostAndSemMatchSetup_gClean23209 honestSaltsOf_ssClean5 runTrace_ssClean5)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (body3Fast_n39 mac3Fast_n39 not_nextEventCollides_ev1_23209_real
   not_nextEventCollides_ev2_23209_real not_readCollisionCli_ssClean5_23209_real
   not_recvCollisionOn_tMut3_clean5_23209_real not_reselectCollisionOn_tMut3_clean5_23209_real
   tMut3_mem_recvReps_clean5_23209_real wire3Fast_n39)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec cksA1_23209 hbSetup spqrA1_23209)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (step_ok_decrypt step_ok_decryptSkipped)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
  (explains_append_split)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003
  (not_signalMsgAcceptedOnlyViaCollision_of_no_explains)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst)
open Symbolic.Swarm.CREF.TR.RecvDec (getLocalState_snd)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_collisionAfterExplainedPrefix_of_from not_collision_nil not_collision_step_env
   not_collision_step_irrelevant not_collision_step_run not_nextEventCollides_accepted_recv)
open Symbolic.Swarm.CREF (rpkT_getMessageSentAt_of_at? rpkT_receiveSignalMsg_some)

/-! ## 1. Witness Constants, Structured Events, and Prefix-5 Bridge -/

/-- Recorded witness setup (`setup_seed = 23209`, `rng_seed = 41`). -/
@[expose] def n39Setup : PQXDHSpqrSetup := setup

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_spec_eq_hb :
    CliSetupMatchesRealPinnedSpec n39Setup = CliSetupMatchesRealPinnedSpec hbSetup := rfl

theorem in3Fast_split :
    in3Fast = 0x02#8 :: body3Fast_n39 ∧
    body3Fast_n39 = wire3Fast_n39 ++ mac3Fast_n39 ∧
    body3Fast_n39.take (body3Fast_n39.length - 8) = wire3Fast_n39 ∧
    body3Fast_n39.drop (body3Fast_n39.length - 8) = mac3Fast_n39 ∧
    wire3Fast_n39.head? = some 0x04#8 ∧
    mac3Fast_n39.length = 8 := by
  decide +kernel

@[expose] def ev0 : RunEvent := evInit
@[expose] def ev1 : RunEvent := evSend
@[expose] def ev2 : RunEvent := evRecv sentWireBytes

@[expose] def ev3 : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := in3Fast
    coins := coins3Fast
    exit := some (0, out3Fast) }

@[expose] def n39Prefix5 : List CliEvent :=
  [.run ev0, .run ev1, .run ev2,
   .env (.leak "alice" leakCk1Fast),
   .env (.leak "alice" leakSpqr1Fast)]

@[expose] def n39Events : List CliEvent :=
  [.run ev0, .run ev1, .run ev2,
   .env (.leak "alice" leakCk1Fast),
   .env (.leak "alice" leakSpqr1Fast),
   .run ev3]

section TraceEq
attribute [local irreducible]
  Symbolic.BugInjection.hexBytes
  leakCk1Fast leakSpqr1Fast in3Fast coins3Fast out3Fast

private theorem n39RawEvents_eq :
    ([.run evInit, .run evSend, .run (evRecv sentWireBytes),
      .env (.leak "alice" (hexBytes leakCk1HexStr)),
      .env (.leak "alice" (hexBytes leakSpqr1HexStr)),
      .run { party := "bob",
             cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
             input := hexBytes in3HexStr,
             coins := hexBytes coins3HexStr,
             exit := some (0, hexBytes out3HexStr) }] : List CliEvent) =
    n39WitnessTrace := by
  unfold evInit evSend evRecv cliCoins0 n39WitnessTrace
    Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
      rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

theorem n39Events_eq : n39Events = n39WitnessTrace := by
  rw [← n39RawEvents_eq]
  unfold n39Events ev0 ev1 ev2 ev3
  rw [leakCk1Hex_eq, leakSpqr1Hex_eq, in3Hex_eq, coins3Hex_eq, out3Hex_eq]

end TraceEq

private theorem leakCk1Fast_eq_cksA1 : leakCk1Fast = cksA1_23209 :=
  eq_of_beq (by rfl_kernel)

private theorem leakSpqr1Fast_eq_spqrA1 : leakSpqr1Fast = spqrA1_23209 :=
  eq_of_beq (by rfl_kernel)

private theorem n39Prefix5_eq_prefix5Events23209 : n39Prefix5 = prefix5Events23209 := by
  unfold n39Prefix5 prefix5Events23209 ev0 ev1 ev2
  rw [leakCk1Fast_eq_cksA1, leakSpqr1Fast_eq_spqrA1]

/-! ## 2. Universal `Explains` Refutation on Call 3 (`0x04` Low-Nibble Version Byte) -/

private theorem gamma_trWireMsg_head {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    (gamma interp S g x.pack).head? =
      some (BitVec.ofNat 8 (x.version.toNat * 16 + x.encodingVariation.versionLowNibble % 16)) := by
  unfold gamma DY.Libsignal.Composed.Refinement.gamma'
  rw [DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)]
  rfl

private theorem parseTrSignalMsg_wire_inv {raw : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg raw = some msg) :
    ∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      msg.wire = x.pack ∧ msg.version = x.version % 16 := by
  unfold parseTrSignalMsg at hp
  rcases hsp : DY.Concat.split raw (raw.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · simp [hsp] at hp
  · simp only [hsp, bind, Option.bind] at hp
    unfold DY.TrWire.trWireMsgFields? at hp
    rcases hv : wire.view? DY.TrWire.TrWireMsg.SubF with _ | x
    · simp [hv] at hp
    · simp only [hv, pure, Option.some.injEq] at hp
      subst hp
      have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
      change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hv
      rw [hv] at hpv
      exact ⟨x, hpv.symm, rfl⟩

private theorem version_nibble_byte_ne_four (ver : UInt8) (lo : Nat)
    (hver : ver % 16 = messageVersion) :
    BitVec.ofNat 8 (ver.toNat * 16 + lo % 16) ≠ 0x04#8 := by
  have hm : ver.toNat % 16 = 4 := by
    have h0 := congrArg UInt8.toNat hver
    rw [UInt8.toNat_mod] at h0
    exact h0
  intro heq
  have hnat : (ver.toNat * 16 + lo % 16) % 256 = 4 := by
    simpa [BitVec.toNat_ofNat] using congrArg BitVec.toNat heq
  omega

private theorem whisper_dec_contradiction {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr tr' : ExecTrace}
    {stIdx msgIdx : Nat} {raw : DY.Bytes} {msg : TRSignalMsg}
    {v : List VisEntry} {inp : VisEntry} {drs outs : List VisEntry}
    (hget : tr.getMessageSentAt msgIdx = some raw)
    (hp : parseTrSignalMsg raw = some msg)
    (hver : msg.version = messageVersion)
    (hv_eq : v = decVis tr tr' stIdx msgIdx (runWrapped ev3) ++
      DY.Libsignal.Composed.Refinement.exposures tr tr')
    (hv_split : v = inp :: (drs ++ outs))
    (hrf : ReadsFaithfully interp r S g tr inp ev3.input) : False := by
  have hwrap : runWrapped ev3 = false := by
    dsimp only [runWrapped, ev3]
    rw [in3Fast_split.1]
    decide
  rw [hwrap] at hv_eq
  unfold decVis at hv_eq
  rw [hget] at hv_eq
  dsimp only [Option.map_some, Option.toList_some, Bool.false_eq_true, ↓reduceIte,
    List.cons_append] at hv_eq
  have hinp : inp = ⟨.recv, [raw], .whisper, none⟩ := (List.cons.inj (hv_split.symm.trans hv_eq)).1
  subst hinp
  dsimp only [ReadsFaithfully, ev3] at hrf
  rw [in3Fast_split.1] at hrf
  obtain ⟨_, _, _, hwf_msg⟩ := hrf
  obtain ⟨hg_wire, _, _, _⟩ := hwf_msg msg hp
  rw [in3Fast_split.2.2.1] at hg_wire
  obtain ⟨x, hx_wire, hx_ver⟩ := parseTrSignalMsg_wire_inv hp
  rw [hx_wire] at hg_wire
  have hhead := (congrArg List.head? hg_wire).symm.trans (gamma_trWireMsg_head x)
  rw [in3Fast_split.2.2.2.2.1] at hhead
  exact version_nibble_byte_ne_four x.version x.encodingVariation.versionLowNibble
    (hx_ver ▸ hver) (Option.some.inj hhead.symm)

theorem not_explains_append_ev3 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEvent} :
    ¬ Explains interp r S g ss vis (evs₁ ++ [.run ev3]) := by
  intro hex
  obtain ⟨_, _, _, _, _, _, _, _, _, hm⟩ := explains_append_split hex
  cases hm with
  | @run0 _ _ _ _ _ _ _ _ hrej _ =>
    exact hrej out3Fast rfl
  | @run1 _ _ pre s _ _ _ v _ _ hrm _ =>
    set tr := runSteps pre _
    obtain ⟨_, _, hfits, _, hok, _, hv_eq, inp, drs, outs, hv_split, hinp, _, _, hrf, _⟩ := hrm
    cases s with
    | bobStart b a kh regA mh pqIdx spqr =>
      have hinp_eq : inp = ⟨.recv, received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList,
          .preKeyRecv, none⟩ := by
        have hv0 := hv_split.symm.trans hv_eq
        unfold stepView bobVis at hv0
        simp only [hok, ↓reduceIte, List.cons_append] at hv0
        injection hv0
      rw [hinp_eq] at hinp
      have hpk_opk : PreKeyRecvOpkMatches interp r S g ev3.input
          (received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList) := hinp.2
      have hpk_rec : ∃ x y z, PreKeyRecvMatches interp r S g ev3.input [x, y, z] := by
        unfold PreKeyRecvOpkMatches at hpk_opk
        rcases hts : received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList with
          _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [hts] at hpk_opk
        · exact False.elim hpk_opk
        · exact False.elim hpk_opk
        · exact False.elim hpk_opk
        · exact ⟨x, y, z, hpk_opk.1⟩
        · exact ⟨x, y, z, hpk_opk.1⟩
        · exact False.elim hpk_opk
      obtain ⟨_, _, _, p, hp, _⟩ := hpk_rec
      dsimp only [ev3] at hp
      rw [in3Fast_split.1] at hp
      cases hp
    | messageDecrypt me stIdx msgIdx pqIdx spqr =>
      have hok_copy := hok
      rw [step_ok_decrypt] at hok_copy
      unfold messageDecrypt at hok_copy
      rw [run_bind_fst] at hok_copy
      rcases hst : ((DY.PersistentLocalState.getLocalState me stIdx : Traceful TRState).run tr).1 with
        _ | st
      · simp [hst] at hok_copy
      · rw [hst, getLocalState_snd] at hok_copy; dsimp only at hok_copy
        rw [run_bind_fst] at hok_copy
        rcases hrsm : ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
        · simp [hrsm] at hok_copy
        · obtain ⟨raw, hat, hp, hver⟩ := rpkT_receiveSignalMsg_some hrsm
          unfold stepView at hv_eq
          simp only [hok, ↓reduceIte] at hv_eq
          exact whisper_dec_contradiction (rpkT_getMessageSentAt_of_at? hat) hp hver hv_eq hv_split hrf
    | messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqr =>
      have hok_copy := hok
      rw [step_ok_decryptSkipped] at hok_copy
      unfold messageDecryptSkipped at hok_copy
      rw [run_bind_fst] at hok_copy
      rcases hst : ((DY.PersistentLocalState.getLocalState me stIdx : Traceful TRState).run tr).1 with
        _ | st
      · simp [hst] at hok_copy
      · rw [hst, getLocalState_snd] at hok_copy; dsimp only at hok_copy
        rw [run_bind_fst] at hok_copy
        rcases hrsm : ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
        · simp [hrsm] at hok_copy
        · obtain ⟨raw, hat, hp, hver⟩ := rpkT_receiveSignalMsg_some hrsm
          unfold stepView at hv_eq
          simp only [hok, ↓reduceIte] at hv_eq
          exact whisper_dec_contradiction (rpkT_getMessageSentAt_of_at? hat) hp hver hv_eq hv_split hrf
    | _ =>
      exact absurd hfits (by simp [Step.FitsCmd, ev3])

theorem not_explains_n39_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry} :
    ¬ Explains interp r S g ss vis trace := by
  change ¬ Explains interp r S g ss vis n39WitnessTrace
  rw [← n39Events_eq]
  exact not_explains_append_ev3 (evs₁ := n39Prefix5)

/-! ## 3. Call 3 Non-Collision & Whole-Trace `SpecHalf` -/

private theorem not_nextEventCollides_ev3_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex5 : Explains interp r S g ss vis n39Prefix5) :
    ¬ NextEventCollides interp r S g ss vis n39Prefix5 ev3 := by
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf hex5.1
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  have hin : ev3.input = wireWhisperTag :: body3Fast_n39 := in3Fast_split.1
  refine not_nextEventCollides_accepted_recv rfl hin (fun _ => ?_) (fun p hp => ?_)
  · rw [n39Prefix5_eq_prefix5Events23209]
    exact not_signalMsgAcceptedOnlyViaCollision_of_no_explains
      (explains_clean5_23209_real hf hSpqr hex5.1)
      (not_readCollisionCli_ssClean5_23209_real hf)
      (by rw [runTrace_ssClean5 ha hb hopk]; exact tMut3_mem_recvReps_clean5_23209_real hc hReal hSpqr hkpk)
      (fun _ _ _ => not_explains_append_ev3)
      (by rw [runTrace_ssClean5 ha hb hopk, honestSaltsOf_ssClean5 ha hb hopk]
          exact not_recvCollisionOn_tMut3_clean5_23209_real hc hReal hSpqr hkpk ha hb hopk)
      (by rw [runTrace_ssClean5 ha hb hopk, honestSaltsOf_ssClean5 ha hb hopk]
          exact not_reselectCollisionOn_tMut3_clean5_23209_real hc hReal hSpqr hkpk ha hb hopk)
  · have htag : wireWhisperTag ≠ wirePrekeyTag := by decide
    simp [parsePreKeyWire, htag] at hp

theorem not_collisionAfterExplainedPrefix_n39_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec n39Setup (interp, W) r)
    (hSpqr : RealSpqrSemantics S) :
    ¬ CollisionAfterExplainedPrefix interp r S trace := by
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r := fits_spec_eq_hb ▸ hf
  have hc := hf_hb.1.2.1
  have hReal := hf_hb.1.2.2
  have hwf := hf_hb.1.1.1
  change ¬ CollisionAfterExplainedPrefix interp r S n39WitnessTrace
  rw [← n39Events_eq]
  apply not_collisionAfterExplainedPrefix_of_from
  unfold n39Events
  apply not_collision_step_irrelevant rfl
  apply not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev1_23209_real hc hReal hwf hex)
  apply not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev2_23209_real hf_hb hSpqr hex)
  apply not_collision_step_env
  apply not_collision_step_env
  apply not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev3_real hf_hb hSpqr hex)
  exact not_collision_nil

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-39-signal-message-version-low-nibble-mask` under `CliSetupMatchesRealPinnedSpec n39Setup`. -/
theorem spec_half_real_spec :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinnedSpec n39Setup) trace := by
  intro ⟨interp, W⟩ r hf
  refine ⟨hf.1.1.1, fun S hSpqr hdisj => ?_⟩
  have hSpqrSem : RealSpqrSemantics S := by
    obtain ⟨hInit, hSend, hRecv, hCk⟩ := hSpqr
    exact ⟨hInit, hSend, hRecv, hCk⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_n39_real hex
  · exact not_collisionAfterExplainedPrefix_n39_real hf hSpqrSem hcol

end Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
