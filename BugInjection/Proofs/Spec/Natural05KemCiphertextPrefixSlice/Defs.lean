/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug05.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.UA.ClassicalBridge
import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux

/-!
# Definitions, Off-Length Decapsulation Pinning, and `Explains` Refutation for `natural-05-kem-ciphertext-prefix-slice`

Defines the mutated 1,570-byte `kyber_ciphertext` wire message `msg38_n05`, the real-primitive
off-1,568-byte decapsulation-pinned compatibility predicate `CliSetupMatchesRealPinnedN05`,
the interpretation lift `implHalf_n05_of_implHalf_real` from standard `CliSetupMatchesRealPinned`,
`CoinsFresh`, satisfiability, and universal refutation of `Explains` (`not_explains_n05`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliElfAddrs CliHooks Inputs Outcome)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol libcruxHmacSymbol)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcDecryptSymbol aesCbcEncryptSymbol sha256CompressFunction
   sha256CompressSymbol torsionShift x25519AgreementSymbol x25519PublicKeySymbol
   x25519TorsionSymbol)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry EventMatchesEntry Explains ExplainsClassical Ghost GhostWF
   HonestBundle MatchesEventsClassical MatchesEventsClassicalAt ModelRunWF Move
   OpaqueSymbolSemantics OutputsMatch PreKeyFields ProtocolSetup ProtocolSetupWF RunMatches Step
   StepsWF VisEventKind VisEntry X25519PubCanonical bobDoneBaseKeys bobOpkPk bobVis concretizeAll
   concretizeKemEncap eventKind exposures gKemEncap gamma kyberKey nextBundleIds node opaqueNode
   parsePreKeyWire pubBytes randTerm runMoves runSteps runTrace runTraceMoves runVis setupTrace
   stepView)
open DY.Libsignal.Composed.Refinement.Cli
  (CliTraces CliTurn CoinsFresh ExternContractsHoldCli HonestBundleFiles InvertsGuarded
   ReadCollisionCliClassical RealPrimsMatch ValidCall bobPreKeyFiles commonFiles elfRel
   initDirs realCliHooks)
open Symbolic.BugInjection
  (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal hexBytes)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli (setup trace)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv breakFree_cons_run
   not_readCollisionCliClassical_of_no_recv xlate_inv_with_noBrk)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct (matchedPrefix6_prefix_reachable)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (hexDigit hexBytes_ofList sentWireBytes)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_kemEncap)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
  (bobStart_accept_ok crit_noleak_of_forall2)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 acceptMsg40_eq_hex cliEvents evInit evRecv evSend nil_eq_hexBytes rngMsg39
   rngMsg39_eq_hex schedFits_evInit_evSend)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.Defs (flatEvents)
open Symbolic.Swarm.CREF (xpl_exposures_kind xpl_vis_eq)

export Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli (setup trace)

/-! ## 1. Mutated Call-2 Wire Bytes `msg38_n05` -/

@[expose] def msg38_n05 : HwBytes :=
  match trace with
  | _ :: _ :: .run ev :: _ => ev.input
  | _ => []

section FastN05Wire

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_n05" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_n05" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

@[expose] def msg38N05Chars : List Char := chars_of_hex_n05 msg38_n05

theorem msg38_n05_head_eq : msg38_n05 = hexBytes (str_of_hex_n05 msg38_n05) := rfl

theorem msg38_n05_str_eq : (str_of_hex_n05 msg38_n05) = String.ofList msg38N05Chars := rfl

@[expose] def msg38N05Fast : HwBytes := hexBytes.go hexDigit msg38N05Chars

end FastN05Wire

theorem msg38_n05_eq_fast : msg38_n05 = msg38N05Fast := by
  change msg38_n05 = hexBytes.go hexDigit msg38N05Chars
  rw [msg38_n05_head_eq, msg38_n05_str_eq, hexBytes_ofList]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem cliEventsN05_eq : cliEvents msg38_n05 = trace := by
  unfold cliEvents evInit evSend evRecv msg38_n05 cliCoins0 trace
  dsimp only
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex,
    sentWireBytes_eq_hex, rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

private theorem msg38N05Fast_props :
    msg38N05Fast.head? = some DY.Libsignal.PQXDH.Refinement.wirePrekeyTag ∧
    msg38N05Fast.head? ≠ some wireWhisperTag ∧
    (parsePreKeyWire msg38N05Fast).isSome = true ∧
    (parsePreKeyWire msg38N05Fast).map (fun p => (p.kyberCiphertext.getD []).length) =
      some 1570 ∧
    (parsePreKeyWire msg38N05Fast).map (fun p => p.preKeyId) = some none := by
  decide +kernel

theorem msg38_n05_props :
    msg38_n05.head? = some DY.Libsignal.PQXDH.Refinement.wirePrekeyTag ∧
    msg38_n05.head? ≠ some wireWhisperTag ∧
    (parsePreKeyWire msg38_n05).isSome = true ∧
    (parsePreKeyWire msg38_n05).map (fun p => (p.kyberCiphertext.getD []).length) =
      some 1570 ∧
    (parsePreKeyWire msg38_n05).map (fun p => p.preKeyId) = some none := by
  rw [msg38_n05_eq_fast]
  exact msg38N05Fast_props

/-! ## 2. Off-1,568-Byte Decapsulation Pinning (`CliSetupMatchesRealPinnedN05`) & `ImplHalf` Lift -/

/-- Default 32-byte zero output on ill-sized `kyberDecapsSymbol` inputs (`ct.length ≠ 1568`),
matching `MlKemExternWitness.cliWitnessInterpMlKem`. -/
@[expose] def n05DefaultRejKey : HwBytes := List.replicate 32 0#8

/-- Overrides `interp` solely on `kyberDecapsSymbol` when the ciphertext slice does not have length
`1568`, preserving all real-primitive contracts and `CliTraces` behavior. -/
@[expose] def interpOff1568Zero (interp : ExternInterpretation) : ExternInterpretation :=
  fun s args =>
    if s = kyberDecapsSymbol then
      match args with
      | [sk, ct] => if ct.length = 1568 then interp s [sk, ct] else some n05DefaultRejKey
      | _ => some n05DefaultRejKey
    else interp s args

/-- Real-primitive compatibility predicate for `#05` extending `CliSetupMatchesRealPinned` with the
total zero fallback of `MlKemExternWitness` on ill-sized (`ct.length ≠ 1568`) Kyber ciphertexts. -/
@[expose] def CliSetupMatchesRealPinnedN05 (w : PQXDHSpqrSetup)
    (iw : ExternInterpretation × CliHooks) (r : ProtocolSetup) : Prop :=
  CliSetupMatchesRealPinned w iw r ∧
    ∀ sk ct, ct.length ≠ 1568 →
      iw.1 kyberDecapsSymbol [sk, ct] = some n05DefaultRejKey

private theorem interpOff1568Zero_other (interp : ExternInterpretation) {s : String}
    (hs : s ≠ kyberDecapsSymbol) :
    interpOff1568Zero interp s = interp s := by
  funext args
  simp [interpOff1568Zero, hs]

private theorem interpOff1568Zero_torsionShift (interp : ExternInterpretation) :
    torsionShift (interpOff1568Zero interp) = torsionShift interp := by
  funext p t
  unfold torsionShift
  rw [interpOff1568Zero_other interp (by decide : x25519TorsionSymbol ≠ kyberDecapsSymbol)]

private theorem interpOff1568Zero_pubBytes (interp : ExternInterpretation) :
    pubBytes (interpOff1568Zero interp) = pubBytes interp := by
  funext sk
  unfold pubBytes
  rw [interpOff1568Zero_other interp (by decide : x25519PublicKeySymbol ≠ kyberDecapsSymbol)]

private theorem interpOff1568Zero_cryptoLaws {interp : ExternInterpretation}
    (h : ExternCryptoLawsHold interp) :
    ExternCryptoLawsHold (interpOff1568Zero interp) := by
  have hpk := interpOff1568Zero_other interp (by decide : x25519PublicKeySymbol ≠ kyberDecapsSymbol)
  have hag := interpOff1568Zero_other interp (by decide : x25519AgreementSymbol ≠ kyberDecapsSymbol)
  have hae := interpOff1568Zero_other interp (by decide : aesCbcEncryptSymbol ≠ kyberDecapsSymbol)
  have had := interpOff1568Zero_other interp (by decide : aesCbcDecryptSymbol ≠ kyberDecapsSymbol)
  have hhm := interpOff1568Zero_other interp (by decide : libcruxHmacSymbol ≠ kyberDecapsSymbol)
  have hts := interpOff1568Zero_torsionShift interp
  refine
    { x25519_agreement_commutes := by simpa [hpk, hag] using h.x25519_agreement_commutes
      x25519_agreement_length := by simpa [hag] using h.x25519_agreement_length
      x25519_public_key_length := by simpa [hpk] using h.x25519_public_key_length
      x25519_agreement_reads_u_coordinate := by
        simpa [hag] using h.x25519_agreement_reads_u_coordinate
      x25519_agreement_torsion_invariant := by
        simpa [hag, hts] using h.x25519_agreement_torsion_invariant
      x25519_agreement_zero_iff_low_order := by
        simpa [hag] using h.x25519_agreement_zero_iff_low_order
      x25519_public_key_not_low_order := by
        simpa [hpk] using h.x25519_public_key_not_low_order
      aes_cbc_decrypt_inverts_encrypt := by
        simpa [hae, had] using h.aes_cbc_decrypt_inverts_encrypt
      aes_cbc_encrypt_of_decrypt := by
        simpa [hae, had] using h.aes_cbc_encrypt_of_decrypt
      hmac_tag_length := by
        simpa [hhm] using h.hmac_tag_length }

private theorem interpOff1568Zero_pubCanonical {interp : ExternInterpretation}
    (h : X25519PubCanonical interp) :
    X25519PubCanonical (interpOff1568Zero interp) := by
  have hpk := interpOff1568Zero_other interp (by decide : x25519PublicKeySymbol ≠ kyberDecapsSymbol)
  simpa [X25519PubCanonical, hpk] using h

private theorem interpOff1568Zero_contracts {interp : ExternInterpretation}
    (hc : ExternContractsHoldCli interp) :
    ExternContractsHoldCli (interpOff1568Zero interp) := by
  have hpk := interpOff1568Zero_other interp (by decide : x25519PublicKeySymbol ≠ kyberDecapsSymbol)
  have hts := interpOff1568Zero_torsionShift interp
  refine ⟨interpOff1568Zero_cryptoLaws hc.1, interpOff1568Zero_pubCanonical hc.2.1, ?_⟩
  simpa [DY.Libsignal.PQXDH.Refinement.X25519TorsionShiftsRejected, hpk, hts] using hc.2.2

private theorem interpOff1568Zero_realPrimsMatch {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    RealPrimsMatch (interpOff1568Zero interp) := by
  have hsha : sha256CompressFunction (interpOff1568Zero interp) = sha256CompressFunction interp := by
    unfold sha256CompressFunction
    rw [interpOff1568Zero_other interp (by decide : sha256CompressSymbol ≠ kyberDecapsSymbol)]
  have hae := interpOff1568Zero_other interp (by decide : aesCbcEncryptSymbol ≠ kyberDecapsSymbol)
  have had := interpOff1568Zero_other interp (by decide : aesCbcDecryptSymbol ≠ kyberDecapsSymbol)
  have hag := interpOff1568Zero_other interp (by decide : x25519AgreementSymbol ≠ kyberDecapsSymbol)
  have hpk := interpOff1568Zero_other interp (by decide : x25519PublicKeySymbol ≠ kyberDecapsSymbol)
  have henc := interpOff1568Zero_other interp
    (by decide : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ kyberDecapsSymbol)
  refine ⟨hsha ▸ hReal.1,
    by simpa [hae] using hReal.2.1,
    by simpa [had] using hReal.2.2.1,
    by simpa [hag] using hReal.2.2.2.1,
    by simpa [hpk] using hReal.2.2.2.2.1,
    by simpa [henc] using hReal.2.2.2.2.2.1,
    ?_⟩
  intro sk ct
  have hlen : ct.toList.length = 1568 := ct.2
  have hdec := hReal.2.2.2.2.2.2 sk ct
  simpa [interpOff1568Zero, hlen] using hdec

private theorem interpOff1568Zero_initDirs (interp : ExternInterpretation) (r : ProtocolSetup) :
    initDirs (interpOff1568Zero interp) r = initDirs interp r := by
  funext p
  unfold initDirs commonFiles bobPreKeyFiles
  rw [interpOff1568Zero_pubBytes interp]

private theorem interpOff1568Zero_validCall (interp : ExternInterpretation) (r : ProtocolSetup)
    (t : CliTurn) (c : DY.Libsignal.Composed.Refinement.Cli.CliCall) :
    ValidCall (interpOff1568Zero interp) r t c ↔ ValidCall interp r t c := by
  have hhb : ∀ files, HonestBundleFiles (interpOff1568Zero interp) r files ↔
      HonestBundleFiles interp r files := by
    intro files
    unfold HonestBundleFiles HonestBundle
    rw [interpOff1568Zero_pubBytes interp]
  unfold ValidCall
  cases c.cmd <;> simp [hhb]

private theorem interpOff1568Zero_cliTraces {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {r : ProtocolSetup} {t : CliTurn} {evs : List CliEvent}
    (htr : CliTraces Rel interp r t evs) :
    CliTraces Rel (interpOff1568Zero interp) r t evs := by
  induction htr with
  | done t => exact .done t
  | clear p _ ih => exact .clear p ih
  | breakInvert hb _ ih => exact .breakInvert hb ih
  | step hlk hvc hinp hrel _ ih =>
    exact .step hlk ((interpOff1568Zero_validCall interp r _ _).mpr hvc) hinp hrel ih
  | stop hlk hvc hinp hrel ho =>
    exact .stop hlk ((interpOff1568Zero_validCall interp r _ _).mpr hvc) hinp hrel ho

private theorem interpOff1568Zero_invertsGuarded {interp : ExternInterpretation}
    {r : ProtocolSetup} {evs : List CliEvent}
    (hg : InvertsGuarded interp r evs) :
    InvertsGuarded (interpOff1568Zero interp) r evs := by
  unfold InvertsGuarded at hg ⊢
  rwa [interpOff1568Zero_pubBytes interp]

private theorem interpOff1568Zero_fits {w : PQXDHSpqrSetup}
    {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned w iw r) :
    CliSetupMatchesRealPinnedN05 w (interpOff1568Zero iw.1, iw.2) r := by
  have hc' := interpOff1568Zero_contracts hf.1.2.1
  have hReal' := interpOff1568Zero_realPrimsMatch hf.1.2.2
  refine ⟨⟨⟨?_, hc', hReal'⟩, hf.2.1, hf.2.2⟩, ?_⟩
  · rcases hf.1.1 with
      ⟨hwf, hopk, hra, hrb, hspk, hkpk, hs0, hs1, hs2, ho5, ho6, ho7, hksec, _, _, _⟩
    exact ⟨hwf, hopk, hra, hrb, hspk, hkpk, hs0, hs1, hs2, ho5, ho6, ho7, hksec,
      hc'.1, hc'.2.1, fun _ hm => nomatch hm⟩
  · intro sk ct hne
    simp [interpOff1568Zero, hne]

/-- Lifts any real-primitive direct-ELF `ImplHalf` at `CliSetupMatchesRealPinned w` to
`CliSetupMatchesRealPinnedN05 w`. -/
theorem implHalf_n05_of_implHalf_real {w : PQXDHSpqrSetup} {elf : ElfImage}
    {addrs : CliElfAddrs} {evs : List CliEvent}
    (hi : (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) elf evs) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinnedN05 w) elf evs := by
  obtain ⟨⟨interp, W⟩, r, hf, ⟨hc, hReal⟩, htr, hg⟩ := hi
  refine ⟨(interpOff1568Zero interp, W), r, interpOff1568Zero_fits (iw := (interp, W)) hf,
    ⟨interpOff1568Zero_contracts hc, interpOff1568Zero_realPrimsMatch hReal⟩, ?_,
    interpOff1568Zero_invertsGuarded hg⟩
  rw [interpOff1568Zero_initDirs interp r]
  exact interpOff1568Zero_cliTraces htr

/-- Non-vacuity of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- Non-vacuity of `CliSetupMatchesRealPinnedN05 setup`. -/
theorem cliSetupMatchesRealPinnedN05_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinnedN05 setup iw r := by
  obtain ⟨iw, r, hf⟩ := cliSetupMatchesRealPinned_satisfiable
  exact ⟨(interpOff1568Zero iw.1, iw.2), r, interpOff1568Zero_fits hf⟩

/-- `CoinsFresh` holds on `trace` under `CliSetupMatchesRealPinned setup`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- `CoinsFresh` holds on `trace` under `CliSetupMatchesRealPinnedN05 setup`. -/
theorem coinsFresh_real_n05 :
    ∀ iw r, CliSetupMatchesRealPinnedN05 setup iw r → CoinsFresh r trace :=
  fun iw r hf => coinsFresh_real iw r hf.1

attribute [local irreducible] Symbolic.BugInjection.hexBytes
cref_hide_foreign_instances

/-! ## 3. Universal Refutation of `Explains` on `trace` (`1,570`-Byte `kyber_ciphertext`) -/

theorem gamma_kemEncap_fst_length_le (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pk e : DY.Bytes) :
    (gamma i S g (DY.PQKem.kemEncap pk e).1).length ≤ 1568 := by
  unfold gamma
  rw [show (DY.PQKem.kemEncap pk e).1 =
        ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack from rfl,
      ms_pack_kemEncap i S g ⟨pk, e⟩]
  dsimp only [gKemEncap, concretizeKemEncap]
  split_ifs
  · dsimp only [node]; exact List.length_take_le 1568 _
  · dsimp only [opaqueNode]; decide

private theorem matchesEventsClassicalAt_exit0_inv {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry} {out : HwBytes}
    (hexit : ev.exit = some (0, out))
    (hme : MatchesEventsClassicalAt i r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches i r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsClassicalAt i r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hme with
  | run0 _ hrej _ => exact False.elim (hrej out hexit)
  | run1 hinv hrm hrest => exact ⟨_, _, _, _, _, rfl, rfl, hinv, hrm, hrest⟩

private theorem matchesEventsClassicalAt_nil_inv {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (hme : MatchesEventsClassicalAt i r S g initIds tr ss [] vis) :
    (∀ x ∈ ss, x.cls = .invisible) ∧ vis = [] := by
  cases hme with
  | nil hinv => exact ⟨hinv, rfl⟩

private theorem stepsWF_append_left :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | _ :: ss₁, ss₂, _tr, ⟨hp, hl, hw⟩ => ⟨hp, hl, stepsWF_append_left ss₁ ss₂ _ hw⟩

private theorem modelRunWF_prefix {r : ProtocolSetup} {ss₁ ss₂ : List Step}
    (h : ModelRunWF r (ss₁ ++ ss₂)) : ModelRunWF r ss₁ := by
  obtain ⟨hrnd, hreach, hwf, hsf⟩ := h
  refine ⟨hrnd, hreach, stepsWF_append_left ss₁ ss₂ _ hwf, ?_⟩
  intro idx j si sj p k b hij hsi hsj hli hoki hlj
  have hi_lt : idx < ss₁.length := (List.getElem?_eq_some_iff.mp hsi).1
  have hj_lt : j < ss₁.length := (List.getElem?_eq_some_iff.mp hsj).1
  have hsi' : (ss₁ ++ ss₂)[idx]? = some si := by rwa [List.getElem?_append_left hi_lt]
  have hsj' : (ss₁ ++ ss₂)[j]? = some sj := by rwa [List.getElem?_append_left hj_lt]
  have htk : (ss₁ ++ ss₂).take idx = ss₁.take idx :=
    List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  exact hsf idx j si sj p k b hij hsi' hsj' hli (by rwa [htk]) hlj

private theorem ghostWF_prefix {g : Ghost} {v₁ v₂ : List VisEntry}
    (h : GhostWF g (v₁ ++ v₂)) : GhostWF g v₁ :=
  ⟨fun v hv => h.1 v (List.mem_append_left _ hv),
   h.2.1,
   fun v hv => h.2.2 v (List.mem_append_left _ hv)⟩

private theorem move_bobStart_next_eq_step (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regA : Nat)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
    (spqrMsgIdx : UInt32) (shown : Nat) (tr : ExecTrace) :
    (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr =
      (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr := by
  dsimp only [Move.next, Move.act, Step.next, Step.toInput]
  erw [Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next]
  exact Symbolic.Proofs.Swarm.UA.XlateSteps.run_bind_pure_snd _ tr

private theorem bobStart_runMatches_vis_inv {i : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {v₂ : List VisEntry}
    {initIds : Option BundlePreKeyIds} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wire : HwBytes}
    (hrm : RunMatches i r S g tr (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx)
      (evRecv wire) v₂ initIds) :
    ∃ inp drs vo,
      v₂ = inp :: (drs ++ [vo]) ∧
      vo.kind = .accept ∧
      (∀ v ∈ v₂, v.kind ≠ .leak) ∧
      BytesMatchEntry i r S g .recv wire inp ∧
      (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis tr = v₂ := by
  obtain ⟨_, _, _, _, hok, _, hv_eq, inp, drs, outs, hv_split, hinp, hdrs, houts, _, _⟩ := hrm
  have hexit_w : (evRecv wire).exit = some (0, acceptMsg40) := rfl
  have hcmd_w : (evRecv wire).cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold OutputsMatch at houts
  rw [hexit_w, hcmd_w] at houts
  obtain ⟨vo, rfl, hvo⟩ := houts
  have hvo_kind : vo.kind = VisEventKind.accept := hvo.1.symm
  have hinp_kind : inp.kind = VisEventKind.recv := hinp.1.symm
  have hdrs_rng : ∀ d ∈ drs, d.kind = VisEventKind.rng := by
    obtain ⟨pieces, hne_p, hpref_p, hf2⟩ := hdrs
    intro d hd
    clear hne_p hpref_p hv_split hv_eq
    induction hf2 with
    | nil => cases hd
    | @cons pc dv _ _ hpd _ ih =>
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hpd.1.symm
      · exact ih hd'
  have hnoleak_v₂ : ∀ v ∈ v₂, v.kind ≠ VisEventKind.leak := by
    rw [hv_split]
    intro v hv
    rcases List.mem_cons.mp hv with hvi | hv'
    · rw [hvi, hinp_kind]; intro h; cases h
    · rcases List.mem_append.mp hv' with hdr | hacc
      · rw [hdrs_rng v hdr]; intro h; cases h
      · rw [List.mem_singleton.mp hacc, hvo_kind]; intro h; cases h
  have hm₂_next := move_bobStart_next_eq_step b a kh regA mh pqIdx spqrMsgIdx v₂.length tr
  have hexp_nil : exposures tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have hv_in : v ∈ v₂ := by
      rw [hv_eq]; dsimp only [stepView]; exact List.mem_append_right _ hv
    exact hnoleak_v₂ v hv_in (xpl_exposures_kind hv)
  have hv₂_bobVis : v₂ =
      bobVis tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) mh (bobOpkPk b kh tr) := by
    rw [hv_eq]; dsimp only [stepView]
    simp only [hok, ↓reduceIte]
    rw [hexp_nil, List.append_nil]
  have hm₂_vis : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis tr = v₂ := by
    rw [xpl_vis_eq]
    change List.take v₂.length
        (bobVis tr ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).next tr)
          mh (bobOpkPk b kh tr)) ++
        exposures tr ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).next tr) = v₂
    rw [hm₂_next, hexp_nil, List.append_nil, ← hv₂_bobVis, List.take_length]
  exact ⟨inp, drs, vo, hv_split, hvo_kind, hnoleak_v₂, hinp, hm₂_vis⟩

private theorem coinSplit_no_leak {σ τ : List MachineEvent}
    (hcs : DY.Libsignal.Composed.Refinement.Cli.CoinSplit σ τ)
    (hσ : ∀ e ∈ σ, eventKind e ≠ VisEventKind.leak) :
    ∀ e ∈ τ, eventKind e ≠ VisEventKind.leak := by
  induction hcs with
  | nil => intro _ h; nomatch h
  | keep _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hσ x List.mem_cons_self
    · exact ih (fun y hy => hσ y (List.mem_cons_of_mem _ hy)) x hx'
  | split _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hr | hx'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      intro h; cases h
    · exact ih (fun y hy => hσ y (List.mem_cons_of_mem _ hy)) x hx'

private theorem not_explains_cliEvents_of_props {i : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {wire : HwBytes}
    (hwf : ProtocolSetupWF r)
    (hq_some : (parsePreKeyWire wire).isSome = true)
    (hkc_len : (parsePreKeyWire wire).map (fun p => (p.kyberCiphertext.getD []).length) =
      some 1570) :
    ¬ Explains i r S g ss vis (cliEvents wire) := by
  intro hex
  have hex_cl := explainsClassical_of hex
    (breakFree_cons_run _ (breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)))
  obtain ⟨pre₀, s₀, rest₀, v₀, vs₀, rfl, rfl, hinv₀, hrm₀, hme₁⟩ :=
    matchesEventsClassicalAt_exit0_inv (out := []) rfl hex_cl.2.2.2
  obtain ⟨pre₁, s₁, rest₁, v₁, vs₁, rfl, rfl, hinv₁, hrm₁, hme₂⟩ :=
    matchesEventsClassicalAt_exit0_inv (out := sentWireBytes) rfl hme₁
  obtain ⟨pre₂, s₂, post₂, v₂, vs₂, rfl, rfl, hinv₂, hrm₂, hme₃⟩ :=
    matchesEventsClassicalAt_exit0_inv (out := acceptMsg40) rfl hme₂
  obtain ⟨_, rfl⟩ := matchesEventsClassicalAt_nil_inv hme₃
  let ss₁₂ := pre₀ ++ s₀ :: (pre₁ ++ s₁ :: pre₂)
  let vis₁₂ := v₀ ++ (v₁ ++ [])
  have hss_split : pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: post₂)) = ss₁₂ ++ (s₂ :: post₂) := by
    simp [ss₁₂, List.append_assoc]
  have hvis_split : v₀ ++ (v₁ ++ (v₂ ++ [])) = vis₁₂ ++ v₂ := by
    simp [vis₁₂, List.append_assoc]
  have hme₁₂ : MatchesEventsClassical i r S g (setupTrace r) ss₁₂ [.run evInit, .run evSend] vis₁₂ :=
    .run1 hinv₀ hrm₀ (.run1 hinv₁ hrm₁ (.nil hinv₂))
  have hex₁₂ : ExplainsClassical i r S g ss₁₂ vis₁₂ [.run evInit, .run evSend] :=
    ⟨hex_cl.1, ghostWF_prefix (hvis_split ▸ hex_cl.2.1),
     modelRunWF_prefix (hss_split ▸ hex_cl.2.2.1), hme₁₂⟩
  have hnrc₁₂ : ¬ ReadCollisionCliClassical i r S g ss₁₂ [.run evInit, .run evSend] := by
    refine not_readCollisionCliClassical_of_no_recv ?_
    intro ev' out' hev' ⟨_, hcmd'⟩ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
    rcases hev' with h1 | h2
    · injection h1 with h1'; subst h1'; cases hcmd'
    · injection h2 with h2'; subst h2'; cases hcmd'
  obtain ⟨τ₁₂, ms₁₂, hex_cli₁₂, _, hnb₁₂, htr₁₂, _, _, _⟩ :=
    xlate_inv_with_noBrk hwf schedFits_evInit_evSend hex₁₂ hnrc₁₂
  have htr_s₂ : runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) =
      runTraceMoves r ms₁₂ := by
    have hr : ∀ (a b : List Step) (t : ExecTrace), runSteps (a ++ b) t = runSteps b (runSteps a t) := by
      intro a b t; induction a generalizing t with | nil => rfl | cons x xs ih => exact ih (x.next t)
    have hrt : runTrace r ss₁₂ =
        runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) := by
      dsimp only [runTrace, ss₁₂]; rw [hr]; dsimp only [runSteps]; rw [hr]; rfl
    exact hrt.symm.trans htr₁₂.symm
  rw [htr_s₂] at hrm₂
  have hbob_nil : bobDoneBaseKeys (runTraceMoves r ms₁₂) = [] := by
    rw [htr₁₂]
    refine bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv hwf.1 hex₁₂.2.2.2 ?_
    intro ev' out' hev' ⟨_, hcmd'⟩ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
    rcases hev' with h1 | h2
    · injection h1 with h1'; subst h1'; cases hcmd'
    · injection h2 with h2'; subst h2'; cases hcmd'
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hq_some
  cases hs₂ : s₂ with
  | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩ := hrm₂
    rw [hs₂] at hpf
    obtain ⟨ek, hek, _⟩ := hpf q hq
    rw [hbob_nil] at hek
    cases hek
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    rw [hs₂] at hrm₂
    obtain ⟨inp, drs, vo, hv_split, hvo_kind, hnoleak_v₂, hinp, hm₂_vis⟩ :=
      bobStart_runMatches_vis_inv hrm₂
    have hvo_mem : vo ∈ (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis
        (runTraceMoves r ms₁₂) := by
      rw [hm₂_vis, hv_split]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨w⟩ := bobStart_accept_ok hvo_mem hvo_kind
    have hinp_ev : EventMatchesEntry i r S g (.recv wire) inp :=
      Symbolic.Proofs.Swarm.UA.XlateSteps.eventMatchesEntry_of_bytesMatchEntry
        (e := .recv wire) hinp
    have hnoleak' : ∀ v ∈ inp :: (drs ++ [vo]), v.kind ≠ VisEventKind.leak := by
      rwa [← hv_split]
    obtain ⟨p', hp', _, hkc, _⟩ :=
      w.preKeyRecvMatches_of_vis (hm₂_vis.trans hv_split) hnoleak' hinp_ev
    have hp_eq : p' = q := Option.some.inj (hp'.symm.trans hq)
    subst hp_eq
    rw [hq, Option.map_some, Option.some.injEq, hkc, Option.getD_some] at hkc_len
    have hw_len : (gamma i S g w.ct).length = 1569 := by
      have hkk : (kyberKey (gamma i S g w.ct)).length = (gamma i S g w.ct).length + 1 := by
        simp [kyberKey]
      omega
    have hnoleak_τ₁₂ : ∀ e ∈ τ₁₂, eventKind e ≠ VisEventKind.leak := by
      refine coinSplit_no_leak hex_cli₁₂.1 ?_
      change ∀ e ∈ [MachineEvent.recv _, .rng _, .pt _, .rng _, .send _],
        eventKind e ≠ VisEventKind.leak
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
    have hnoleak_ms₁₂ : ∀ v ∈ runVis r ms₁₂, v.kind ≠ VisEventKind.leak :=
      crit_noleak_of_forall2 hnoleak_τ₁₂ hex_cli₁₂.2.1.2.2.2.2.2
    have hns₁₂ : ∀ m' ∈ ms₁₂, m'.isSetup = false := hex_cli₁₂.2.1.2.1.2.1
    have hreach₁₂ : (runTraceMoves r ms₁₂).Reachable DY.Libsignal.Composed.reachability :=
      matchedPrefix6_prefix_reachable
        ⟨hex_cli₁₂.2.1.1, hex_cli₁₂.2.1.2.1, hex_cli₁₂.2.1.2.2.2.2.2⟩ ms₁₂ []
        (List.append_nil _).symm
    obtain ⟨_, _, a', b', spk', opk', j, _, _, hAlice, _⟩ :=
      w.aliceMatch_and_ek_dhPk_of_no_leak hwf.1 hns₁₂ hreach₁₂ hnoleak_ms₁₂ hnb₁₂
    have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable (runTraceMoves r ms₁₂) hreach₁₂
    obtain ⟨t', _, _, _, _, _, _, hagree_a, _⟩ :=
      hinv.aliceDone a' b' w.ikAPk (DY.DiffieHellman.dhPk w.ikB) spk'
        (DY.PQKem.kemPk w.pqsk) opk' w.ek w.ct w.keys j hAlice
    have hct_eq : w.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk w.pqsk) (randTerm (t' + 1) 32)).1 :=
      congrArg Prod.fst hagree_a
    have hle := gamma_kemEncap_fst_length_le i S g (DY.PQKem.kemPk w.pqsk) (randTerm (t' + 1) 32)
    rw [← hct_eq, hw_len] at hle
    omega
  | _ =>
    obtain ⟨_, _, hfits_cmd, _⟩ := hrm₂
    rw [hs₂] at hfits_cmd
    cases hfits_cmd

/-- Refutes `Explains` on `N05KemCiphertextPrefixSliceCli.trace` for any interpretation and
well-formed setup: Call 2's outer `kyber_ciphertext` has length `1570` (`γ ct` of length `1569`),
whereas every honest `kemEncap` ciphertext has length `≤ 1568` and `bobDoneBaseKeys` is empty prior
to Call 2. -/
theorem not_explains_n05 {i : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hwf : ProtocolSetupWF r) :
    ¬ Explains i r S g ss vis trace := by
  rw [← cliEventsN05_eq]
  exact not_explains_cliEvents_of_props hwf msg38_n05_props.2.2.1 msg38_n05_props.2.2.2.1

end Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
