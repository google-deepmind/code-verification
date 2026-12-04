/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol

/-!
# Universal Clean-Prefix `+Δ` Shift Bridge (`ShiftLift`)

Turnkey barrel and top-level combinators for lifting any legacy multi-call `SpecHalf` /
clean-prefix disproof onto `cliCompShapeKeygen` (`SignalSessionSecureKeygenFor`):

1. **Re-exports** the entire modular shift bridge:
   - `ShiftLiftCore`, `ShiftLiftGamma`, `ShiftLiftTrace`, `ShiftLiftStep`, `ShiftLiftSafe`,
   - `ShiftLiftExplain` (`explainsKeygen_of_shift`, `recvRep_mem_of_shift`,
     `preKeyRep_mem_of_shift`, `modelAccepts_of_step_shift`, `modelAccepts_of_shift`),
   - `ShiftLiftMemo` (`shiftExtraLeavesKg`, kernel-reducible `shiftExtraLeavesDisjointBool` &
     `shiftExtraLeavesBytesDisjointBool`, `shiftMemoTermOkBool`,
     `not_memoCollisionOnKeygen_of_shift`, `_bytes`, `_candHsBool`),
   - `ShiftLiftNoCol` (`shift_context_of_explains`, `not_kyberMismatchOnKeygen_of_shift`,
     `not_macTagForgeryOrCollisionKg_of_shift`, `not_recvCollisionOnKeygen_of_shift`,
     `not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift`,
     `not_reselectCollisionOnKeygen_of_shift_rk_inj`,
     `not_reselectCollisionOnKeygen_of_shift_wit`,
     `not_readCollisionKeygen_of_no_recv_steps`, `not_readCollisionKeygen_of_recvSplits`,
     `not_stepReadsCollision_{bobStart,decrypt,decryptSkipped}_of_shift`),
   - `ForwardProj` (`not_explainsKeygen_of_legacy`) and `SendRecvNoCol`
     (`not_nextEventCollidesKeygen_{init,keygen,recv_rejected,recv_nonV4,send_of_legacy_noMemo}`).
2. **Turnkey `NextEventCollidesKeygen` Refutation Combinators:**
   - `not_nextEventCollidesKeygen_prekey_start` (fresh PreKey `recv` via `bobStart`),
   - `not_nextEventCollidesKeygen_prekey_promoted_of_accepts` (intermediate promoted PreKey `recv`),
   - `not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains` (final failing promoted PreKey `recv`),
   - `not_nextEventCollidesKeygen_whisper_of_accepts` (intermediate Whisper `recv`),
   - `not_nextEventCollidesKeygen_whisper_of_noFullExplains` (final failing Whisper `recv`),
   - `not_nextEventCollidesKeygen_send_of_legacy` (any `.send` with `ev.input.length ∉ {32, 64}`).
3. **Trace-Level `NoCollisionFromKg` & `SpecHalf` Combinators:**
   - `NoCollisionFromKg`, `not_collisionAfterExplainedPrefixKeygen_of_from`,
   - `noCollisionFromKg_{nil,clear,env,run,init,keygen,recv_rejected,recv_nonV4,send_of_legacy}`,
   - `noCollisionFromKg_tail_of_noPrefixExplains`,
   - `specHalfKeygen_of_noFull_and_noCol`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address Inputs Outcome)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup Step VisEntry randTerm
   runTrace)
open DY.Libsignal.Composed.Refinement.Cli (RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg BobSessionStartCollidesOrImplicitRejectsOnKeygen CliEventKg
   CollisionAfterExplainedPrefixKeygen ExplainsKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenSetup KeygenSetupWF ModelAcceptsTermAfterAttackerSendsKg NextEventCollidesKeygen
   PreKeyRepKg ReadCollisionKeygen RealPrimsMatchKg RecvCollisionOnKeygen
   RepresentationsCollideOrAcceptedCollideKg ReselectCollisionOnKeygen activeBobBaseKeyKg
   honestSaltsOfKeygen preKeyRepresentationsOnKeygen realOpaqueSem recvRepresentationsOnKg
   runTraceN)
open Symbolic.BugInjection (KeygenWitnessRec PQXDHSpqrSetup cliCompShapeKeygen)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init not_nextEventCollidesKeygen_keygen
   not_nextEventCollidesKeygen_recv_nonV4 not_nextEventCollidesKeygen_recv_rejected
   not_nextEventCollidesKeygen_send_of_legacy_noMemo)

/-! ## 1. Turnkey `NextEventCollidesKeygen` Refutation Combinators -/

/-- Refutes `RepresentationsCollideOrAcceptedCollideKg` on a clean witness `(gN, ssN, visN)`
when `tN ∈ recvRepresentationsOnKg` is accepted (`ModelAcceptsTermAfterAttackerSendsKg`) and
has neither `RecvCollisionOnKeygen` nor `ReselectCollisionOnKeygen`. -/
theorem not_repsCollideOrAcceptedCollideKg_of_accepts {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁Kg : List CliEventKg} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {ev : RunEvent} {b : HwBytes} {tN : DY.Bytes}
    (hRep : tN ∈ recvRepresentationsOnKg interp S gN (runTraceN ks ssN) b)
    (hAcc : ModelAcceptsTermAfterAttackerSendsKg interp kemKeyGen ks kb S gN ssN evs₁Kg ev tN)
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN)
    (hNoResel : ¬ ReselectCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN) :
    ¬ RepresentationsCollideOrAcceptedCollideKg interp kemKeyGen ks kb S evs₁Kg gN ssN visN ev b := by
  rintro (hAll | ⟨_, hAccCol⟩)
  · rcases hAll tN hRep with hR | hRes
    · exact hNoRecv hR
    · exact hNoResel hRes
  · exact hNoRecv (hAccCol tN hRep hAcc)

/-- Refutes `RepresentationsCollideOrAcceptedCollideKg` on a clean witness `(gN, ssN, visN)`
when `evs₁Kg ++ [.run ev]` has NO explanation (`∀ g' ss' vis', ¬ ExplainsKeygen ...`), killing
the `∃ t ∈ reps, accepts t` disjunct automatically, and `tN ∈ recvRepresentationsOnKg` has
neither `RecvCollisionOnKeygen` nor `ReselectCollisionOnKeygen`. -/
theorem not_repsCollideOrAcceptedCollideKg_of_noFullExplains {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁Kg : List CliEventKg} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {ev : RunEvent} {b : HwBytes} {tN : DY.Bytes}
    (hRep : tN ∈ recvRepresentationsOnKg interp S gN (runTraceN ks ssN) b)
    (hNoFull : ∀ g' ss' vis', ¬ ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis'
      (evs₁Kg ++ [.run ev]))
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN)
    (hNoResel : ¬ ReselectCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN) :
    ¬ RepresentationsCollideOrAcceptedCollideKg interp kemKeyGen ks kb S evs₁Kg gN ssN visN ev b := by
  rintro (hAll | ⟨⟨_, _, _, _, _, g₁, vis₁, _, _, _, _, _, hexFull⟩, _⟩)
  · rcases hAll tN hRep with hR | hRes
    · exact hNoRecv hR
    · exact hNoResel hRes
  · exact hNoFull g₁ _ vis₁ hexFull

/-- **Fresh PreKey `recv` (`bobStart`):** Refutes `NextEventCollidesKeygen` for ANY adversarial
`(g, ss, vis)` using a single clean witness `(gN, ssN, visN)` explaining `evs₁Kg` with no
`ReadCollisionKeygen`, a representation `xN ∈ preKeyRepresentationsOnKeygen`, and
`¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen`. -/
theorem not_nextEventCollidesKeygen_prekey_start {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g gN : Ghost} {ss ssN : List Step} {vis visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : Address}
    {tag : BitVec 8} {body : HwBytes} {pKg : PreKeyFields} {xN : PreKeyRepKg}
    (hcmd : ev.cmd = .recv peer)
    (hinp : ev.input = tag :: body)
    (htag : tag ≠ wireWhisperTag)
    (hpKg : parsePreKeyWire (tag :: body) = some pKg)
    (hnotAct : ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁Kg) pKg)
    (hexKg : ExplainsKeygen interp kemKeyGen ks kb S gN ssN visN evs₁Kg)
    (hNoRead : ¬ ReadCollisionKeygen interp kemKeyGen ks S gN ssN evs₁Kg)
    (hRep : xN ∈ preKeyRepresentationsOnKeygen interp ks S gN (runTraceN ks ssN) (tag :: body))
    (hNoBob : ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp kemKeyGen ks S gN
      (runTraceN ks ssN) visN (honestSaltsOfKeygen ks ssN) pKg xN) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁Kg ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd, hinp]
  rintro ⟨_, ⟨rfl, _⟩ | ⟨p, hp, hbranch⟩⟩
  · exact htag rfl
  · rw [hpKg] at hp; injection hp with hp; subst hp
    rcases hbranch with ⟨hAct, _⟩ | ⟨_, _, _, hAll⟩
    · exact hnotAct hAct
    · exact hNoBob (hAll gN ssN visN hexKg hNoRead xN hRep)

/-- **Intermediate Promoted PreKey `recv` (`ActiveBobBaseKeyMatchesKg`):** Refutes
`NextEventCollidesKeygen` for ANY adversarial `(g, ss, vis)` using a clean witness `(gN, ssN, visN)`
where `tN ∈ recvRepresentationsOnKg ... pKg.message` is accepted by the model and does not collide
or reselect. -/
theorem not_nextEventCollidesKeygen_prekey_promoted_of_accepts {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g gN : Ghost} {ss ssN : List Step} {vis visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : Address}
    {tag : BitVec 8} {body : HwBytes} {pKg : PreKeyFields} {tN : DY.Bytes}
    (hcmd : ev.cmd = .recv peer)
    (hinp : ev.input = tag :: body)
    (htag : tag ≠ wireWhisperTag)
    (hpKg : parsePreKeyWire (tag :: body) = some pKg)
    (hAct : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁Kg) pKg)
    (hexKg : ExplainsKeygen interp kemKeyGen ks kb S gN ssN visN evs₁Kg)
    (hNoRead : ¬ ReadCollisionKeygen interp kemKeyGen ks S gN ssN evs₁Kg)
    (hRep : tN ∈ recvRepresentationsOnKg interp S gN (runTraceN ks ssN) pKg.message)
    (hAcc : ModelAcceptsTermAfterAttackerSendsKg interp kemKeyGen ks kb S gN ssN evs₁Kg ev tN)
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN)
    (hNoResel : ¬ ReselectCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁Kg ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd, hinp]
  rintro ⟨_, ⟨rfl, _⟩ | ⟨p, hp, hbranch⟩⟩
  · exact htag rfl
  · rw [hpKg] at hp; injection hp with hp; subst hp
    rcases hbranch with ⟨_, _, _, _, hAll⟩ | ⟨hnotAct, _⟩
    · exact not_repsCollideOrAcceptedCollideKg_of_accepts hRep hAcc hNoRecv hNoResel
        (hAll gN ssN visN hexKg hNoRead)
    · exact hnotAct hAct

/-- **Final Failing Promoted PreKey `recv` (`ActiveBobBaseKeyMatchesKg`):** Refutes
`NextEventCollidesKeygen` for ANY adversarial `(g, ss, vis)` when `evs₁Kg ++ [.run ev]` has no
`ExplainsKeygen` (from `ForwardProj.not_explainsKeygen_of_legacy`). -/
theorem not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g gN : Ghost} {ss ssN : List Step} {vis visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : Address}
    {tag : BitVec 8} {body : HwBytes} {pKg : PreKeyFields} {tN : DY.Bytes}
    (hcmd : ev.cmd = .recv peer)
    (hinp : ev.input = tag :: body)
    (htag : tag ≠ wireWhisperTag)
    (hpKg : parsePreKeyWire (tag :: body) = some pKg)
    (hAct : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁Kg) pKg)
    (hexKg : ExplainsKeygen interp kemKeyGen ks kb S gN ssN visN evs₁Kg)
    (hNoRead : ¬ ReadCollisionKeygen interp kemKeyGen ks S gN ssN evs₁Kg)
    (hRep : tN ∈ recvRepresentationsOnKg interp S gN (runTraceN ks ssN) pKg.message)
    (hNoFull : ∀ g' ss' vis', ¬ ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis'
      (evs₁Kg ++ [.run ev]))
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN)
    (hNoResel : ¬ ReselectCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁Kg ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd, hinp]
  rintro ⟨_, ⟨rfl, _⟩ | ⟨p, hp, hbranch⟩⟩
  · exact htag rfl
  · rw [hpKg] at hp; injection hp with hp; subst hp
    rcases hbranch with ⟨_, _, _, _, hAll⟩ | ⟨hnotAct, _⟩
    · exact not_repsCollideOrAcceptedCollideKg_of_noFullExplains hRep hNoFull hNoRecv hNoResel
        (hAll gN ssN visN hexKg hNoRead)
    · exact hnotAct hAct

/-- **Intermediate Whisper `recv`:** Refutes `NextEventCollidesKeygen` for ANY adversarial
`(g, ss, vis)` using a clean witness `(gN, ssN, visN)` where `tN ∈ recvRepresentationsOnKg ... body`
is accepted by the model and does not collide or reselect. -/
theorem not_nextEventCollidesKeygen_whisper_of_accepts {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g gN : Ghost} {ss ssN : List Step} {vis visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : Address}
    {body : HwBytes} {tN : DY.Bytes}
    (hcmd : ev.cmd = .recv peer)
    (hinp : ev.input = wireWhisperTag :: body)
    (hnotPk : parsePreKeyWire (wireWhisperTag :: body) = none)
    (hexKg : ExplainsKeygen interp kemKeyGen ks kb S gN ssN visN evs₁Kg)
    (hNoRead : ¬ ReadCollisionKeygen interp kemKeyGen ks S gN ssN evs₁Kg)
    (hRep : tN ∈ recvRepresentationsOnKg interp S gN (runTraceN ks ssN) body)
    (hAcc : ModelAcceptsTermAfterAttackerSendsKg interp kemKeyGen ks kb S gN ssN evs₁Kg ev tN)
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN)
    (hNoResel : ¬ ReselectCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁Kg ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd, hinp]
  rintro ⟨_, ⟨_, _, hAll⟩ | ⟨_, hp, _⟩⟩
  · exact not_repsCollideOrAcceptedCollideKg_of_accepts hRep hAcc hNoRecv hNoResel
      (hAll gN ssN visN hexKg hNoRead)
  · rw [hnotPk] at hp; cases hp

/-- **Final Failing Whisper `recv`:** Refutes `NextEventCollidesKeygen` for ANY adversarial
`(g, ss, vis)` when `evs₁Kg ++ [.run ev]` has no `ExplainsKeygen` (from
`ForwardProj.not_explainsKeygen_of_legacy`). -/
theorem not_nextEventCollidesKeygen_whisper_of_noFullExplains {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g gN : Ghost} {ss ssN : List Step} {vis visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {ev : RunEvent} {peer : Address}
    {body : HwBytes} {tN : DY.Bytes}
    (hcmd : ev.cmd = .recv peer)
    (hinp : ev.input = wireWhisperTag :: body)
    (hnotPk : parsePreKeyWire (wireWhisperTag :: body) = none)
    (hexKg : ExplainsKeygen interp kemKeyGen ks kb S gN ssN visN evs₁Kg)
    (hNoRead : ¬ ReadCollisionKeygen interp kemKeyGen ks S gN ssN evs₁Kg)
    (hRep : tN ∈ recvRepresentationsOnKg interp S gN (runTraceN ks ssN) body)
    (hNoFull : ∀ g' ss' vis', ¬ ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis'
      (evs₁Kg ++ [.run ev]))
    (hNoRecv : ¬ RecvCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN)
    (hNoResel : ¬ ReselectCollisionOnKeygen interp ks S gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁Kg ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd, hinp]
  rintro ⟨_, ⟨_, _, hAll⟩ | ⟨_, hp, _⟩⟩
  · exact not_repsCollideOrAcceptedCollideKg_of_noFullExplains hRep hNoFull hNoRecv hNoResel
      (hAll gN ssN visN hexKg hNoRead)
  · rw [hnotPk] at hp; cases hp

/-- **Turnkey `.send` Refutation:** Convenience alias for
`SendRecvNoCol.not_nextEventCollidesKeygen_send_of_legacy_noMemo`. Works black-box for every
prefix and every `.send` event with `ev.input.length ≠ 32 ∧ ev.input.length ≠ 64`. -/
theorem not_nextEventCollidesKeygen_send_of_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ev : RunEvent} {peer : Address}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evs₁Kg evs₁0 = true)
    (hcmd : ev.cmd = .send peer)
    (hpt_len32 : ev.input.length ≠ 32) (hpt_len64 : ev.input.length ≠ 64)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hnoMemo : ∀ (interp' : ExternInterpretation) (r0 : ProtocolSetup)
      (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry),
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 →
      RealSpqrMatch S →
      Explains interp' r0 S g0 ss0 vis0 evs₁0 →
      g0.σ (runTrace r0 ss0).length 32 = ev.input →
      ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
          (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
          [randTerm (runTrace r0 ss0).length 32]) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gN ssN visN evs₁Kg ev :=
  not_nextEventCollidesKeygen_send_of_legacy_noMemo hc hreal hcompat hevs hcmd hpt_len32 hpt_len64
    hexp hnoMemo

/-! ## 2. Trace-Level `NoCollisionFromKg` & `SpecHalf` Combinators -/

/-- No split `rest = δ ++ .run ev :: evs₂` starting from prefix `evs₁` has an explained prefix
`evs₁ ++ δ` followed by a colliding `NextEventCollidesKeygen` at `ev`. -/
@[expose] def NoCollisionFromKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (ks : KeygenSetup) (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics)
    (evs₁ rest : List CliEventKg) : Prop :=
  ∀ (δ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg)
    (g : Ghost) (ss : List Step) (vis : List VisEntry),
    rest = δ ++ (.run ev :: evs₂) →
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs₁ ++ δ) →
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis (evs₁ ++ δ) ev

theorem not_collisionAfterExplainedPrefixKeygen_iff {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs : List CliEventKg} :
    ¬ CollisionAfterExplainedPrefixKeygen interp kemKeyGen ks kb S evs ↔
      NoCollisionFromKg interp kemKeyGen ks kb S [] evs := by
  constructor
  · intro h δ ev evs₂ g ss vis heq hExp hNext
    rw [List.nil_append] at hExp hNext
    exact h ⟨δ, ev, evs₂, g, ss, vis, heq, hExp, hNext⟩
  · rintro h ⟨evs₁, ev, evs₂, g, ss, vis, heq, hExp, hNext⟩
    exact h evs₁ ev evs₂ g ss vis heq (by simpa using hExp) (by simpa using hNext)

theorem not_collisionAfterExplainedPrefixKeygen_of_from {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs : List CliEventKg}
    (h : NoCollisionFromKg interp kemKeyGen ks kb S [] evs) :
    ¬ CollisionAfterExplainedPrefixKeygen interp kemKeyGen ks kb S evs :=
  not_collisionAfterExplainedPrefixKeygen_iff.mpr h

theorem noCollisionFromKg_nil {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ [] := by
  intro δ _ _ _ _ _ heq
  cases δ <;> cases heq

theorem noCollisionFromKg_clear {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {p : Participant} {rest : List CliEventKg}
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.clear p]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.clear p :: rest) := by
  intro δ ev evs₂ g ss vis heq hExp
  cases δ with
  | nil => cases heq
  | cons d δ' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hassoc : evs₁ ++ (.clear p :: δ') = (evs₁ ++ [.clear p]) ++ δ' := by
      simp [List.append_assoc]
    rw [hassoc] at hExp ⊢
    exact h_tail δ' ev evs₂ g ss vis rfl hExp

theorem noCollisionFromKg_env {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {e : EnvEvent} {rest : List CliEventKg}
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.env e]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.env e :: rest) := by
  intro δ ev evs₂ g ss vis heq hExp
  cases δ with
  | nil => cases heq
  | cons d δ' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hassoc : evs₁ ++ (.env e :: δ') = (evs₁ ++ [.env e]) ++ δ' := by
      simp [List.append_assoc]
    rw [hassoc] at hExp ⊢
    exact h_tail δ' ev evs₂ g ss vis rfl hExp

theorem noCollisionFromKg_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {ev : RunEvent} {rest : List CliEventKg}
    (h_here : ∀ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs₁ →
      ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev)
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.run ev]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.run ev :: rest) := by
  intro δ ev' evs₂ g ss vis heq hExp
  cases δ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rw [List.append_nil] at hExp ⊢
    exact h_here g ss vis hExp
  | cons d δ' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hassoc : evs₁ ++ (.run ev :: δ') = (evs₁ ++ [.run ev]) ++ δ' := by
      simp [List.append_assoc]
    rw [hassoc] at hExp ⊢
    exact h_tail δ' ev' evs₂ g ss vis rfl hExp

theorem noCollisionFromKg_init {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {ev : RunEvent} {rest : List CliEventKg}
    {peer : Address} {dir : String}
    (hcmd : ev.cmd = .init peer dir)
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.run ev]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.run ev :: rest) :=
  noCollisionFromKg_run (fun _ _ _ _ => not_nextEventCollidesKeygen_init hcmd) h_tail

theorem noCollisionFromKg_keygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {ev : RunEvent} {rest : List CliEventKg}
    {me : Address} {n : Nat}
    (hcmd : ev.cmd = .keygen me n)
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.run ev]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.run ev :: rest) :=
  noCollisionFromKg_run (fun _ _ _ _ => not_nextEventCollidesKeygen_keygen hcmd) h_tail

theorem noCollisionFromKg_recv_rejected {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {ev : RunEvent} {rest : List CliEventKg}
    {peer : Address}
    (hcmd : ev.cmd = .recv peer)
    (hrej : ∀ out, ev.exit ≠ some (0, out))
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.run ev]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.run ev :: rest) :=
  noCollisionFromKg_run (fun _ _ _ _ => not_nextEventCollidesKeygen_recv_rejected hcmd hrej) h_tail

theorem noCollisionFromKg_recv_nonV4 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ : List CliEventKg} {ev : RunEvent} {rest : List CliEventKg}
    {peer : Address}
    (hcmd : ev.cmd = .recv peer)
    (hnow : ev.input.head? ≠ some wireWhisperTag)
    (hnonV4 : ∀ p, parsePreKeyWire ev.input = some p → p.version ≠ 4)
    (h_tail : NoCollisionFromKg interp kemKeyGen ks kb S (evs₁ ++ [.run ev]) rest) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ (.run ev :: rest) :=
  noCollisionFromKg_run (fun _ _ _ _ => not_nextEventCollidesKeygen_recv_nonV4 hcmd hnow hnonV4)
    h_tail

theorem noCollisionFromKg_send_of_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ev : RunEvent}
    {rest : List CliEventKg} {peer : Address}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evs₁Kg evs₁0 = true)
    (hcmd : ev.cmd = .send peer)
    (hpt_len32 : ev.input.length ≠ 32) (hpt_len64 : ev.input.length ≠ 64)
    (hnoMemo : ∀ (interp' : ExternInterpretation) (r0 : ProtocolSetup)
      (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry),
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 →
      RealSpqrMatch S →
      Explains interp' r0 S g0 ss0 vis0 evs₁0 →
      g0.σ (runTrace r0 ss0).length 32 = ev.input →
      ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
          (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
          [randTerm (runTrace r0 ss0).length 32])
    (h_tail : NoCollisionFromKg interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) (evs₁Kg ++ [.run ev]) rest) :
    NoCollisionFromKg interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) evs₁Kg (.run ev :: rest) :=
  noCollisionFromKg_run
    (fun _ _ _ hex => not_nextEventCollidesKeygen_send_of_legacy_noMemo hc hreal hcompat hevs
      hcmd hpt_len32 hpt_len64 hex hnoMemo)
    h_tail

/-- Closes any remaining suffix `rest` when every prefix `evs₁ ++ δ` (for `δ` a prefix of `rest`)
already has no `ExplainsKeygen`. -/
theorem noCollisionFromKg_of_noPrefixExplains {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {evs₁ rest : List CliEventKg}
    (hno : ∀ δ ev evs₂, rest = δ ++ .run ev :: evs₂ →
      ∀ g ss vis, ¬ ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs₁ ++ δ)) :
    NoCollisionFromKg interp kemKeyGen ks kb S evs₁ rest := by
  intro δ ev evs₂ g ss vis heq hExp _
  exact hno δ ev evs₂ heq g ss vis hExp

/-- One-liner assembling `(cliCompShapeKeygen elf).SpecHalf fits evsKg` from:
1. `KeygenSetupWF r.ks`,
2. `¬ ExplainsKeygen ... evsKg` (typically via `ForwardProj.not_explainsKeygen_of_legacy`), and
3. `NoCollisionFromKg ... [] evsKg` (typically built step-by-step with `noCollisionFromKg_*`). -/
theorem specHalfKeygen_of_noFull_and_noCol {elf : ElfImage}
    {fits : ExternInterpretation → KeygenWitnessRec elf → Prop}
    {evsKg : List CliEventKg}
    (hKwf : ∀ interp r, fits interp r → KeygenSetupWF r.ks)
    (hNoFull : ∀ interp r, fits interp r →
      ∀ g ss vis, ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb
        (realOpaqueSem interp) g ss vis evsKg)
    (hNoCol : ∀ interp r, fits interp r →
      NoCollisionFromKg interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb
        (realOpaqueSem interp) [] evsKg) :
    (cliCompShapeKeygen elf).SpecHalf fits evsKg := by
  intro interp r hfit
  refine ⟨hKwf interp r hfit, fun _ _ hdisj => ?_⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact hNoFull interp r hfit g ss vis hex
  · exact not_collisionAfterExplainedPrefixKeygen_of_from (hNoCol interp r hfit) hcol

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
