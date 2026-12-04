/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.BootBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import

/-!
# Universal `CliTracesKeygen` 5-Slot Assembly Driver & `nA = 0, nB = 0` Milestone (`S03`)

Provides the whole-trace induction driver `comp_refines_cli_keygen_of_slots` over `SlotEnv.StepInvKg`
for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`,
parameterized by the five post-boot CLI refinement slots (`CliKeygenSlotContracts`: `SlotInit`,
`SlotSend`, `SlotRecvW`, `SlotRecvProm`, `SlotRecvNo`). Both the staged `nA = 0, nB = 0` milestone
`comp_refines_cli_keygen_n0` and the full top-level theorem in `RefinementKeygen` reuse this
single driver directly.

- **Proof idea:** Inducts directly on `CliTracesKeygen` while maintaining `SlotEnv.StepInvKg` on
  `evs_pre`, using `SlotEnv.stepInvKg_{init,clear,breakInvert,leaks,aborted_run}` for environment,
  session-clear, break/invert, leak, and abort steps, and dispatching every guarded `.step` call
  exhaustively to `CliKeygenSlotContracts` (`init`, `send`, `recvWhisper`, `recvPrekeyProm`,
  `recvPrekeyNoMatch`).
- **Status:** proved `0 sorry` (`CliKeygenSlotContracts`, `comp_refines_cli_keygen_of_slots`, and
  `comp_refines_cli_keygen_n0` verified against `SlotEnv` + Mode-B Amendment #3 `CliEventKg`).
- **Falsification:** Verified `KeygenRunMatchesModel R` alone does not constrain `R` on post-boot
  calls (a 1-step Bob `.recv` on `c.stdin = []` exiting `(0, [])` satisfies `KeygenRunMatchesModel`,
  `KeygenBoot`, `CliTracesKeygen`, and `InvertsGuardedKeygen` while falsifying both `ExplainsKeygen`
  and `CollisionAfterExplainedPrefixKeygen`); parameterizing by `CliKeygenSlotContracts` (discharged
  from `PostBootCliCorrectFor R` by the 5 concrete slots) closes this gap cleanly.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.MilestoneN0

open CryptoGames.LibsignalSession (GhostState)
open CryptoGames.MLKEM (kyber1024KeyPair)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (RecordExtras)
open CryptoVerification.SignalSession (Address Inputs Outcome PqParty realPEParams)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields parsePreKey)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot PqFieldsMatch)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliEventKg CliTracesKeygen CliTurnKg CollisionAfterExplainedPrefixKeygen ExplainsKeygen
  ExternContractsHoldKeygen InputsForKg InvertsGuardedKeygen KeygenBoot KeygenSetup KeygenSetupWF
  NextEventCollidesKeygen RealPrimsMatchKg ValidCallKeygen realOpaqueSem runEventOfKg
)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.Proofs.Keygen.BootBridge (KeygenRunMatchesModel)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor StepInvKg invertsGuardedKeygen_prefix stepInvKg_aborted_run
  stepInvKg_breakInvert stepInvKg_clear stepInvKg_init stepInvKg_leaks
)

/-! ## 1. Uniform Five-Slot Post-Boot Refinement Contract (`0 ≤ nA, nB ≤ 100`) -/

/-- The five post-boot CLI refinement slots (`SlotInit`, `SlotSend`, `SlotRecvW`, `SlotRecvProm`,
`SlotRecvNo`) packaged over `SlotEnv.StepInvKg` for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
structure CliKeygenSlotContracts {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks) : Prop where
  init : ∀ {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
      {c : CliCallKg} {peer : Address} {dir : String} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot},
    StepInvKg interp ks kb t evs accepted →
    ValidCallKeygen ks kb.rawDirB t c →
    c.cmd = .init peer dir →
    InputsForKg c (t.dirs c.party) i →
    Rel i (some (.exited code out files)) →
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted
  send : ∀ {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
      {c : CliCallKg} {peer : Address} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot},
    StepInvKg interp ks kb t evs accepted →
    ValidCallKeygen ks kb.rawDirB t c →
    c.cmd = .send peer →
    InputsForKg c (t.dirs c.party) i →
    Rel i (some (.exited code out files)) →
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted
  recvWhisper : ∀ {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
      {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot},
    StepInvKg interp ks kb t evs accepted →
    ValidCallKeygen ks kb.rawDirB t c →
    c.cmd = .recv peer →
    c.stdin = wireWhisperTag :: body →
    InputsForKg c (t.dirs c.party) i →
    Rel i (some (.exited code out files)) →
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out)))
  recvPrekeyProm : ∀ {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
      {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields},
    StepInvKg interp ks kb t evs accepted →
    ValidCallKeygen ks kb.rawDirB t c →
    c.party = ks.bob →
    c.cmd = .recv peer →
    c.stdin = wirePrekeyTag :: body →
    InputsForKg c (t.dirs c.party) i →
    Rel i (some (.exited code out files)) →
    PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) →
    stB.session = some (x, g_s) →
    parsePreKey body = some q →
    PqFieldsMatch x g_s q →
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out)))
  recvPrekeyNoMatch : ∀ {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
      {c : CliCallKg} {peer : Address} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot},
    StepInvKg interp ks kb t evs accepted →
    ValidCallKeygen ks kb.rawDirB t c →
    c.party = ks.bob →
    c.cmd = .recv peer →
    c.stdin.head? ≠ some wireWhisperTag →
    (∀ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes) (body : HwBytes)
        (q : PreKeyFields),
      PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) →
      stB.session = some (x, g_s) →
      c.stdin = wirePrekeyTag :: body →
      parsePreKey body = some q →
      ¬ PqFieldsMatch x g_s q) →
    InputsForKg c (t.dirs c.party) i →
    Rel i (some (.exited code out files)) →
    (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
    ∃ g ss vis,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out)))

/-! ## 2. Universal `CliTracesKeygen` Induction Driver (`0 ≤ nA, nB ≤ 100`) -/

private theorem cliTracesKeygen_refines_step
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hwf : KeygenSetupWF ks)
    (hslots : CliKeygenSlotContracts interp ks kb)
    {t : CliTurnKg} {evs_suf : List CliEventKg}
    (htr : CliTracesKeygen Rel kyber1024KeyPair ks kb.rawDirB t evs_suf) :
    ∀ (evs_pre : List CliEventKg) (accepted : List HwBytes),
      StepInvKg interp ks kb t evs_pre accepted →
      InvertsGuardedKeygen interp kyber1024KeyPair ks (evs_pre ++ evs_suf) →
      (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g ss vis (evs_pre ++ evs_suf)) ∨
      CollisionAfterExplainedPrefixKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) (evs_pre ++ evs_suf) := by
  induction htr with
  | done _ =>
    intro evs_pre _ hinv _
    rw [List.append_nil]
    obtain ⟨g, ss, vis, hE, _⟩ := hinv.witness
    exact Or.inl ⟨g, ss, vis, hE⟩
  | @clear t evs_rest p _ ih =>
    intro evs_pre accepted hinv hinvG
    have hassoc : evs_pre ++ .clear p :: evs_rest = (evs_pre ++ [.clear p]) ++ evs_rest := by
      simp [List.append_assoc]
    rw [hassoc] at hinvG ⊢
    exact ih (evs_pre ++ [.clear p]) accepted (stepInvKg_clear hwf p hinv) hinvG
  | @breakInvert t e evs_rest hbi _ ih =>
    intro evs_pre accepted hinv hinvG
    have hassoc : evs_pre ++ .env e :: evs_rest = (evs_pre ++ [.env e]) ++ evs_rest := by
      simp [List.append_assoc]
    rw [hassoc] at hinvG ⊢
    have hinvG₁ : InvertsGuardedKeygen interp kyber1024KeyPair ks (evs_pre ++ [.env e]) :=
      invertsGuardedKeygen_prefix hinvG
    exact ih (evs_pre ++ [.env e]) accepted (stepInvKg_breakInvert hwf hbi hinvG₁ hinv) hinvG
  | @step t leaks c i code out files evs_rest hleaks hvc hin hrun _ ih =>
    intro evs_pre accepted hinv hinvG
    have hassoc : evs_pre ++ (leaks ++ .run (runEventOfKg c (some (code, out))) :: evs_rest) =
        ((evs_pre ++ leaks) ++ [.run (runEventOfKg c (some (code, out)))]) ++ evs_rest := by
      simp [List.append_assoc]
    rw [hassoc] at hinvG ⊢
    have hinv_leaks : StepInvKg interp ks kb t (evs_pre ++ leaks) accepted :=
      stepInvKg_leaks hwf hleaks hinv
    have hstep :
        (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
          ((evs_pre ++ leaks) ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
        ∃ g ss vis,
          ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp)
            g ss vis (evs_pre ++ leaks) ∧
          NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp)
            g ss vis (evs_pre ++ leaks) (runEventOfKg c (some (code, out))) := by
      cases hcmd : c.cmd with
      | keygen _ _ =>
        have hguard := hvc.2.2.2.2
        rw [hcmd] at hguard
        exact False.elim hguard
      | init peer dir =>
        exact Or.inl ⟨accepted, hslots.init hinv_leaks hvc hcmd hin hrun⟩
      | send peer =>
        exact Or.inl ⟨accepted, hslots.send hinv_leaks hvc hcmd hin hrun⟩
      | recv peer =>
        cases hstdin : c.stdin with
        | nil =>
          have hnw : c.stdin.head? ≠ some wireWhisperTag := by simp [hstdin]
          have hbob : c.party = ks.bob := by
            have hguard := hvc.2.2.2.2
            rw [hcmd] at hguard
            rcases hguard.2.2.2 with ⟨_, body, hst, _⟩ | ⟨hbob, _, _⟩
            · rw [hstdin] at hst; cases hst
            · exact hbob
          have hnomatch : ∀ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
              (body : HwBytes) (q : PreKeyFields),
              PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) →
              stB.session = some (x, g_s) →
              c.stdin = wirePrekeyTag :: body →
              parsePreKey body = some q →
              ¬ PqFieldsMatch x g_s q := by
            intro _ _ _ _ _ _ _ hst; rw [hstdin] at hst; cases hst
          exact hslots.recvPrekeyNoMatch hinv_leaks hvc hbob hcmd hnw hnomatch hin hrun
        | cons tag body =>
          by_cases htag : tag = wireWhisperTag
          · subst htag
            rcases hslots.recvWhisper hinv_leaks hvc hcmd hstdin hin hrun with hok | hcol
            · exact Or.inl ⟨accepted, hok⟩
            · exact Or.inr hcol
          · have hnw : c.stdin.head? ≠ some wireWhisperTag := by
              simpa [hstdin] using htag
            have hbob : c.party = ks.bob := by
              have hguard := hvc.2.2.2.2
              rw [hcmd] at hguard
              rcases hguard.2.2.2 with ⟨_, body', hst, _⟩ | ⟨hbob, _, _⟩
              · rw [hstdin] at hst; injection hst with hteq; exact False.elim (htag hteq)
              · exact hbob
            by_cases hprom : ∃ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
                (body' : HwBytes) (q : PreKeyFields),
                PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) ∧
                stB.session = some (x, g_s) ∧
                c.stdin = wirePrekeyTag :: body' ∧
                parsePreKey body' = some q ∧
                PqFieldsMatch x g_s q
            · obtain ⟨stB, x, g_s, body', q, hB, hsess, hst_pk, hq, hpm⟩ := hprom
              rcases hslots.recvPrekeyProm hinv_leaks hvc hbob hcmd hst_pk hin hrun hB hsess hq hpm
                  with hok | hcol
              · exact Or.inl ⟨accepted, hok⟩
              · exact Or.inr hcol
            · have hnomatch : ∀ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
                  (body' : HwBytes) (q : PreKeyFields),
                  PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) →
                  stB.session = some (x, g_s) →
                  c.stdin = wirePrekeyTag :: body' →
                  parsePreKey body' = some q →
                  ¬ PqFieldsMatch x g_s q :=
                fun stB x g_s body' q hB hsess hst_pk hq hpm =>
                  hprom ⟨stB, x, g_s, body', q, hB, hsess, hst_pk, hq, hpm⟩
              exact hslots.recvPrekeyNoMatch hinv_leaks hvc hbob hcmd hnw hnomatch hin hrun
    rcases hstep with ⟨accepted', hinv'⟩ | ⟨g, ss, vis, hE, hN⟩
    · exact ih ((evs_pre ++ leaks) ++ [.run (runEventOfKg c (some (code, out)))])
        accepted' hinv' hinvG
    · exact Or.inr ⟨evs_pre ++ leaks, runEventOfKg c (some (code, out)), evs_rest,
        g, ss, vis, by simp [List.append_assoc], hE, hN⟩
  | @stop t leaks c _ _ hleaks _ _ _ _ =>
    intro evs_pre accepted hinv _
    have hinv_leaks : StepInvKg interp ks kb t (evs_pre ++ leaks) accepted :=
      stepInvKg_leaks hwf hleaks hinv
    obtain ⟨g, ss, vis, hE, _⟩ := stepInvKg_aborted_run (c := c) hinv_leaks
    exact Or.inl ⟨g, ss, vis, by simpa [List.append_assoc] using hE⟩

/-- Universal whole-trace directory-opaque CLI refinement for arbitrary `0 ≤ nA, nB ≤ 100` and
arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`, given the five post-boot slot contracts
(`CliKeygenSlotContracts`). Shared directly by `comp_refines_cli_keygen_n0` (`S03`) and
`RefinementKeygen` (`S07`). -/
theorem comp_refines_cli_keygen_of_slots
    {R : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel R)
    (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kb : KeygenBoot R ks)
    (hslots : CliKeygenSlotContracts interp ks kb)
    (evs : List CliEventKg)
    (htr : CliTracesKeygen R kyber1024KeyPair ks kb.rawDirB (CliTurnKg.init kb.initDirs) evs)
    (hinv : InvertsGuardedKeygen interp kyber1024KeyPair ks evs) :
    (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb
      (realOpaqueSem interp) g ss vis evs) ∨
    CollisionAfterExplainedPrefixKeygen interp kyber1024KeyPair ks kb
      (realOpaqueSem interp) evs := by
  have h0 := stepInvKg_init hmod interp hcontracts hmatch ks hwf kb
  simpa using cliTracesKeygen_refines_step hwf hslots htr [] [] h0 (by simpa using hinv)

/-! ## 3. Staged `nA = 0, nB = 0` Milestone (`S03`) -/

/-- Staged `nA = 0, nB = 0` directory-opaque refinement theorem over `R` satisfying
`KeygenRunMatchesModel` and the five post-boot slot contracts (`CliKeygenSlotContracts`). -/
theorem comp_refines_cli_keygen_n0
    (R : Inputs → Option Outcome → Prop)
    (hmod : KeygenRunMatchesModel R)
    (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0)
    (kb : KeygenBoot R ks)
    (hslots : CliKeygenSlotContracts interp ks kb)
    (evs : List CliEventKg)
    (htr : CliTracesKeygen R kyber1024KeyPair ks kb.rawDirB
      (CliTurnKg.init kb.initDirs) evs)
    (hinv : InvertsGuardedKeygen interp kyber1024KeyPair ks evs) :
    (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb
      (realOpaqueSem interp) g ss vis evs) ∨
      CollisionAfterExplainedPrefixKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) evs := by
  have _ := hnA
  have _ := hnB
  exact comp_refines_cli_keygen_of_slots hmod interp hcontracts hmatch ks hwf kb hslots evs htr hinv

end Symbolic.Proofs.Keygen.MilestoneN0
