/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import

/-!
# Invariance Under `interpOfParams`

Proves `explainsM_interpOfParams_eq`, `collisionAtCliM_interpOfParams_eq`, and `xportM`
parametrically over `UAMode` (covering both `Explains` and `ExplainsClassical`), and instantiates
`xport : UAXportSpec` for `.classical`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.Xport

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY.Libsignal.HwEvents (CliEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.E2E (PEParams)
open Symbolic.Swarm.CREF.Cli (interpOfParams gamma_interpOfParams gamma'_interpOfParams
  pubBytes_interpOfParams kyberDecapsBytes_interpOfParams kyberEncapsBytes_interpOfParams)
open Symbolic.Proofs.Swarm.UA.Defs (UAXportSpec)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs
  (UAMode EnvMatchesM MatchesEventsAtM MatchesEventsM ExplainsM ReadCollisionCliM
   ModelAcceptsTermAfterAttackerSendsM RepresentationsCollideOrAcceptedCollideM
   SignalMsgAcceptedOnlyViaCollisionM PreKeyStartCollidesOrRejectsM PrefixExplainingGhostsM
   NextEventCollidesM CollisionAfterExplainedPrefixM UAXportSpecM
   matchesEventsAtM_nil matchesEventsAtM_run1 matchesEventsAtM_run0 matchesEventsAtM_env
   matchesEventsAtM_rec explainsM_iff readCollisionCliM_iff modelAcceptsM_iff repsCollideM_iff
   signalMsgExcM_iff preKeyExcM_iff prefixGhostsM_mem_iff nextEventCollidesM_iff
   collisionAfterM_iff)

private theorem matchesEventsAtM_imp {m : UAMode} {i₁ i₂ : ExternInterpretation}
    (hrm : @RunMatches i₁ = @RunMatches i₂) (hem : EnvMatchesM m i₁ = EnvMatchesM m i₂)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : _root_.DY.ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAtM m i₁ r S g initIds tr ss evs vis) :
    MatchesEventsAtM m i₂ r S g initIds tr ss evs vis :=
  matchesEventsAtM_rec
    (P := fun initIds tr ss evs vis => MatchesEventsAtM m i₂ r S g initIds tr ss evs vis)
    (fun _ _ _ hpre => matchesEventsAtM_nil hpre)
    (fun _ _ _ _ _ _ _ _ _ hpre hrun _ ih => matchesEventsAtM_run1 hpre (hrm ▸ hrun) ih)
    (fun _ _ _ _ _ _ _ hpre hrej _ ih => matchesEventsAtM_run0 hpre hrej ih)
    (fun _ _ _ _ _ _ _ _ _ hpre henv _ ih => matchesEventsAtM_env hpre (hem ▸ henv) ih)
    hm

private theorem bytesMatchEntry_interpOfParams_eq (interp : ExternInterpretation) (P : PEParams) :
    @BytesMatchEntry (interpOfParams interp P) = @BytesMatchEntry interp := by
  funext r S g k b v initIds
  simp only [BytesMatchEntry, PreKeyBundleLayoutMatches, BundleSignedKeysMatch, SendMatches,
    PreKeyRecvOpkMatches, PreKeyRecvMatches, gamma_interpOfParams, pubBytes_interpOfParams]

private theorem recvRepresentationsOn_interpOfParams_eq
    (interp : ExternInterpretation) (P : PEParams) :
    recvRepresentationsOn (interpOfParams interp P) = recvRepresentationsOn interp := by
  funext S g tr b
  simp only [recvRepresentationsOn, gamma_interpOfParams]

private theorem preKeyRepresentationsOn_interpOfParams_eq
    (interp : ExternInterpretation) (P : PEParams) :
    preKeyRepresentationsOn (interpOfParams interp P) = preKeyRepresentationsOn interp := by
  funext r S g tr b
  simp only [preKeyRepresentationsOn, PreKeyRecvMatches, FaithfulInner,
    gamma_interpOfParams, pubBytes_interpOfParams]

private theorem matchesEventsAtM_interpOfParams_eq (m : UAMode) (interp : ExternInterpretation)
    (P : PEParams) :
    MatchesEventsAtM m (interpOfParams interp P) = MatchesEventsAtM m interp := by
  have hbme := bytesMatchEntry_interpOfParams_eq interp P
  have hrr := recvRepresentationsOn_interpOfParams_eq interp P
  have hpkr := preKeyRepresentationsOn_interpOfParams_eq interp P
  have hrf : ReadsFaithfully (interpOfParams interp P) = ReadsFaithfully interp := by
    funext r S g tr v b; simp only [ReadsFaithfully, hrr, hpkr]
  have hpf : PathFaithfulAt (interpOfParams interp P) = PathFaithfulAt interp := by
    funext S g tr s b; simp only [PathFaithfulAt, gamma_interpOfParams]
  have hdm : DrawsMatch (interpOfParams interp P) = DrawsMatch interp := by
    funext r S g drs coins; simp only [DrawsMatch, hbme]
  have hom : @OutputsMatch (interpOfParams interp P) = @OutputsMatch interp := by
    funext r S g ev outs initIds; simp only [OutputsMatch, hbme]
  have hrm : @RunMatches (interpOfParams interp P) = @RunMatches interp := by
    funext r S g tr s ev vis initIds; simp only [RunMatches, hbme, hdm, hom, hrf, hpf]
  have hem : EnvMatchesM m (interpOfParams interp P) = EnvMatchesM m interp := by
    funext r S g tr s ev vis
    cases m <;> cases ev <;> simp only [EnvMatchesM, EnvMatches, EnvMatchesClassical,
      gamma_interpOfParams, hbme]
  funext r S g initIds tr ss evs vis
  exact propext ⟨matchesEventsAtM_imp hrm hem, matchesEventsAtM_imp hrm.symm hem.symm⟩

theorem explainsM_interpOfParams_eq (m : UAMode) (interp : ExternInterpretation) (P : PEParams) :
    ExplainsM m (interpOfParams interp P) = ExplainsM m interp := by
  have hcompat : GhostAndSemMatchSetup (interpOfParams interp P) = GhostAndSemMatchSetup interp := by
    funext r S g
    simp only [GhostAndSemMatchSetup, gamma_interpOfParams, kyberDecapsBytes_interpOfParams]
  have hme := matchesEventsAtM_interpOfParams_eq m interp P
  funext r S g ss vis evs
  exact propext (by simp only [explainsM_iff, MatchesEventsM, hcompat, hme])

theorem collisionAtCliM_interpOfParams_eq (m : UAMode) (interp : ExternInterpretation)
    (P : PEParams) :
    CollisionAfterExplainedPrefixM m (interpOfParams interp P) =
      CollisionAfterExplainedPrefixM m interp := by
  have hex := explainsM_interpOfParams_eq m interp P
  have hbme := bytesMatchEntry_interpOfParams_eq interp P
  have hrr := recvRepresentationsOn_interpOfParams_eq interp P
  have hpkr := preKeyRepresentationsOn_interpOfParams_eq interp P
  have hme := matchesEventsAtM_interpOfParams_eq m interp P
  have hmc : MemoCollisionOn (interpOfParams interp P) = MemoCollisionOn interp := by
    funext r S g known tr vis nt np; simp only [MemoCollisionOn, gamma'_interpOfParams]
  have hwt : whisperTrials (interpOfParams interp P) = whisperTrials interp := by
    funext r S g tr msg; simp only [whisperTrials, gamma_interpOfParams]
  have hos : MacTagForgeryOrCollision (interpOfParams interp P) = MacTagForgeryOrCollision interp := by
    funext S g known honest msg ctxs
    simp only [MacTagForgeryOrCollision, UnknownSeedMacGuess, TruncatedMacSeedCollision,
      gamma_interpOfParams]
  have hrc : RecvCollisionOn (interpOfParams interp P) = RecvCollisionOn interp := by
    funext r S g tr vis salts t; simp only [RecvCollisionOn, hmc, hwt, hos]
  have hrsc : ReselectCollisionOn (interpOfParams interp P) = ReselectCollisionOn interp := by
    funext r S g tr vis salts t; simp only [ReselectCollisionOn, gamma_interpOfParams, hrr, hrc]
  have hkmo : KyberMismatchOn (interpOfParams interp P) = KyberMismatchOn interp := by
    funext r S g p x
    simp only [KyberMismatchOn, gamma_interpOfParams,
      kyberEncapsBytes_interpOfParams, kyberDecapsBytes_interpOfParams]
  have hbsc : BobSessionStartCollidesOrImplicitRejectsOn (interpOfParams interp P) =
      BobSessionStartCollidesOrImplicitRejectsOn interp := by
    funext r S g tr vis salts p x
    simp only [BobSessionStartCollidesOrImplicitRejectsOn, hkmo, hmc, hos]
  have hsrc : StepReadsCollisionOn (interpOfParams interp P) = StepReadsCollisionOn interp := by
    funext r S g tr vis₁ salts input ms
    cases ms <;> simp only [StepReadsCollisionOn, hrc, hkmo]
  have hrdc : ReadCollisionCliM m (interpOfParams interp P) = ReadCollisionCliM m interp := by
    funext r S g ss evs
    exact propext (by simp only [readCollisionCliM_iff, MatchesEventsM, hme, hsrc])
  have hac : ModelAcceptsTermAfterAttackerSendsM m (interpOfParams interp P) =
      ModelAcceptsTermAfterAttackerSendsM m interp := by
    funext r S g ss evs₁ ev t
    exact propext (by simp only [modelAcceptsM_iff, hex])
  have hwe : SignalMsgAcceptedOnlyViaCollisionM m (interpOfParams interp P) =
      SignalMsgAcceptedOnlyViaCollisionM m interp := by
    funext r S g ss evs₁ ev b
    exact propext (by simp only [signalMsgExcM_iff, repsCollideM_iff, hrr, hex, hrdc, hac, hrc, hrsc])
  have hpke : PreKeyStartCollidesOrRejectsM m (interpOfParams interp P) =
      PreKeyStartCollidesOrRejectsM m interp := by
    funext r S g ss evs₁ b p
    exact propext (by simp only [preKeyExcM_iff, hpkr, hex, hrdc, hbsc])
  have hkbk : KnownBaseKeyOn (interpOfParams interp P) = KnownBaseKeyOn interp := by
    funext S g tr p; simp only [KnownBaseKeyOn, gamma_interpOfParams]
  have hpg : PrefixExplainingGhostsM m (interpOfParams interp P) =
      PrefixExplainingGhostsM m interp := by
    funext r S g ss evs₁
    ext g'
    simp only [prefixGhostsM_mem_iff, hex]
  have hnec : NextEventCollidesM m (interpOfParams interp P) = NextEventCollidesM m interp := by
    funext r S g ss vis evs₁ ev
    exact propext (by simp only [nextEventCollidesM_iff, pubBytes_interpOfParams,
      hwe, hpke, hkbk, hpg, hbme, hmc])
  funext r S evs
  exact propext (by simp only [collisionAfterM_iff, hex, hnec])

theorem xportM (m : UAMode) : UAXportSpecM m := by
  cases m with
  | full =>
    intro interp P r S
    refine ⟨fun g ss vis evs => ?_, fun evs => ?_⟩
    · change ExplainsM .full (interpOfParams interp P) r S g ss vis evs ↔ _
      rw [explainsM_interpOfParams_eq .full interp P]; rfl
    · change CollisionAfterExplainedPrefixM .full (interpOfParams interp P) r S evs ↔ _
      rw [collisionAtCliM_interpOfParams_eq .full interp P]; rfl
  | classical =>
    intro interp P r S
    refine ⟨fun g ss vis evs => ?_, fun evs => ?_⟩
    · change ExplainsM .classical (interpOfParams interp P) r S g ss vis evs ↔ _
      rw [explainsM_interpOfParams_eq .classical interp P]; rfl
    · change CollisionAfterExplainedPrefixM .classical (interpOfParams interp P) r S evs ↔ _
      rw [collisionAtCliM_interpOfParams_eq .classical interp P]; rfl

theorem explains_interpOfParams_eq (interp : ExternInterpretation) (P : PEParams) :
    ExplainsClassical (interpOfParams interp P) = ExplainsClassical interp :=
  explainsM_interpOfParams_eq .classical interp P

theorem collisionAtCli_interpOfParams_eq (interp : ExternInterpretation) (P : PEParams) :
    CollisionAfterExplainedPrefixClassical (interpOfParams interp P) =
      CollisionAfterExplainedPrefixClassical interp :=
  collisionAtCliM_interpOfParams_eq .classical interp P

/-- `ExplainsClassical` and `CollisionAfterExplainedPrefixClassical` are invariant under
`interpOfParams`. -/
theorem xport : UAXportSpec :=
  xportM .classical

end Symbolic.Proofs.Swarm.UA.Xport
