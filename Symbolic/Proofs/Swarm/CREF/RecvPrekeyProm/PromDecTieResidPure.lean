/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Concat
import Symbolic.Specifications.Model.EquationalTheory.Kem
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.Faithful -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromDecTieResidPureA
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure

/-!
# Residual Seed-Exclusion Assembly for Promote Record-State Tie

Proves `prom_abs_of_xplBlock` and combines the five residual seed-exclusion obligations in
`prom_tieResid_at_clean`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (createChain)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles
  pqxdhIkm pqxdhKdf agree serializedIk)
open DY.Libsignal.TripleRatchet (TREvent spqrA2B)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompRatchet
open Symbolic.Swarm.COMPOSED.CompPresPQXDH

section DoneOpkEkAkProof

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

end DoneOpkEkAkProof

private theorem g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32_pdtrp3b3
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) {Q : DY.Bytes → Prop}
    (hQ : TR.G1.Spine.SeedSepAKRun interpretation r₀ S g ms Q)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms)) :
    TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32 interpretation r₀ S g ms hQ hKem32

/-- `G1cAttackerBuiltSeedExcl'` holds on `ms₀ ++ pre` for any `XplBlock` under a `MatchedPrefix`. -/
theorem prom_abs_of_xplBlock
    (interpretation : ExternInterpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move}
    {acc blk : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g (ms₀ ++ (pre ++ m :: post)) (acc ++ blk))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk) :
    TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g (ms₀ ++ pre) := by
  have hrun_pre : ModelRun r (ms₀ ++ pre) := pdtr_prom_resid_modelRun_pre hB
  have hT : (runTraceMoves r (ms₀ ++ pre)).Reachable
      DY.Libsignal.Composed.reachability := hrun_pre.2.2.1.1
  have hKem32_full := TR.G1.Spine.aliceKemLen32_of_matchedPrefix hmp
  have hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r (ms₀ ++ pre)) := by
    intro t a b ikA ikB spk pqpk opk ek ct keys hev
    have hle : runTraceMoves r (ms₀ ++ pre) ≤ runTraceMoves r (ms₀ ++ (pre ++ m :: post)) := by
      rw [← List.append_assoc, TR.runTrace_append (ms₁ := ms₀ ++ pre)]
      exact TR.le_runMoves_fst (m :: post) (runTraceMoves r (ms₀ ++ pre))
    exact hKem32_full t a b ikA ikB spk pqpk opk ek ct keys
      (Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_mono hle hev)
  have hLink : TR.G1.Spine.RecvLinkStored (runTraceMoves r (ms₀ ++ pre)) :=
    TR.G1.Spine.recvLinkStored_of_reachable hT
  have hRkTwin : TR.G1.Spine.RkTwinStmt interpretation S g (runTraceMoves r (ms₀ ++ pre)) :=
    TR.G1.Spine.rkTwin interpretation S g hT
      (TR.G1.Spine.aliceBobTwin_of_reachable interpretation S g hT hKem32)
  have hRkTwinStored : TR.G1.Spine.RkTwinStoredStmt interpretation S g (runTraceMoves r (ms₀ ++ pre)) :=
    TR.G1.Spine.rkTwinStored interpretation S g hT
  have hRootTwin : TR.G1.Spine.RootTwinStmt interpretation S g (runTraceMoves r (ms₀ ++ pre)) :=
    TR.G1.Spine.rootTwin interpretation S g hT hKem32 hRkTwin
  have hQ := TR.G1.Spine.seedSepAKRun_of interpretation r S g (ms₀ ++ pre)
    hT hLink hRkTwin hRkTwinStored hRootTwin
  exact g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32_pdtrp3b3 interpretation r S g (ms₀ ++ pre) hQ hKem32

/-- Assembles the five residual seed facts consumed by `prom_rcvDecTie_at` from `MatchedPrefix`,
`XplBlock`, and `A2bSeedRkAliasRes`. -/
theorem prom_tieResid_at_clean
    (interpretation : ExternInterpretation)
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move}
    {acc blk : List MachineEvent}
    (hmp : MatchedPrefix interpretation r S who g (ms₀ ++ (pre ++ m :: post)) (acc ++ blk))
    (hmp₀ : MatchedPrefix interpretation r S who g ms₀ acc)
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hrkAlias : TR.RecvDecStep.A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc) :
    TR.TRRecvFreshAll r ms₀ ∧
      TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g (ms₀ ++ pre) ∧
      TR.RecvDecStep.A2bCrossSeedExcl interpretation r S g (ms₀ ++ pre) acc ∧
      TR.RecvDecStep.A2bSeedShapeEqRes interpretation r S g (ms₀ ++ pre) acc ∧
      TR.RecvDecStep.A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc :=
  ⟨prom_fresh_of_matchedPrefix interpretation hmp₀,
   prom_abs_of_xplBlock interpretation hmp hB,
   prom_crossSeedExcl interpretation,
   prom_seedShapeEqRes_of_modelRun interpretation r S g (ms₀ ++ pre) acc
     (pdtr_prom_resid_modelRun_pre hB),
   hrkAlias⟩

end Symbolic.Swarm.CREF.CliPure
