/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Swarm.CREF.Stage1Kyber -- shake: keep
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRk
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.PureCRel -- shake: keep
import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- shake: keep
import Symbolic.Proofs.SR.RecvSpecWPure -- shake: keep
import Symbolic.Proofs.Refinement.RngFree.SendSpecPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPureA

/-!
# Honest Seed Shape Injectivity for Composed Sessions

Proves `honestSkelUniq_of_reachable_compat`, establishing that equal term shapes under `gamma'`
between an honest sender seed `(kdfCk st_s.cks).2` and a receiver seed `mkSeed` force term equality
on reachable composed traces.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr SpqrSem at?_append_of_lt gamma_concat gamma_dhPk getLocalState_fst leValue_leBytes length_leBytes newRandoms_append_rnd p25519_lt p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (kdfCk)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.Refinement Proofs.libsignal.RngG

open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3 Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec (at?_append_of_lt)
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF.TR.FreshSigma hiding TREntry StEntry
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding at?_append_of_lt

unseal DY.Bytes in
private instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_randTerm32_at (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (idx : Nat) :
    gamma interpretation S g (randTerm idx 32) = g.σ idx 32 := by
  unfold gamma gamma' randTerm
  show ((({ timestamp := idx, size := 32 } : DY.Random.Random DY.Bytes).pack).rec (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interpretation S g)]; rfl

private theorem ikm_eq_of_peel_at
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    (hσ32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot T t → (g.σ (t + 1) 32).length = 32)
    {u₀ v₀ : DY.Bytes}
    (hhole : ∀ d₁ d₂ : DY.Bytes,
      Symbolic.Swarm.CREF.TR.G1.SpineIkm.Peel u₀ v₀ d₁ d₂ →
      Symbolic.Swarm.CREF.TR.G1.SpineIkm.DhHole d₁ →
      Symbolic.Swarm.CREF.TR.G1.SpineIkm.DhHole d₂ →
      (gamma' interpretation S g d₁).shape = (gamma' interpretation S g d₂).shape → d₁ = d₂) :
    ∀ (c c' : Bool) (m₁ m₂ : DY.Bytes),
      Symbolic.Swarm.CREF.TR.G1.SpineIkm.PeelKdf u₀ v₀ m₁ m₂ →
      Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmR T c m₁ →
      Symbolic.Swarm.CREF.TR.G1.Spine.LoggedIkmR T c' m₂ →
      (c ^^ c') = true →
      (gamma' interpretation S g m₁).shape = (gamma' interpretation S g m₂).shape → m₁ = m₂ :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.ikm_eq_of_peel_at interpretation S g hreach hσ32 hhole

theorem honestSkelUniq_of_reachable_compat
    (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hreach : (runTraceMoves r ms).Reachable reachability)
    (hσ32 : ∀ t, Symbolic.Swarm.COMPOSED.CompInv.AliceSlot (runTraceMoves r ms) t → (g.σ (t + 1) 32).length = 32)
    {st_s st₀ : TRState}
    (hst_s : st_s ∈ availableStates r (runTraceMoves r ms))
    (hst₀ : st₀ ∈ availableStates r (runTraceMoves r ms))
    {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hshape : (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
      (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed :=
  let hhole := fun d₁ d₂ hP hd₁ (_ : Symbolic.Swarm.CREF.TR.G1.SpineIkm.DhHole d₂)
      (_ : (gamma' interpretation S g d₁).shape = (gamma' interpretation S g d₂).shape) =>
    Symbolic.Swarm.CREF.TR.G1.Spine.hdh_of_spineRk interpretation S g
      (Symbolic.Swarm.CREF.TR.G1.Spine.ikAt_spkAt_false (runTraceMoves r ms))
      (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_ikAt_false (runTraceMoves r ms))
      (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_spkAt_false (runTraceMoves r ms))
      (Symbolic.Swarm.CREF.TR.G1.Spine.ekAt_opkAt_false (runTraceMoves r ms))
      (fun _ _ h => Symbolic.Swarm.CREF.TR.G1.Spine.loggedIkmRk_roleHoles h)
      rfl
      (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_send_runTrace hst_s)
      (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_recvSeed_runTrace hst₀ hseed)
      hshape d₁ d₂ hP hd₁
  Symbolic.Swarm.CREF.TR.G1.Spine.seed_eq_of_shape_eq_peel interpretation r S g ms hst_s hst₀ hseed
    hhole (ikm_eq_of_peel_at interpretation S g hreach hσ32 hhole) hshape

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
