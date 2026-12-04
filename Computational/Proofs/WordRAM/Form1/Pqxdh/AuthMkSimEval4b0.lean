/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `Auth.mk` Receive Pre-Program & RO `kernel_rfl` Arm Certificates (`AuthMkSimEval4b0`, `#18`)

Untrusted proof module (`std3` axioms only). Defines `mkRecvPreC` and proves `cert_ro1` and
`cert_ro2`, shared by `AuthMkSimEval4bT`, `AuthMkSimEval4bF`, and `AuthMkSimEval4b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b0

open _root_.ReductionDsl (Comp PB)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (authRT)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roFixedShadowArmC roRootFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (authMkRecvPreKB
  mkPostRunC mkRebuildE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (tyCkLeB tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (evalCompMk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckRespBoundOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (PrfRoTy RStMkTy RecvInTy
  mkRespShp mkStShp)

noncomputable section RecvDefAndRoCerts

@[expose] def mkRecvPreC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [RecvInTy]
      (.prod RStMkTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun _bud =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun core =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
        (authMkRecvPreKB S F.K_on F.K_ro opk core x sh) fun r =>
        .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r)
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh)))) fun preSh =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v preSh)) fun _pre =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v preSh)) fun _sh1 =>
  mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
    (.succ .zero) .zero

theorem cert_ro1 (F : AuthKindFuels) :
    (evalCompMk 30000 true false (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons (t := PrfRoTy) mkStShp.1 .nil))
      (.bind (roFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))).isSome = true ∧
    (match evalCompMk 932068 false false (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons (t := PrfRoTy) mkStShp.1 .nil))
        (.bind (roFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))) with
     | some (sr, s1) =>
         tyCkLeB authRT sr (ckRespBoundOf 32 32) &&
         tyCkStepStB authRT sr mkRespShp &&
         tyCkStepStB PrfRoTy s1 mkStShp.1
     | none => false) = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

theorem cert_ro2 (F : AuthKindFuels) :
    (evalCompMk 30000 true false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (.cons (t := PrfRoTy) mkStShp.1 .nil))
      (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0)))))).isSome = true ∧
    (match evalCompMk 932068 false false
        (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (.cons (t := PrfRoTy) mkStShp.1 .nil))
        (.bind (roRootFixedShadowArmC aiPrfMk F.K_cap (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (mkRebuildE (.fst .v2) (.snd .v0))))) with
     | some (sr, s1) =>
         tyCkLeB authRT sr (ckRespBoundOf 32 32) &&
         tyCkStepStB authRT sr mkRespShp &&
         tyCkStepStB PrfRoTy s1 mkStShp.1
     | none => false) = true :=
  ⟨by kernel_rfl, by kernel_rfl⟩

end RecvDefAndRoCerts

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b0
