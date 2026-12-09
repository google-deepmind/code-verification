/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import

/-!
# Composition option C: simulation-equality link helpers (SC5, untrusted)

Per-instance simulation equalities (`KindSimEq`, `PrefixSimEq`) and stage-1/stage-2 transfer
helpers (`stageOne_bind_pure`, `prefixFields_of_pair_eq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.Link

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros TwoStageRAMTransducer)
open CryptoGames.LibsignalSession (GhostState)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes bhTargetGameSpec stageOneAsProbComp)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG BhG PrefixCtx prefixStage1 prefixStage2
  kindWire)

/-- The single-session `SM` adversary type of the composition (codomain of `prefixStage2`). -/
abbrev SmAdv (ℓ : ℕ) : Type :=
  CryptoGames.SM.Adversary (GhostState Bytes) (CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes

/-- `stageOneAsProbComp` commutes with a pure post-map. -/
theorem stageOne_bind_pure {ℓ : ℕ} {α β : Type} (X : OracleComp (unifSpec + SessG ℓ) α)
    (g : α → β) :
    stageOneAsProbComp (X >>= fun o => pure (g o)) = g <$> stageOneAsProbComp X := by
  simp [stageOneAsProbComp, map_eq_bind_pure_comp]

/-- **`prefixBias` / `prefixMQ` transfer** for one session: from the paired-run equality of the
word-RAM `prefixRed` (stage 1 at `SM` cap `0`, stage 2 at cap `qTot`) with a DSL stage-1 run `X'`
and continuations `f'`, every stage-1-mixed experiment agrees at every `flip`, and stage-2 query
bounds transfer. -/
theorem prefixFields_of_pair_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (Rp : TwoStageRAMTransducer)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) {β : Type}
    (X' : OracleComp (unifSpec + SessG ℓ) (PrefixCtx × β))
    (f' : β → Bool → SmAdv ℓ)
    (h : (prefixStage1 MP w qTot c Rp B >>= fun o =>
        pure (o.1, fun flip => prefixStage2 (S := S) MP w qTot c Rp o.2 flip)) =
      (X' >>= fun o => pure (o.1, f' o.2))) :
    (∀ {δ : Type} (Ψ : PrefixCtx → SmAdv ℓ → ProbComp δ) (flip : Bool),
      (stageOneAsProbComp (prefixStage1 MP w qTot c Rp B) >>= fun o =>
          Ψ o.1 (prefixStage2 (S := S) MP w qTot c Rp o.2 flip)) =
        (stageOneAsProbComp X' >>= fun o => Ψ o.1 (f' o.2 flip))) ∧
    (∀ (q : ℕ),
      (∀ o' ∈ support (stageOneAsProbComp X'), ∀ flip, MakesAtMostQueries (f' o'.2 flip) q) →
      ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c Rp B)), ∀ flip,
        MakesAtMostQueries (prefixStage2 (S := S) MP w qTot c Rp o.2 flip) q) := by
  have hS := congrArg stageOneAsProbComp h
  rw [stageOne_bind_pure, stageOne_bind_pure] at hS
  refine ⟨fun Ψ flip => ?_, fun q hq o ho flip => ?_⟩
  · have h' := congrArg (fun m => m >>= fun p => Ψ p.1 (p.2 flip)) hS
    simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] using h'
  · have hSup := congrArg support hS
    simp only [support_map] at hSup
    have hmem : (o.1, fun flip => prefixStage2 (S := S) MP w qTot c Rp o.2 flip) ∈
        (fun o => (o.1, f' o.2)) '' support (stageOneAsProbComp X') := by
      rw [← hSup]; exact ⟨o, ho, rfl⟩
    obtain ⟨o', ho', he⟩ := hmem
    have hEq : f' o'.2 flip = prefixStage2 (S := S) MP w qTot c Rp o.2 flip :=
      congrFun (congrArg Prod.snd he) flip
    exact hEq ▸ hq o' ho' flip

/-- The **kind simulation equality** of a word-RAM `kindRed` against `X` on `B_A`: the trusted
primitive run of the word-RAM eval is `X`. -/
@[expose] def KindSimEq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (Rk : OracleRAMTransducer) (X : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  MP.run (SignalPqxdh.keyIndSpec S) (fun _ => SignalPqxdh.KeyIndResponse.noneResp) (2 * qTot) c
    (Rk.eval w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot) = X

/-- The **prefix simulation equality** of a word-RAM `prefixRed` against a DSL stage-1 run `X'` with
stage-2 continuations `f'`. -/
@[expose] def PrefixSimEq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (Rp : TwoStageRAMTransducer) {β : Type} (X' : OracleComp (unifSpec + SessG ℓ) (PrefixCtx × β))
    (f' : β → Bool → SmAdv ℓ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : Prop :=
  (prefixStage1 (S := S) MP w qTot c Rp B_A >>= fun o =>
      pure (o.1, fun flip => prefixStage2 (S := S) MP w qTot c Rp o.2 flip)) =
    (X' >>= fun o => pure (o.1, f' o.2))

end Computational.Proofs.WordRAM.Form1.Composition.Link
