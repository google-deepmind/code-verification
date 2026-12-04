/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Arm1ChainHonest`, `Arm2ChainHonest`, `KeyIndChainHonestHyps` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
-- proof-setup: allow-public-import (bridge lemmas used in statements' proofs)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `KeyInd` instantiation of the `PqCanonExecBridge` (`PqCanonKeyIndExec`, ADV)

Untrusted, proofs only. Reduces L5's `PqCanonHeadline.KeyIndChainHonestHyps S` (the
`chain_halts` + `honestResp` leaves of the 3 `KeyInd` arms `sig`, `gdh`, `shcr`) to
**per-phase invariant leaves**, via the `PqCanonExecBridge` §2/§3 lemmas
(`handleChainHaltsByKind_of_inv` + `handleChainHonestResp_of_inv`,
`stage1ChainHaltsByKind_of_inv` + `stage1ChainHonestResp_of_inv`).

1. **Generic arm adapters (§1, reusable for the 7 `Auth` arms):** worst-case leaves
   `Arm1PhaseLeaves` / `Arm2PhaseLeaves` (headline parameters: `K = 2`, `qFuel = b.q_total`, every
   caller-chosen per-phase query caps `qInit` / `qKind kk` / `qFin` (per executed kind `kk`), space `canonSpace`, `RAMMacros.none`; **no** response-length
   obligation on worst-case runs) and honest-run leaves `Arm1HonestLeaves` / `Arm2HonestLeaves`
   (the `≤ n` game-response fit is required only along honest answers, so a dishonest worst-case
   `spkSig` longer than `n` is not an obstruction). `arm1ChainHonest_of_leaves` /
   `arm2ChainHonest_of_leaves` produce `Arm1ChainHonest` / `Arm2ChainHonest`.
2. **Honest ⇒ short answers (§2, closed, for discharging honest leaves from worst-case phase
   facts via `PqCanonExecBridge.evalRAMPhase_honest_of_haltsAt`):** `primAnsHonest_shortAnsAt`,
   `sigDdhAnsHonest_shortAnsAt`.
3. **Honest inputs fit `keyIndNIO n` (§3, closed):** `sigIn_fit`, `gdhIn_fit`, `shcrIn₁_fit`,
   `shcrIn₂_fit`.
4. **`KeyInd` assembly (§4):** `KeyIndExecLeaves S` and `keyIndChainHonestHyps_of_leaves`.

The leaves are exactly the bridge's obligations at the headline parameters (no new side
conditions); all snapshot invariants are caller-chosen.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMSnapshot ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum evalRAMPhase stepFuel)
open _root_.SignalPqxdh (Bytes PrimQuery QueryBudget Setup primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len encode_bytes_len
  encode_prod_len primImpl_shortAnsAt shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest PrimAnsHonest
  RAMPhaseHaltsAt ShcrIn₁Honest supportHonest ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide keyIndNIO
  pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest Arm2ChainHonest
  KeyIndChainHonestHyps canonKeyIndHeadlineReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv
  handleChainHonestResp_of_inv stage1ChainHaltsByKind_of_inv stage1ChainHonestResp_of_inv)

/-- The headline's canonical per-arm space cap. -/
@[expose] def canonSpace (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) : ℕ :=
  min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2

/-! ## 1. Generic arm adapters -/

section Arm1

variable {ι ιW ιT In Out : Type} {G : OracleSpec ι} {W : OracleSpec ιW} {T : OracleSpec ιT}
  [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- **Per-phase invariant leaves of a 1-stage canonical arm** at the headline parameters: a
snapshot invariant `Good` established by `initP`, preserved by `handleP` (one fewer remaining query
of the executed kind, game response of length `≤ n`), and from which `finishP` halts. -/
structure Arm1PhaseLeaves (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ)
    (counts : Fin 2 → ℕ) (qI : ℕ) (qK : Fin 2 → ℕ) (qF : ℕ) (ansW : W.Domain → ℕ)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer) where
  /-- Caller-chosen snapshot invariant (remaining fuel, remaining per-kind counts). -/
  Good : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop
  /-- `initP` halts from the empty snapshot on every `nIO`-bounded input, establishing `Good`. -/
  init : ∀ x : In, (wire.cIn.encode x).length ≤ nIO →
    RAMPhaseHaltsAt W w RAMMacros.none R.initP R.tInit qI
      (canonSpace S b q_off nIO) ansW
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < canonSpace S b q_off nIO) ∧
        (∃ a tail, wire.cAIn.decode outBits = some (a, tail)) ∧ Good b.q_total counts snap₀)
      (RAMSnapshot.empty R.r) (wire.cIn.encode x)
  /-- `finishP` halts from every `Good` snapshot with a decodable output. -/
  fin : ∀ k rem snap, Good k rem snap → ∀ c : Bool, (wire.cAOut.encode c).length ≤ n →
    RAMPhaseHaltsAt W w RAMMacros.none R.finishP R.tFin qF
      (canonSpace S b q_off nIO) ansW
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        (∃ out tail, wire.cOut.decode outBits = some (out, tail)))
      snap (wire.cAOut.encode c)
  /-- `handleP` halts on every in-budget game query, re-establishing `Good`. -/
  step : ∀ k rem snap, Good (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin 2),
    wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
    RAMPhaseHaltsAt W w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK wire.game t)
      (qK kk) (canonSpace S b q_off nIO) ansW
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        outBits = BitCodec.encode (wire.game.decR t outBits) ∧
        Good k (Function.update rem kk (rem kk - 1)) snap')
      snap (wire.game.encQ t)

/-- **Honest-run leaves of a 1-stage canonical arm**: an honest snapshot invariant `H`
established by honest `initP` runs and preserved by honest `handleP` runs, which return
re-encodable game responses of length `≤ n` (honest answers `honestW`, honest inputs
`honestIn`; no worst-case answer-length assumption). -/
structure Arm1HonestLeaves (b : QueryBudget) (w n : ℕ) (counts : Fin 2 → ℕ)
    (honestIn : In → Prop) (honestW : (q : W.Domain) → W.Range q → Prop)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer) where
  /-- Caller-chosen honest snapshot invariant. -/
  H : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop
  init : ∀ x : In, honestIn x →
    ∀ p₀ ∈ supportHonest honestW
        (evalRAMPhase (spec := W) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
          (wire.cIn.encode x)),
      H b.q_total counts p₀.2
  step : ∀ k rem snap, H (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin 2),
    wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
    ∀ p ∈ supportHonest honestW
        (evalRAMPhase (spec := W) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK wire.game t) snap (wire.game.encQ t)),
      p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n ∧
      H k (Function.update rem kk (rem kk - 1)) p.2

/-- **`Arm1ChainHonest` from worst-case per-phase leaves + honest-run leaves.** -/
theorem arm1ChainHonest_of_leaves {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ}
    {counts : Fin 2 → ℕ} {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {wire : TransducerWireSpec G W T In Unit Bool Out} {R : OracleRAMTransducer}
    (L : Arm1PhaseLeaves S b w n nIO q_off counts (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) ansW
      wire R)
    (LH : Arm1HonestLeaves b w n counts honestIn honestW wire R) :
    Arm1ChainHonest S b w n nIO q_off counts ansW honestIn honestW wire R :=
  ⟨handleChainHaltsByKind_of_inv wire R w RAMMacros.none 2 b.q_total counts (pqCanonQFix S b q_off)
      (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) n nIO (canonSpace S b q_off nIO) ansW L.Good
      L.init L.fin L.step,
    handleChainHonestResp_of_inv wire R w RAMMacros.none 2 b.q_total counts n honestIn honestW
      LH.H LH.init LH.step⟩

end Arm1

section Arm2

variable {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι} {T : OracleSpec ιT}
  [∀ t : G.Domain, BitCodec (G.Range t)]

/-- **Per-phase invariant leaves of a 2-stage canonical arm** (oracles `primSpec` in both stages,
answer budget `pqPrimAnsBudget`) at the headline parameters. -/
structure Arm2PhaseLeaves (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ)
    (counts : Fin 2 → ℕ) (qI qCD qRes qF : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop) where
  /-- Stage-1 snapshot invariant. -/
  Good₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop
  /-- Snapshot invariant after `chDoneP` (adversary finished in Stage 1 with bit `c`). -/
  Done : Bool → RAMSnapshot R.r → Prop
  /-- Snapshot invariant after `handlePreP` paused for the challenge on game query `t`. -/
  Paused : (Fin 2 → ℕ) → G.Domain → RAMSnapshot R.r → Prop
  /-- Stage-2 post-loop snapshot invariant (indexed by the Stage-2 input). -/
  Good₂ : In₂ → ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop
  init : ∀ x₁ : In₁, (wire.cIn₁.encode x₁).length ≤ nIO →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.initP R.tInit qI
      (canonSpace S b q_off nIO) pqPrimAnsBudget
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < canonSpace S b q_off nIO) ∧
        (∃ a tail, wire.cAIn.decode outBits = some (a, tail)) ∧ Good₁ b.q_total counts snap₀)
      (RAMSnapshot.empty R.r) (wire.cIn₁.encode x₁)
  chDone : ∀ k rem snap, Good₁ k rem snap → ∀ c : Bool, (wire.cAOut.encode c).length ≤ n →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD
      (canonSpace S b q_off nIO) pqPrimAnsBudget
      (fun chBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        (∃ ch tail, wire.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧ Done c snap')
      snap (wire.cAOut.encode c)
  done : ∀ c snap, Done c snap → ∀ x₂ : In₂, (wire.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qF
      (canonSpace S b q_off nIO) pqPrimAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        (∃ out tail, wire.cOut.decode outBits = some (out, tail)))
      snap (wire.cAOut.encode c ++ wire.cIn₂.encode x₂)
  pre : ∀ k rem snap, Good₁ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin 2),
    wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game t)
      (qPreK kk) (canonSpace S b q_off nIO) pqPrimAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        match outBits with
        | true :: chBits =>
            (∃ ch tail, wire.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            Paused (Function.update rem kk (rem kk - 1)) t snap'
        | false :: respBits =>
            respBits = BitCodec.encode (wire.game.decR t respBits) ∧
            Good₁ k (Function.update rem kk (rem kk - 1)) snap'
        | [] => False)
      snap (wire.game.encQ t)
  res : ∀ rem t snap, Paused rem t snap → ∀ x₂ : In₂, (wire.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.resumeP R.tRes qRes
      (canonSpace S b q_off nIO) pqPrimAnsBudget
      (fun respBits snap₁ =>
        (∀ a ∈ snap₁.touched, a < canonSpace S b q_off nIO) ∧
        respBits = BitCodec.encode (wire.game.decR t respBits) ∧
        Good₂ x₂ b.q_total rem snap₁)
      snap (wire.cIn₂.encode x₂)
  postFin : ∀ x₂ k rem snap, Good₂ x₂ k rem snap → ∀ c : Bool,
    (wire.cAOut.encode c).length ≤ n →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qF
      (canonSpace S b q_off nIO) pqPrimAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        (∃ out tail, wire.cOut.decode outBits = some (out, tail)))
      snap (wire.cAOut.encode c ++ wire.cIn₂.encode x₂)
  postStep : ∀ x₂ k rem snap, Good₂ x₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin 2),
    wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
    RAMPhaseHaltsAt primSpec w RAMMacros.none R.handlePostP
      (stepFuel w R.tPost R.tPostK wire.game t) (qPostK kk) (canonSpace S b q_off nIO)
      pqPrimAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < canonSpace S b q_off nIO) ∧
        outBits = BitCodec.encode (wire.game.decR t outBits) ∧
        Good₂ x₂ k (Function.update rem kk (rem kk - 1)) snap')
      snap (wire.game.encQ t)

/-- **Honest `primSpec` answers fit `pqPrimAnsBudget`.** -/
theorem primAnsHonest_shortAnsAt (q : PrimQuery) (a : primSpec.Range q) (h : PrimAnsHonest q a) :
    ShortAnsAt primSpec pqPrimAnsBudget q a := by
  obtain ⟨P, hP, hSpqr, ha⟩ := h
  exact primImpl_shortAnsAt hP hSpqr q a ha

/-- **Honest-run leaves of a 2-stage canonical arm** (`PrimAnsHonest` answers in both stages):
honest invariants `H₁` (Stage 1), `HP rem ch t` (paused on `t` with challenge `ch`) and `H₂`
(Stage-2 post loop). -/
structure Arm2HonestLeaves (b : QueryBudget) (w n : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop) where
  H₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop
  HP : (Fin 2 → ℕ) → Ch → G.Domain → RAMSnapshot R.r → Prop
  H₂ : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop
  init : ∀ x₁ : In₁, honestIn₁ x₁ →
    ∀ p₀ ∈ supportHonest PrimAnsHonest
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (wire.cIn₁.encode x₁)),
      H₁ b.q_total counts p₀.2
  chDone : ∀ k rem snap, H₁ k rem snap → ∀ c : Bool, (wire.cAOut.encode c).length ≤ n →
    ∀ p ∈ supportHonest PrimAnsHonest
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
          (wire.cAOut.encode c)),
      chOK (wire.cCh.decodeOut p.1)
  pre : ∀ k rem snap, H₁ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin 2),
    wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
    ∀ p ∈ supportHonest PrimAnsHonest
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t)),
      match p.1 with
      | true :: chBits =>
          chOK (wire.cCh.decodeOut chBits) ∧
          HP (Function.update rem kk (rem kk - 1)) (wire.cCh.decodeOut chBits) t p.2
      | false :: respBits =>
          respBits = BitCodec.encode (wire.game.decR t respBits) ∧ respBits.length ≤ n ∧
          H₁ k (Function.update rem kk (rem kk - 1)) p.2
      | [] => False
  res : ∀ rem ch t snap, HP rem ch t snap → ∀ x₂ : In₂, honestIn₂ ch x₂ →
    ∀ p₁ ∈ supportHonest PrimAnsHonest
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.resumeP R.tRes snap
          (wire.cIn₂.encode x₂)),
      p₁.1 = BitCodec.encode (wire.game.decR t p₁.1) ∧ p₁.1.length ≤ n ∧ H₂ b.q_total rem p₁.2
  postStep : ∀ k rem snap, H₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin 2),
    wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
    ∀ p ∈ supportHonest PrimAnsHonest
        (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t)),
      p.1 = BitCodec.encode (wire.game.decR t p.1) ∧ p.1.length ≤ n ∧
      H₂ k (Function.update rem kk (rem kk - 1)) p.2

/-- **`Arm2ChainHonest` from worst-case per-phase leaves + honest-run leaves.** -/
theorem arm2ChainHonest_of_leaves {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ}
    {counts : Fin 2 → ℕ} {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    (L : Arm2PhaseLeaves S b w n nIO q_off counts (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off) wire R chOK)
    (LH : Arm2HonestLeaves b w n counts honestIn₁ honestIn₂ wire R chOK) :
    Arm2ChainHonest S b w n nIO q_off counts honestIn₁ honestIn₂ wire R chOK :=
  ⟨stage1ChainHaltsByKind_of_inv wire R w RAMMacros.none 2 b.q_total b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQKind S b q_off) (pqCanonQKind S b q_off) n nIO (canonSpace S b q_off nIO)
      pqPrimAnsBudget pqPrimAnsBudget chOK L.Good₁ L.Done L.Paused L.Good₂ L.init L.chDone L.done
      L.pre L.res L.postFin L.postStep,
    stage1ChainHonestResp_of_inv wire R w RAMMacros.none 2 b.q_total b.q_total counts n honestIn₁
      honestIn₂ PrimAnsHonest PrimAnsHonest chOK LH.H₁ LH.HP LH.H₂ LH.init LH.chDone LH.pre LH.res
      LH.postStep⟩

end Arm2

/-! ## 2. Honest ⇒ short challenger answers (`primSpec + sigAndDdhSpec`) -/

theorem pqChalAnsBudget_eq :
    (pqChalAnsBudget : (primSpec + sigAndDdhSpec).Domain → ℕ) =
      ansBudgetSum pqPrimAnsBudget (ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17)) := by
  funext q
  rcases q with _ | (_ | _) <;> rfl

/-- **Honest `primSpec + sigAndDdhSpec` answers fit `pqChalAnsBudget`.** -/
theorem sigDdhAnsHonest_shortAnsAt (q : (primSpec + sigAndDdhSpec).Domain)
    (a : (primSpec + sigAndDdhSpec).Range q) (h : SigDdhAnsHonest q a) :
    ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget q a := by
  rw [pqChalAnsBudget_eq]
  rcases q with q₁ | (sq | dq)
  · rw [shortAnsAt_sum_inl_iff]
    exact primAnsHonest_shortAnsAt q₁ a h
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_sum_inl_iff]
    have hL : a.length = 64 := h
    unfold ShortAnsAt
    change (BitCodec.encode sq ++ @BitCodec.encode Bytes _ a).length ≤ (BitCodec.encode sq).length + 2 ^ 17
    rw [List.length_append, encode_bytes_len, hL]
    exact Nat.add_le_add_left (by decide) _
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_sum_inr_iff]
    unfold ShortAnsAt
    change (BitCodec.encode dq ++ @BitCodec.encode Bool _ a).length ≤ (BitCodec.encode dq).length + 2 ^ 17
    rw [List.length_append, encode_bool_len]
    exact Nat.add_le_add_left (by decide) _

/-! ## 3. Honest `KeyInd` challenge inputs fit `keyIndNIO n` -/

theorem sigIn_fit {ι : Type} {G : OracleSpec ι} (g : _root_.MainSecurity.GameWireCodec G) (n : ℕ)
    (pk : Bytes) (h : SigInHonest pk) : ((sigWire g).cIn.encode pk).length ≤ keyIndNIO n := by
  have hL : pk.length ≤ 32 := h
  change (BitCodec.encode pk).length ≤ n + 2 ^ 18
  rw [encode_bytes_len]
  omega

theorem gdhIn_fit {ι : Type} {G : OracleSpec ι} (g : _root_.MainSecurity.GameWireCodec G) (n : ℕ)
    (uv : Bytes × Bytes) (h : GdhInHonest uv) :
    ((gdhWire g).cIn.encode uv).length ≤ keyIndNIO n := by
  obtain ⟨h1, h2⟩ := h
  change (BitCodec.encode uv).length ≤ n + 2 ^ 18
  rw [encode_prod_len, encode_bytes_len, encode_bytes_len]
  omega

theorem shcrIn₁_fit {ι : Type} {G : OracleSpec ι} (g : _root_.MainSecurity.GameWireCodec G)
    (n : ℕ) (ps : Bytes × Bytes) (h : ShcrIn₁Honest ps) :
    ((shcrWire g).cIn₁.encode ps).length ≤ keyIndNIO n := by
  obtain ⟨h1, h2⟩ := h
  change (BitCodec.encode ps).length ≤ n + 2 ^ 18
  rw [encode_prod_len, encode_bytes_len, encode_bytes_len]
  omega

theorem shcrIn₂_fit {ι : Type} {G : OracleSpec ι} (g : _root_.MainSecurity.GameWireCodec G)
    (n : ℕ) (ch : Bytes) (sc : Bytes × Bytes) (h : ShcrIn₂Honest ch sc) :
    ((shcrWire g).cIn₂.encode sc).length ≤ keyIndNIO n := by
  obtain ⟨h1, h2⟩ := h
  change (BitCodec.encode sc).length ≤ n + 2 ^ 18
  rw [encode_prod_len, encode_bytes_len, encode_bytes_len]
  omega

/-! ## 4. `KeyInd` assembly -/

/-- **Per-phase leaves for the 3 `KeyInd` arms** at every `UnboundedSide S b w n`, on the
canonical headline reductions `canonKeyIndHeadlineReds S b w n`: worst-case phase halting
(`Arm{1,2}PhaseLeaves`, no response-length obligation) plus honest-run leaves
(`Arm{1,2}HonestLeaves`, where the `≤ n` response fit is required only on honest runs, e.g. with the
64-byte `spkSig` from `SigDdhAnsHonest`). -/
structure KeyIndExecLeaves (S : Setup) where
  sig : ∀ b w n, UnboundedSide S b w n → PqCanonRes.KeyIndBudgetClamped b →
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).sig
  sigH : ∀ b w n, UnboundedSide S b w n → PqCanonRes.KeyIndBudgetClamped b →
    Arm1HonestLeaves b w n (keyIndKindCounts b) SigInHonest SigDdhAnsHonest
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).sig
  gdh : ∀ b w n, UnboundedSide S b w n → PqCanonRes.KeyIndBudgetClamped b →
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).gdh
  gdhH : ∀ b w n, UnboundedSide S b w n → PqCanonRes.KeyIndBudgetClamped b →
    Arm1HonestLeaves b w n (keyIndKindCounts b) GdhInHonest SigDdhAnsHonest
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).gdh
  shcr : ∀ b w n, UnboundedSide S b w n → PqCanonRes.KeyIndBudgetClamped b →
    Arm2PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr (fun _ => True)
  shcrH : ∀ b w n, UnboundedSide S b w n → PqCanonRes.KeyIndBudgetClamped b →
    Arm2HonestLeaves b w n (keyIndKindCounts b) ShcrIn₁Honest ShcrIn₂Honest
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr (fun _ => True)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
