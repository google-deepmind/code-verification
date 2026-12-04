/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFits -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX -- proof-setup: allow-public-import

/-!
# Schedule, Width Hypotheses & Invariants for the `Auth.shcr` Strong Phase Bundle

Untrusted proof module (`std3` axioms only). Shared, stub-free definitions for the strong
per-phase facts of the canonical 2-stage `Auth.shcr` arm `canonAuShcrR2`:

* `AuShcrWidthHyps` (all derivable from `UnboundedAuthSide`);
* the two-path heap schedule `auShcrDelta`, `auShcrHpInit`, `auShcrHp₁`, `auShcrHpD`, `auShcrHp₂`
  and their `≤ pqCanonHm` ceilings (via `canonAuShcr_hp_le_hm`);
* the `NatInvAt` snapshot invariants `auShcrInv{₁,D,P,₂}` and the DSL reachability invariants
  `auShcrReach{₁,D,P,₂}` (`ShcrFitsStInv` / `ShcrFitsPauseInv` at the `(c0, c1)` split).

Consumed by `PqCanonAuthShcrStrongInitCdRes`, `PqCanonAuthShcrStrongPrePost` and
`PqCanonAuthShcrStrong`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs

open _root_.MainSecurity (RAMMacros RAMSnapshot RAMWidthOK RAMWordWindow stepFuel)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (auShcrAns auShcrArm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin shcrWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (pauseTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase (ShcrFitsPauseInv
  ShcrFitsStInv shcrBA shcrLKey)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonAuShcr_hp_le_hm
  pqCanon2HpRes pqCanonDelta pqCanonHB pqCanonHm q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (ShcrPauseKeyBounds ShcrStKeyBounds)

/-! ## 1. Width hypotheses -/

/-- Parameter side conditions used by every `Auth.shcr` strong-phase closer (all components of
`UnboundedAuthSide` except `n ≤ ramWireMax`). -/
structure AuShcrWidthHyps (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hn : authWireMin ≤ n
  hS : SetupFits32 S
  hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

theorem AuShcrWidthHyps.ofUnboundedAuthSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuShcrWidthHyps S b w n :=
  ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

theorem AuShcrWidthHyps.hw0 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) : 0 < w := by
  have := h.hw64; omega

theorem AuShcrWidthHyps.win {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) : RAMWordWindow w :=
  ⟨h.hw64, h.hw192⟩

theorem AuShcrWidthHyps.q192 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : AuShcrWidthHyps S b w n) : b.q_total ≤ 2 ^ 192 :=
  q_total_le_two_pow_192_of_ramWidthOK h.win h.hwOK

theorem authKindCounts_zero_le (b : QueryBudget) :
    authKindCounts b 0 ≤ min b.q_on b.q_total := le_rfl

theorem authKindCounts_one_le (b : QueryBudget) : authKindCounts b 1 ≤ b.q_total :=
  Nat.min_le_right _ _

/-! ## 2. Two-path heap schedule -/

/-- Heap base of the compiled `Auth.shcr` arm (`HB` of `canonAuShcrNatRC2`). -/
abbrev auShcrHB (w n : ℕ) : ℕ := pqCanonHB w (authNIO n)

/-- Per-kind heap step increment `Δ_kk` for `canonAuShcrR2`. -/
@[expose] def auShcrDelta (S : Setup) (b : QueryBudget) (n : ℕ) : Fin 2 → ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).shcr

/-- Post-`init` heap pointer (`HB + (tDI + (35 * cInit + shcrXI))`). -/
@[expose] def auShcrHpInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  auShcrHB w n + ((canonAuthHeadlineFuels S b n).shcrTDI +
    (35 * (canonAuShcrR2 S b w hw0).init.cost + (canonAuthHeadlineFuels S b n).shcrXI))

/-- Stage-1 / paused heap pointer after `c0` kind-0 and `c1` kind-1 queries. -/
@[expose] def auShcrHp₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auShcrHpInit S b hw0 n + c0 * auShcrDelta S b n 0 + c1 * auShcrDelta S b n 1

/-- Post-`chDone` heap pointer (Stage-1 completion without pause). -/
@[expose] def auShcrHpD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  auShcrHp₁ S b hw0 n (authKindCounts b 0) (authKindCounts b 1) +
    ((canonAuthHeadlineFuels S b n).shcrTDC +
      (35 * (canonAuShcrR2 S b w hw0).chDone.cost + (canonAuthHeadlineFuels S b n).shcrXC))

/-- Stage-2 heap pointer after `resume` and cumulative `c0` kind-0 and `c1` kind-1 queries. -/
@[expose] def auShcrHp₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auShcrHpInit S b hw0 n +
    ((canonAuthHeadlineFuels S b n).shcrTDR +
      (35 * (canonAuShcrR2 S b w hw0).resume.cost + (canonAuthHeadlineFuels S b n).shcrXR)) +
    c0 * auShcrDelta S b n 0 + c1 * auShcrDelta S b n 1

/-- Universal heap ceiling for `Auth.shcr`. -/
abbrev auShcrHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

theorem auShcrHpD_add_fin_le_hm (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) :
    auShcrHpD S b hw0 n +
      ((canonAuthHeadlineFuels S b n).shcrTDF +
        (35 * (canonAuShcrR2 S b w hw0).finish.cost +
          (canonAuthHeadlineFuels S b n).shcrXF)) ≤ auShcrHm S b n := by
  refine le_trans ?_ (canonAuShcr_hp_le_hm S b (n := n) hw0 hq192 le_rfl le_rfl)
  dsimp only [auShcrHpD, auShcrHp₁, auShcrHpInit, auShcrDelta, pqCanon2HpRes, auShcrHB,
    canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

theorem auShcrHp₁_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    auShcrHp₁ S b hw0 n c0 c1 ≤ auShcrHm S b n := by
  have hm0 : c0 * auShcrDelta S b n 0 ≤ authKindCounts b 0 * auShcrDelta S b n 0 :=
    Nat.mul_le_mul_right _ hc0
  have hm1 : c1 * auShcrDelta S b n 1 ≤ authKindCounts b 1 * auShcrDelta S b n 1 :=
    Nat.mul_le_mul_right _ hc1
  have hD := auShcrHpD_add_fin_le_hm S b (n := n) hw0 hq192
  dsimp only [auShcrHpD, auShcrHp₁] at hD ⊢
  omega

theorem auShcrHp₂_add_fin_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    auShcrHp₂ S b hw0 n c0 c1 +
      ((canonAuthHeadlineFuels S b n).shcrTDF +
        (35 * (canonAuShcrR2 S b w hw0).finish.cost +
          (canonAuthHeadlineFuels S b n).shcrXF)) ≤ auShcrHm S b n := by
  refine le_trans ?_ (canonAuShcr_hp_le_hm S b (n := n) hw0 hq192 hc0 hc1)
  dsimp only [auShcrHp₂, auShcrHpInit, auShcrDelta, pqCanon2HpRes, auShcrHB,
    canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

theorem auShcrHp₂_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    auShcrHp₂ S b hw0 n c0 c1 ≤ auShcrHm S b n :=
  le_trans (Nat.le_add_right _ _) (auShcrHp₂_add_fin_le_hm S b hw0 hq192 hc0 hc1)

/-! ## 3. Snapshot (`NatInvAt`) and reachability invariants -/

/-- Stage-1 `NatInvAt` snapshot invariant for `canonAuShcrR2`. -/
@[expose] def auShcrInv₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  NatInvAt w sEnc (auShcrHB w n)
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHm S b n) (canonAuShcrR2 S b w hw0).σ snap s

/-- Stage-1 DSL reachability invariant for `canonAuShcrR2` (`ShcrFitsStInv` at the consumed
`(c0, c1) = (cnt0 - rem0, cnt1 - rem1)` split, at the headline fuel parameter `n`), plus the
`c0`-independent `ShcrStKeyBounds` at query-wire cap `nQ` consumed by the `CompXB` closers (all
`auShcrReach*` carry it as their last conjunct; `auShcrReachP` also carries `ShcrPauseKeyBounds`). -/
@[expose] def auShcrReach₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n nQ : ℕ)
    (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  k ≤ b.q_total ∧
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  ShcrFitsStInv S b n shcrBA (shcrLKey n) (authKindCounts b 0 - rem 0)
    (authKindCounts b 1 - rem 1) s ∧
  ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) s.1

/-- Post-`chDone` `NatInvAt` snapshot invariant for `canonAuShcrR2`. -/
@[expose] def auShcrInvD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (_c : Bool) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  NatInvAt w sEnc (auShcrHB w n) (auShcrHpD S b hw0 n)
    (auShcrHm S b n) (canonAuShcrR2 S b w hw0).σ snap s

/-- Post-`chDone` DSL reachability invariant for `canonAuShcrR2` (`chDone` returns its input state,
so the Stage-1 state invariant at an arbitrary in-budget split is kept). -/
@[expose] def auShcrReachD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n nQ : ℕ)
    (_c : Bool) (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  (∃ c0 c1, c0 ≤ authKindCounts b 0 ∧ c1 ≤ authKindCounts b 1 ∧
    ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s) ∧
  ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) s.1

/-- Paused `NatInvAt` snapshot invariant on `.prod π σ` for `canonAuShcrR2`. -/
@[expose] def auShcrInvP (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (rem : Fin 2 → ℕ) (_t : AuthQuery S) (snap : RAMSnapshot numRegs)
    (pv : (canonAuShcrR2 S b w hw0).π.denote)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  NatInvAt w sEnc (auShcrHB w n)
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHm S b n)
    (.prod (canonAuShcrR2 S b w hw0).π (canonAuShcrR2 S b w hw0).σ) snap (pv, s)

/-- Paused DSL reachability invariant for `canonAuShcrR2` (`handlePre` only pauses on online kind
`0`, after consuming it: `rem` is already decremented, so the split is `(cnt0 - rem0, cnt1 - rem1)`
with `cnt0 - rem0 ≥ 1`). -/
@[expose] def auShcrReachP (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n nQ : ℕ)
    (rem : Fin 2 → ℕ) (_t : AuthQuery S)
    (pv : (canonAuShcrR2 S b w hw0).π.denote)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  rem 0 < authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  ShcrFitsPauseInv S b n shcrBA (n / 8) (shcrLKey n) (authKindCounts b 0 - rem 0)
    (authKindCounts b 1 - rem 1) pv s ∧
  ShcrPauseKeyBounds 14563 (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) (nQ / 9) pv ∧
  ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) s.1

/-- Stage-2 `NatInvAt` snapshot invariant for `canonAuShcrR2`. -/
@[expose] def auShcrInv₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (x₂ : Bytes × Bytes) (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n ∧
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  NatInvAt w sEnc (auShcrHB w n)
    (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHm S b n) (canonAuShcrR2 S b w hw0).σ snap s

/-- Stage-2 DSL reachability invariant for `canonAuShcrR2` (`resume` bumps the online split by one:
`(cnt0 - rem0 + 1, cnt1 - rem1)`). -/
@[expose] def auShcrReach₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n nQ : ℕ)
    (_x₂ : Bytes × Bytes) (k : ℕ) (rem : Fin 2 → ℕ)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  k ≤ b.q_total ∧
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  ShcrFitsStInv S b n shcrBA (shcrLKey n) (authKindCounts b 0 - rem 0 + 1)
    (authKindCounts b 1 - rem 1) s ∧
  ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) s.1

/-! ## 4. Strengthened `(k, rem)`-indexed phase bundle `AuShcrStrongPhasesQ` -/

/-- Canonical `0 < w` witness for the `Auth.shcr` strong bundle. -/
theorem auShcr_hw0 {w : ℕ} (hw : 64 ≤ w) : 0 < w := by omega

/-- **Strengthened `(k, rem)`-indexed per-phase `PhaseOKG` bundle for `canonAuShcrR2`** at
`Ans := auShcrAns w hw0`, transducer wire parameter `n` and independent game-query bit-length cap
`nQ`. Unlike `Arm2PhaseFacts` it keeps the output-decoding equalities of `init`/`cd`/`done`/
`postFin`/`res`/`post` (needed by `#15` and by `auShcr_honestLeaves_at`), and drops the vacuous
`cAOut`-length guards. Projects to `AuShcrPhaseFactsAt` via `toPhaseFactsQ`. -/
structure AuShcrStrongPhasesQ (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n nQ : ℕ) where
  Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  Reach₁ : ℕ → (Fin 2 → ℕ) → (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  InvD : Bool → RAMSnapshot numRegs → (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  ReachD : Bool → (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  InvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs →
    (canonAuShcrR2 S b w (auShcr_hw0 hw)).π.denote →
    (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  ReachP : (Fin 2 → ℕ) → AuthQuery S → (canonAuShcrR2 S b w (auShcr_hw0 hw)).π.denote →
    (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  Inv₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  Reach₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) →
    (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote → Prop
  init :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ x, ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (authGame S)).cIn₁.encode x)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).init (.cons x .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : Unit × (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote) =>
          (shcrWire (authGame S)).cAIn.decodeOut p.1 = q.1 ∧
            Inv₁ b.q_total (authKindCounts b) p.2 q.2)
  reachInit :
    ∀ x, ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 hw)).init (.cons x .nil)),
        Reach₁ b.q_total (authKindCounts b) v.2
  cd :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.chDoneP T.tCD snap ((shcrWire (authGame S)).cAOut.encode c)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).chDone (.cons s (.cons c .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c' : Bytes) =>
          (shcrWire (authGame S)).cCh.decodeOut p.1 = c' ∧ InvD c p.2 s)
  reachCD :
    ∀ k rem s (c : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 hw)).chDone (.cons s (.cons c .nil))),
        ReachD c s
  done :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂ : Bytes × Bytes,
      ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.finishP T.tFin snap
        ((shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          (shcrWire (authGame S)).cOut.decodeOut p.1 = o)
  pre :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.handlePreP (stepFuel w T.tPre T.tPreK (shcrWire (authGame S)).game t) snap
        ((shcrWire (authGame S)).game.encQ t)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (PreRel (canonAuShcrR2 S b w (auShcr_hw0 hw)) t (shcrWire (authGame S)).game
          (shcrWire (authGame S)).cCh
          (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t))
  reachPre :
    ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        match v with
        | .inl (_, s') => Reach₁ k (Function.update rem kk (rem kk - 1)) s'
        | .inr (_, pv, s') => ReachP (Function.update rem kk (rem kk - 1)) t pv s'
  res :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.resumeP T.tRes snap ((shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).resume (.cons s (.cons pv (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : (authCodec S).R.denote × (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote) =>
          (shcrWire (authGame S)).game.decR t p.1 = (authCodec S).rdec t q.1 ∧
            Inv₂ x₂ b.q_total rem p.2 q.2)
  reachRes :
    ∀ rem t pv s, ReachP rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 hw)).resume
          (.cons s (.cons pv (.cons x₂ .nil)))),
        Reach₂ x₂ b.q_total rem v.2
  postFin :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.finishP T.tFin snap
        ((shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          (shcrWire (authGame S)).cOut.decodeOut p.1 = o)
  post :
    letI := (kiPrWS w (auShcr_hw0 hw)).domCodec
    letI := (kiPrWS w (auShcr_hw0 hw)).pairCodec
    let T := auShcrArm2T S b hw n
    ∀ x₂ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      Inv₂ x₂ (k + 1) rem snap s → Reach₂ x₂ (k + 1) rem s →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 hw))
        T.handlePostP (stepFuel w T.tPost T.tPostK (shcrWire (authGame S)).game t) snap
        ((shcrWire (authGame S)).game.encQ t)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : (authCodec S).R.denote × (canonAuShcrR2 S b w (auShcr_hw0 hw)).σ.denote) =>
          (shcrWire (authGame S)).game.decR t p.1 = (authCodec S).rdec t q.1 ∧
            Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2)
  reachPost :
    ∀ x₂ k rem s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      Reach₂ x₂ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 hw)) (auShcrAns w (auShcr_hw0 hw))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 hw)).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) v.2

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs
