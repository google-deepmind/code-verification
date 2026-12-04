/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonNoDh  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX  -- proof-setup: allow-public-import

/-!
# Closed `Auth.gdh` (`#5`) `D` (`AuthGdhClosedD`)

Untrusted, proof-side only. Builds the headline `AuTGdhDynReach S b hs` with every field
discharged from existing per-field lemmas, `costXStep` reduced (via `auTGdh_costXStep_of_xStep`) to
the single named `handle` `exactX` bound `AuTGdhXStepN`, and instantiates the `#5` closers
`AuthGdhCHT` / `AuthGdhQCT` / `AuthGdhExecOKT` with GDH-INIT's premise-free honest certificate
`auTGdhHonestReachN`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (unboundedAuthSide_toNoWireMax)

open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuTGdhDynReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit (auTGdh_xInit_unbounded
  gdhInHonest_cIn_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid (auTGdh_costXStep_of_xStep)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD

/-! ## `D`: the headline `AuTGdhDynReach` with every field but the `handle` `exactX` bound -/

/-- Remaining named hypothesis: the per-kind `exactX` bound on `handle` at every `AuTGdhReach2 n`
state that also satisfies the reachable canonical-position invariant `AuTGdhPosCanon32` (the `hX`
premise of `AuthGdhSimMid.auTGdh_costXStep_of_xStep`, which yields `costXStep`). `auTGdhDynReachN`
conjoins `AuTGdhPosCanon32` into its `Reach2` field, so this extra premise is discharged internally
(`auTGdh_posCanon32_init` / `auTGdh_posCanon32_step_raw`) and never exported upward. -/
@[expose] def AuTGdhXStepN (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : Prop :=
  let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  ∀ (_hw64 : 64 ≤ w) {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : AuthQuery S},
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n →
    AuthGdhReach2.AuTGdhReach2 S b n c0 c1 s →
    AutoPqAuthGdhDX.AuTGdhPosCanon32 s →
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOff +
            160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))

/-- Drops the `k = 0` step term from the `auTGdh_fits_of_side` level bound (abstract in `N`, `D`, so
no unfolding of the concrete program caps). -/
theorem fits_drop_zero_step {w N D : ℕ} (h : Fits w (N + 0 * D + D + 1)) : Fits w (N + D + 1) := by
  rw [Nat.zero_mul, Nat.add_zero] at h
  exact h

set_option linter.style.haveILetI false in
/-- **Headline `D`** (`AuTGdhDynReach S b hs`): every field discharged; `costXStep` from `hX`. -/
def auTGdhDynReachN {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (hX : AuTGdhXStepN S b hs) : AuTGdhDynReach S b hs :=
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw0 : 0 < w := hw0_of_side hSide
  have hF := fun {k : ℕ} (hk : k ≤ authKindCounts b 0 + authKindCounts b 1) =>
    AuthGdhFitsSide.auTGdh_fits_of_side (q_cap := n) hSide (AuthGdhHonestReach.le_authNIO n) hk
  have hL : n / 9 ≤ 2 ^ 192 := (hF (k := 0) (Nat.zero_le _)).1
  have hq17 : n / 9 ≤ 2 ^ 17 := AutoPqAuthGdhDX.hq17_of_le_ramWireMax hs.2.2.1
  { Reach2 := fun c0 c1 s =>
      AuthGdhReach2.AuTGdhReach2 S b n c0 c1 s ∧ AutoPqAuthGdhDX.AuTGdhPosCanon32 s
    reachInit := fun x _ =>
      AuthGdhReach2.forall_and_of (AuthGdhReach2.auTGdhReach2_init S b (q_cap := n) hw0 x)
        (AutoPqAuthGdhDX.auTGdh_posCanon32_init S b hw0 x)
    reachStep0 := fun {c0 _ _ t} hc0 _ hsum _ ht hR =>
      AuthGdhReach2.forall_and_of (AuthGdhReach2.auTGdhReach2_step0 S b hw0 hL t ht hR.1)
        (AutoPqAuthGdhDX.auTGdh_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 t ht
          (by omega) (fun _ => by omega))
    reachStep1 := fun {_ _ _ t} _ _ hsum hk ht hR =>
      AuthGdhReach2.forall_and_of (AuthGdhReach2.auTGdhReach2_step1 S b hw0 hL t ht hR.1)
        (AutoPqAuthGdhDX.auTGdh_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 t ht
          (by omega) (fun h0 => absurd h0 hk))
    fitsInit := fun x hx => by
      have h0 := hF (k := 0) (Nat.zero_le _)
      have hNF : Fits w (AuthGdhDynXArms.auTGdhN0 S b n + AuthGdhDynXArms.auTGdhD S b + 1) :=
        fits_drop_zero_step h0.2.2.2
      exact AuthGdhInitSplit.auTGdh_fitsInit_of (q_cap := n)
        (N := AuthGdhDynXArms.auTGdhN0 S b n) S b hw0 hL x hx (Nat.le_refl _) h0.2.1 h0.2.2.1 hNF
    fitsStep := fun {c0 c1 _ t} hc0 hc1 _ _ _ ht hR => by
      have h := hF (k := c0 + c1) (by omega)
      exact AuthGdhDynXStep.auTGdh_fitsStep_of S b hw0 hL t ht (Nat.le_add_right _ _) hR.1.1
        h.2.1 h.2.2.1 h.2.2.2
    fitsFin := fun {c0 c1 _} bv hc0 hc1 _ hR => by
      have h := hF (k := c0 + c1) (by omega)
      exact AuthGdhDynXStep.auTGdh_fitsFin_of S b hw0 hL bv (Nat.le_add_right _ _) hR.1.1
        h.2.1 h.2.2.1 h.2.2.2
    xInit := fun _ x hx =>
      AuthGdhSimMid.auTGdh_xInit_unbounded hs x (gdhInHonest_cIn_len_le hs.2.1 hx)
    costXStep := fun hw64 {_ _ s t} hc0 hc1 hsum hk0 hk1 ht hR =>
      auTGdh_costXStep_of_xStep S b hw0 s t (hX hw64 hc0 hc1 hsum hk0 hk1 ht hR.1 hR.2)
    xFin := fun hw64 {_ _ s} bv _ _ _ hR =>
      AutoPqAuthGdhDX.auTGdh_costXFin_of_stOK S b n hw64 hs.1.2 hw0 s bv hR.2
    respStep := fun {_ _ s t} _ _ _ _ _ ht hR =>
      AuthGdhReach2.auTGdhReach2_resp S b hw0 hL t ht hR.1
        (AuthGdhHonNoDh.auTGdh_handle_noDh S b hw0 s _)
    qShortStepOn := fun {_ _ _ t} _ _ _ _ ht hR =>
      AuthGdhDynXStep.auTGdh_qShortStep S b hw0 hq17 t ht (Nat.le_add_right _ _) hR.1.1
    qShortStepOn_shortDom := fun {_ _ _ t} _ _ _ _ ht hR =>
      AuthGdhDynXShort.auTGdh_qShortStep_shortDom S b hw0 hq17 t ht (Nat.le_add_right _ _) hR.1.1 }

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD
