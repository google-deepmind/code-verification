/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTightInit  -- proof-setup: allow-public-import

/-!
# 2-kind reachable-state predicate for `canonAuTGdhR` (`AuthGdhReach2`)

Untrusted, proof-side only.

`AuTGdhReach2 S b q_cap c0 c1 s := AuTGdhStOKAt S b q_cap (c0 + c1) s ∧ AuTGdhTightSt S b q_cap s`,
the intended `AuTGdhDynReachG.Reach2`. This file proves the `reachStep0` / `reachStep1` / `respStep`
field bodies against it; `hL : q_cap / 9 ≤ 2 ^ 192` and `NoDhSecretsAuth` stay premises to be
discharged at the `AuTGdhDynReachG` construction site.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2

open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (ValLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuTGdhStOK AuTGdhStOKAt auTGdhAns
  auTGdhN0 auTGdhD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep (auTGdh_stStep)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep (auGdhTightStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound (auTGdh_tightHdl auTGdh_respStep_of)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

/-- Tight state shape at wire level `q_cap / 9`. -/
@[expose] def AuTGdhTightSt (q_cap : ℕ) (s : a1g2ShadowStTy.denote) : Prop :=
  ValLev 0 0 0 (q_cap / 9) a1g2ShadowStTy auGdhTightStShp s

/-- Intended `AuTGdhDynReachG.Reach2`. -/
@[expose] def AuTGdhReach2 (S : Setup) (b : QueryBudget) (q_cap c0 c1 : ℕ)
    (s : (a1g2KindProgH S b).σ.denote) : Prop :=
  AuTGdhStOKAt S b q_cap (c0 + c1) s ∧ AuTGdhTightSt q_cap s

/-- One `handle` step from `AuTGdhStOKAt k ∧ tight` to `AuTGdhStOKAt (k + 1) ∧ tight`. -/
theorem auTGdhReach_step (S : Setup) (b : QueryBudget) {w q_cap k : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote}
    (hs : AuTGdhStOKAt S b q_cap k s) (hT : AuTGdhTightSt q_cap s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhStOKAt S b q_cap (k + 1) v.2 ∧ AuTGdhTightSt q_cap v.2 := by
  intro v hv
  have hN0 : auTGdhN0 S b q_cap ≤ auTGdhN0 S b q_cap + k * auTGdhD S b := Nat.le_add_right _ _
  refine ⟨?_, (auTGdh_tightHdl S b hw0 hL t ht hN0 hs hT v hv).2⟩
  have H := auTGdh_stStep S b hw0 hL t ht hN0 hs v hv
  unfold AuTGdhStOKAt
  rwa [Nat.succ_mul, ← Nat.add_assoc]

/-- `reachStep0` body. -/
theorem auTGdhReach2_step0 (S : Setup) (b : QueryBudget) {w q_cap c0 c1 : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote} (hR : AuTGdhReach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhReach2 S b q_cap (c0 + 1) c1 v.2 := by
  intro v hv
  have H := auTGdhReach_step S b hw0 hL t ht hR.1 hR.2 v hv
  refine ⟨?_, H.2⟩
  rw [show c0 + 1 + c1 = c0 + c1 + 1 by omega]
  exact H.1

/-- `reachStep1` body. -/
theorem auTGdhReach2_step1 (S : Setup) (b : QueryBudget) {w q_cap c0 c1 : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote} (hR : AuTGdhReach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhReach2 S b q_cap c0 (c1 + 1) v.2 :=
  auTGdhReach_step S b hw0 hL t ht hR.1 hR.2

/-- `respStep` body. -/
theorem auTGdhReach2_resp (S : Setup) (b : QueryBudget) {w q_cap c0 c1 n : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote} (hR : AuTGdhReach2 S b q_cap c0 c1 s)
    (hno : ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (_root_.MainSecurity.BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000 :=
  auTGdh_respStep_of S b hw0 hL t ht (Nat.le_add_right _ _) hR.1 hR.2 hno

/-- `AuTGdhStOKAt 0` at init. -/
theorem auTGdhReach2_initSt (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      AuTGdhStOKAt S b q_cap (0 + 0) v.2 := by
  intro v hv
  have hS := AuthGdhInitSplit.auTGdh_stInit S b hw0 (q_cap := q_cap) uv v hv
  show AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap + (0 + 0) * auTGdhD S b) v.2
  rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  exact hS

/-- Tight state at init. -/
theorem auTGdhReach2_initT (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      AuTGdhTightSt q_cap v.2 := fun v hv =>
  AuthGdhTightInit.auTGdh_tightInit S b hw0 uv (q_cap / 9) v hv

/-- Pointwise conjunction of two `∀ v, M v → _` facts; applying it with `M`, `P`, `Q` inferred from
the two init lemmas avoids re-checking `v.2` against the unfolded `AuTGdhReach2` (no init re-reduction). -/
theorem forall_and_of {α : Sort _} {M P Q : α → Prop} (hP : ∀ v, M v → P v)
    (hQ : ∀ v, M v → Q v) : ∀ v, M v → P v ∧ Q v := fun v hv => ⟨hP v hv, hQ v hv⟩

/-- `reachInit` body: the init lands in `AuTGdhReach2 0 0` (no extra premises). -/
theorem auTGdhReach2_init (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      AuTGdhReach2 S b q_cap 0 0 v.2 :=
  forall_and_of (auTGdhReach2_initSt S b (q_cap := q_cap) hw0 uv)
    (auTGdhReach2_initT S b (q_cap := q_cap) hw0 uv)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
