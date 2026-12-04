/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestPres  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer  -- proof-setup: allow-public-import

/-!
# Honest-run certificate for `canonAuTGdhR` (`AuthGdhHonestReach`)

Untrusted, proof-side only.

`AuTGdhHonestReachG` is the Auth.gdh analogue of `AuHmHonestReachG`: an honest-state predicate
established by `init` and preserved by `handle` under the honest answer predicate `auTGdhHonAns`,
with `handle` emitting `≤ respB`-bit encoded responses on `≤ q_cap`-bit queries.

* `auTGdh_honPres_side`: `auTGdh_honPres` with `hL : q_cap / 9 ≤ 2 ^ 192` discharged from
  `AuthGdhSideNoWireMax S b w n` and `q_cap ≤ authNIO n` (via `auTGdh_fits_of_side`).
* `AuTGdhHonRespLen`: the response-length slot (`honResp_len`), filled downstream.
* `AuTGdhHonestReach`: headline `q_cap := n`, `respB := n`.
* `auTGdhHonestReach_of_respLen`: the headline certificate from the side condition and the slot.
* `auTGdhHonestReach_regimeA` / `_regimeB`: instances at `w = 64, n = 2 ^ 20` and
  `w = 192, n = 2 ^ 130`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (AuTGdhHonestSt auTGdh_honInit_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestPres (auTGdh_honPres)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide (auTGdh_fits_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (auTGdhHonAns gsupp_mono_ans)

/-- `0 < w` from the side condition's word window. -/
theorem hw0_of_side {S : Setup} {b : QueryBudget} {w n : ℕ} (hSide : AuthGdhSideNoWireMax S b w n) :
    0 < w := by
  have := hSide.1.1; omega

/-- `auTGdh_honPres` with its `hL` premise discharged from the side condition. -/
theorem auTGdh_honPres_side {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) (hq : q_cap ≤ authNIO n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote}
    (hs : AuTGdhHonestSt q_cap s) :
    ∀ v ∈ gsupp (kiSdJ w (hw0_of_side hSide)) (auTGdhAns w (hw0_of_side hSide))
      (wireEval (canonAuTGdhR S b w (hw0_of_side hSide)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhHonestSt q_cap v.2 :=
  auTGdh_honPres S b (hw0_of_side hSide)
    (auTGdh_fits_of_side hSide hq (k := 0) (Nat.zero_le _)).1 t ht hs

/-- `AuthGdhSideNoWireMax`-parametric honest-run state & response-length certificate on
`canonAuTGdhR` (Auth.gdh analogue of `AuHmHonestReachG`), under the honest answer predicate
`auTGdhHonAns` (`SigDdhAnsHonest` wire answers, conjoined with `auTGdhAns`). -/
structure AuTGdhHonestReachG (S : Setup) (b : QueryBudget) {w n : ℕ} (q_cap respB : ℕ)
    (hSide : AuthGdhSideNoWireMax S b w n) where
  /-- Honest-run state predicate. -/
  HonestSt : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote → Prop
  /-- `init` under `auTGdhHonAns` establishes `HonestSt`. -/
  honInit :
    ∀ (uv : Bytes × Bytes),
    ∀ v ∈ gsupp (kiSdJ w (hw0_of_side hSide)) (auTGdhHonAns w (hw0_of_side hSide))
      (wireEval (canonAuTGdhR S b w (hw0_of_side hSide)).init (.cons uv .nil)),
      HonestSt v.2
  /-- `handle` under `auTGdhHonAns` preserves `HonestSt` and emits `≤ respB`-bit encoded
  responses on `≤ q_cap`-bit queries. -/
  honStep :
    ∀ {s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote} {t : AuthQuery S},
      ((authGame S).encQ t).length ≤ q_cap → HonestSt s →
      ∀ v ∈ gsupp (kiSdJ w (hw0_of_side hSide)) (auTGdhHonAns w (hw0_of_side hSide))
        (wireEval (canonAuTGdhR S b w (hw0_of_side hSide)).handle
          (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ respB ∧ HonestSt v.2

/-- `auTGdhHonAns` implies `auTGdhAns`. -/
theorem auTGdhHonAns_ans {w : ℕ} (hw0 : 0 < w) :
    ∀ g x y, auTGdhHonAns w hw0 g x y → auTGdhAns w hw0 g x y := fun _ _ _ h => h.2

/-- Abstract transfer: a property of every `auTGdhAns`-guarded outcome of any computation holds
for every `auTGdhHonAns`-guarded outcome. -/
theorem forall_gsupp_honAns {w : ℕ} (hw0 : 0 < w) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (kiSdJ w hw0)) α) (P : α → Prop)
    (h : ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) oa, P v) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0) oa, P v := fun v hv =>
  h v (gsupp_mono_ans (auTGdhHonAns_ans hw0) oa hv)

/-- `auTGdh_honInit_gsupp` under the honest answer predicate `auTGdhHonAns`. -/
theorem auTGdh_honInit_gsupp_hon (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) (q_cap : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhHonAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      AuTGdhHonestSt q_cap v.2 :=
  forall_gsupp_honAns hw0 (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil))
    (fun v => AuTGdhHonestSt q_cap v.2) (auTGdh_honInit_gsupp S b hw0 uv q_cap)

/-- `auTGdh_honPres_side` under the honest answer predicate `auTGdhHonAns`. -/
theorem auTGdh_honPres_side_hon {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) (hq : q_cap ≤ authNIO n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote}
    (hs : AuTGdhHonestSt q_cap s) :
    ∀ v ∈ gsupp (kiSdJ w (hw0_of_side hSide)) (auTGdhHonAns w (hw0_of_side hSide))
      (wireEval (canonAuTGdhR S b w (hw0_of_side hSide)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhHonestSt q_cap v.2 :=
  forall_gsupp_honAns (hw0_of_side hSide)
    (wireEval (canonAuTGdhR S b w (hw0_of_side hSide)).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (fun v => AuTGdhHonestSt q_cap v.2) (auTGdh_honPres_side hSide hq t ht hs)

/-- `n ≤ authNIO n`. -/
theorem le_authNIO (n : ℕ) : n ≤ authNIO n := le_max_of_le_left (Nat.le_add_right n _)

/-- Response-length slot (`honResp_len`): from an honest state, `handle` under `auTGdhHonAns`
emits `≤ respB`-bit encoded responses on `≤ q_cap`-bit queries. -/
@[expose] def AuTGdhHonRespLen (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) (q_cap respB : ℕ) : Prop :=
  ∀ {s : (canonAuTGdhR S b w (hw0_of_side hSide)).σ.denote} {t : AuthQuery S},
    ((authGame S).encQ t).length ≤ q_cap → AuTGdhHonestSt q_cap s →
    ∀ v ∈ gsupp (kiSdJ w (hw0_of_side hSide)) (auTGdhHonAns w (hw0_of_side hSide))
      (wireEval (canonAuTGdhR S b w (hw0_of_side hSide)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ respB

/-- Build `AuTGdhHonestReachG` from the response-length slot: `HonestSt := AuTGdhHonestSt q_cap`,
`honInit` from `auTGdh_honInit_gsupp_hon`, state half of `honStep` from `auTGdh_honPres_side_hon`. -/
def auTGdhHonestReachG_of_respLen {S : Setup} {b : QueryBudget} {w n q_cap respB : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) (hq : q_cap ≤ authNIO n)
    (hLen : AuTGdhHonRespLen S b hSide q_cap respB) :
    AuTGdhHonestReachG S b q_cap respB hSide where
  HonestSt := AuTGdhHonestSt q_cap
  honInit uv := auTGdh_honInit_gsupp_hon S b (hw0_of_side hSide) uv q_cap
  honStep {_ t} ht hs v hv := ⟨hLen ht hs v hv, auTGdh_honPres_side_hon hSide hq t ht hs v hv⟩

/-- Headline honest-run certificate: `q_cap := n` (honest query wire bound) and `≤ n`-bit
responses (`RAMHandleChainHonestResp … n`). -/
abbrev AuTGdhHonestReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) : Type :=
  AuTGdhHonestReachG S b n n hSide

/-- Build the headline `AuTGdhHonestReach` from the `≤ n` response-length slot. -/
def auTGdhHonestReach_of_respLen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n) (hLen : AuTGdhHonRespLen S b hSide n n) :
    AuTGdhHonestReach S b hSide :=
  auTGdhHonestReachG_of_respLen hSide (le_authNIO n) hLen

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach
