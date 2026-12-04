/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (`atomicSmRT` in exported `KindAnsSemSm` / `ansShpSm`)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Splitting `KindReach` into a shape part and a semantic part (`HaltedKindReachSplit`, ADV #66 Track B)

Untrusted, proofs only (`Computational/Proofs/`). These are the shared definitions for the generic
KindOK route:

* `kindReachShp S ℓ nIO k` is the shape part of `KindReach`: every list length is capped at `k`
  (with no `min`).
* `KindReachSem S ℓ b qStart qTot m s` is the semantic part: `m ≤ qTot`, the ghost
  well-formedness of clause 3, the `nInst + 1` clamp on the `insts` / `instMeta` / tracker list
  lengths, and the clause-5 tracker byte caps.
* `kindReach_iff : KindReach m s ↔ Sat (kindReachShp (qTot - m)) s ∧ KindReachSem m s`.
* `KindAnsSemSm` / `ansShpSm` / `ansShpFs`: semantic part and literal shapes of the `sm` / `fs`
  arm answers.

(`KSupp` and its combinators live in `HaltedKindKSupp`.)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Sig Ty atomicSig)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach kindUniformShp
  kindDrvShp kindSessHShp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## Shape / semantic split of `KindReach` -/

section Split

/-- `kindDrvShp` with the `insts` / `instMeta` list caps at `k` (no `min nInst`). -/
@[expose] def kindDrvShpK (S : Setup) (ℓ nIO k : ℕ) {Pt : Type} : Shp (drvTy S ℓ Pt) :=
  let small := fun (t : Ty (atomicSig ℓ Pt)) => kindUniformShp 500 (2 ^ 17) k (2 ^ 32) t
  let sendEntryShp : Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)) :=
    (small _, (kindUniformShp (nIO + 500) (nIO + 2 ^ 17) k (2 ^ 32) _, small _))
  let gsShp : Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)) :=
    kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _
  let instEntryShp : Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy
      (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)) :=
    (small _, (small _, (small _, (small _, (small _, gsShp)))))
  (((k, small _), ((k, small _), ((k, small _), (k, sendEntryShp)))),
   ((k, small _),
    (((k, small _), (k, small _)),
     ((k, instEntryShp),
      ((k, small _),
       (kindUniformShp 500 (2 ^ 17) 0 0 _,
        ((), ())))))))

/-- **Shape part** of `KindReach` at `k = qTot - m` steps: every list length is capped at `k`. -/
@[expose] def kindReachShp (S : Setup) (ℓ nIO k : ℕ) {Pt : Type} :
    Shp (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) :=
  (kindDrvShpK S ℓ nIO k, (k, kindSessHShp ℓ k))

/-- **Semantic part** of `KindReach` (`k := qTot - m`,
`nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)`):
1. `m ≤ qTot`;
2. (clause 3) every active session `gs` in `insts` satisfies `GhostSnapWFW k` on both parties;
3. the `appendL (nInst + 1)` clamp: `insts`, `instMeta` and the tracker list have length
   `≤ nInst + 1`;
4. (clause 5) every tracker has raw `V1State` bytes `≤ 2 ^ 17` on both parties and honest-wire
   byte lengths `≤ 2 * ℓ + 130000`. -/
@[expose] def KindReachSem (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  let k := qTot - m
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2) ∧
    (s.1.2.2.2.1.length ≤ nInst + 1 ∧ s.1.2.2.2.2.1.length ≤ nInst + 1 ∧
      s.2.length ≤ nInst + 1) ∧
    (∀ sh ∈ s.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000)

/-- A `min a k` list cap splits into the plain cap `k` plus the length bound `≤ a`. -/
theorem sat_list_min_iff {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool) (t : Ty S₀)
    (a k : ℕ) (sh : Shp t) (l : List t.denote) :
    Sat enc (.list t) (min a k, sh) l ↔ Sat enc (.list t) (k, sh) l ∧ l.length ≤ a := by
  simp only [Sat, le_min_iff]
  exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩

/-- **Split of `KindReach`** into its shape part (`kindReachShp`, list caps `k = qTot - m`) and
its semantic part (`KindReachSem`). -/
theorem kindReach_iff (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) :
    KindReach S ℓ nIO b qStart qTot m s ↔
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) s ∧
        KindReachSem S ℓ b qStart qTot m s := by
  constructor
  · rintro ⟨hm, ⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, hgs, ⟨hSl, hS⟩, htr⟩
    exact ⟨⟨⟨hA, hE, hF, ⟨(le_min_iff.1 hIl).2, hI⟩, ⟨(le_min_iff.1 hMl).2, hM⟩, hK⟩,
        ⟨(le_min_iff.1 hSl).2, hS⟩⟩,
      hm, hgs, ⟨(le_min_iff.1 hIl).1, (le_min_iff.1 hMl).1, (le_min_iff.1 hSl).1⟩, htr⟩
  · rintro ⟨⟨⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, ⟨hSl, hS⟩⟩,
      hm, hgs, ⟨hIn, hMn, hSn⟩, htr⟩
    exact ⟨hm, ⟨hA, hE, hF, ⟨le_min_iff.2 ⟨hIn, hIl⟩, hI⟩, ⟨le_min_iff.2 ⟨hMn, hMl⟩, hM⟩, hK⟩,
      hgs, ⟨le_min_iff.2 ⟨hSn, hSl⟩, hS⟩, htr⟩

end Split

/-! ## Answer shapes and answer semantics for the `sm` / `fs` arms -/

section Ans

/-- **Semantic part** of the `sm` answer `a = (wire?, (recv?, ghost?))`: an accepted receive
result has counter `t ≤ qTot + 1` and index `i ≤ 2 ^ 32`, and a returned ghost state is
`GhostSnapWFW (qTot - m)`. -/
@[expose] def KindAnsSemSm (ℓ : ℕ) {Pt : Type} (qTot m : ℕ) (a : (atomicSmRT ℓ Pt).denote) :
    Prop :=
  (∀ t i mm, a.2.1 = some (.inr (t, (i, mm))) → t ≤ qTot + 1 ∧ i ≤ 2 ^ 32) ∧
    (∀ g, a.2.2 = some g → GhostSnapWFW (qTot - m) g)

/-- **Literal shape** of the `sm` answer: the wire slot is `B 32` with `≤ 2ℓ + 2^21` bytes
(`9 · (2ℓ + 2^21) + 1` bits), and the receive-result / ghost slots have loose closed-form caps. -/
@[expose] def ansShpSm (ℓ k : ℕ) {Pt : Type} : Shp (atomicSmRT ℓ Pt) :=
  ((2 * ℓ + 2 ^ 21, 9 * (2 * ℓ + 2 ^ 21) + 1),
   (((), (k + 2 ^ 32, (k + 2 ^ 32, (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25)))),
    (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25)))

/-- **Literal shape** of the `fs` answer (`Option ℕ` index): `natCap = 2 ^ 32 + k`. -/
@[expose] def ansShpFs (ℓ k : ℕ) {Pt : Type} : Shp (Ty.opt (S := atomicSig ℓ Pt) .nat) :=
  2 ^ 32 + k

theorem sat_ansShpSm_wire {ℓ k : ℕ} {Pt : Type} [BitCodec Pt] {a : (atomicSmRT ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (ansShpSm ℓ k) a) : ∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21 := by
  rcases a with ⟨_ | c', rest⟩
  · intro c hc; cases hc
  · intro c hc
    cases hc
    have h2 : (aEnc ℓ Pt (.bytes 32) c').length ≤ 9 * (2 * ℓ + 2 ^ 21) + 1 := h.1.2
    rw [aEnc_bytes_length] at h2
    omega

theorem sat_ansShpFs_idx {ℓ k : ℕ} {Pt : Type} [BitCodec Pt] {a : Option ℕ}
    (h : Sat (aEnc ℓ Pt) (Ty.opt .nat) (ansShpFs ℓ k (Pt := Pt)) a) :
    ∀ idx, a = some idx → idx ≤ 2 ^ 32 + k := by
  rcases a with _ | n
  · intro idx hc; cases hc
  · intro idx hc
    cases hc
    exact h

end Ans

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
