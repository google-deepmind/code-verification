/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (`atomicSmRT` in exported `KindAnsSemSm`)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch

/-!
# Splitting `KindReach` into a shape part and a semantic part (`HaltedKindReachSplit`, ADV #66 Track B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Sig Ty atomicSig)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach kindUniformShp
  kindSessHShp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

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
   ((k, small _), (((k, small _), (k, small _)),
     ((k, instEntryShp), ((k, small _), (kindUniformShp 500 (2 ^ 17) 0 0 _, ((), ())))))))

@[expose] def kindReachShp (S : Setup) (ℓ nIO k : ℕ) {Pt : Type} :
    Shp (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) :=
  (kindDrvShpK S ℓ nIO k, (k, kindSessHShp ℓ k))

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

theorem sat_list_min_iff {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool) (t : Ty S₀)
    (a k : ℕ) (sh : Shp t) (l : List t.denote) :
    Sat enc (.list t) (min a k, sh) l ↔ Sat enc (.list t) (k, sh) l ∧ l.length ≤ a := by
  simp only [Sat, le_min_iff]
  exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩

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
  · rintro ⟨⟨⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, ⟨hSl, hS⟩⟩, hm, hgs, ⟨hIn, hMn, hSn⟩, htr⟩
    exact ⟨hm, ⟨hA, hE, hF, ⟨le_min_iff.2 ⟨hIn, hIl⟩, hI⟩, ⟨le_min_iff.2 ⟨hMn, hMl⟩, hM⟩, hK⟩,
      hgs, ⟨le_min_iff.2 ⟨hSn, hSl⟩, hS⟩, htr⟩

@[expose] def KindAnsSemSm (ℓ : ℕ) {Pt : Type} (qTot m : ℕ) (a : (atomicSmRT ℓ Pt).denote) :
    Prop :=
  (∀ t i mm, a.2.1 = some (.inr (t, (i, mm))) → t ≤ qTot + 1 ∧ i ≤ 2 ^ 32) ∧
    (∀ g, a.2.2 = some g → GhostSnapWFW (qTot - m) g)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
