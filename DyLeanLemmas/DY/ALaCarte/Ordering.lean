/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import DY.ALaCarte.Ordering
import all DY.ALaCarte.Ordering
import DyLeanLemmas.DY.ALaCarte.Basic

public section

theorem DY.ALaCarte.ContainerFor.compare_eq_same_id_empty
    {f : Type → Type} [DY.ALaCarte.FunctorSizeOf f] [DY.ALaCarte.Representable f]
    [inst : DY.ALaCarte.RepresentableOrd f]
    (x1 x2 : DY.ALaCarte.ContainerFor f)
    (hid : x1.val.id = x2.val.id)
    (has1 : x1.val.as = #[]) (has2 : x2.val.as = #[]) :
    Ord.compare x1 x2 =
      (inst.ctorDataOrd x2.val.id).compare (hid ▸ x1.val.data) x2.val.data := by
  rcases x1 with ⟨⟨id1, d1, as1⟩, hw1⟩
  rcases x2 with ⟨⟨id2, d2, as2⟩, hw2⟩
  dsimp only at hid has1 has2
  subst hid
  subst has1
  subst has2
  change @_root_.DY.ALaCarte.Container.compare _ _ inst.ctoridOrd inst.ctoridOrd_lawfulEq inst.ctorDataOrd
      ⟨{ id := id1, data := d1, as := #[] }, hw1⟩
      ⟨{ id := id1, data := d2, as := #[] }, hw2⟩ = _
  unfold _root_.DY.ALaCarte.Container.compare _root_.DY.ALaCarte.BareContainer.compare
  dsimp only
  have hself : (inst.ctoridOrd).compare id1 id1 = Ordering.eq :=
    (inst.ctoridOrd_lawfulEq).compare_self
  rw [hself]
  dsimp only
  rw [Array.compareLex_eq_compareLex_toList]
  simp only [List.compareLex, Ordering.then_eq]

theorem DY.ALaCarte.FunctorUnion.ctorDataOrd_eq
    {a : Type} [Ord a] [Std.LawfulEqOrd a] [Std.TransOrd a]
    (fs : a → Type → Type)
    [∀ id, DY.ALaCarte.FunctorSizeOf (fs id)]
    [∀ id, DY.ALaCarte.Representable (fs id)]
    [∀ id, DY.ALaCarte.RepresentableOrd (fs id)]
    (id : DY.ALaCarte.FunctorUnion.CtorId fs) :
    DY.ALaCarte.RepresentableOrd.ctorDataOrd (f := DY.ALaCarte.FunctorUnion fs) id =
      DY.ALaCarte.RepresentableOrd.ctorDataOrd (f := fs id.idHead) id.idTail := by
  rfl

theorem DY.ALaCarte.ContainerFor.compare_pack_union_empty
    {a : Type} [DecidableEq a] [Ord a] [Std.LawfulEqOrd a] [Std.TransOrd a]
    {fs : a → Type → Type}
    [∀ id, DY.ALaCarte.FunctorSizeOf (fs id)]
    [∀ id, DY.ALaCarte.Representable (fs id)]
    [∀ id, DY.ALaCarte.RepresentableOrd (fs id)]
    (idx : a)
    (x1 x2 : fs idx (DY.ALaCarte.ContainerFor (DY.ALaCarte.FunctorUnion fs)))
    (hid : (DY.ALaCarte.Representable.toRepr (f := fs idx) x1).id =
           (DY.ALaCarte.Representable.toRepr (f := fs idx) x2).id)
    (has1 : (DY.ALaCarte.Representable.toRepr (f := fs idx) x1).as.toArray = #[])
    (has2 : (DY.ALaCarte.Representable.toRepr (f := fs idx) x2).as.toArray = #[]) :
    Ord.compare
      (DY.ALaCarte.Container.pack (fs idx) (g := DY.ALaCarte.FunctorUnion fs) x1)
      (DY.ALaCarte.Container.pack (fs idx) (g := DY.ALaCarte.FunctorUnion fs) x2) =
      (DY.ALaCarte.RepresentableOrd.ctorDataOrd (f := fs idx)
        (DY.ALaCarte.Representable.toRepr (f := fs idx) x2).id).compare
        (hid ▸ (DY.ALaCarte.Representable.toRepr (f := fs idx) x1).data)
        (DY.ALaCarte.Representable.toRepr (f := fs idx) x2).data := by
  have hv : ∀ (x : fs idx (DY.ALaCarte.ContainerFor (DY.ALaCarte.FunctorUnion fs))),
      (DY.ALaCarte.Representable.toRepr (f := fs idx) x).as.toArray = #[] →
      (DY.ALaCarte.Container.pack (fs idx) (g := DY.ALaCarte.FunctorUnion fs) x).val =
        { id := { idHead := idx, idTail := (DY.ALaCarte.Representable.toRepr (f := fs idx) x).id },
          data := (DY.ALaCarte.Representable.toRepr (f := fs idx) x).data,
          as := #[] } := by
    intro x hx
    rw [DY.ALaCarte.Container.pack_val,
      DY.ALaCarte.SubFunctorTC.inj_step (f := fs idx) (g := DY.ALaCarte.FunctorUnion fs) (h := DY.ALaCarte.FunctorUnion fs),
      DY.ALaCarte.SubFunctorTC.inj_refl, DY.ALaCarte.FunctorUnion.inj_eq,
      DY.ALaCarte.FunctorUnion.toRepr_eq]
    dsimp only
    rw [hx]
    simp only [Array.unattach_empty]
  have hval_eq : ∀ (p1 p2 : DY.ALaCarte.ContainerFor (DY.ALaCarte.FunctorUnion fs))
      (id1 id2 : DY.ALaCarte.Representable.CtorId (fs idx))
      (d1 : (DY.ALaCarte.Representable.ctors (f := fs idx) id1).Data)
      (d2 : (DY.ALaCarte.Representable.ctors (f := fs idx) id2).Data)
      (hp1 : p1.val = { id := { idHead := idx, idTail := id1 }, data := d1, as := #[] })
      (hp2 : p2.val = { id := { idHead := idx, idTail := id2 }, data := d2, as := #[] })
      (hi : id1 = id2),
      Ord.compare p1 p2 =
        (DY.ALaCarte.RepresentableOrd.ctorDataOrd (f := fs idx) id2).compare (hi ▸ d1) d2 := by
    intro ⟨v1, w1⟩ ⟨v2, w2⟩ id1 id2 d1 d2 hp1 hp2 hi
    dsimp only at hp1 hp2
    subst hp1
    subst hp2
    subst hi
    exact DY.ALaCarte.ContainerFor.compare_eq_same_id_empty ⟨_, w1⟩ ⟨_, w2⟩ rfl rfl rfl
  exact hval_eq _ _ _ _ _ _ (hv x1 has1) (hv x2 has2) hid

end
