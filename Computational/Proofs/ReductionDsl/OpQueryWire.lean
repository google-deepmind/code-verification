/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryRest

/-!
# Wire bijections for op-as-query interfaces

Untrusted. `WireBij W J` says that the compile wire of an interface `J` over `unifSpec + W`
(queries `Σ g : J.Tag, (J.dom g).denote`, answers `(J.cod g).denote`) is in bijection with `W`:
* `toQ` renames queries, with `J.enc g x = .inr (toQ g x)`;
* `ofQ` is its two-sided inverse;
* `ansBack` decodes answers (it is `J.dec g x`, up to `HEq`), and `ansFwd` is its two-sided inverse.

`WireBij.bridge` is the per-query compatibility of `wireBridge J` with the trusted
`unifSpec + W` bridge.

`PrimBij` is the analogous data for the primitive part of
`J = addRest (withOpQ I (TEmbed.mid P W) tbl stbl) Rt`: tabled ops, tabled samplers and rest
tags onto `P`. `WireBij.lift` combines a `PrimBij` with a `WireBij W I` into
`WireBij (P + W) J`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQuery

open OracleSpec OracleComp
open _root_.ReductionDsl

variable {S : Sig}

/-! ## Wire bijections -/

/-- The compile wire of `J` is in bijection with `W`, compatibly with `J.enc`/`J.dec`. -/
structure WireBij {ιW : Type} (W : OracleSpec ιW) (J : Iface S (unifSpec + W)) where
  toQ : (g : J.Tag) → (J.dom g).denote → ιW
  enc_eq : ∀ g x, J.enc g x = .inr (toQ g x)
  ofQ : ιW → Σ g : J.Tag, (J.dom g).denote
  ofQ_toQ : ∀ g x, ofQ (toQ g x) = ⟨g, x⟩
  toQ_ofQ : ∀ q, toQ (ofQ q).1 (ofQ q).2 = q
  ansBack : (g : J.Tag) → (x : (J.dom g).denote) → W (toQ g x) → (J.cod g).denote
  dec_heq : ∀ g x, HEq (J.dec g x) (ansBack g x)
  ansFwd : (g : J.Tag) → (x : (J.dom g).denote) → (J.cod g).denote → W (toQ g x)
  back_fwd : ∀ g x b, ansBack g x (ansFwd g x b) = b
  fwd_back : ∀ g x a, ansFwd g x (ansBack g x a) = a

theorem map_liftM_query_heq {ι : Type} {T : OracleSpec ι} {i j : ι} (h : i = j) {β : Type}
    (f : T i → β) (f' : T j → β) (hf : HEq f f') :
    f <$> (liftM (T.query i) : OracleComp T _) = f' <$> (liftM (T.query j) : OracleComp T _) := by
  subst h
  cases hf
  rfl

variable {ιW : Type} {W : OracleSpec ιW}

/-- `wireBridge J` and the trusted `unifSpec + W` bridge agree on each wire query. -/
theorem WireBij.bridge {J : Iface S (unifSpec + W)} (B : WireBij W J) (g : J.Tag)
    (x : (J.dom g).denote) :
    J.dec g x <$> (liftM ((unifSpec + W).query (J.enc g x)) : OracleComp (unifSpec + W) _) =
      B.ansBack g x <$>
        (liftM ((unifSpec + W).query (.inr (B.toQ g x))) : OracleComp (unifSpec + W) _) :=
  map_liftM_query_heq (B.enc_eq g x) _ _ (B.dec_heq g x)

/-! ## The standard embeddings -/

variable {ιP : Type}

/-- `unifSpec + W` inside `unifSpec + (P + W)`: coins stay coins and `W` is the right summand. -/
@[expose] def TEmbed.mid (P : OracleSpec ιP) (W : OracleSpec ιW) :
    TEmbed (unifSpec + W) (unifSpec + (P + W)) where
  emb := fun i => match i with
    | .inl u => .inl u
    | .inr w => .inr (.inr w)
  cast := fun i => match i with
    | .inl _ => id
    | .inr _ => id

/-- `P` inside `unifSpec + (P + W)` as the middle summand. -/
@[expose] def TEmbed.primL (P : OracleSpec ιP) (W : OracleSpec ιW) :
    TEmbed P (unifSpec + (P + W)) where
  emb := fun q => .inr (.inl q)
  cast := fun _ a => a

variable {P : OracleSpec ιP}

theorem TEmbed.mid_heq {Sg : Sig} {τ : Ty Sg} (i : ℕ ⊕ ιW) (q : ιW) (h : i = .inr q)
    (d : (unifSpec + W) i → τ.denote) (f : W q → τ.denote) (hd : HEq d f) :
    HEq (fun a : (unifSpec + (P + W)) ((TEmbed.mid P W).emb i) => d ((TEmbed.mid P W).cast i a))
      f := by
  subst h
  exact hd

/-! ## Primitive bijections -/

section Prim

variable {O : Ops S} {I : Iface S (unifSpec + W)}
  {tbl : OpQTbl O (unifSpec + (P + W))} {stbl : SampQTbl I (unifSpec + (P + W))}
  {Rt : RestQ S (unifSpec + (P + W))}

variable (I tbl stbl Rt) in
/-- Primitive tags of `addRest (withOpQ I E tbl stbl) Rt`. -/
abbrev PrimTag : Type :=
  {o : O.Op // (tbl o).isSome = true} ⊕ {s : I.smp.Samp // (stbl s).isSome = true} ⊕ Rt.R

variable (P) in
/-- The lifted interface. -/
abbrev liftIface (I : Iface S (unifSpec + W)) (tbl : OpQTbl O (unifSpec + (P + W)))
    (stbl : SampQTbl I (unifSpec + (P + W))) (Rt : RestQ S (unifSpec + (P + W))) :
    Iface S (unifSpec + (P + W)) :=
  Iface.addRest (withOpQ I (TEmbed.mid P W) tbl stbl) Rt

/-- A primitive tag as a tag of the lifted interface. -/
@[expose] def ptag : PrimTag I tbl stbl Rt → (liftIface P I tbl stbl Rt).Tag
  | .inl o => .inl (.inl o)
  | .inr (.inl s) => .inl (.inr (.inl s))
  | .inr (.inr r) => .inr r

variable (P I tbl stbl Rt) in
/-- The primitive tags of the lifted interface are in bijection with `P`. -/
structure PrimBij where
  toP : (g : PrimTag I tbl stbl Rt) → ((liftIface P I tbl stbl Rt).dom (ptag g)).denote → ιP
  enc_eq : ∀ g x, (liftIface P I tbl stbl Rt).enc (ptag g) x = .inr (.inl (toP g x))
  ofP : ιP → Σ g : PrimTag I tbl stbl Rt, ((liftIface P I tbl stbl Rt).dom (ptag g)).denote
  ofP_toP : ∀ g x, ofP (toP g x) = ⟨g, x⟩
  toP_ofP : ∀ q, toP (ofP q).1 (ofP q).2 = q
  ansBack : (g : PrimTag I tbl stbl Rt) → (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) →
    P (toP g x) → ((liftIface P I tbl stbl Rt).cod (ptag g)).denote
  dec_heq : ∀ g x, HEq ((liftIface P I tbl stbl Rt).dec (ptag g) x) (ansBack g x)
  ansFwd : (g : PrimTag I tbl stbl Rt) → (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) →
    ((liftIface P I tbl stbl Rt).cod (ptag g)).denote → P (toP g x)
  back_fwd : ∀ g x b, ansBack g x (ansFwd g x b) = b
  fwd_back : ∀ g x a, ansFwd g x (ansBack g x a) = a

variable (hP : PrimBij P I tbl stbl Rt) (hI : WireBij W I)

/-- Query renaming of the lifted interface. -/
@[expose] def liftToQ : (g : (liftIface P I tbl stbl Rt).Tag) →
    ((liftIface P I tbl stbl Rt).dom g).denote → ιP ⊕ ιW
  | .inl (.inl o), x => .inl (hP.toP (.inl o) x)
  | .inl (.inr (.inl s)), x => .inl (hP.toP (.inr (.inl s)) x)
  | .inl (.inr (.inr g)), x => .inr (hI.toQ g x)
  | .inr r, x => .inl (hP.toP (.inr (.inr r)) x)

theorem liftToQ_ptag (g : PrimTag I tbl stbl Rt)
    (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) :
    liftToQ hP hI (ptag g) x = .inl (hP.toP g x) := by
  rcases g with o | s | r <;> rfl

/-- Inverse renaming. -/
@[expose] def liftOfQ : ιP ⊕ ιW → Σ g : (liftIface P I tbl stbl Rt).Tag,
    ((liftIface P I tbl stbl Rt).dom g).denote
  | .inl p => ⟨ptag (hP.ofP p).1, (hP.ofP p).2⟩
  | .inr w => ⟨.inl (.inr (.inr (hI.ofQ w).1)), (hI.ofQ w).2⟩

theorem liftOfQ_inl (p : ιP) :
    liftOfQ hP hI (.inl p) = ⟨ptag (hP.ofP p).1, (hP.ofP p).2⟩ := rfl

theorem liftOfQ_inr (w : ιW) :
    liftOfQ hP hI (.inr w) = ⟨.inl (.inr (.inr (hI.ofQ w).1)), (hI.ofQ w).2⟩ := rfl

theorem liftOfQ_toQ_ptag (g : PrimTag I tbl stbl Rt)
    (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) :
    liftOfQ hP hI (liftToQ hP hI (ptag g) x) = ⟨ptag g, x⟩ := by
  rw [liftToQ_ptag, liftOfQ_inl, hP.ofP_toP]

theorem liftOfQ_toQ_mid (g : I.Tag) (x : (I.dom g).denote) :
    liftOfQ hP hI (.inr (hI.toQ g x)) =
      (⟨.inl (.inr (.inr g)), x⟩ : Σ g : (liftIface P I tbl stbl Rt).Tag,
        ((liftIface P I tbl stbl Rt).dom g).denote) := by
  rw [liftOfQ_inr, hI.ofQ_toQ]

/-- Answer decoding of the lifted interface. -/
@[expose] def liftAnsBack : (g : (liftIface P I tbl stbl Rt).Tag) →
    (x : ((liftIface P I tbl stbl Rt).dom g).denote) → (P + W) (liftToQ hP hI g x) →
    ((liftIface P I tbl stbl Rt).cod g).denote
  | .inl (.inl o), x => hP.ansBack (.inl o) x
  | .inl (.inr (.inl s)), x => hP.ansBack (.inr (.inl s)) x
  | .inl (.inr (.inr g)), x => hI.ansBack g x
  | .inr r, x => hP.ansBack (.inr (.inr r)) x

/-- Answer encoding of the lifted interface. -/
@[expose] def liftAnsFwd : (g : (liftIface P I tbl stbl Rt).Tag) →
    (x : ((liftIface P I tbl stbl Rt).dom g).denote) →
    ((liftIface P I tbl stbl Rt).cod g).denote → (P + W) (liftToQ hP hI g x)
  | .inl (.inl o), x => hP.ansFwd (.inl o) x
  | .inl (.inr (.inl s)), x => hP.ansFwd (.inr (.inl s)) x
  | .inl (.inr (.inr g)), x => hI.ansFwd g x
  | .inr r, x => hP.ansFwd (.inr (.inr r)) x

/-- **Lift of wire bijections**: a primitive bijection and a `W`-bijection of `I` give a
`(P + W)`-bijection of `addRest (withOpQ I (TEmbed.mid P W) tbl stbl) Rt`. -/
@[expose] def WireBij.lift : WireBij (P + W) (liftIface P I tbl stbl Rt) where
  toQ := liftToQ hP hI
  enc_eq := by
    rintro ((o | s | g) | r) x
    · exact hP.enc_eq (.inl o) x
    · exact hP.enc_eq (.inr (.inl s)) x
    · change (TEmbed.mid P W).emb (I.enc g x) = _
      rw [hI.enc_eq g x]
      rfl
    · exact hP.enc_eq (.inr (.inr r)) x
  ofQ := liftOfQ hP hI
  ofQ_toQ := by
    rintro ((o | s | g) | r) x
    · exact liftOfQ_toQ_ptag hP hI (.inl o) x
    · exact liftOfQ_toQ_ptag hP hI (.inr (.inl s)) x
    · exact liftOfQ_toQ_mid hP hI g x
    · exact liftOfQ_toQ_ptag hP hI (.inr (.inr r)) x
  toQ_ofQ := by
    rintro (p | w)
    · change liftToQ hP hI (ptag (hP.ofP p).1) (hP.ofP p).2 = _
      rw [liftToQ_ptag, hP.toP_ofP]
    · change Sum.inr (hI.toQ (hI.ofQ w).1 (hI.ofQ w).2) = _
      rw [hI.toQ_ofQ]
  ansBack := liftAnsBack hP hI
  dec_heq := by
    rintro ((o | s | g) | r) x
    · exact hP.dec_heq (.inl o) x
    · exact hP.dec_heq (.inr (.inl s)) x
    · exact TEmbed.mid_heq (I.enc g x) (hI.toQ g x) (hI.enc_eq g x) (I.dec g x) (hI.ansBack g x)
        (hI.dec_heq g x)
    · exact hP.dec_heq (.inr (.inr r)) x
  ansFwd := liftAnsFwd hP hI
  back_fwd := by
    rintro ((o | s | g) | r) x b
    · exact hP.back_fwd (.inl o) x b
    · exact hP.back_fwd (.inr (.inl s)) x b
    · exact hI.back_fwd g x b
    · exact hP.back_fwd (.inr (.inr r)) x b
  fwd_back := by
    rintro ((o | s | g) | r) x a
    · exact hP.fwd_back (.inl o) x a
    · exact hP.fwd_back (.inr (.inl s)) x a
    · exact hI.fwd_back g x a
    · exact hP.fwd_back (.inr (.inr r)) x a

@[simp] theorem WireBij.lift_toQ_inr (g : I.Tag) (x : (I.dom g).denote) :
    (WireBij.lift hP hI).toQ (.inl (.inr (.inr g))) x = .inr (hI.toQ g x) := rfl

theorem WireBij.lift_toQ_ptag (g : PrimTag I tbl stbl Rt)
    (x : ((liftIface P I tbl stbl Rt).dom (ptag g)).denote) :
    (WireBij.lift hP hI).toQ (ptag g) x = .inl (hP.toP g x) :=
  liftToQ_ptag hP hI g x

end Prim

end Computational.Proofs.ReductionDsl.OpQuery
