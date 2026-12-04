/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval  -- proof-setup: allow-public-import

/-!
# Loop-cap invariance under canonicalization (`AuthMkSimLoopCaps`)

Untrusted, proof-side only (`std3` axioms only). `compLoopCaps (canonPrfMkC W c) = compLoopCaps c`:
the canonical query normalizer only inserts loop-free width adapters, so the syntactic loop-cap
list seen by the `dynX` evaluator is unchanged. This avoids unfolding `canonPrfMkC` (with its
`dite`s on widths) when discharging the `compLoopCaps` side condition of an evaluator certificate.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps

open _root_.ReductionDsl (Comp Expr Iface Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqPrfMkIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT castPB widenPBE widenSigDom
  widenSpqrRecvDom widenDmkDom widenAeadDom canonSaltE fit32VarE zero32E canonAuthPTagQuery
  canonPrfMkQuery canonPrfMkC mapQueryComp)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

theorem compLoopCaps_mapQueryComp
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compLoopCaps (fQ g e) = exprLoopCaps e) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compLoopCaps (mapQueryComp @fQ c) = compLoopCaps c
  | _, _, .ret _ => rfl
  | _, _, .sample _ _ => rfl
  | _, _, .query g e => hfQ g e
  | _, _, .bind c k => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ c,
        compLoopCaps_mapQueryComp fQ hfQ k]
  | _, _, .ite b c d => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ c,
        compLoopCaps_mapQueryComp fQ hfQ d]
  | _, _, .caseOpt e n s => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ n,
        compLoopCaps_mapQueryComp fQ hfQ s]
  | _, _, .caseSum e l r => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ l,
        compLoopCaps_mapQueryComp fQ hfQ r]
  | _, _, .iter n e body => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ body]
  | _, _, .findM K l p => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ p]
  | _, _, .anyM K l p => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ p]
  | _, _, .mapM K l f => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ f]
  | _, _, .consumeFirstM K l p mk => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ p]
  | _, _, .foldM K l z f => by
      simp only [mapQueryComp, compLoopCaps, compLoopCaps_mapQueryComp fQ hfQ f]

theorem exprLoopCaps_castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : exprLoopCaps (castPB h e) = exprLoopCaps e := by
  cases h; rfl

theorem exprLoopCaps_widenPBE (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) : exprLoopCaps (widenPBE k M e) = exprLoopCaps e := by
  unfold widenPBE
  split_ifs <;> simp only [exprLoopCaps_castPB, exprLoopCaps]

theorem exprLoopCaps_widenSigDom (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprLoopCaps (widenSigDom m M e) = exprLoopCaps e := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · simp only [exprLoopCaps, exprLoopCaps_widenPBE, List.append_nil]

theorem exprLoopCaps_widenSpqrRecvDom (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    exprLoopCaps (widenSpqrRecvDom c M e) = exprLoopCaps e := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp only [exprLoopCaps, exprLoopCaps_widenPBE, List.append_nil]

theorem exprLoopCaps_widenDmkDom (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    exprLoopCaps (widenDmkDom s M e) = exprLoopCaps e := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · simp only [exprLoopCaps, exprLoopCaps_widenPBE, List.append_nil]

theorem exprLoopCaps_widenAeadDom (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    exprLoopCaps (widenAeadDom a b A B e) = exprLoopCaps e := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [exprLoopCaps, exprLoopCaps_widenPBE, List.append_nil]

theorem exprLoopCaps_canonSaltE (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) :
    exprLoopCaps (canonSaltE s M e) = exprLoopCaps e := by
  simp only [canonSaltE, exprLoopCaps, exprLoopCaps_widenPBE, zero32E, fit32VarE,
    List.append_nil]

theorem compLoopCaps_canonAuthPTagQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, compLoopCaps (inj t e) = exprLoopCaps e) :
    ∀ (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom),
      compLoopCaps (canonAuthPTagQuery W inj t e) = exprLoopCaps e := by
  intro t e
  rcases t with (_ | _ | _ | _ | _ | m | m | _ | _ | _ | m) |
    (_ | _ | _ | ⟨p, c⟩ | ⟨p, c⟩ | s | ⟨a, m, c⟩ | ⟨a, c, m⟩) <;>
    dsimp only [canonAuthPTagQuery]
  all_goals try first
    | exact hinj _ _
    | exact (hinj _ _).trans (exprLoopCaps_widenSigDom _ _ _)
    | exact (hinj _ _).trans (exprLoopCaps_widenPBE _ _ _)
    | exact (hinj _ _).trans (exprLoopCaps_widenDmkDom _ _ _)
  all_goals
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      first
        | exact hinj _ _
        | exact (hinj _ _).trans (exprLoopCaps_widenSpqrRecvDom _ _ _)
        | exact (hinj _ _).trans (exprLoopCaps_widenAeadDom _ _ _ _ _)
    · simp only [compLoopCaps, exprLoopCaps, hinj, exprLoopCaps_widenPBE,
        exprLoopCaps_widenSpqrRecvDom, exprLoopCaps_widenAeadDom, List.append_nil]

theorem compLoopCaps_canonPrfMkQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    compLoopCaps (canonPrfMkQuery W g e) = exprLoopCaps e := by
  rcases g with t | s
  · exact compLoopCaps_canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ => rfl) t e
  · exact exprLoopCaps_canonSaltE s W.prfMk e

theorem compLoopCaps_canonPrfMkC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    compLoopCaps (canonPrfMkC W c) = compLoopCaps c :=
  compLoopCaps_mapQueryComp _ (fun g e => compLoopCaps_canonPrfMkQuery W g e) c

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps
