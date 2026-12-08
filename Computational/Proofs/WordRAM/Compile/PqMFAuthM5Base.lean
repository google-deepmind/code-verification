/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import

/-!
# Shared Compile-Stats & Static-Filter Combinators for Audit-M5 Reductions (`PqMFAuthM5Base`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Re-exports `PqMFTightRawAuth.{PhaseCanonStats, generic_auth_raw1, generic_auth_raw2}` together
with `compNB`, `authPhaseB`, `compOpsB`, and `QueriesIn` lift combinators for the shared
`AuthM5KBase` atomic wrappers (`liftM5Comp1`, `liftM5PrimChal1`, `syncM5ShadowRespC`,
`roM5ShadowArmC`, `roRootM5ShadowArmC`) used across all Audit-M5 Word-RAM shards.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base

open OracleSpec
open _root_.ReductionDsl (Comp Expr Iface PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.LegacyCosted (ChallengerOracle pqChalIface pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift embedTy mapComp mapSamp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authRespAtomicTy roBothAvlTy roRootShadowStepC roShadowStepC syncRoBothC syncRoHeadB192C
   syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase
  (authM5AtomicTy authM5ShadowStTy liftM5Comp1 liftM5PrimChal1 roM5ShadowArmC roRootM5ShadowArmC
   syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlInsertAtPathC avlSearchB192C avlSearchPair32C)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_rename)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNB_bind compNB_mono
  compNB_rename exprNB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_mono
  authPhaseB_rename exprLenB of_authPhaseB of_exprLenB)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename qin_mapComp)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)

/-! ## §1. `compNB`, `authPhaseB`, `compOpsB`, and `QueriesIn` for `liftM5Comp1` / `liftM5PrimChal1` -/

theorem compNB_liftM5Comp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {K Ke : ℕ} {a r : Ty pqSig} {c : Comp pqxdhOps I [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true) (hc : compNB K (mapComp tl c) = true) :
    compNB (K + Ke + 5) (liftM5Comp1 tl c e) = true := by
  unfold liftM5Comp1
  refine compNB_mono (K := (Ke + 1) + K + 1) (by omega) (compNB_bind ?_ ?_)
  · have ne := Nat.le_of_ble_eq_true he
    exact Nat.ble_eq_true_of_le (by dsimp only [compNodes]; omega)
  · exact Eq.trans (compNB_rename K (mapComp tl c) _) hc

theorem compNB_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) {K Ke : ℕ} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprNB Ke e = true)
    (hc : compNB K (mapComp tl (liftPrimComp (C := C) c)) = true) :
    compNB (K + Ke + 5) (liftM5PrimChal1 tl c e) = true :=
  compNB_liftM5Comp1 tl he hc

theorem authPhaseB_liftM5Comp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A : AtomicIface T} (tl : TagLift I A) {L S Q Le : ℕ} {a r : Ty pqSig}
    {c : Comp pqxdhOps I [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tl c) = true) :
    authPhaseB (L + Le + 10) S Q (liftM5Comp1 tl c e) = true := by
  have eL := of_exprLenB he
  unfold liftM5Comp1
  have hRet : authPhaseB Le 0 0 (Comp.ret (I := A.toIface) e) = true := by
    simp only [authPhaseB, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le eL, Nat.ble_eq_true_of_le le_rfl⟩, Nat.ble_eq_true_of_le le_rfl⟩
  exact authPhaseB_mono (L := Le + L + 6) (S := 0 + S) (Q := 0 + Q) (by omega) (by omega) (by omega)
    (authPhaseB_bind hRet (Eq.trans (authPhaseB_rename L S Q (mapComp tl c) _) hc))

theorem authPhaseB_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) {L S Q Le : ℕ} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true)
    (hc : authPhaseB L S Q (mapComp tl (liftPrimComp (C := C) c)) = true) :
    authPhaseB (L + Le + 10) S Q (liftM5PrimChal1 tl c e) = true :=
  authPhaseB_liftM5Comp1 tl he hc

theorem compOpsB_liftM5Comp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A : AtomicIface T} (tl : TagLift I A) (p : pqAtomicOps.Op → Bool)
    {a r : Ty pqSig} {c : Comp pqxdhOps I [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB p e = true) (hc : compOpsB p (mapComp tl c) = true) :
    compOpsB p (liftM5Comp1 tl c e) = true := by
  unfold liftM5Comp1
  exact compOpsB_bind (by simpa [compOpsB] using he) (by rw [compOpsB_rename]; exact hc)

theorem compOpsB_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (p : pqAtomicOps.Op → Bool)
    {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB p e = true)
    (hc : compOpsB p (mapComp tl (liftPrimComp (C := C) c)) = true) :
    compOpsB p (liftM5PrimChal1 tl c e) = true :=
  compOpsB_liftM5Comp1 tl p he hc

theorem qin_liftM5Comp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {U : A.toIface.Tag → Prop} {a r : Ty pqSig} {c : Comp pqxdhOps I [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : QueriesIn U (mapComp tl c)) :
    QueriesIn U (liftM5Comp1 tl c e) :=
  ⟨trivial, qin_compRename hc⟩

theorem qin_liftPrimComp {C : ChallengerOracle} {U : (pqChalIface C).Tag → Prop}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} {c : Comp pqxdhOps pqPrimIface Γ t}
    (h : QueriesIn (fun g => U (Sum.inl g)) c) :
    QueriesIn U (liftPrimComp (C := C) c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem qin_liftM5PrimChal1 {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) {U : A.toIface.Tag → Prop} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (hc : QueriesIn (fun g => ∀ (Γ' : List (Ty pqAtomicSig)) e',
      QueriesIn U (tl.mapQuery (Γ := Γ') (Sum.inl g) e')) c) :
    QueriesIn U (liftM5PrimChal1 tl c e) :=
  qin_liftM5Comp1 tl (qin_mapComp tl (qin_liftPrimComp hc))

/-! ## §2. `QueriesIn` for Shared M5 Shadow Helpers (`syncM5ShadowRespC`, `ro*M5ShadowArmC`) -/

theorem qin_syncM5ShadowRespC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    QueriesIn U (syncM5ShadowRespC (I := I) cap rsmE roBothE) := by
  simp [syncM5ShadowRespC, syncRoBothC, syncRoHeadB192C, syncRoHeadPair32C,
    avlSearchB192C, avlSearchPair32C, avlInsertAtPathC, QueriesIn]

theorem qin_roM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {U : A.toIface.Tag → Prop} (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    QueriesIn U (roM5ShadowArmC A checkAuth cap msE secE) := by
  cases checkAuth <;>
    simp [roM5ShadowArmC, roShadowStepC, avlSearchB192C, avlInsertAtPathC, mapSamp, QueriesIn]

theorem qin_roRootM5ShadowArmC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {U : A.toIface.Tag → Prop} (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    QueriesIn U (roRootM5ShadowArmC A checkAuth cap msE inpE) := by
  cases checkAuth <;>
    simp [roRootM5ShadowArmC, roRootShadowStepC, avlSearchPair32C, avlInsertAtPathC, mapSamp,
      QueriesIn]

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
