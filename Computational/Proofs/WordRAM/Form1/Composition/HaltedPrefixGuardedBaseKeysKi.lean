/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# `BaseKeysInv` & Key-Independence Step Preservation (`HaltedPrefixGuardedBaseKeysKi`, #67)

Untrusted, proofs only (`Computational/Proofs/`). `BaseKeysInv`, `koskBundleOkCFuel = pure false`
on malformed non-32-byte bundle public keys (`initiateCFuel_eval_bad`), and preservation across
`pqxdh1KeyRealStepClampedC`, split verbatim from `HaltedPrefixGuardedSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var anyML bundleT findML keyIndQT sidT)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (E2EPureOp e2eCryptoOps e2eOps e2eSig)
open Computational.Proofs.E2E.Dsl.ClampsLossless (e2eCryptoOps_eval_x25519Base_lossless)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel natEqE
  registerB revealBFuel revealDh1KeyRealB revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext anyML_pure anyMV beSetRevE beSpkPk bindV bndIkB
  bndOpkB bndSpkB caseOptV e2eKeyIndStateTy eFind eLet eMap env_get_succ env_get_zero eval_v_cons
  eval_v_refl findHonestCFuel findML_pure findMV finValE isAdvRegC isGameOpkCFuel isGameSpkCFuel
  isSomeE koskBundleOkCFuel letV mkStepAPqxdhHooks oePk oeSetConsE orE peIkPk peSetCorrE rNoneE
  recordRespCFuel rsE setAcceptNoOpkE setAcceptOpkE setAdvE setOpkE setPrinE setSpkE stAdv stOpk
  stPrin stSpk v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixRedHalted)
open Computational.Proofs.E2E.Dsl.TablesHonest (eval_e2eCryptoOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal (of_mem_support_bind_eval
  of_mem_support_caseOpt_eval of_mem_support_ite_eval of_mem_support_ret_bind_eval
  of_mem_support_ret_eval)

section GuardedQueryBoundsAndSim

/-! ### `BaseKeysInv` & Exact `koskBundleOkCFuel = pure false` on `¬ Bundle32OkProp` -/

namespace Internal

@[expose] def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

theorem unliftVal_liftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftVal (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

theorem unliftVal_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).1 = unliftVal (Pt := Pt) (t := a) p.1 := by
  have h := congrArg Prod.fst (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftVal (Pt := Pt) (t := a)) h
  rwa [unliftVal_liftVal] at h2

theorem unliftVal_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).2 = unliftVal (Pt := Pt) (t := b) p.2 := by
  have h := congrArg Prod.snd (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftVal (Pt := Pt) (t := b)) h
  rwa [unliftVal_liftVal] at h2

end Internal

open Internal

/-- Raw-state invariant stating every EC public key stored in `stPrin`, `stSpk`, `stOpk`, and
`stAdv` is of the form `P.x25519Base sk` for some scalar `sk`. -/
@[expose] def BaseKeysInv {ℓ : ℕ} {S : Setup} (P : Primitives)
    (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, ∃ sk, e.2.2.1 = P.x25519Base sk) ∧
  (∀ b ∈ st.2.2.1, ∃ sk, b.2.2.1 = P.x25519Base sk) ∧
  (∀ o ∈ st.2.2.2.1, ∃ sk, o.2.2.1 = P.x25519Base sk) ∧
  (∀ a ∈ st.2.2.2.2.2.2.2.2.2.2, ∃ sk, a.2 = P.x25519Base sk)

namespace Internal

theorem baseKeysInv_empty {ℓ : ℕ} {S : Setup} (P : Primitives) {b : Bool} :
    BaseKeysInv (ℓ := ℓ) (S := S) P
      (b, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))) :=
  ⟨by simp, by simp, by simp, by simp⟩

end Internal

open Internal

private theorem pow8_beq_false_of_ne32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk ent : SignalPqxdh.Bytes} (hpk : pk.length ≠ 32) (hent : ∃ sk, ent = P.x25519Base sk) :
    ((P.pow8 pk).take 32 == (P.pow8 ent).take 32) = false ∧
    ((P.pow8 ent).take 32 == (P.pow8 pk).take 32) = false := by
  obtain ⟨sk, rfl⟩ := hent
  have hp1 : (P.pow8 pk).take 32 = P.pow8 pk :=
    List.take_of_length_le (hP.toWellFormedPrimitivesδ.pow8_len pk).le
  have hp2 : (P.pow8 (P.x25519Base sk)).take 32 = P.pow8 (P.x25519Base sk) :=
    List.take_of_length_le (hP.toWellFormedPrimitivesδ.pow8_len _).le
  rw [hp1, hp2]
  have hne : P.pow8 pk ≠ P.pow8 (P.x25519Base sk) :=
    fun hEq => hpk (hP.pow8_base_len pk sk hEq)
  exact ⟨beq_false_of_ne hne, beq_false_of_ne hne.symm⟩

set_option linter.unusedSimpArgs false in
private theorem findHonestCFuel_eval_pure {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (psE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.list (.prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy)))
    (ikE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ)
    (hInv : ∀ e ∈ psE.eval ρ, ∃ sk, e.2.2.1 = P.x25519Base sk) :
    ∃ r?, (findHonestCFuel (S := S)
        (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel psE ikE).eval ρ = pure r? ∧
      ((ikE.eval ρ).length ≠ 32 → r? = none) := by
  simp only [findHonestCFuel, letV, bindV, findMV, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind]
  let xs := (psE.eval ρ).take (min nFuel S.N_id)
  let ik := ikE.eval ρ
  have hPure : findML (m := OracleComp T)
      (fun e => pure (((P.pow8 ik).take 32 == (P.pow8 e.2.2.1).take 32) : Bool)) xs =
      pure (xs.find? fun e => (P.pow8 ik).take 32 == (P.pow8 e.2.2.1).take 32) :=
    findML_pure _ xs
  refine ⟨xs.find? fun e => (P.pow8 ik).take 32 == (P.pow8 e.2.2.1).take 32, ?_, ?_⟩
  · exact hPure
  · intro hne
    rw [List.find?_eq_none]
    intro e he
    have heMem := List.mem_of_mem_take he
    exact (pow8_beq_false_of_ne32 hP hne (hInv e heMem)).1 ▸ Bool.false_ne_true

set_option linter.unusedSimpArgs false in
private theorem isAdvRegC_eval_pure {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (asE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.list (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32))))
    (pkE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ)
    (hInv : ∀ a ∈ asE.eval ρ, ∃ sk, a.2 = P.x25519Base sk) :
    ∃ r : Bool, (isAdvRegC (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel asE pkE).eval ρ = pure r ∧
      ((pkE.eval ρ).length ≠ 32 → r = false) := by
  simp only [isAdvRegC, letV, bindV, anyMV, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind]
  let xs := (asE.eval ρ).take nFuel
  let pk := pkE.eval ρ
  have hPure : anyML (m := OracleComp T)
      (fun a => pure (((P.pow8 pk).take 32 == (P.pow8 a.2).take 32) : Bool)) xs =
      pure (xs.any fun a => (P.pow8 pk).take 32 == (P.pow8 a.2).take 32) :=
    anyML_pure _ xs
  refine ⟨xs.any fun a => (P.pow8 pk).take 32 == (P.pow8 a.2).take 32, hPure, ?_⟩
  intro hne
  rw [List.any_eq_false]
  intro a ha
  exact (pow8_beq_false_of_ne32 hP hne (hInv a (List.mem_of_mem_take ha))).1 ▸ Bool.false_ne_true

set_option linter.unusedSimpArgs false in
private theorem isGameSpkCFuel_eval_pure {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (bsE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.list (.prod (.prod .nat .nat) Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy)))
    (pkE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ)
    (hInv : ∀ b ∈ bsE.eval ρ, ∃ sk, b.2.2.1 = P.x25519Base sk) :
    ∃ r : Bool, (isGameSpkCFuel (S := S)
        (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel bsE pkE).eval ρ = pure r ∧
      ((pkE.eval ρ).length ≠ 32 → r = false) := by
  simp only [isGameSpkCFuel, letV, bindV, anyMV, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind, beSpkPk]
  let xs := (bsE.eval ρ).take (min nFuel S.N_spk_tot)
  let pk := pkE.eval ρ
  have hPure : anyML (m := OracleComp T)
      (fun b => pure (((P.pow8 b.2.2.1).take 32 == (P.pow8 pk).take 32) : Bool)) xs =
      pure (xs.any fun b => (P.pow8 b.2.2.1).take 32 == (P.pow8 pk).take 32) :=
    anyML_pure _ xs
  refine ⟨xs.any fun b => (P.pow8 b.2.2.1).take 32 == (P.pow8 pk).take 32, hPure, ?_⟩
  intro hne
  rw [List.any_eq_false]
  intro b hb
  exact (pow8_beq_false_of_ne32 hP hne (hInv b (List.mem_of_mem_take hb))).2 ▸ Bool.false_ne_true

set_option linter.unusedSimpArgs false in
private theorem isGameOpkCFuel_eval_pure {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (osE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.list (.prod (.prod .nat (.prod .nat .nat))
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy)))
    (pkE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ)
    (hInv : ∀ o ∈ osE.eval ρ, ∃ sk, o.2.2.1 = P.x25519Base sk) :
    ∃ r : Bool, (isGameOpkCFuel (S := S)
        (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel osE pkE).eval ρ = pure r ∧
      ((pkE.eval ρ).length ≠ 32 → r = false) := by
  simp only [isGameOpkCFuel, letV, bindV, anyMV, mkStepAPqxdhHooks, Comp.eval, Expr.eval,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval, env_get_zero, env_get_succ, pure_bind, oePk]
  let xs := (osE.eval ρ).take (min nFuel S.N_opk_tot)
  let pk := pkE.eval ρ
  have hPure : anyML (m := OracleComp T)
      (fun o => pure (((P.pow8 o.2.2.1).take 32 == (P.pow8 pk).take 32) : Bool)) xs =
      pure (xs.any fun o => (P.pow8 o.2.2.1).take 32 == (P.pow8 pk).take 32) :=
    anyML_pure _ xs
  refine ⟨xs.any fun o => (P.pow8 o.2.2.1).take 32 == (P.pow8 pk).take 32, hPure, ?_⟩
  intro hne
  rw [List.any_eq_false]
  intro o ho
  exact (pow8_beq_false_of_ne32 hP hne (hInv o (List.mem_of_mem_take ho))).2 ▸ Bool.false_ne_true

set_option linter.unusedSimpArgs false in
private theorem koskBundleOkCFuel_eval_false_of_bad {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT)
    (ρ : Env Γ)
    (hInv : BaseKeysInv P (stE.eval ρ))
    (hBad : ¬ ((bndE.eval ρ).1.length = 32 ∧ (bndE.eval ρ).2.2.1.length = 32 ∧
      ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32)) :
    (koskBundleOkCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stE bndE).eval ρ = pure false := by
  dsimp only [koskBundleOkCFuel, letV, bindV, Comp.eval, Expr.eval, env_get_zero, env_get_succ]
  rw [pure_bind]
  let τ0 : Ty (e2eSig ℓ) := .prod (e2eKeyIndStateTy ℓ S) CryptoVerification.E2E.Costed.bundleT
  let sb : Var (τ0 :: Γ) τ0 := .zero
  let ρ0 : Env (τ0 :: Γ) := .cons (t := τ0) (stE.eval ρ, bndE.eval ρ) ρ
  obtain ⟨hIk?, hhIk, hhIkBad⟩ := findHonestCFuel_eval_pure (S := S) hP nFuel
    (stPrin (.fst (v sb))) (bndIkB (.snd (v sb))) ρ0
    (by simp only [stPrin, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
      Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.1)
  rw [hhIk, pure_bind]
  let τIk : Ty (e2eSig ℓ) :=
    .opt (.prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy)
  obtain ⟨aIk, haIk, haIkBad⟩ := isAdvRegC_eval_pure hP nFuel
    (stAdv (.fst (v sb))) (bndIkB (.snd (v sb)))
    (.cons (t := τIk) hIk? ρ0)
    (by simp only [stAdv, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
      Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.2.2.2)
  rw [haIk, pure_bind]
  obtain ⟨gSpk, hgSpk, hgSpkBad⟩ := isGameSpkCFuel_eval_pure (S := S) hP nFuel
    (stSpk (.fst (v sb))) (bndSpkB (.snd (v sb)))
    (.cons (t := .bool) aIk (.cons (t := τIk) hIk? ρ0))
    (by simp only [stSpk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
      Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.2.1)
  rw [hgSpk, pure_bind]
  obtain ⟨aSpk, haSpk, haSpkBad⟩ := isAdvRegC_eval_pure hP nFuel
    (stAdv (.fst (v sb))) (bndSpkB (.snd (v sb)))
    (.cons (t := .bool) gSpk (.cons (t := .bool) aIk (.cons (t := τIk) hIk? ρ0)))
    (by simp only [stAdv, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
      Expr.eval, Env.get, env_get_zero, ρ0, sb]; exact hInv.2.2.2)
  rw [haSpk, pure_bind]
  let ρ4 := Env.cons (t := .bool) aSpk (.cons (t := .bool) gSpk (.cons (t := .bool) aIk (.cons (t := τIk) hIk? ρ0)))
  have hOpk : ∃ okOpk : Bool,
      (caseOptV (bndOpkB (.snd (v sb)))
        (.ret (.bool true))
        (fun opk =>
          bindV (isGameOpkCFuel (S := S) (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel
            (stOpk (.fst (v sb))) (.snd (v opk)))
            fun gOpk =>
            bindV (isAdvRegC (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel
              (stAdv (.fst (v sb))) (.snd (v opk))) fun aOpk =>
              .ret (orE (v gOpk) (v aOpk)))).eval ρ4 = pure okOpk ∧
      ((¬ ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32) → okOpk = false) := by
    simp only [caseOptV, Comp.eval, Expr.eval, bndOpkB,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl, Env.get, env_get_zero, ρ4, ρ0, sb]
    rcases hopk : (bndE.eval ρ).2.2.2.2.1 with _ | ⟨oid, opkPk⟩
    · refine ⟨true, rfl, fun h => absurd (by simp) h⟩
    · dsimp only [bindV, Comp.eval]
      let τOpk : Ty (e2eSig ℓ) := .prod CryptoVerification.E2E.Costed.PU32 (CryptoVerification.E2E.Costed.PB 32)
      let vOpk : Var (τOpk :: .bool :: .bool :: .bool :: τIk :: τ0 :: Γ) τOpk := .zero
      obtain ⟨gOpk, hgOpk, hgOpkBad⟩ := isGameOpkCFuel_eval_pure (S := S) hP nFuel
        (stOpk (.fst (v sb)))
        (.snd (v vOpk)) (.cons (t := τOpk) (oid, opkPk) ρ4)
        (by simp only [stOpk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
          Expr.eval, Env.get, env_get_zero, ρ4, ρ0, sb]; exact hInv.2.2.1)
      rw [hgOpk, pure_bind]
      obtain ⟨aOpk, haOpk, haOpkBad⟩ := isAdvRegC_eval_pure hP nFuel
        (stAdv (.fst (v sb)))
        (.snd (v vOpk)) (.cons (t := .bool) gOpk (.cons (t := τOpk) (oid, opkPk) ρ4))
        (by simp only [stAdv, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
          Expr.eval, Env.get, env_get_zero, ρ4, ρ0, sb]; exact hInv.2.2.2)
      rw [haOpk, pure_bind]
      simp only [orE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl, Expr.eval, Env.get, env_get_zero,
        env_get_succ]
      refine ⟨!(!gOpk && !aOpk), rfl, fun hNotAll => ?_⟩
      have hne : opkPk.length ≠ 32 := by
        intro h32; apply hNotAll; intro o ho; simp at ho; subst ho; exact h32
      rw [hgOpkBad hne, haOpkBad hne]; rfl
  obtain ⟨okOpk, hOpkEval, hOpkBad⟩ := hOpk
  dsimp only [bindV, sb, ρ4, ρ0] at hOpkEval
  rw [hOpkEval, pure_bind]
  simp only [orE, isSomeE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl, Expr.eval, Env.get, env_get_zero,
    env_get_succ]
  by_cases hik : (bndE.eval ρ).1.length = 32
  · by_cases hspk : (bndE.eval ρ).2.2.1.length = 32
    · have hopkBad : ¬ ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32 :=
        fun hall => hBad ⟨hik, hspk, hall⟩
      rw [hOpkBad hopkBad, Bool.and_false]
    · rw [hgSpkBad hspk, haSpkBad hspk]; simp
  · rw [hhIkBad hik, haIkBad hik]; simp

namespace Internal

set_option linter.unusedSimpArgs false in
theorem initiateCFuel_eval_bad {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT)
    (ρ : Env Γ)
    (hInv : BaseKeysInv P (ρ.get stV))
    (hBad : ¬ ((bndE.eval ρ).1.length = 32 ∧ (bndE.eval ρ).2.2.1.length = 32 ∧
      ∀ o ∈ (bndE.eval ρ).2.2.2.2.1, o.2.length = 32)) :
    (initiateCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE uE bndE).eval ρ =
      pure (.inl (), ρ.get stV) := by
  unfold initiateCFuel
  dsimp only [letV, Comp.eval, Expr.eval, env_get_zero, env_get_succ]
  rw [pure_bind]
  split_ifs
  · simp only [rsE, rNoneE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl, Expr.eval]
  · dsimp only [caseOptV, Comp.eval, Expr.eval]
    rcases ((eFind (min nFuel S.N_id) (stPrin (v stV)) fun p =>
        natEqE (.fst (v p)) (.fst (.snd (v .zero)))).eval _) with _ | uFound
    · simp only [rsE, rNoneE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl, Expr.eval]
    · dsimp only [bindV, Comp.eval]
      let τSub : Ty (e2eSig ℓ) :=
        .prod (CryptoVerification.E2E.Costed.sidT S) (.prod .nat CryptoVerification.E2E.Costed.bundleT)
      let sub : Var (τSub :: Γ) τSub := .zero
      let τPrin : Ty (e2eSig ℓ) :=
        .prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy
      let ρ2 : Env (τPrin :: τSub :: Γ) :=
        .cons (t := τPrin) uFound
          (.cons (t := τSub) (sidE.eval ρ, ((finValE (mkStepAPqxdhHooks ℓ P C K decT encT I₀) uE).eval ρ, bndE.eval ρ)) ρ)
      have hKosk := koskBundleOkCFuel_eval_false_of_bad (S := S) (C := C) (K := K) (Pt := Pt)
        (decT := decT) (encT := encT) (I₀ := I₀) hP nFuel
        (v stV) (.snd (.snd (v sub))) ρ2
        (by simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
          Expr.eval, Env.get, env_get_zero, env_get_succ, ρ2]; exact hInv)
        (by simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl,
          Expr.eval, Env.get, env_get_zero, env_get_succ, ρ2, sub]; exact hBad)
      rw [hKosk, pure_bind]
      simp only [rsE, rNoneE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_cons,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_v_refl, Expr.eval, Env.get, env_get_zero,
        Bool.not_false, ↓reduceIte, Comp.eval]

end Internal

open Internal

/-! ### Preservation of `BaseKeysInv` across all `prefixRedHalted` subprograms -/

private theorem baseKeysInv_of_setSess_or_Resp {ℓ : ℕ} {S : Setup} {P : Primitives}
    {st st' : (e2eKeyIndStateTy ℓ S).denote}
    (hInv : BaseKeysInv P st)
    (h1 : st'.2.1 = st.2.1) (h2 : st'.2.2.1 = st.2.2.1)
    (h3 : st'.2.2.2.1 = st.2.2.2.1) (h4 : st'.2.2.2.2.2.2.2.2.2.2 = st.2.2.2.2.2.2.2.2.2.2) :
    BaseKeysInv P st' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hInv.1
  · rw [h2]; exact hInv.2.1
  · rw [h3]; exact hInv.2.2.1
  · rw [h4]; exact hInv.2.2.2

private theorem recordRespCFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (rE : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S))
    (ρ : Env Γ) {st' : (e2eKeyIndStateTy ℓ S).denote}
    (hInv : BaseKeysInv P (stE.eval ρ))
    (hst' : st' ∈ support ((recordRespCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stE rE).eval ρ)) :
    BaseKeysInv P st' := by
  unfold recordRespCFuel letV bindV at hst'
  refine of_mem_support_ret_bind_eval hst' fun hst' => ?_
  refine of_mem_support_bind_eval hst' fun _ _ hst' => ?_
  refine of_mem_support_bind_eval hst' fun _ _ hst' => ?_
  refine of_mem_support_ret_eval hst' fun hst' => ?_
  subst hst'
  exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl

private theorem initPrin1KeyBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((initPrin1KeyBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold initPrin1KeyBFuel letV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun sec _ hout => ?_
  refine of_mem_support_bind_eval hout fun pk hpk hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  dsimp only [mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
    eval_e2eCryptoOp, env_get_zero, env_get_succ] at hpk
  rw [support_pure, Set.mem_singleton_iff] at hpk
  subst hout
  have hxb := e2eCryptoOps_eval_x25519Base_lossless ℓ hP.toWellFormedPrimitivesδ C K sec
  dsimp only [e2eCryptoOps] at hxb
  rw [hxb] at hpk
  refine ⟨?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  intro e he
  dsimp only [rsE, setPrinE, eLet, v, Ext.wk, Ext.refl, Ext.step, stPrin, Expr.eval, Env.get,
    env_get_zero, env_get_succ] at he
  rcases List.mem_cons.mp he with rfl | heOld
  · exact ⟨sec, by dsimp only; exact hpk⟩
  · exact hInv.1 e heOld

private theorem corruptBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((corruptBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold corruptBFuel letV caseOptV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_caseOpt_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun found hout => ?_)
  refine of_mem_support_ret_eval hout fun hout => ?_
  subst hout
  refine ⟨?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  intro e he
  dsimp only [rsE, setPrinE, eMap, peSetCorrE, peIkPk, eLet, v, Ext.wk, Ext.refl, Ext.step, stPrin,
    Expr.eval, env_get_zero, env_get_succ] at he
  rw [List.mem_map] at he
  obtain ⟨p0, hp0Take, hp0Eq⟩ := he
  have hp0 := hInv.1 p0 (List.mem_of_mem_take hp0Take)
  split_ifs at hp0Eq <;> (subst hp0Eq; exact hp0)

private theorem genSpkBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((genSpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold genSpkBFuel letV caseOptV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun uFound hout => ?_)
  refine of_mem_support_bind_eval hout fun spkSk _ hout => ?_
  refine of_mem_support_bind_eval hout fun spkPk hspkPk hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  dsimp only [mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
    eval_e2eCryptoOp, env_get_zero, env_get_succ] at hspkPk
  rw [support_pure, Set.mem_singleton_iff] at hspkPk
  subst hout
  have hxb := e2eCryptoOps_eval_x25519Base_lossless ℓ hP.toWellFormedPrimitivesδ C K spkSk
  dsimp only [e2eCryptoOps] at hxb
  rw [hxb] at hspkPk
  refine ⟨hInv.1, ?_, hInv.2.2.1, hInv.2.2.2⟩
  intro b hb
  dsimp only [rsE, setSpkE, eLet, v, Ext.wk, Ext.refl, Ext.step, stSpk, Expr.eval, Env.get,
    env_get_zero, env_get_succ] at hb
  rcases List.mem_cons.mp hb with rfl | hbOld
  · exact ⟨spkSk, by dsimp only; exact hspkPk⟩
  · exact hInv.2.1 b hbOld

private theorem genOpkBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (oE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_opk))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((genOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE oE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold genOpkBFuel letV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun opkSk _ hout => ?_
  refine of_mem_support_bind_eval hout fun opkPk hopkPk hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  dsimp only [mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
    eval_e2eCryptoOp, env_get_zero, env_get_succ] at hopkPk
  rw [support_pure, Set.mem_singleton_iff] at hopkPk
  subst hout
  have hxb := e2eCryptoOps_eval_x25519Base_lossless ℓ hP.toWellFormedPrimitivesδ C K opkSk
  dsimp only [e2eCryptoOps] at hxb
  rw [hxb] at hopkPk
  refine ⟨hInv.1, hInv.2.1, ?_, hInv.2.2.2⟩
  intro o ho
  dsimp only [rsE, setOpkE, eLet, v, Ext.wk, Ext.refl, Ext.step, stOpk, Expr.eval, Env.get,
    env_get_zero, env_get_succ] at ho
  rcases List.mem_cons.mp ho with rfl | hoOld
  · exact ⟨opkSk, by dsimp only; exact hopkPk⟩
  · exact hInv.2.2.1 o hoOld

private theorem initiateCFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT)
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((initiateCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE uE bndE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold initiateCFuel letV caseOptV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ite_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ite_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_caseOpt_eval hout
    (fun hout => of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  subst hout
  exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl

private theorem acceptOpkBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (oE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_opk))
    (hdrE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((acceptOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV kE jE oE hdrE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold acceptOpkBFuel letV caseOptV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun st2 hst2 hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  subst hout
  refine recordRespCFuel_pres_baseKeys (I₀ := I₀) nFuel _ _ _ ?_ hst2
  refine ⟨hInv.1, hInv.2.1, ?_, hInv.2.2.2⟩
  intro o ho
  dsimp only [setAcceptOpkE, eMap, oeSetConsE, oePk, eLet, v, Ext.wk, Ext.refl, Ext.step, stOpk,
    Expr.eval, env_get_zero, env_get_succ] at ho
  rw [List.mem_map] at ho
  obtain ⟨o0, ho0Take, ho0Eq⟩ := ho
  have ho0 := hInv.2.2.1 o0 (List.mem_of_mem_take ho0Take)
  split_ifs at ho0Eq <;> (subst ho0Eq; exact ho0)

private theorem setAcceptNoOpkE_pres_baseKeys {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)}
    {P : Primitives} {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr O Γ (e2eKeyIndStateTy ℓ S))
    (usedE : Expr O Γ _) (seenE : Expr O Γ _)
    (ρ : Env Γ) (hInv : BaseKeysInv P (stE.eval ρ)) :
    BaseKeysInv P ((setAcceptNoOpkE stE usedE seenE).eval ρ) := by
  unfold setAcceptNoOpkE eLet v
  exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl

set_option linter.unusedSimpArgs false in
private theorem acceptNoOpkBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (lE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_no_opk))
    (hdrE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT)
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((acceptNoOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV kE jE lE hdrE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold acceptNoOpkBFuel letV caseOptV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_bind_eval hout fun _ _ hout => ?_
  refine of_mem_support_bind_eval hout fun st2 hst2 hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  subst hout
  exact recordRespCFuel_pres_baseKeys (I₀ := I₀) nFuel _ _ _
    (setAcceptNoOpkE_pres_baseKeys _ _ _ _
      (by simp only [v, eval_v_refl, eval_v_cons, Expr.eval, Env.get, env_get_zero, env_get_succ];
          exact hInv))
    hst2

namespace Internal

theorem testBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((testBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold testBFuel letV caseOptV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_caseOpt_eval hout
    (fun hout => ?_)
    (fun _ hout => of_mem_support_ret_eval hout fun hout => by
      subst hout; exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl)
  exact of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => of_mem_support_ret_eval hout fun hout => by
      subst hout; exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl)

end Internal

open Internal

private theorem revealBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((revealBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold revealBFuel letV caseOptV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_caseOpt_eval hout
    (fun hout => ?_)
    (fun _ hout =>
      of_mem_support_ite_eval hout
        (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
        (fun h => of_mem_support_ret_eval h fun h => by
          subst h; exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl))
  exact of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout =>
      of_mem_support_ite_eval hout
        (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
        (fun h => of_mem_support_ret_eval h fun h => by
          subst h; exact baseKeysInv_of_setSess_or_Resp hInv rfl rfl rfl rfl))

private theorem registerB_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (skE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((registerB (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) stV skE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold registerB letV bindV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ite_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun hout => ?_)
  refine of_mem_support_bind_eval hout fun pk hpk hout => ?_
  refine of_mem_support_ret_eval hout fun hout => ?_
  dsimp only [mkStepAPqxdhHooks, v, Ext.wk, Ext.refl, Ext.step, Comp.eval, Expr.eval, Env.get,
    eval_e2eCryptoOp, env_get_zero, env_get_succ] at hpk
  rw [support_pure, Set.mem_singleton_iff] at hpk
  subst hout
  have hxb := e2eCryptoOps_eval_x25519Base_lossless ℓ hP.toWellFormedPrimitivesδ C K (skE.eval ρ)
  dsimp only [e2eCryptoOps] at hxb
  rw [hxb] at hpk
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, ?_⟩
  intro a ha
  dsimp only [rsE, setAdvE, eLet, v, Ext.wk, Ext.refl, Ext.step, stAdv, Expr.eval, Env.get,
    env_get_zero, env_get_succ] at ha
  rcases List.mem_cons.mp ha with rfl | haOld
  · exact ⟨skE.eval ρ, by dsimp only; exact hpk⟩
  · exact hInv.2.2.2 a haOld

namespace Internal

theorem revealSpkBFuel_pres_baseKeys {ℓ : ℕ} {S : Setup}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id))
    (jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (ρ.get stV))
    (hout : out ∈ support ((revealSpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold revealSpkBFuel letV caseOptV at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_caseOpt_eval hout
    (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
    (fun _ hout => ?_)
  refine of_mem_support_ret_eval hout fun hout => ?_
  subst hout
  refine ⟨hInv.1, ?_, hInv.2.2.1, hInv.2.2.2⟩
  intro b hb
  dsimp only [rsE, setSpkE, eMap, beSetRevE, beSpkPk, eLet, v, Ext.wk, Ext.refl, Ext.step, stSpk,
    Expr.eval, env_get_zero, env_get_succ] at hb
  rw [List.mem_map] at hb
  obtain ⟨b0, hb0Take, hb0Eq⟩ := hb
  have hb0 := hInv.2.1 b0 (List.mem_of_mem_take hb0Take)
  split_ifs at hb0Eq <;> (subst hb0Eq; exact hb0)

end Internal

open Internal

private theorem of_mem_support_caseSum_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b c : Ty S₀}
    {sumE : Expr O Γ (.sum a b)} {lC : Comp O I₀ (a :: Γ) c} {rC : Comp O I₀ (b :: Γ) c}
    {ρ : Env Γ} {v : c.denote} {R : Prop}
    (hv : v ∈ support ((Comp.caseSum sumE lC rC).eval ρ))
    (h1 : ∀ x, v ∈ support (lC.eval (.cons x ρ)) → R)
    (h2 : ∀ y, v ∈ support (rC.eval (.cons y ρ)) → R) : R := by
  dsimp only [Comp.eval] at hv
  generalize sumE.eval ρ = s at hv
  cases s with
  | inl x => exact h1 x hv
  | inr y => exact h2 y hv

namespace Internal

theorem pqxdh1KeyRealStepClampedC_pres_baseKeys {ℓ : ℕ} {S : Setup} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (hP : CryptoWellFormedPrimitivesδ P) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (qE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (ρ : Env Γ) {out : _}
    (hInv : BaseKeysInv P (stE.eval ρ))
    (hout : out ∈ support ((pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT I₀ nAdv stE qE).eval ρ)) :
    BaseKeysInv P out.2 := by
  unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG pqxdh1KeyRealBodyClampedG at hout
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_ret_bind_eval hout fun hout => ?_
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact initPrin1KeyBFuel_pres_baseKeys hP nAdv _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact corruptBFuel_pres_baseKeys nAdv _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact genSpkBFuel_pres_baseKeys hP nAdv _ _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact genOpkBFuel_pres_baseKeys hP nAdv _ _ _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · unfold initiateOpkBFuel at hout
    exact of_mem_support_ite_eval hout
      (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
      (fun h => initiateCFuel_pres_baseKeys nAdv _ _ _ _ _
        (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) h)
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · unfold initiateNoOpkBFuel at hout
    exact of_mem_support_ite_eval hout
      (fun h => of_mem_support_ret_eval h fun h => by subst h; exact hInv)
      (fun h => initiateCFuel_pres_baseKeys nAdv _ _ _ _ _
        (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) h)
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact acceptOpkBFuel_pres_baseKeys nAdv _ _ _ _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact acceptNoOpkBFuel_pres_baseKeys nAdv _ _ _ _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact testBFuel_pres_baseKeys nAdv _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · unfold ro1KeyRealB bindV at hout
    refine of_mem_support_bind_eval hout fun _ _ hout => ?_
    exact of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · unfold revealDh1KeyRealB at hout
    exact of_mem_support_ret_eval hout fun hout => by subst hout; exact hInv
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact revealBFuel_pres_baseKeys nAdv _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  refine of_mem_support_caseSum_eval hout (fun _ hout => ?_) fun _ hout => ?_
  · exact registerB_pres_baseKeys hP _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout
  · exact revealSpkBFuel_pres_baseKeys nAdv _ _ _ _
      (by dsimp only [v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]; exact hInv) hout

end Internal

end GuardedQueryBoundsAndSim

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi
