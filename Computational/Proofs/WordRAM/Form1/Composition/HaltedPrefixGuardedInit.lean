/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# Guarded 2-Stage Prefix `init` / `chDone` / `resume` Closers & Invariants (`HaltedPrefixGuardedInit`, D1 / #67)

Untrusted, proofs only (`Computational/Proofs/`). Part (a) of the 3-way split of
`HaltedPrefixGuardedPhaseSem`: auxiliary state invariants (`PrefixDrKeyLen32`,
`PrefixKiRespStInv`, `PrefixPreInstLen`, `emptyPrefixState`, `drvFlipState`, `DrvFlipPres`,
`PrefixStdInv`) and concrete `init`, `chDone`, and `resume` `gsupp` + invariant-carrying closers
on `haltedPurePrefixRed2Sat` and `haltedPurePrefixRed2Guarded` using single-phase
`gsupp_compUnInl2_inlR` / `gsupp_liftPureRed2_{init,resume}` (never constructing 6-phase tuples).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy emptyDrvStateHaltedE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Expr liftE2EExpr)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftRen liftTy renExpr
  wk1Expr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase (PrefixKeyLenAndClamps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PrefixInitOKFor
  PrefixResumeOKFor gsupp_compUnInl2_inlR gsupp_liftPureRed2_init gsupp_liftPureRed2_resume
  init_prefixReach1 lowerPrefixOpC lowerPrefixOpC_ret_of_qFree prefixOpIface
  resume_prefixReach2_and_ansPost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixKeyLenInv PrefixReach1 PrefixReach1Sem PrefixReach2 PrefixReach2Sem PrefixReachP
  PrefixStateSem prefixReach1_iff prefixReach2_iff prefixReachShp_le prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

section PhaseClosers

/-- Tight `≤ 32`-byte bound on all three components `(rk, (ck, pk))` of a `DRKey` tuple
(definitionally identical to `HaltedPrefixKiSem.DrKeyLen32`). -/
@[expose] def PrefixDrKeyLen32 (dk : List UInt8 × (List UInt8 × List UInt8)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Secret-key and `DRKey` `≤ 32`-byte invariant on `drvSt : (liftTy (e2eKeyIndStateTy ℓ S)).denote`
(definitionally identical to `HaltedPrefixKiSem.PrefixKiRespLenInv`). -/
@[expose] def PrefixKiRespStInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.1.length ≤ 32) ∧
    (∀ s ∈ st.2.2.2.2.1,
      PrefixDrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      PrefixDrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (∀ r ∈ st.2.2.2.2.2.1,
      PrefixDrKeyLen32 r.2.2.2.2.2.2.2.1 ∧
      PrefixDrKeyLen32 r.2.2.2.2.2.2.2.2.1)

/-- Stage-1 pre-pause `insts` length invariant (`k < nInst → s.1.2.2.2.1.length ≤ k`,
definitionally identical to `HaltedPrefixPreSem.PrefixPreInstLen`). -/
@[expose] def PrefixPreInstLen {S : Setup} {ℓ : ℕ} {Pt : Type} (k nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  k < nInst → s.1.2.2.2.1.length ≤ k

/-- Concrete empty state produced by `emptyDrvStateHaltedE (.bool false)` paired with `[]`. -/
@[expose] def emptyPrefixState (S : Setup) (ℓ : ℕ) (Pt : Type) :
    (PrefixExecSigmaTy S ℓ Pt).denote :=
  ((([], ([], ([], []))),
    ([], (([], []), ([], ([],
      ((false, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))),
        (false, false))))))), [])

/-- State update performed by `drvSetBitHaltedE (.fst .v0) .v2` in `resume`. -/
@[expose] def drvFlipState {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool) :
    (PrefixExecSigmaTy S ℓ Pt).denote :=
  ((s.1.1, (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, (s.1.2.2.2.2.1,
    (s.1.2.2.2.2.2.1, (flip, s.1.2.2.2.2.2.2.2))))))), s.2)

/-- Predicate asserting that a state invariant `R` is preserved when `resume` sets `drvBit := flip`. -/
@[expose] def DrvFlipPres {S : Setup} {ℓ : ℕ} {Pt : Type}
    (R : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  ∀ s flip, R s → R (drvFlipState s flip)

theorem prefixKeyLenAndClamps_of_stateSem {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart u : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : PrefixStateSem S ℓ b qStart u s) :
    PrefixKeyLenAndClamps (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s :=
  ⟨h.1, h.2.2.1⟩

theorem emptyPrefixState_kindGsInv (S : Setup) (ℓ : ℕ) (Pt : Type) :
    KindGsInv S ℓ (emptyPrefixState S ℓ Pt) :=
  fun _ hd => nomatch hd

theorem emptyPrefixState_preInstLen (S : Setup) (ℓ k nInst : ℕ) (Pt : Type) :
    PrefixPreInstLen k nInst (emptyPrefixState S ℓ Pt) :=
  fun _ => Nat.zero_le k

theorem emptyPrefixState_keyLenInv (S : Setup) (ℓ : ℕ) (Pt : Type) :
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (emptyPrefixState S ℓ Pt).1.2.2.2.2.2.1 := by
  simp only [emptyPrefixState, PrefixKeyLenInv, List.not_mem_nil, false_implies, implies_true,
    and_self]

theorem emptyPrefixState_kiRespStInv (S : Setup) (ℓ : ℕ) (Pt : Type) :
    PrefixKiRespStInv (S := S) (ℓ := ℓ) (Pt := Pt) (emptyPrefixState S ℓ Pt).1.2.2.2.2.2.1 := by
  simp only [emptyPrefixState, PrefixKiRespStInv, List.not_mem_nil, false_implies, implies_true,
    and_self]

theorem emptyPrefixState_keyLenAndClamps (S : Setup) (ℓ nInst : ℕ) (Pt : Type) :
    PrefixKeyLenAndClamps nInst (emptyPrefixState S ℓ Pt) :=
  ⟨emptyPrefixState_keyLenInv S ℓ Pt, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem DrvFlipPres.and {S : Setup} {ℓ : ℕ} {Pt : Type}
    {R₁ R₂ : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    (h₁ : DrvFlipPres R₁) (h₂ : DrvFlipPres R₂) :
    DrvFlipPres (fun s => R₁ s ∧ R₂ s) :=
  fun s flip h => ⟨h₁ s flip h.1, h₂ s flip h.2⟩

theorem drvFlipPres_kindGsInv (S : Setup) (ℓ : ℕ) {Pt : Type} :
    DrvFlipPres (KindGsInv S ℓ (Pt := Pt)) :=
  fun _ _ h => h

theorem drvFlipPres_drvSt {S : Setup} {ℓ : ℕ} {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) :
    DrvFlipPres (S := S) (ℓ := ℓ) (Pt := Pt) (fun s => R_st s.1.2.2.2.2.2.1) :=
  fun _ _ h => h

theorem drvFlipPres_keyLenAndClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ) :
    DrvFlipPres (PrefixKeyLenAndClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst) :=
  fun _ _ h => h

/-- Combined standard global state invariant `KindGsInv S ℓ ∧ PrefixKeyLenAndClamps nInst ∧ R_st drvSt`. -/
@[expose] def PrefixStdInv (S : Setup) (ℓ nInst : ℕ) {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  KindGsInv S ℓ s ∧
    PrefixKeyLenAndClamps nInst s ∧
    R_st s.1.2.2.2.2.2.1

theorem emptyPrefixState_stdInv (S : Setup) (ℓ nInst : ℕ) {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop)
    (h0 : R_st (emptyPrefixState S ℓ Pt).1.2.2.2.2.2.1) :
    PrefixStdInv S ℓ nInst R_st (emptyPrefixState S ℓ Pt) :=
  ⟨emptyPrefixState_kindGsInv S ℓ Pt, emptyPrefixState_keyLenAndClamps S ℓ nInst Pt, h0⟩

theorem drvFlipPres_stdInv (S : Setup) (ℓ nInst : ℕ) {Pt : Type}
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) :
    DrvFlipPres (PrefixStdInv S ℓ nInst R_st) :=
  (drvFlipPres_kindGsInv S ℓ).and
    ((drvFlipPres_keyLenAndClamps nInst).and (drvFlipPres_drvSt R_st))

private theorem mem_gsupp_retW_iff {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (x : t.denote) :
    x ∈ gsupp I A (wireEval (.ret e) ρ) ↔ x = e.eval ρ := by
  constructor
  · exact eq_of_mem_gsupp_retW A
  · rintro rfl
    simp [wireEval, gsupp]

/-- Generic `init` `gsupp` output-characterization predicate over `cInit`. -/
@[expose] def PrefixInitEqFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ out ∈ gsupp J A (wireEval cInit (.cons () .nil)),
    out = ((), emptyPrefixState S ℓ Pt)

/-- Exact `↔` `init` `gsupp` characterization over `cInit`. -/
@[expose] def PrefixInitIffFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ out,
    out ∈ gsupp J A (wireEval cInit (.cons () .nil)) ↔ out = ((), emptyPrefixState S ℓ Pt)

private theorem wireEval_guarded_init_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (ρ : Env [.unit]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).init ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.init) ρ) :=
  gsupp_liftPureRed2_init (W := SessG ℓ) MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)) A ρ

private theorem lower_ret_init_ctx_bridge {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (d : ∀ {Γ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env [.unit]) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (Comp.ret (Γ := [.unit]) (t := .prod .unit R_orig.σ)
          (.pair .unit (.pair (d (.bool false)) .nil)))) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (Comp.ret (Γ := [.unit]) (t := .prod .unit (PrefixExecSigmaTy S ℓ Pt))
          (.pair .unit (.pair (d (.bool false)) .nil)))) ρ) := rfl

private theorem init_gsupp_iff_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    (hgs : ∀ (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (ρ : Env [.unit]),
      gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cInit ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ret (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := prefixOpIface ℓ Pt MP w hw0)
            (.pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil))) ρ)) :
    PrefixInitIffFor S ℓ MP w hw0 cInit := by
  intro A out
  rw [hgs A (.cons () .nil)]
  let initE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  have hEval : initE.eval (.cons () .nil) = ((), emptyPrefixState S ℓ Pt) := rfl
  exact (mem_gsupp_retW_iff (AnsPred.inl A) initE (.cons () .nil) out).trans
    (by rw [hEval])

private theorem prefixInitEqFor_of_iff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    (hIff : PrefixInitIffFor S ℓ MP w hw0 cInit) :
    PrefixInitEqFor S ℓ MP w hw0 cInit :=
  fun A out hout => (hIff A out).1 hout

@[expose] def GuardedPrefixInitIff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixInitIffFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

/-- Concrete `init` `gsupp` output-characterization on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixInitEq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixInitEqFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

theorem guarded_init_gsupp_iff_empty {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixInitIff S ℓ MP qep w hw0 b qStart qDR qInst k := by
  refine init_gsupp_iff_for S ℓ MP w hw0 (fun A0 ρ => ?_)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let initE_orig : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit R_orig.σ) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  let initE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)
  have hInitEq : R_orig.init = .ret initE_orig := rfl
  exact (wireEval_guarded_init_eq S ℓ MP w hw0 R_orig A0 ρ).trans
    ((congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hInitEq).trans
      ((lower_ret_init_ctx_bridge S ℓ MP qep w hw0 b qStart qDR qInst k (AnsPred.inl A0)
          (@emptyDrvStateHaltedE S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) ρ).trans
        (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0) (wireEval c ρ))
          (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 initE rfl))))

theorem guarded_init_gsupp_eq_empty {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixInitEq S ℓ MP qep w hw0 b qStart qDR qInst k :=
  prefixInitEqFor_of_iff S ℓ MP w hw0
    (guarded_init_gsupp_iff_empty S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- Generic invariant-carrying `init` obligation over `cInit`. -/
@[expose] def PrefixInitInvOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ out ∈ gsupp J A (wireEval cInit (.cons () .nil)),
    PrefixReach1 S ℓ nIO b qStart qTot qTot out.2 ∧ R_all out.2 ∧ R_pre out.2

/-- Concrete invariant-carrying `init` obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixInitInvOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  PrefixInitInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all R_pre
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init

private theorem init_reach1_with_inv_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {cInit : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [.unit] (.prod .unit (PrefixExecSigmaTy S ℓ Pt))}
    (hR0 : R_all (emptyPrefixState S ℓ Pt))
    (hPre0 : R_pre (emptyPrefixState S ℓ Pt))
    (hReach0 : PrefixInitOKFor S ℓ MP w nIO hw0 b qStart qTot cInit)
    (hEq0 : PrefixInitEqFor S ℓ MP w hw0 cInit) :
    PrefixInitInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all R_pre cInit := by
  intro A out hout
  have hReach := hReach0 A out hout
  have hEq := hEq0 A out hout
  rw [hEq] at hReach ⊢
  exact ⟨hReach, hR0, hPre0⟩

/-- **Invariant-carrying `init` closer** on `haltedPurePrefixRed2Guarded`. -/
theorem guarded_init_reach1_with_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    {R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    (hR0 : R_all (emptyPrefixState S ℓ Pt))
    (hPre0 : R_pre (emptyPrefixState S ℓ Pt)) :
    GuardedPrefixInitInvOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot R_all R_pre :=
  init_reach1_with_inv_for S ℓ MP w nIO hw0 b qStart qTot hR0 hPre0
    (init_prefixReach1 S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot)
    (guarded_init_gsupp_eq_empty S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- **Stage-1 → Stage-2 `chDone` semantic transition (`PrefixReach1Sem m s → PrefixReach2Sem qTot s`)**. -/
theorem chDone_reach1Sem_to_reach2Sem {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (_hm : m ≤ qTot) (hs : PrefixReach1Sem S ℓ b qStart qTot m s) :
    PrefixReach2Sem S ℓ b qStart qTot qTot s :=
  ⟨le_rfl, prefixStateSem_mono (by omega : qTot - m ≤ qTot + 1 + (qTot - qTot)) hs.2⟩

/-- **Stage-1 → Stage-2 `chDone` full reachability transition (`PrefixReach1 m s → PrefixReach2 qTot s`)**. -/
theorem chDone_reach1_to_reach2 {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} [BitCodec Pt] {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m ≤ qTot) (hs : PrefixReach1 S ℓ nIO b qStart qTot m s) :
    PrefixReach2 S ℓ nIO b qStart qTot qTot s := by
  obtain ⟨hShp, hSem⟩ := (prefixReach1_iff S ℓ nIO b qStart qTot m s).1 hs
  exact (prefixReach2_iff S ℓ nIO b qStart qTot qTot s).2
    ⟨sat_mono (aEnc ℓ Pt) _ _ _ s
       (prefixReachShp_le S ℓ nIO (by omega : qTot - m ≤ qTot + 1 + (qTot - qTot))) hShp,
     chDone_reach1Sem_to_reach2Sem hm hSem⟩

/-- **Stage-1 → Stage-2 `chDone` invariant-carrying transition**: preserves `R_all` on unchanged `s`. -/
theorem chDone_reach1_to_reach2_with_inv {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget}
    {qStart qTot m : ℕ} {Pt : Type} [BitCodec Pt]
    {R_all R_pre : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m ≤ qTot)
    (hs : PrefixReach1 S ℓ nIO b qStart qTot m s ∧ R_all s ∧ R_pre s) :
    PrefixReach2 S ℓ nIO b qStart qTot qTot s ∧ R_all s :=
  ⟨chDone_reach1_to_reach2 hm hs.1, hs.2.1⟩

private theorem qFree_renExpr_local {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
      (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t),
      qFree tbl (renExpr f e) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op o a => by simp only [renExpr, qFree, qFree_renExpr_local tbl f a]
  | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a | _, _, _, f, .not a
  | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a | _, _, _, f, .inr a
  | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a =>
      qFree_renExpr_local tbl f a
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
      simp only [renExpr, qFree, qFree_renExpr_local tbl f a, qFree_renExpr_local tbl f b]
  | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b | _, _, _, f, .mapB _ a b
  | _, _, _, f, .letE a b => by
      simp only [renExpr, qFree, qFree_renExpr_local tbl f a, qFree_renExpr_local tbl (liftRen f) b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      simp only [renExpr, qFree, qFree_renExpr_local tbl f a, qFree_renExpr_local tbl f b,
        qFree_renExpr_local tbl f c]
  | _, _, _, f, .caseOpt a b c => by
      simp only [renExpr, qFree, qFree_renExpr_local tbl f a, qFree_renExpr_local tbl f b,
        qFree_renExpr_local tbl (liftRen f) c]
  | _, _, _, f, .caseSum a b c => by
      simp only [renExpr, qFree, qFree_renExpr_local tbl f a, qFree_renExpr_local tbl (liftRen f) b,
        qFree_renExpr_local tbl (liftRen f) c]
  | _, _, _, f, .foldrB _ a b c => by
      simp only [renExpr, qFree, qFree_renExpr_local tbl f a, qFree_renExpr_local tbl f b,
        qFree_renExpr_local tbl (liftRen (liftRen f)) c]

private theorem qFree_liftE2EExpr_of_noOps_local {ℓ : ℕ} {Pt : Type}
    {P : _root_.SignalPqxdh.Primitives} {C : _root_.CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) T') :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      ExprOps (fun _ => False) e → qFree tbl (liftE2EExpr (Pt := Pt) e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => nomatch h.1
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_liftE2EExpr_of_noOps_local tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [liftE2EExpr, qFree, qFree_liftE2EExpr_of_noOps_local tbl a h.1,
        qFree_liftE2EExpr_of_noOps_local tbl b h.2, Bool.and_self]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [liftE2EExpr, qFree, qFree_liftE2EExpr_of_noOps_local tbl a h.1,
        qFree_liftE2EExpr_of_noOps_local tbl b h.2.1, qFree_liftE2EExpr_of_noOps_local tbl c h.2.2,
        Bool.and_self]

/-- Generic `resume` `gsupp` output-characterization predicate over `cRes`. -/
@[expose] def PrefixResumeEqFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (pv : Option ℕ) (flip : Bool),
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      rs = ((Sum.inl (Sum.inr pv) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote),
        drvFlipState s flip)

/-- Exact `↔` `resume` `gsupp` characterization over `cRes`. -/
@[expose] def PrefixResumeIffFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (pv : Option ℕ) (flip : Bool) rs,
    rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))) ↔
      rs = ((Sum.inl (Sum.inr pv) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote),
        drvFlipState s flip)

private theorem wireEval_guarded_resume_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, R.π, .bool]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).resume ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.resume) ρ) :=
  gsupp_liftPureRed2_resume (W := SessG ℓ) MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)) A ρ

private theorem gsupp_wireEval_rpG_resume_ctx {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [(haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ,
       (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ))
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
        (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)) c ρ) =
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval c ρ) := rfl

private theorem lower_ret_drvSetBit_ctx_bridge {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (d : ∀ {Γ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt) →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool →
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (Comp.ret
          (Γ := [R_orig.σ, R_orig.π, .bool])
          (t := .prod (e2eTargetGameCodec S ℓ Pt).R R_orig.σ)
          (.pair (.inl (.inr (.var (.succ .zero))))
            (.pair (d (.fst (.var .zero)) (.var (.succ (.succ .zero))))
              (.snd (.var .zero)))))) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (Comp.ret
          (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
          (t := .prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
          (.pair (.inl (.inr (.var (.succ .zero))))
            (.pair (d (.fst (.var .zero)) (.var (.succ (.succ .zero))))
              (.snd (.var .zero)))))) ρ) := rfl

private theorem resume_gsupp_iff_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hgs : ∀ (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
      (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]),
      gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cRes ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ret
            (t := .prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))
            (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (I := prefixOpIface ℓ Pt MP w hw0)
            (.pair (.inl (.inr (.var (.succ .zero))))
              (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
                (.snd (.var .zero))))) ρ)) :
    PrefixResumeIffFor S ℓ MP w hw0 cRes := by
  intro A s pv flip rs
  rw [hgs A (.cons s (.cons pv (.cons flip .nil)))]
  let resE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  have hEvalEq :
      resE.eval (.cons s (.cons pv (.cons flip .nil))) =
        ((Sum.inl (Sum.inr pv) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote),
          drvFlipState s flip) := rfl
  exact ⟨fun h => (eq_of_mem_gsupp_retW (AnsPred.inl A) h).trans hEvalEq,
    fun h => (mem_gsupp_retW_iff (AnsPred.inl A) resE (.cons s (.cons pv (.cons flip .nil))) rs).2
      (h.trans hEvalEq.symm)⟩

private theorem prefixResumeEqFor_of_iff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hIff : PrefixResumeIffFor S ℓ MP w hw0 cRes) :
    PrefixResumeEqFor S ℓ MP w hw0 cRes :=
  fun A s pv flip rs hrs => (hIff A s pv flip rs).1 hrs

@[expose] def GuardedPrefixResumeIff {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixResumeIffFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

/-- Concrete `Rp'.resume` `gsupp` output-characterization on `haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixResumeEq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) : Prop :=
  PrefixResumeEqFor S ℓ MP w hw0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

theorem guarded_resume_gsupp_iff_flip {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixResumeIff S ℓ MP qep w hw0 b qStart qDR qInst k := by
  refine resume_gsupp_iff_for S ℓ MP w hw0 (fun A0 ρ => ?_)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let resE_orig : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [R_orig.σ, R_orig.π, .bool]
      (.prod (e2eTargetGameCodec S ℓ Pt).R R_orig.σ) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  let resE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) :=
    .pair (.inl (.inr (.var (.succ .zero))))
      (.pair (drvSetBitHaltedE (.fst (.var .zero)) (.var (.succ (.succ .zero))))
        (.snd (.var .zero)))
  have hResEq : R_orig.resume = .ret resE_orig := rfl
  have hqfDrv :
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (drvSetBitHaltedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT)
          (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
          (.fst (.var .zero)) (.var (.succ (.succ .zero)))) = true := by
    dsimp only [drvSetBitHaltedE, lift1Expr, wk1Expr]
    simp only [qFree, Bool.and_self, Bool.true_and]
    rw [qFree_renExpr_local]
    exact qFree_liftE2EExpr_of_noOps_local (modelRawTbl ℓ Pt (SessG ℓ) MP) _
      (by simp [drvSetBitE, ExprOps])
  have hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) resE = true := by
    simp only [resE, qFree, hqfDrv, Bool.and_self]
  exact (gsupp_wireEval_rpG_resume_ctx S ℓ MP qep w hw0 b qStart qDR qInst k A0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume ρ).trans
    ((wireEval_guarded_resume_eq S ℓ MP w hw0 R_orig A0 ρ).trans
      ((congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hResEq).trans
        ((lower_ret_drvSetBit_ctx_bridge S ℓ MP qep w hw0 b qStart qDR qInst k (AnsPred.inl A0)
            (@drvSetBitHaltedE S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) ρ).trans
          (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A0) (wireEval c ρ))
            (lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 resE hqf)))))

/-- **Concrete `Rp'.resume` `gsupp` closer** on `haltedPurePrefixRed2Guarded`. -/
theorem guarded_resume_gsupp_eq_flip {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    GuardedPrefixResumeEq S ℓ MP qep w hw0 b qStart qDR qInst k :=
  prefixResumeEqFor_of_iff S ℓ MP w hw0
    (guarded_resume_gsupp_iff_flip S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- Generic invariant-carrying `resume` (`t`-indexed) obligation over `cRes`. -/
@[expose] def PrefixResumeInvOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ t pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    PrefixReachP S ℓ nIO b qStart qTot t pv s ∧ R_all s →
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      (PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2 ∧ R_all rs.2) ∧
        PrefixHandleAnsPost ℓ (qTot + 1) rs.1

/-- Generic invariant-carrying `resume` (`∃ t`-packaged) obligation over `cRes`. -/
@[expose] def PrefixResumeInvExOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop)
    (cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0
  ∀ A : AnsPred J, ∀ pv (s : (PrefixExecSigmaTy S ℓ Pt).denote) (flip : Bool),
    ((∃ t₀, PrefixReachP S ℓ nIO b qStart qTot t₀ pv s) ∧ R_all s) →
    ∀ rs ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons flip .nil)))),
      (PrefixReach2 S ℓ nIO b qStart qTot qTot rs.2 ∧ R_all rs.2) ∧
        PrefixHandleAnsPost ℓ (qTot + 1) rs.1

/-- Concrete invariant-carrying `resume` (`t`-indexed) obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixResumeInvOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

/-- Concrete invariant-carrying `resume` (`∃ t`-packaged) obligation on `Rp' := haltedPurePrefixRed2Guarded`. -/
@[expose] def GuardedPrefixResumeInvExOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop) : Prop :=
  PrefixResumeInvExOKFor S ℓ MP w nIO hw0 b qStart qTot R_all
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume

private theorem resume_reach2_and_ansPost_with_inv_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hFlip : DrvFlipPres R_all)
    (hRes0 : PrefixResumeOKFor S ℓ MP w nIO hw0 b qStart qTot cRes)
    (hEq0 : PrefixResumeEqFor S ℓ MP w hw0 cRes) :
    PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all cRes := by
  intro A t pv s flip hs rs hrs
  obtain ⟨hR2, hAns⟩ := hRes0 A t pv s flip hs.1 rs hrs
  have hEq := hEq0 A s pv flip rs hrs
  refine ⟨⟨hR2, ?_⟩, hAns⟩
  rw [hEq]
  exact hFlip s flip hs.2

private theorem resume_reach2_and_ansPost_with_inv_ex_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qTot : ℕ)
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop}
    {cRes : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hMain : PrefixResumeInvOKFor S ℓ MP w nIO hw0 b qStart qTot R_all cRes) :
    PrefixResumeInvExOKFor S ℓ MP w nIO hw0 b qStart qTot R_all cRes := by
  intro A pv s flip ⟨⟨t₀, ht₀⟩, hR⟩ rs hrs
  exact hMain A t₀ pv s flip ⟨ht₀, hR⟩ rs hrs

/-- **Invariant-carrying `resume` closer (`t`-indexed `PrefixReachP`)** on
`haltedPurePrefixRed2Guarded`. -/
theorem guarded_resume_reach2_and_ansPost_with_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (qTot + 1))
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} (hFlip : DrvFlipPres R_all) :
    GuardedPrefixResumeInvOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot R_all :=
  resume_reach2_and_ansPost_with_inv_for S ℓ MP w nIO hw0 b qStart qTot hFlip
    (resume_prefixReach2_and_ansPost S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot hqStart)
    (guarded_resume_gsupp_eq_flip S ℓ MP qep w hw0 b qStart qDR qInst k)

/-- **Invariant-carrying `resume` closer (`∃ t`-packaged)** on `haltedPurePrefixRed2Guarded`. -/
theorem guarded_resume_reach2_and_ansPost_with_inv_ex {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hqStart : qStart ≤ 2 ^ 32 + (qTot + 1))
    {R_all : (PrefixExecSigmaTy S ℓ Pt).denote → Prop} (hFlip : DrvFlipPres R_all) :
    GuardedPrefixResumeInvExOK S ℓ MP qep w nIO hw0 b qStart qDR qInst k qTot R_all :=
  resume_reach2_and_ansPost_with_inv_ex_for S ℓ MP w nIO hw0 b qStart qTot
    (guarded_resume_reach2_and_ansPost_with_inv S ℓ MP qep w nIO hw0
      b qStart qDR qInst k qTot hqStart hFlip)

end PhaseClosers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
