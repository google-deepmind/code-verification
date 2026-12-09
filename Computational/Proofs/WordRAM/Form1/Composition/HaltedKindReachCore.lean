/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindReach`, `compKindAnsPred`, `lowerKindE`, `lowerKindC` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`e2eTargetGameCodecSat`, `haltedPureKindRedSat` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`haltedDrStepOps` in exported signatures)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import (`onlineClampedBudget` in exported signatures)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`haltedStepLocalSmGenC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Core `gsupp` & Subprogram `KindReach` Preservation Lemmas (`HaltedKindReachCore`, D1, #66 P2)

Untrusted, proofs only (`Computational/Proofs/`). Provides `KindReach.prin_pk_le`, `gsupp`
combinators on `lowerKindC`, unconditional `kindReach_init_holds` / `kindReach_mirror_holds`, and
the `kindReach_handle_of_arms` dispatcher.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E (bhCtlUnStart e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open _root_.ReductionDsl (AtomicBaseUnif BV256 Comp E2EKeyIndTag Env Expr FinT Iface Ops Sig Ty
  UniformSamplerTag Var atomicE2EOps atomicPureOps atomicSig e2eKeyIndTargetIface keyIndQT
  keyIndQdec keyIndQenc keyIndRT keyIndRdec liftRen sidT sidV smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy emptyDrvStateAtomicE
  finishStartSpkHaltedClampedC finishStartSpkHaltedClampedE initKindC kiQueryOkClampedE
  liftE2EExpr liftLet1E mirrorClampedBodyE mirrorClampedE prepStartSpkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (mkAtomicRevealSpkSkE mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (mirBody_eval_rest
  mirBody_sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
  (haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC lowerKindC_bind lowerKindC_caseOpt_nq
    lowerKindC_caseOpt_pure lowerKindC_caseSum_pure lowerKindC_ite_nq lowerKindC_ite_pure
    lowerKindC_query_pure lowerKindC_ret lowerKindC_sample_pure lowerKindE lowerKindE_pure
    pureifyExpr pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach KindReach.step_noop
  ghostSnapWFW_mono isPureE2EOp_of_qFree kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (wireEval_renameM)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_pbytes_length)

/-! ## §1. Principal Public-Key Width Projection from `KindReach` -/

/-- Every registered principal entry `x ∈ s.1.1.1` in a `KindReach` state has byte length
`≤ 2 ^ 14` and `≤ 14563`. -/
theorem KindReach.prin_pk_le {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} [BitCodec Pt]
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot m s) :
    ∀ x ∈ s.1.1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ 14563 := by
  intro x hx
  obtain ⟨hblk, hbits⟩ : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) x.2 :=
    (h.2.1.1.1.2 x hx).2
  change (x.2.length + 31) / 32 ≤ 500 at hblk
  change (aEnc ℓ Pt (.pbytes 32) x.2).length ≤ 2 ^ 17 at hbits
  rw [aEnc_pbytes_length ℓ Pt 32 x.2] at hbits
  have h14 : (2 : ℕ) ^ 14 = 16384 := by norm_num
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [h14]; omega

/-! ## §2. `gsupp` Monotonicity & Guard-Oblivious `lowerKindC` Branching -/

open Classical in
theorem gsupp_mono_ansPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {J : Iface S₀ T}
    {A₁ A₂ : AnsPred J} (hA : ∀ g x y, A₁ g x y → A₂ g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α) :
    gsupp J A₁ oa ⊆ gsupp J A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q _ ih =>
    intro z hz; rcases q with u | ⟨g, x⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨v, hv, hmx⟩ := hz; exact ⟨v, hv, ih v hmx⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hmx⟩ := hz; refine ⟨y, hy, ?_⟩
      by_cases h1 : A₁ g x y
      · rw [ite_eq_left h1] at hmx; rw [ite_eq_left (hA g x y h1)]; exact ih y hmx
      · rw [ite_eq_right h1] at hmx; simp at hmx

private theorem wireEval_wk1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (c : Comp O J Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval (Comp.wk1 (a := a) c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c (fun ⦃_⦄ v => .succ v) ρ (.cons x ρ) (fun _ _ => rfl)

private theorem wireEval_liftRen_wk1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O J (a :: Γ) t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := b) v)))
      (.cons x (.cons y ρ)) = wireEval c (.cons x ρ) :=
  wireEval_renameM c (liftRen (fun ⦃_⦄ v => .succ v)) (.cons x ρ) (.cons x (.cons y ρ))
    (fun _ v => by cases v <;> rfl)

/-- Any `v` in `gsupp` of `lowerKindC (.ite b c d)` lies in `gsupp` of `lowerKindC c` or
`lowerKindC d`. -/
theorem gsupp_lowerKindC_ite {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw (.ite b c d)) ρ)) :
    v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ) ∨
      v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw d) ρ) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = true
  · rw [lowerKindC_ite_pure S ℓ MP w hw b c d (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)] at hv
    dsimp only [wireEval] at hv; split at hv
    · exact .inl hv
    · exact .inr hv
  · rw [lowerKindC_ite_nq S ℓ MP w hw b c d (Bool.eq_false_iff.2 hq)] at hv
    obtain ⟨bv, _, hbr⟩ := mem_gsupp_bind hv
    cases bv
    · exact .inr (by simpa only [wireEval, Expr.eval, Env.get, wireEval_wk1, Bool.false_eq_true, ↓reduceIte] using hbr)
    · exact .inl (by simpa only [wireEval, Expr.eval, Env.get, wireEval_wk1, ↓reduceIte] using hbr)

/-- Any `v` in `gsupp` of `lowerKindC (.caseOpt e n s)` lies in `gsupp` of `lowerKindC n` or
`lowerKindC s` at `.cons x ρ`. -/
theorem gsupp_lowerKindC_caseOpt {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw (.caseOpt e n s)) ρ)) :
    v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw n) ρ) ∨
      ∃ x : a.denote,
        v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
          (wireEval (lowerKindC S ℓ MP w hw s) (.cons x ρ)) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true
  · have he := isPureE2EOp_of_qFree (keyIndSpec S) MP e hq
    rw [lowerKindC_caseOpt_pure S ℓ MP w hw e n s he] at hv
    dsimp only [wireEval] at hv
    rcases hp : (pureifyExpr e he).eval ρ with _ | x <;> rw [hp] at hv
    · exact .inl hv
    · exact .inr ⟨x, hv⟩
  · rw [lowerKindC_caseOpt_nq S ℓ MP w hw e n s (Bool.eq_false_iff.2 hq)] at hv
    obtain ⟨ev, _, hbr⟩ := mem_gsupp_bind hv
    cases ev with
    | none => exact .inl (by simpa only [wireEval, Expr.eval, Env.get, wireEval_wk1] using hbr)
    | some x => exact .inr ⟨x, by simpa only [wireEval, Expr.eval, Env.get, wireEval_liftRen_wk1] using hbr⟩

/-! ## §3. `.keyInd` Answer Cap & Game Query Input Cap Helpers -/

theorem compKindAnsPred_keyInd_encode_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (kqV : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) (krV : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote)
    (hA : compKindAnsPred S ℓ Pt MP w hw (2 ^ 17) (.inl (.inr (.inr .keyInd))) kqV krV) :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) krV)).length ≤ 2 ^ 17 :=
  (shortAnsAt_kindWire_iff S ℓ Pt (fun _ => 2 ^ 17)
    ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) kqV)
    ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inr (.inr .keyInd))) kqV krV)).1 hA

theorem bhDomain_ki_encode_le {S : Setup} {ℓ nIO : ℕ} (kq : KeyIndQuery S)
    (hQ : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    (BitCodec.encode kq).length ≤ nIO := by
  change (false :: false :: BitCodec.encode kq).length ≤ nIO at hQ
  simp only [List.length_cons] at hQ; omega

/-! ## §4. Unconditional `init` & `mirror` `KindReach` Preservation -/

private theorem satNil {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {s : Computational.Proofs.WordRAM.Compile.NatRange.Shp (.list t)} :
    Sat enc (.list t) s [] :=
  ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩

private theorem haltedPureKindRedSat_init_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    @Eq (Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin))
        [.unit] (.prod .unit (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))))
      (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init
      (lowerKindC S ℓ MP w (hwPos hWin)
        (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))) :=
  (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).1

/-- **Unconditional `init` `KindReach` preservation.** -/
theorem kindReach_init_holds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst qTot : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin))) :
    let J := compKindIface S ℓ Pt MP w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    ∀ v ∈ gsupp J A (wireEval Rk.init (.cons () .nil)),
      KindReach S ℓ nIO b qStart qTot qTot v.2 := by
  intro J Rk v hv
  let hw := hwPos hWin
  let v' : Unit × ((drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) := v
  have hv' : v' ∈ gsupp J A (wireEval
      (lowerKindC S ℓ MP w hw
        (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))) :
          Comp _ _ [.unit] (.prod .unit (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))))
      (.cons () .nil)) := by
    rw [← haltedPureKindRedSat_init_eq S ℓ MP qep w hWin b qStart qDR qInst]; exact hv
  change KindReach S ℓ nIO b qStart qTot qTot v'.2
  rw [lowerKindC_bind, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w hw _ .unit (by trivial), lowerKindC_ret,
    lowerKindE_pure S ℓ MP w hw _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hv'
  dsimp only [wireEval] at hv'
  obtain ⟨_, hdrv, hvRet⟩ := mem_gsupp_bind hv'
  obtain ⟨_, _, hdrvRet⟩ := mem_gsupp_bind hdrv
  rw [mem_gsupp_pure hdrvRet] at hvRet; rw [mem_gsupp_pure hvRet]
  erw [pureifyExpr_eval, pureifyExpr_eval]
  simp only [emptyDrvStateAtomicE, Expr.eval, Env.get]
  exact ⟨le_rfl,
    ⟨⟨satNil, satNil, satNil, satNil⟩, satNil, ⟨satNil, satNil⟩, satNil, satNil,
      ⟨trivial, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil⟩,
      trivial, trivial⟩,
    fun _ hd => absurd hd List.not_mem_nil,
    ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩,
    fun _ hsh => absurd hsh List.not_mem_nil⟩

/-- **`Fits w`-free `mirrorClampedE` `KindReach` preservation** at `onlineClampedBudget b`. -/
theorem kindReach_mirror_holds {Pt : Type} [BitCodec Pt]
    {S : Setup} (hS : SetupFits32 S) {ℓ nIO : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart qTot m : ℕ)
    {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
      .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0))
    (hm : m < qTot)
    (hR : KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))))
    (hq : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ nIO)
    (hr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ 2 ^ 17) :
    KindReach S ℓ nIO b qStart qTot m
      ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) (.fst .v3) .v1 .v0).eval ρ,
       (ρ.get (.succ (.succ (.succ .zero)))).2) := by
  let b_on := onlineClampedBudget b
  let k := qTot - (m + 1)
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  let s := ρ.get (.succ (.succ (.succ .zero)))
  have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b_on (.fst .v3) .v1 .v0).eval ρ =
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b_on)).eval
        (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil) := by
    simp only [mirrorClampedE, liftLet1E, Expr.eval]; exact Expr.wkTop1_eval _ _ _
  rw [hev]
  obtain ⟨_, hdrv, hgs, hsh, htr⟩ := hR
  have hsat := mirBody_sat (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S hS b_on nIO (nInst + 1) k
    (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil) hdrv hq hr
  rw [← show qTot - m = k + 1 by dsimp only [k]; omega] at hsat
  have hrest := mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b_on
    (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil)
  have hk_le : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  exact ⟨by omega, hsat,
    fun d hd gs hgs0 => let hd' : d ∈ s.1.2.2.2.1 := hrest ▸ hd
      ⟨ghostSnapWFW_mono hk_le (hgs d hd' gs hgs0).1, ghostSnapWFW_mono hk_le (hgs d hd' gs hgs0).2⟩,
    sat_mono (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) _ _ _ ⟨min_le_min_left _ hk_le, kindSessHShp_le ℓ hk_le⟩ hsh,
    htr⟩

/-! ## §5. Active Subprogram `gsupp` `KindReach` Obligations & Outer `Rk.handle` Dispatcher -/

/-- Context of `finishStartSpkHaltedC` inside `kindStartStepHaltedC`. -/
abbrev finishStartCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  BV256 (ℓ := ℓ) (Pt := Pt) :: keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) ::
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

/-- Semantic `gsupp` `KindReach` preservation for `finishStartSpkHaltedClampedE` (`start = some` arm). -/
def FinishStartReachOK (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (b : QueryBudget) (nIO qStart qTot : ℕ) : Prop :=
  let J := compKindIface S ℓ Pt MP w (hwPos hWin)
  let A17 := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) (ρ : Env (finishStartCtx S ℓ Pt Γ')),
    m < qTot →
    KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 →
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 →
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17 →
    ∀ v ∈ gsupp J A17 (wireEval (lowerKindE S ℓ MP w (hwPos hWin)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)) ρ),
      KindReach S ℓ nIO b qStart qTot m v.2

/-- Context of `haltedStepLocalSmGenC` inside `kindHandleHalted`. -/
abbrev haltedStepCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod .nat (atomicSmQT ℓ Pt) :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

/-- Semantic `gsupp` `KindReach` preservation for `haltedStepLocalSmGenC` (`sm` arm). -/
def HaltedStepReachOK (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (b : QueryBudget) (nIO qStart qInst qep qTot : ℕ) : Prop :=
  let J := compKindIface S ℓ Pt MP w (hwPos hWin)
  let A17 := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) (ρ : Env (haltedStepCtx S ℓ Pt Γ')),
    m < qTot → KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) →
    (∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) →
    ∀ v ∈ gsupp J A17 (wireEval (lowerKindC S ℓ MP w (hwPos hWin)
      (haltedStepLocalSmGenC (S := S)
        (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep
        .v1 (.fst .v0) (.snd .v0))) ρ),
      KindReach S ℓ nIO b qStart qTot m v.2

private theorem mirrorClampedE_pure {S : Setup} {ℓ : ℕ} {Pt : Type}
    (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget)
    {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))} :
    ExprOps IsPureE2EOp
      (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b
        (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
          .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)
        (.fst .v3) .v1 .v0) := by
  have hno : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      ExprOps (fun _ => False) e → ExprOps IsPureE2EOp e := fun e => by
    induction e <;> simp only [ExprOps] <;> first | (intro h; exact h.1.elim) | tauto
  simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, ExprOps,
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM]
  exact ⟨⟨trivial, trivial, trivial⟩, hno _ (HaltedKindV2Base.mirBody_noOps S b)⟩

private def explicitKindHandleC {Pt : Type} (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qInst : ℕ) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt)
      [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))) :=
  let b_on := onlineClampedBudget b
  .caseSum .v1
    (.caseSum .v0
      (.ite (kiQueryOkClampedE b_on qStart (.fst .v2) .v0)
        (.bind (.query E2EKeyIndTag.keyInd .v0)
          (.ret (.pair (.inl (.inl .v0)) (.pair (mirrorClampedE b_on (.fst .v3) .v1 .v0) (.snd .v3)))))
        (.ret (.pair (.inl (.inl (.inl .unit))) .v2)))
      (.bind (.bind (.ret (.pair .v2 .v0))
          (.caseOpt (prepStartSpkClampedE b_on qStart (.fst (.fst .v0)) (.snd .v0))
            (.ret (.pair .none (.fst .v0)))
            (.bind (.query E2EKeyIndTag.keyInd (mkAtomicTestSessionE (.snd .v1)))
              (.ite (Computational.Proofs.E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE .v0)
                (.bind (.query E2EKeyIndTag.keyInd (mkAtomicRevealSpkSkE .v1))
                  (.bind (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
                    (finishStartSpkHaltedClampedC b_on qStart
                      (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
                (.ret (.pair .none (.fst .v2)))))))
        (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
    (.bind (haltedStepLocalSmGenC
        (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))

private theorem haltedPureKindRedSat_handle_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    @Eq (Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin))
        [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q]
        (.prod (e2eTargetGameCodec S ℓ Pt).R (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))))
      (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle
      (lowerKindC S ℓ MP w (hwPos hWin) (explicitKindHandleC S ℓ MP qep b qStart qInst)) :=
  (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.1

attribute [local irreducible] lowerKindC lowerKindE

private theorem gsupp_lowerKindC_ret_pure {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw (.ret e)) ρ))
    (he : ExprOps IsPureE2EOp e) : v = e.eval ρ := by
  rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e he] at hv
  exact (mem_gsupp_pure hv).trans (pureifyExpr_eval e he ρ)

private theorem gsupp_lowerKindC_caseSum_inl {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw (.caseSum e l r)) ρ))
    (he : ExprOps IsPureE2EOp e) {x : a.denote} (hx : e.eval ρ = Sum.inl x) :
    v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw l) (.cons x ρ)) := by
  rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he] at hv
  dsimp only [wireEval] at hv; rwa [(pureifyExpr_eval e he ρ).trans hx] at hv

private theorem gsupp_lowerKindC_caseSum_inr {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw (.caseSum e l r)) ρ))
    (he : ExprOps IsPureE2EOp e) {y : b.denote} (hy : e.eval ρ = Sum.inr y) :
    v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw r) (.cons y ρ)) := by
  rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he] at hv
  dsimp only [wireEval] at hv; rwa [(pureifyExpr_eval e he ρ).trans hy] at hv

/-- **Outer `Rk.handle` `gsupp` `KindReach` dispatcher.** -/
theorem kindReach_handle_of_arms {Pt : Type} [BitCodec Pt]
    (S : Setup) (hS : SetupFits32 S) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w nIO : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qDR qInst qTot : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (hA : ∀ g x y, A g x y → compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17) g x y)
    (hFinStart : FinishStartReachOK S ℓ w Pt MP hWin b nIO qStart qTot)
    (hStepSm : HaltedStepReachOK S ℓ w Pt MP hWin b nIO qStart qInst qep qTot) :
    let J := compKindIface S ℓ Pt MP w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m s, m < qTot → KindReach S ℓ nIO b qStart qTot (m + 1) s →
      ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO →
        ∀ v ∈ gsupp J A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
          KindReach S ℓ nIO b qStart qTot m v.2 := by
  intro J Rk Cd m s hm hR t hQin v hv
  let hw := hwPos hWin
  let A17 := compKindAnsPred S ℓ Pt MP w hw (2 ^ 17)
  let s' : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote := s
  let q' : (e2eTargetGameCodec S ℓ Pt).Q.denote := Cd.qenc t
  let v' : (e2eTargetGameCodec S ℓ Pt).R.denote ×
      ((drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) := v
  have hv17 : v' ∈ gsupp J A17 (wireEval
      (lowerKindC S ℓ MP w hw (explicitKindHandleC S ℓ MP qep b qStart qInst))
      (.cons s' (.cons q' .nil))) := by
    rw [← haltedPureKindRedSat_handle_eq S ℓ MP qep w hWin b qStart qDR qInst]
    exact gsupp_mono_ansPred hA _ hv
  have hR' : KindReach S ℓ nIO b qStart qTot (m + 1) s' := hR
  change KindReach S ℓ nIO b qStart qTot m v'.2
  unfold explicitKindHandleC at hv17; dsimp only at hv17
  rcases t with (kq | ctl) | ⟨idx, sq⟩
  · have hvKi := gsupp_lowerKindC_caseSum_inl MP hw A17
      (gsupp_lowerKindC_caseSum_inl MP hw A17 hv17 (by trivial)
        (x := Sum.inl (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)) rfl)
      (by trivial) (x := keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) rfl
    rcases gsupp_lowerKindC_ite MP hw A17 _ _ _ _ hvKi with hvMir | hvSkip
    · rw [lowerKindC_bind, lowerKindC_query_pure S ℓ MP w hw E2EKeyIndTag.keyInd .v0 (by trivial)] at hvMir
      obtain ⟨kr, hkr, hvRet⟩ := mem_gsupp_bind hvMir
      have hkrLen := compKindAnsPred_keyInd_encode_le MP hw _ kr
        (gsupp_query_inr_subset A17 (.inl (.inr (.inr E2EKeyIndTag.keyInd))) _ hkr)
      rw [gsupp_lowerKindC_ret_pure MP hw A17 hvRet ⟨trivial, mirrorClampedE_pure MP (onlineClampedBudget b), trivial⟩]
      have hkqLen : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq))).length ≤ nIO := by
        rw [Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc]
        exact bhDomain_ki_encode_le kq hQin
      exact kindReach_mirror_holds hS MP b qStart qTot m _ hm hR' hkqLen hkrLen
    · rw [gsupp_lowerKindC_ret_pure MP hw A17 hvSkip (by trivial)]
      exact KindReach.step_noop hR' (Nat.le_succ m)
  · have hvCtl := gsupp_lowerKindC_caseSum_inr MP hw A17
      (gsupp_lowerKindC_caseSum_inl MP hw A17 hv17 (by trivial)
        (x := Sum.inr (sidV (ℓ := ℓ) (Pt := Pt) (bhCtlUnStart ctl))) rfl)
      (by trivial) (y := sidV (ℓ := ℓ) (Pt := Pt) (bhCtlUnStart ctl)) rfl
    rw [lowerKindC_bind] at hvCtl
    obtain ⟨stOut, hstOut, hvRet⟩ := mem_gsupp_bind hvCtl
    rw [gsupp_lowerKindC_ret_pure MP hw A17 hvRet (by trivial)]
    dsimp only [Expr.eval, Expr.v0, Env.get]
    rw [lowerKindC_bind] at hstOut
    obtain ⟨p0, hp0, hCase⟩ := mem_gsupp_bind hstOut
    rw [gsupp_lowerKindC_ret_pure MP hw A17 hp0 (by trivial)] at hCase
    dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get] at hCase
    rcases gsupp_lowerKindC_caseOpt MP hw A17 _ _ _ _ hCase with hNone | ⟨uj, hSome⟩
    · rw [gsupp_lowerKindC_ret_pure MP hw A17 hNone (by trivial)]
      exact KindReach.step_noop hR' (Nat.le_succ m)
    · unfold finishStartSpkHaltedClampedC at hSome
      rw [lowerKindC_bind, lowerKindC_query_pure S ℓ MP w hw E2EKeyIndTag.keyInd _
        (by simp only [mkAtomicTestSessionE, ExprOps]; trivial)] at hSome
      obtain ⟨kr1, hkr1, hSome1⟩ := mem_gsupp_bind hSome
      rcases gsupp_lowerKindC_ite MP hw A17 _ _ _ _ hSome1 with hThen | hElse
      · rw [lowerKindC_bind, lowerKindC_query_pure S ℓ MP w hw E2EKeyIndTag.keyInd _
            (by simp only [mkAtomicRevealSpkSkE, ExprOps]; trivial),
          lowerKindC_bind, lowerKindC_sample_pure S ℓ MP w hw (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
            (by trivial), lowerKindC_ret] at hThen
        obtain ⟨kr2, hkr2, hSome2⟩ := mem_gsupp_bind hThen
        obtain ⟨ac, _, hFin⟩ := mem_gsupp_bind hSome2
        have hkr1Len : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr1)).length ≤ 2 ^ 17 :=
          compKindAnsPred_keyInd_encode_le MP hw _ kr1
            (gsupp_query_inr_subset A17 (.inl (.inr (.inr E2EKeyIndTag.keyInd))) _ hkr1)
        have hkr2Len : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr2)).length ≤ 2 ^ 17 :=
          compKindAnsPred_keyInd_encode_le MP hw _ kr2
            (gsupp_query_inr_subset A17 (.inl (.inr (.inr E2EKeyIndTag.keyInd))) _ hkr2)
        let hApp := fun h1 h2 h3 => hFinStart m _ _ hm h1 h2 h3 stOut hFin
        exact hApp hR' hkr2Len hkr1Len
      · rw [gsupp_lowerKindC_ret_pure MP hw A17 hElse (by trivial)]
        exact KindReach.step_noop hR' (Nat.le_succ m)
  · have hvSm := gsupp_lowerKindC_caseSum_inr MP hw A17 hv17 (by trivial)
      (y := (min idx (2 ^ (w - 2)), smQenc (ℓ := ℓ) (Pt := Pt) sq)) rfl
    rw [lowerKindC_bind] at hvSm
    obtain ⟨smOut, hsmOut, hvRet⟩ := mem_gsupp_bind hvSm
    rw [gsupp_lowerKindC_ret_pure MP hw A17 hvRet (by trivial)]
    let hApp := fun h1 h2 => hStepSm m _ _ hm h1 h2 smOut hsmOut
    exact hApp hR' ⟨.inr (idx, sq), hQin, rfl⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
