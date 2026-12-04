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
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Core `gsupp` & Subprogram `KindReach` Preservation Lemmas (`HaltedKindReachCore`, D1, #66 P2)

Untrusted, proofs only (`Computational/Proofs/`). Provides:

1. **`KindReach.prin_pk_le`:** derives `x.2.length ≤ 2 ^ 14 ∧ x.2.length ≤ 14563` for every
   registered principal entry `x ∈ s.1.1.1` directly from `KindReach` (`(500, 2 ^ 17)` `PB 32` cap).
2. **`gsupp` combinators on `lowerKindC`:** monotonicity `gsupp_mono_ansPred` and guard-oblivious
   branching `gsupp_lowerKindC_ite` / `gsupp_lowerKindC_caseOpt` (no unfolding of `kiQueryOk` or
   `prepStartSpk` guards needed).
3. **`kindReach_init_holds`:** unconditional `KindReach qTot` on `gsupp` of `Rk.init`.
4. **`kindReach_mirror_holds`:** `Fits w`-free `KindReach (m + 1) ↦ KindReach m` on
   `mirrorClampedE (onlineClampedBudget b)` (using only `SetupFits32 S`).
5. **`FinishStartReachOK` / `HaltedStepReachOK` & `kindReach_handle_of_arms`:** reduces `Rk.handle`
   `gsupp` `KindReach` preservation across all `ki` / `start` / `sm` branches to the two active
   arm postconditions `FinishStartReachOK` (`start = some`) and `HaltedStepReachOK` (`sm`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E (bhCtlUnStart bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs)
open _root_.ReductionDsl (AtomicBaseUnif BV256 Comp E2EKeyIndTag Env Expr FinT Iface Ops Sig Ty
  UniformSamplerTag Var atomicE2EOps atomicPureOps atomicSig e2eKeyIndTargetIface keyIndQT
  keyIndQdec keyIndQenc keyIndRT keyIndRdec liftRen sidT sidV smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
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
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror (mirBody_eval_rest
  mirBody_sound)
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
`≤ 2 ^ 14` and `≤ 14563` (from the `(500, 2 ^ 17)` `PB 32` leaf shape in `kindDrvShp`). -/
theorem KindReach.prin_pk_le {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} [BitCodec Pt]
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot m s) :
    ∀ x ∈ s.1.1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ 14563 := by
  intro x hx
  have hpk : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) x.2 :=
    (h.2.1.1.1.2 x hx).2
  obtain ⟨hblk, hbits⟩ := hpk
  change (x.2.length + 31) / 32 ≤ 500 at hblk
  change (aEnc ℓ Pt (.pbytes 32) x.2).length ≤ 2 ^ 17 at hbits
  rw [aEnc_pbytes_length ℓ Pt 32 x.2] at hbits
  have h14 : (2 : ℕ) ^ 14 = 16384 := by norm_num
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [h14]
  omega

/-! ## §2. `gsupp` Monotonicity & Guard-Oblivious `lowerKindC` Branching -/

open Classical in
theorem gsupp_mono_ansPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {J : Iface S₀ T}
    {A₁ A₂ : AnsPred J} (hA : ∀ g x y, A₁ g x y → A₂ g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α) :
    gsupp J A₁ oa ⊆ gsupp J A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q mx ih =>
      intro z hz
      rcases q with u | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          support_bind, Set.mem_iUnion] at hz ⊢
        obtain ⟨v, hv, hmx⟩ := hz
        exact ⟨v, hv, ih v hmx⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr,
          support_bind, Set.mem_iUnion] at hz ⊢
        obtain ⟨y, hy, hmx⟩ := hz
        refine ⟨y, hy, ?_⟩
        by_cases h1 : A₁ g x y
        · rw [ite_eq_left h1] at hmx
          rw [ite_eq_left (hA g x y h1)]
          exact ih y hmx
        · rw [ite_eq_right h1] at hmx
          simp at hmx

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

private theorem wireEval_ite_var_zero_wk1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c d : Comp O J Γ t) (bv : Bool) (ρ : Env Γ) :
    (if (Expr.var (O := O) .zero).eval (Env.cons (t := .bool) bv ρ) = true then
        wireEval (Comp.wk1 (a := .bool) c) (Env.cons (t := .bool) bv ρ)
      else
        wireEval (Comp.wk1 (a := .bool) d) (Env.cons (t := .bool) bv ρ)) =
      if bv = true then wireEval c ρ else wireEval d ρ := by
  cases bv
  · exact wireEval_wk1 (a := .bool) d false ρ
  · exact wireEval_wk1 (a := .bool) c true ρ

private theorem wireEval_caseOpt_var_zero_wk1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (n : Comp O J Γ t) (s : Comp O J (a :: Γ) t) (ev : (Ty.opt a).denote) (ρ : Env Γ) :
    wireEval (.caseOpt (.var .zero) (Comp.wk1 (a := .opt a) n)
        (s.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := .opt a) v))))
        (Env.cons (t := .opt a) ev ρ) =
      match ev with
      | none => wireEval n ρ
      | some x => wireEval s (.cons x ρ) := by
  cases ev
  · exact wireEval_wk1 (a := .opt a) n none ρ
  · rename_i x; exact wireEval_liftRen_wk1 (b := .opt a) s x (some x) ρ

/-- Any `v` in `gsupp` of `lowerKindC (.ite b c d)` lies in `gsupp` of `lowerKindC c` or
`lowerKindC d` (whether `b` is pure or contains tabled oracle ops). -/
theorem gsupp_lowerKindC_ite {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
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
  · have hb := isPureE2EOp_of_qFree (keyIndSpec S) MP b hq
    rw [lowerKindC_ite_pure S ℓ MP w hw b c d hb] at hv
    dsimp only [wireEval] at hv
    split at hv
    · exact .inl hv
    · exact .inr hv
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = false :=
      Bool.eq_false_iff.2 hq
    rw [lowerKindC_ite_nq S ℓ MP w hw b c d hqf] at hv
    dsimp only [wireEval] at hv
    obtain ⟨bv, _, hbr⟩ := mem_gsupp_bind hv
    rw [wireEval_ite_var_zero_wk1] at hbr
    cases bv
    · exact .inr hbr
    · exact .inl hbr

/-- Any `v` in `gsupp` of `lowerKindC (.caseOpt e n s)` lies in `gsupp` of `lowerKindC n` or
`lowerKindC s` at `.cons x ρ` (whether `e` is pure or contains tabled oracle ops). -/
theorem gsupp_lowerKindC_caseOpt {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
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
    rcases hp : (pureifyExpr e he).eval ρ with _ | x
    · rw [hp] at hv; exact .inl hv
    · rw [hp] at hv; exact .inr ⟨x, hv⟩
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = false :=
      Bool.eq_false_iff.2 hq
    rw [lowerKindC_caseOpt_nq S ℓ MP w hw e n s hqf] at hv
    have hv' : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw e) ρ >>= fun ev =>
          wireEval (.caseOpt (.var .zero) (lowerKindC S ℓ MP w hw n).wk1
            ((lowerKindC S ℓ MP w hw s).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
            (.cons ev ρ)) := hv
    obtain ⟨ev, _, hbr⟩ := mem_gsupp_bind hv'
    rw [wireEval_caseOpt_var_zero_wk1] at hbr
    cases ev with
    | none => exact .inl hbr
    | some x => exact .inr ⟨x, hbr⟩

/-! ## §3. `.keyInd` Answer Cap & Game Query Input Cap Helpers -/

theorem compKindAnsPred_keyInd_encode_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (kqV : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote)
    (krV : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote)
    (hA : compKindAnsPred S ℓ Pt MP w hw (2 ^ 17) (.inl (.inr (.inr .keyInd))) kqV krV) :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) krV)).length ≤ 2 ^ 17 := by
  dsimp only [compKindAnsPred] at hA
  exact (shortAnsAt_kindWire_iff S ℓ Pt (fun _ => 2 ^ 17)
    ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) kqV)
    ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inr (.inr .keyInd))) kqV krV)).1 hA

theorem bhDomain_ki_encode_le {S : Setup} {ℓ nIO : ℕ} (kq : KeyIndQuery S)
    (hQ : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    (BitCodec.encode kq).length ≤ nIO := by
  change (false :: false :: BitCodec.encode kq).length ≤ nIO at hQ
  simp only [List.length_cons] at hQ
  omega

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

/-- **Unconditional `init` `KindReach` preservation:** every `v` in `gsupp` of `Rk.init`
satisfies `KindReach` at full remaining count `qTot` (for ANY `AnsPred A`, since `Rk.init` makes
zero oracle queries). -/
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
    rw [← haltedPureKindRedSat_init_eq S ℓ MP qep w hWin b qStart qDR qInst]
    exact hv
  change KindReach S ℓ nIO b qStart qTot qTot v'.2
  rw [lowerKindC_bind, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w hw _ .unit (by trivial),
    lowerKindC_ret,
    lowerKindE_pure S ℓ MP w hw _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindC_ret,
    lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hv'
  dsimp only [wireEval] at hv'
  obtain ⟨drv, hdrv, hvRet⟩ := mem_gsupp_bind hv'
  obtain ⟨b0, _, hdrvRet⟩ := mem_gsupp_bind hdrv
  rw [mem_gsupp_pure hdrvRet] at hvRet
  rw [mem_gsupp_pure hvRet]
  erw [pureifyExpr_eval, pureifyExpr_eval]
  simp only [emptyDrvStateAtomicE, Expr.eval, Env.get]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨satNil, satNil, satNil, satNil⟩, satNil, ⟨satNil, satNil⟩, satNil, satNil,
      ⟨trivial, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil⟩,
      trivial, trivial⟩
  · intro d hd; exact absurd hd List.not_mem_nil
  · exact ⟨Nat.zero_le _, fun x hx => absurd hx List.not_mem_nil⟩
  · intro sh hsh; exact absurd hsh List.not_mem_nil

/-- **`Fits w`-free `mirrorClampedE` `KindReach` preservation** at `onlineClampedBudget b`:
instantiates `mirBody_sound` at an artificial word width `w' := (qTot - (m + 1)) + b.q_total + 2`
so zero `Fits w` hypotheses are required! -/
theorem kindReach_mirror_holds {Pt : Type} [BitCodec Pt]
    {S : Setup} (hS : SetupFits32 S) {ℓ nIO : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart qTot m : ℕ)
    {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) ::
      keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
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
  let w' := k + b.q_total + 2
  have hw_pow : w' < 2 ^ w' := Nat.lt_two_pow_self
  have hbon_le : b_on.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hkFit : Fits w' (k + 1) := lt_of_lt_of_le (by dsimp only [w']; omega) hw_pow.le
  have hsFit : Fits w' (min b_on.q_total S.N_spk_tot) := by
    have hle : min b_on.q_total S.N_spk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hbon_le
    exact lt_of_lt_of_le (by dsimp only [w']; omega) hw_pow.le
  have hoFit : Fits w' (min b_on.q_total S.N_opk_tot) := by
    have hle : min b_on.q_total S.N_opk_tot ≤ b.q_total := (Nat.min_le_left _ _).trans hbon_le
    exact lt_of_lt_of_le (by dsimp only [w']; omega) hw_pow.le
  let s := ρ.get (.succ (.succ (.succ .zero)))
  have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b_on (.fst .v3) .v1 .v0).eval ρ =
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b_on)).eval
        (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil) := by
    simp only [mirrorClampedE, liftLet1E, Expr.eval]
    exact Expr.wkTop1_eval _ _ _
  rw [hev]
  obtain ⟨hm1, hdrv, hgs, hsh, htr⟩ := hR
  have hsat := (mirBody_sound (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S hS b_on w' nIO (nInst + 1) k hkFit hsFit hoFit
    (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil) hdrv hq hr).2
  have hk_eq : qTot - m = k + 1 := by dsimp only [k]; omega
  rw [← hk_eq] at hsat
  have hrest := mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b_on
    (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil)
  have hk_le : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine ⟨by omega, hsat, ?_, ?_, htr⟩
  · intro d hd gs hgs0
    have hd' : d ∈ s.1.2.2.2.1 := by rw [hrest] at hd; exact hd
    exact ⟨ghostSnapWFW_mono hk_le (hgs d hd' gs hgs0).1,
      ghostSnapWFW_mono hk_le (hgs d hd' gs hgs0).2⟩
  · exact sat_mono (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) _ _ _
      ⟨min_le_min_left _ hk_le, kindSessHShp_le ℓ hk_le⟩ hsh

/-! ## §5. Active Subprogram `gsupp` `KindReach` Obligations & Outer `Rk.handle` Dispatcher -/

/-- Context of `finishStartSpkHaltedC` inside `kindStartStepHaltedC` (matches `finishStartCtx` in
`HaltedKindHandleKindOK`). -/
abbrev finishStartCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  BV256 (ℓ := ℓ) (Pt := Pt) ::
    keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    keyIndRT (ℓ := ℓ) (Pt := Pt) ::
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
    KindReach S ℓ nIO b qStart qTot (m + 1)
      (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 →
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 →
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤
      2 ^ 17 →
    ∀ v ∈ gsupp J A17 (wireEval (lowerKindE S ℓ MP w (hwPos hWin)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)) ρ),
      KindReach S ℓ nIO b qStart qTot m v.2

/-- Context of `haltedStepLocalSmGenC` inside `kindHandleHalted` (matches `haltedStepCtx` in
`HaltedKindHandleKindOK`). -/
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
    m < qTot →
    KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) →
    (∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) →
    ∀ v ∈ gsupp J A17 (wireEval (lowerKindC S ℓ MP w (hwPos hWin)
      (haltedStepLocalSmGenC (S := S)
        (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep
        .v1 (.fst .v0) (.snd .v0))) ρ),
      KindReach S ℓ nIO b qStart qTot m v.2

private theorem mkAtomicTestSessionE_pure {ℓ : ℕ} {Pt : Type} {S : Setup}
    {O : Ops (atomicSig ℓ Pt)} {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    (sidE : Expr O Γ (sidT (ℓ := ℓ) (Pt := Pt) S)) (h : ExprOps P sidE) :
    ExprOps P (mkAtomicTestSessionE sidE) := by
  simpa [mkAtomicTestSessionE, ExprOps] using h

private theorem mkAtomicRevealSpkSkE_pure {ℓ : ℕ} {Pt : Type} {S : Setup}
    {O : Ops (atomicSig ℓ Pt)} {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    (ujE : Expr O Γ (.prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv)))
    (h : ExprOps P ujE) :
    ExprOps P (mkAtomicRevealSpkSkE ujE) := by
  simpa [mkAtomicRevealSpkSkE, ExprOps] using h

private theorem mirrorClampedE_pure {S : Setup} {ℓ : ℕ} {Pt : Type}
    (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget)
    {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))} :
    ExprOps IsPureE2EOp
      (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b
        (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
          .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)
        (.fst .v3) .v1 .v0) := by
  have h0 := AutoCompHaltedKindMirror.mirBody_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S b
  have hno : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      ExprOps (fun _ => False) e → ExprOps IsPureE2EOp e := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
    | op _ _ _ => intro h; exact h.1.elim
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
    | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
    | letE _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
        intro h; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, ExprOps,
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM]
  exact ⟨⟨trivial, trivial, trivial⟩, hno _ h0⟩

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
          (.ret (.pair (.inl (.inl .v0))
            (.pair (mirrorClampedE b_on (.fst .v3) .v1 .v0) (.snd .v3)))))
        (.ret (.pair (.inl (.inl (.inl .unit))) .v2)))
      (.bind
        (.bind (.ret (.pair .v2 .v0))
          (.caseOpt
            (prepStartSpkClampedE b_on qStart (.fst (.fst .v0)) (.snd .v0))
            (.ret (.pair .none (.fst .v0)))
            (.bind
              (.query E2EKeyIndTag.keyInd (mkAtomicTestSessionE (.snd .v1)))
              (.ite (Computational.Proofs.E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE .v0)
                (.bind
                  (.query E2EKeyIndTag.keyInd (mkAtomicRevealSpkSkE .v1))
                  (.bind
                    (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
                    (finishStartSpkHaltedClampedC b_on qStart
                      (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
                (.ret (.pair .none (.fst .v2)))))))
        (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
    (.bind
      (haltedStepLocalSmGenC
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

private theorem gsupp_wireEval_bind {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {A : AnsPred J} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {c : Comp O J Γ a} {k : Comp O J (a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (hv : v ∈ gsupp J A (wireEval (.bind c k) ρ)) :
    ∃ x ∈ gsupp J A (wireEval c ρ), v ∈ gsupp J A (wireEval k (.cons x ρ)) :=
  mem_gsupp_bind hv

private theorem gsupp_lowerKindC_caseSum_inl {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw (.caseSum e l r)) ρ))
    (he : ExprOps IsPureE2EOp e) {x : a.denote} (hx : e.eval ρ = Sum.inl x) :
    v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw l) (.cons x ρ)) := by
  rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he] at hv
  have hp : (pureifyExpr e he).eval ρ = Sum.inl x := (pureifyExpr_eval e he ρ).trans hx
  dsimp only [wireEval] at hv
  rw [hp] at hv
  exact hv

private theorem gsupp_lowerKindC_caseSum_inr {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t}
    {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw (.caseSum e l r)) ρ))
    (he : ExprOps IsPureE2EOp e) {y : b.denote} (hy : e.eval ρ = Sum.inr y) :
    v ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
      (wireEval (lowerKindC S ℓ MP w hw r) (.cons y ρ)) := by
  rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he] at hv
  have hp : (pureifyExpr e he).eval ρ = Sum.inr y := (pureifyExpr_eval e he ρ).trans hy
  dsimp only [wireEval] at hv
  rw [hp] at hv
  exact hv

/-- **Outer `Rk.handle` `gsupp` `KindReach` dispatcher:** closes `ki` (`mirror` + `skip`) and
`start = none` unconditionally (under `SetupFits32 S` and `hA`), and routes `start = some` to
`FinishStartReachOK` and `sm` to `HaltedStepReachOK`. -/
theorem kindReach_handle_of_arms {Pt : Type} [BitCodec Pt]
    (S : Setup) (hS : SetupFits32 S) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst qTot : ℕ)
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
  unfold explicitKindHandleC at hv17
  dsimp only at hv17
  rcases t with (kq | ctl) | ⟨idx, sq⟩
  · -- `t = .inl (.inl kq)` (`ki` branch)
    have hvKi := gsupp_lowerKindC_caseSum_inl MP hw A17 hv17 (by trivial)
      (x := Sum.inl (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)) rfl
    have hvKi' := gsupp_lowerKindC_caseSum_inl MP hw A17 hvKi (by trivial)
      (x := keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) rfl
    rcases gsupp_lowerKindC_ite MP hw A17 _ _ _ _ hvKi' with hvMir | hvSkip
    · -- `kiQueryOk = true`: `.query .keyInd` followed by `mirrorClampedE`
      rw [lowerKindC_bind,
        lowerKindC_query_pure S ℓ MP w hw E2EKeyIndTag.keyInd .v0 (by trivial),
        lowerKindC_ret,
        lowerKindE_pure S ℓ MP w hw _
          (by exact ⟨trivial, mirrorClampedE_pure MP (onlineClampedBudget b), trivial⟩)] at hvMir
      obtain ⟨kr, hkr, hvRet⟩ := gsupp_wireEval_bind hvMir
      have hkrA : A17 (.inl (.inr (.inr .keyInd))) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) kr := by
        have hq0 := gsupp_query_inr_subset A17 (.inl (.inr (.inr E2EKeyIndTag.keyInd))) _ hkr
        erw [pureifyExpr_eval] at hq0
        exact hq0
      have hkrLen := compKindAnsPred_keyInd_encode_le MP hw _ kr hkrA
      dsimp only [wireEval] at hvRet
      rw [mem_gsupp_pure hvRet]
      erw [pureifyExpr_eval]
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get]
      have hkqLen : (BitCodec.encode
          (keyIndQdec (ℓ := ℓ) (Pt := Pt) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq))).length ≤ nIO := by
        rw [Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc]
        exact bhDomain_ki_encode_le kq hQin
      exact kindReach_mirror_holds hS MP b qStart qTot m _ hm hR' hkqLen hkrLen
    · -- `kiQueryOk = false`: returns `s'` unchanged
      rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hvSkip
      dsimp only [wireEval] at hvSkip
      rw [mem_gsupp_pure hvSkip]
      erw [pureifyExpr_eval]
      dsimp only [Expr.eval, Expr.v2, Env.get]
      exact KindReach.step_noop hR' (Nat.le_succ m)
  · -- `t = .inl (.inr ctl)` (`start` branch)
    have hvCtl := gsupp_lowerKindC_caseSum_inl MP hw A17 hv17 (by trivial)
      (x := Sum.inr (sidV (ℓ := ℓ) (Pt := Pt) (bhCtlUnStart ctl))) rfl
    have hvCtl' := gsupp_lowerKindC_caseSum_inr MP hw A17 hvCtl (by trivial)
      (y := sidV (ℓ := ℓ) (Pt := Pt) (bhCtlUnStart ctl)) rfl
    rw [lowerKindC_bind] at hvCtl'
    obtain ⟨stOut, hstOut, hvRet⟩ := gsupp_wireEval_bind hvCtl'
    rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hvRet
    dsimp only [wireEval] at hvRet
    rw [mem_gsupp_pure hvRet]
    erw [pureifyExpr_eval]
    dsimp only [Expr.eval, Expr.v0, Env.get]
    -- Unpack `kindStartStepHaltedC`
    rw [lowerKindC_bind, lowerKindC_ret,
      lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hstOut
    obtain ⟨p0, hp0, hCase⟩ := gsupp_wireEval_bind hstOut
    dsimp only [wireEval] at hp0
    rw [mem_gsupp_pure hp0] at hCase
    erw [pureifyExpr_eval] at hCase
    dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get] at hCase
    rcases gsupp_lowerKindC_caseOpt MP hw A17 _ _ _ _ hCase with hNone | ⟨uj, hSome⟩
    · -- `prepStartSpk = none`: returns `(.none, s')`
      rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hNone
      dsimp only [wireEval] at hNone
      rw [mem_gsupp_pure hNone]
      erw [pureifyExpr_eval]
      dsimp only [Expr.eval, Expr.v0, Env.get]
      exact KindReach.step_noop hR' (Nat.le_succ m)
    · -- `prepStartSpk = some uj`: `testSession` query, then `ite krIsDrKeyRespAtomicE`
      unfold finishStartSpkHaltedClampedC at hSome
      rw [lowerKindC_bind,
        lowerKindC_query_pure S ℓ MP w hw E2EKeyIndTag.keyInd _
          (mkAtomicTestSessionE_pure _ (by trivial))] at hSome
      obtain ⟨kr1, hkr1, hSome1⟩ := gsupp_wireEval_bind hSome
      rcases gsupp_lowerKindC_ite MP hw A17 _ _ _ _ hSome1 with hThen | hElse
      · rw [lowerKindC_bind,
          lowerKindC_query_pure S ℓ MP w hw E2EKeyIndTag.keyInd _
            (mkAtomicRevealSpkSkE_pure _ (by trivial)),
          lowerKindC_bind,
          lowerKindC_sample_pure S ℓ MP w hw (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
            (by trivial),
          lowerKindC_ret] at hThen
        obtain ⟨kr2, hkr2, hSome2⟩ := gsupp_wireEval_bind hThen
        obtain ⟨ac, _, hFin⟩ := gsupp_wireEval_bind hSome2
        have hkr1Len : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr1)).length ≤ 2 ^ 17 :=
          compKindAnsPred_keyInd_encode_le MP hw _ kr1
            (gsupp_query_inr_subset A17 (.inl (.inr (.inr E2EKeyIndTag.keyInd))) _ hkr1)
        have hkr2Len : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr2)).length ≤ 2 ^ 17 :=
          compKindAnsPred_keyInd_encode_le MP hw _ kr2
            (gsupp_query_inr_subset A17 (.inl (.inr (.inr E2EKeyIndTag.keyInd))) _ hkr2)
        let hApp := fun h1 h2 h3 => hFinStart m _ _ hm h1 h2 h3 stOut hFin
        exact hApp hR' hkr2Len hkr1Len
      · rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hElse
        dsimp only [wireEval] at hElse
        rw [mem_gsupp_pure hElse]
        erw [pureifyExpr_eval]
        dsimp only [Expr.eval, Expr.v2, Env.get]
        exact KindReach.step_noop hR' (Nat.le_succ m)
  · -- `t = .inr (idx, sq)` (`sm` branch)
    have hvSm := gsupp_lowerKindC_caseSum_inr MP hw A17 hv17 (by trivial)
      (y := (min idx (2 ^ (w - 2)), smQenc (ℓ := ℓ) (Pt := Pt) sq)) rfl
    rw [lowerKindC_bind] at hvSm
    obtain ⟨smOut, hsmOut, hvRet⟩ := gsupp_wireEval_bind hvSm
    rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hvRet
    dsimp only [wireEval] at hvRet
    rw [mem_gsupp_pure hvRet]
    erw [pureifyExpr_eval]
    dsimp only [Expr.eval, Expr.v0, Env.get]
    let hApp := fun h1 h2 => hStepSm m _ _ hm h1 h2 smOut hsmOut
    exact hApp hR' ⟨.inr (idx, sq), hQin, rfl⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
