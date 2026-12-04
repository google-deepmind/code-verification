/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Tight `descBits` Bounds for `redsHalted.kindRed` (`≤ 2 ^ 26` / `2 ^ 34`) and `redsHalted.prefixRed` (`≤ 2 ^ 28` / `2 ^ 36`)

Untrusted, proofs only. Evaluates `uCompG` on all subprograms of `redsHalted.kindRed` and
`redsHalted.prefixRed k` via `Nat.ble` kernel reduction plus the `≤ 128`-byte `serializedPartyAddresses`
bound, and exports `redsHalted_kindRed_cresLe`, `redsHalted_prefixRed_cresLe`,
`haltedKindWideTransducer_descBits_tight`, and `haltedPrefixGuarded_descBits_tight`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty atomicBaseSamplers atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface e2eSessionTargetIface)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (Bytes serializedPartyAddresses)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (CRes URes
  aIsC aOpL aOpQL aOpQW aOpW eIsC eOpL eOpQL eOpQW eOpW
  kindTransducer_descBits_tight_of_uCompG prefixGuarded_descBits_tight_of_uCompG
  uCompG uCompG_liftE2ECoinComp uCompG_liftSessionComp uCompG_renComp uCompG_wk1Comp
  uExprG uExprG_liftE2EExpr_aux uExprG_liftE2EExpr_dr uExprG_liftE2EExpr_start
  uExprG_renameM uExprG_wk1Expr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compTwoOpsInst haltedKindWideBaseTransducer haltedKindWideTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (guardedRC2Of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)

local macro "eU" Pt:term:max e:term:max : term =>
  `(uExprG (eIsC (Pt := $Pt)) (eOpL (Pt := $Pt)) (eOpW (Pt := $Pt)) (eOpQL (Pt := $Pt)) (eOpQW (Pt := $Pt)) $e)
local macro "eC" Pt:term:max g:term:max c:term:max : term =>
  `(uCompG (eIsC (Pt := $Pt)) (eOpL (Pt := $Pt)) (eOpW (Pt := $Pt)) (eOpQL (Pt := $Pt)) (eOpQW (Pt := $Pt)) $g $c)
local macro "aU" e:term:max : term => `(uExprG aIsC aOpL aOpW aOpQL aOpQW $e)
local macro "aC" g:term:max c:term:max : term => `(uCompG aIsC aOpL aOpW aOpQL aOpQW $g $c)

local macro "u5_simp" : term =>
  `(⟨rfl, by simp [uExprG], by simp [uExprG], le_rfl, le_rfl, le_rfl⟩)

/-! ## §1. Order Predicates, `Nat.ble` Reflection, Monotonicity, & `eOp128` Bridge -/

private structure UResLe (a b : URes) : Prop where
  qf : a.qf = b.qf
  nodes : a.nodes ≤ b.nodes
  len : a.len ≤ b.len
  opW : a.opW ≤ b.opW
  mprimQ : a.mprimQ ≤ b.mprimQ
  qLen : a.qLen ≤ b.qLen

private theorem UResLe.compN {a b : URes} (h : UResLe a b) : a.compN ≤ b.compN := by
  unfold URes.compN; rw [h.qf]; split_ifs <;> have := h.nodes <;> omega

private theorem UResLe.refl (a : URes) : UResLe a a := ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private theorem UResLe.qf_eq {a : URes} {q n l w m ql} (h : UResLe a ⟨q, n, l, w, m, ql⟩) : a.qf = q := h.qf

private def uresLeB (a b : URes) : Bool :=
  (a.qf == b.qf) && Nat.ble a.nodes b.nodes && Nat.ble a.len b.len &&
    Nat.ble a.opW b.opW && Nat.ble a.mprimQ b.mprimQ && Nat.ble a.qLen b.qLen

private theorem uresLe_of_leB {a b : URes} (h : uresLeB a b = true) : UResLe a b := by
  simp only [uresLeB, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private structure CResLe (a b : CRes) : Prop where
  nodes : a.nodes ≤ b.nodes
  len : a.len ≤ b.len
  opW : a.opW ≤ b.opW
  samps : a.samps ≤ b.samps
  mprimQ : a.mprimQ ≤ b.mprimQ
  gameQ : a.gameQ ≤ b.gameQ
  qLen : a.qLen ≤ b.qLen

private theorem CResLe.trans {a b c : CRes} (h1 : CResLe a b) (h2 : CResLe b c) : CResLe a c :=
  ⟨h1.nodes.trans h2.nodes, h1.len.trans h2.len, h1.opW.trans h2.opW, h1.samps.trans h2.samps,
   h1.mprimQ.trans h2.mprimQ, h1.gameQ.trans h2.gameQ, h1.qLen.trans h2.qLen⟩

private theorem CResLe.add {a₁ b₁ a₂ b₂ : CRes} (h1 : CResLe a₁ b₁) (h2 : CResLe a₂ b₂) :
    CResLe (a₁.add a₂) (b₁.add b₂) :=
  ⟨Nat.add_le_add h1.nodes h2.nodes, Nat.add_le_add h1.len h2.len, Nat.add_le_add h1.opW h2.opW,
   Nat.add_le_add h1.samps h2.samps, Nat.add_le_add h1.mprimQ h2.mprimQ,
   Nat.add_le_add h1.gameQ h2.gameQ, Nat.add_le_add h1.qLen h2.qLen⟩

private def cresLeB (a b : CRes) : Bool :=
  Nat.ble a.nodes b.nodes && Nat.ble a.len b.len && Nat.ble a.opW b.opW &&
    Nat.ble a.samps b.samps && Nat.ble a.mprimQ b.mprimQ && Nat.ble a.gameQ b.gameQ &&
    Nat.ble a.qLen b.qLen

private theorem cresLe_of_leB {a b : CRes} (h : cresLeB a b = true) : CResLe a b := by
  simp only [cresLeB, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

local syntax "ures_done" "[" term,* "]" : tactic
local macro_rules
  | `(tactic| ures_done [$_:term,*]) =>
      `(tactic| ((try casesm* UResLe _ _, CResLe _ _); (try dsimp (config := { zeta := false }) only at *); refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only); omega)))
local syntax "cres_done" "[" term,* "]" : tactic
local macro_rules
  | `(tactic| cres_done [$_:term,*]) =>
      `(tactic| ((try casesm* UResLe _ _, CResLe _ _); (try dsimp (config := { zeta := false }) only at *); refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only); omega)))

private theorem uExprG_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)} {t : Ty S}
    (v : _root_.ReductionDsl.Var Γ t) : UResLe (uExprG isC opL opW opQL opQW (.var v : Expr O Γ t)) ⟨true, 3, 24, 0, 0, 0⟩ := u5_simp
private theorem uExprG_fst_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)} {a b : Ty S}
    (v : _root_.ReductionDsl.Var Γ (.prod a b)) : UResLe (uExprG isC opL opW opQL opQW (.fst (.var v) : Expr O Γ a)) ⟨true, 3, 24, 0, 0, 0⟩ := u5_simp
private theorem uExprG_snd_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)} {a b : Ty S}
    (v : _root_.ReductionDsl.Var Γ (.prod a b)) : UResLe (uExprG isC opL opW opQL opQW (.snd (.var v) : Expr O Γ b)) ⟨true, 3, 24, 0, 0, 0⟩ := u5_simp

private theorem uCompG_gQ_eq_of_gameQ_zero {S : Sig} {O : Ops S} (isC : O.Op → Bool)
    (opL opW opQL opQW : O.Op → ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (gQ : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (h0 : (uCompG isC opL opW opQL opQW 0 c).gameQ = 0) :
    uCompG isC opL opW opQL opQW gQ c = uCompG isC opL opW opQL opQW 0 c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [uCompG] at h0
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      simp only [uCompG] at h0 ⊢; rw [ihc (by omega), ihk (by omega)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [uCompG] at h0 ⊢; rw [ih h0]

private theorem uCompG_gQ_eq_of_le_zero {S : Sig} {O : Ops S} (isC : O.Op → Bool)
    (opL opW opQL opQW : O.Op → ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (gQ : ℕ) {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {B : CRes}
    (h : CResLe (uCompG isC opL opW opQL opQW 0 c) B) (hg : B.gameQ = 0) :
    CResLe (uCompG isC opL opW opQL opQW gQ c) B := by
  rwa [uCompG_gQ_eq_of_gameQ_zero isC opL opW opQL opQW gQ c (by have := h.gameQ; omega)]

private def eOpL128 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (e2eOps ℓ P C K decT encT).Op → ℕ
  | o@(.inl (.bytesLit w v)) => if w.1 = 32 then (match v with | [] => 14 | _ :: _ => 142) else eOpL (Pt := Pt) o
  | o => eOpL (Pt := Pt) o

private def eOpW128 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (e2eOps ℓ P C K decT encT).Op → ℕ
  | o@(.inl (.bytesLit w v)) => if w.1 = 32 then (match v with | [] => 10 | _ :: _ => 6922) else eOpW (Pt := Pt) o
  | o => eOpW (Pt := Pt) o

private def opLit32Len {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (e2eOps ℓ P C K decT encT).Op → List ℕ
  | .inl (.bytesLit 32 v) => [v.length]
  | _ => []

private def exprLit32Lens {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Expr (e2eOps ℓ P C K decT encT) Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => exprLit32Lens a
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => exprLit32Lens a ++ exprLit32Lens b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => exprLit32Lens a ++ exprLit32Lens b ++ exprLit32Lens c
  | _, _, .op o a => opLit32Len o ++ exprLit32Lens a

private def compLit32Lens {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Comp (e2eOps ℓ P C K decT encT) I Γ t → List ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLit32Lens e
  | _, _, .bind c k => compLit32Lens c ++ compLit32Lens k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => exprLit32Lens b ++ compLit32Lens c ++ compLit32Lens d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => exprLit32Lens e ++ compLit32Lens b
  | _, _, .consumeFirstM _ l p mk => exprLit32Lens l ++ compLit32Lens p ++ exprLit32Lens mk
  | _, _, .foldM _ l z f => exprLit32Lens l ++ exprLit32Lens z ++ compLit32Lens f

private theorem eOpL_le_eOpL128 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) (h : ∀ n ∈ opLit32Len o, n ≤ 128) :
    eOpL (Pt := Pt) o ≤ eOpL128 (Pt := Pt) o ∧ eOpW (Pt := Pt) o ≤ eOpW128 (Pt := Pt) o := by
  rcases o with o | _ | _
  · cases o with
    | bytesLit w v =>
        rcases w with ⟨m, _⟩; by_cases hw : m = 32
        · subst hw
          cases v with
          | nil => exact ⟨le_rfl, le_rfl⟩
          | cons b bs =>
              have hv := h (b :: bs).length (List.mem_singleton_self _)
              change 14 + (b :: bs).length ≤ 142 ∧ 10 + 54 * (b :: bs).length ≤ 6922; omega
        · simp only [eOpL128, eOpW128, hw, ↓reduceIte]; exact ⟨le_rfl, le_rfl⟩
    | _ => exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

private theorem uExprG_le_eOp128 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (h : ∀ n ∈ exprLit32Lens e, n ≤ 128) :
    UResLe (eU Pt e) (uExprG (eIsC (Pt := Pt)) (eOpL128 (Pt := Pt)) (eOpW128 (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact UResLe.refl _
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      have ha := ih h; have hca := ha.compN; simp only [uExprG, ha.qf]; split_ifs <;> ures_done [ha]
  | add _ _ iha ihb | sub _ _ iha ihb | and _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb =>
      have ha := iha fun n hn => h n (List.mem_append_left _ hn)
      have hb := ihb fun n hn => h n (List.mem_append_right _ hn)
      have hca := ha.compN; have hcb := hb.compN; simp only [uExprG, ha.qf, hb.qf]; split_ifs <;> ures_done [ha, hb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      have ha := iha fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have hb := ihb fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have hc := ihc fun n hn => h n (List.mem_append_right _ hn)
      have hca := ha.compN; have hcb := hb.compN; have hcc := hc.compN
      simp only [uExprG, ha.qf, hb.qf, hc.qf]; split_ifs <;> ures_done [ha, hb, hc]
  | op o _ iha =>
      have ha := iha fun n hn => h n (List.mem_append_right _ hn)
      obtain ⟨hL, hW⟩ := eOpL_le_eOpL128 (Pt := Pt) o fun n hn => h n (List.mem_append_left _ hn)
      have hca := ha.compN; simp only [uExprG, ha.qf]; split_ifs <;> ures_done [ha]

private theorem uCompG_le_eOp128 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (gQ : ℕ) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : Comp (e2eOps ℓ P C K decT encT) I Γ t)
    (h : ∀ n ∈ compLit32Lens c, n ≤ 128) :
    CResLe (eC Pt gQ c) (uCompG (eIsC (Pt := Pt)) (eOpL128 (Pt := Pt)) (eOpW128 (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) gQ c) := by
  induction c with
  | ret e => have he := uExprG_le_eOp128 e h; have hce := he.compN; simp only [uCompG]; cres_done [he]
  | bind _ _ ihc ihk =>
      have hc := ihc fun n hn => h n (List.mem_append_left _ hn)
      have hk := ihk fun n hn => h n (List.mem_append_right _ hn)
      simp only [uCompG]; cres_done [hc, hk]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have hb := uExprG_le_eOp128 b fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have hc := ihc fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have hd := ihd fun n hn => h n (List.mem_append_right _ hn)
      have hcb := hb.compN; simp only [uCompG, hb.qf]; cases hb; cases hc; cases hd
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; (try split_ifs) <;> omega)
  | sample _ e | query _ e =>
      have he := uExprG_le_eOp128 (Pt := Pt) e h; have hce := he.compN; simp only [uCompG, he.qf]
      cases he; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; (try split_ifs) <;> omega)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have he := uExprG_le_eOp128 (Pt := Pt) e fun n hn => h n (List.mem_append_left _ hn)
      have hb := ih fun n hn => h n (List.mem_append_right _ hn); have hce := he.compN; simp only [uCompG, he.qf]
      cases he; cases hb; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; (try split_ifs) <;> omega)
  | consumeFirstM _ l _ mk ih =>
      have hl := uExprG_le_eOp128 (Pt := Pt) l fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have hp := ih fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have hm := uExprG_le_eOp128 (Pt := Pt) mk fun n hn => h n (List.mem_append_right _ hn)
      have hcl := hl.compN; have hcm := hm.compN; simp only [uCompG, hl.qf, hm.qf]
      cases hl; cases hp; cases hm; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; (try split_ifs) <;> omega)
  | foldM _ l z _ ih =>
      have hl := uExprG_le_eOp128 (Pt := Pt) l fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have hz := uExprG_le_eOp128 (Pt := Pt) z fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have hf := ih fun n hn => h n (List.mem_append_right _ hn)
      have hcl := hl.compN; have hcz := hz.compN; simp only [uCompG, hl.qf, hz.qf]
      cases hl; cases hz; cases hf; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; (try split_ifs) <;> omega)

private def optBytesLen : Option Bytes → List ℕ
  | none => []
  | some bs => [bs.length]

private theorem mem_optBytesLen_le_128 (p q : CryptoGames.Party) {n : ℕ}
    (hn : n ∈ optBytesLen (serializedPartyAddresses uuidTryParse p q)) : n ≤ 128 := by
  cases h : serializedPartyAddresses uuidTryParse p q with
  | none => simp [optBytesLen, h] at hn
  | some bs => simp only [optBytesLen, h, List.mem_singleton] at hn; subst hn; exact serializedPartyAddresses_length_le_128 uuidTryParse p q bs h

private theorem cresLe_of_lit32_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {c : Comp (e2eOps ℓ P C K decT encT) I Γ t} {B : CRes}
    {zs : List ℕ} (hz : ∀ n ∈ zs, n ≤ 128) (p₁ q₁ p₂ q₂ : CryptoGames.Party)
    (hlit : compLit32Lens c = zs ++ optBytesLen (serializedPartyAddresses uuidTryParse p₁ q₁) ++
      optBytesLen (serializedPartyAddresses uuidTryParse p₂ q₂))
    (hle : cresLeB (uCompG (eIsC (Pt := Pt)) (eOpL128 (Pt := Pt)) (eOpW128 (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) 0 c) B = true) :
    CResLe (eC Pt 0 c) B :=
  CResLe.trans (uCompG_le_eOp128 0 c fun n hn => by
    rw [hlit] at hn; simp only [List.mem_append] at hn
    rcases hn with (h0 | h1) | h2
    · exact hz n h0
    · exact mem_optBytesLen_le_128 p₁ q₁ h1
    · exact mem_optBytesLen_le_128 p₂ q₂ h2) (cresLe_of_leB hle)

/-! ## §2. Kernel-Checked `uExprG` / `uCompG` Bounds on All 21 Subprograms -/

section SubprogramBounds

variable {Pt : Type} (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private theorem k01_kiQueryOkE (q n : ℕ) :
    UResLe (eU Pt (E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      q n (Γ := [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨false, 874, 10392, 15490, 4, 4000⟩ :=
  uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k02_mirrorClampedBodyE (b : QueryBudget) :
    UResLe (eU Pt (E2E.Dsl.HaltedStartSessionSim.mirrorClampedBodyE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) S b))
      ⟨true, 968, 11970, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k03_prepStartSpkE (a b c d e : ℕ) :
    UResLe (eU Pt (E2E.Dsl.E2EStateRepr.prepStartSpkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      a b c d e (Γ := [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨true, 1411, 30218, 64042, 0, 0⟩ :=
  uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k04_finishSpkWithPqrClampedBodyE (b : QueryBudget) (q : ℕ) :
    UResLe (eU Pt (E2E.Dsl.HaltedStartSessionSim.finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b q))
      ⟨false, 1628, 27331, 44028, 6, 6000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k05_finishKindE (q : ℕ) :
    UResLe (eU Pt (E2E.Dsl.FreshnessSim.finishKindE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      q (Γ := [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) .bool]) (.fst (.var .zero)) (.snd (.var .zero))))
      ⟨true, 74, 680, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k06_drvSetBitE :
    UResLe (eU Pt (E2E.Dsl.M3Interfaces.drvSetBitE (S := S) (ℓ := ℓ) (O := e2eOps ℓ P C K decT encT)
      (Γ := [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) .bool]) (.fst (.var .zero)) (.snd (.var .zero))))
      ⟨true, 57, 552, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k07_promoteSlotKC (q : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.StartAndExtSm.promoteSlotKC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q
      (Γ := [.prod .nat (.prod (.opt .nat) (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨331, 3453, 2332, 0, 0, 0, 0⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k08_extSmStepC (a b c : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      a b c (Γ := [.prod .nat (.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨1204, 34866, 151140, 0, 0, 5, 5500⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k09_finishPrefixClampedC (q n : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.FreshnessSim.finishPrefixClampedC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q n
      (Γ := [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (.prod .bool .bool)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨1184, 11699, 45024, 1, 12, 0, 12000⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k10_kiStepBodyClampedC (q : ℕ) (b : QueryBudget) :
    CResLe (eC Pt 1100 (E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q b))
      ⟨19891, 316032, 951658, 25, 136, 0, 136000⟩ := cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k11_localStartBodyClampedC (b : QueryBudget) (q : ℕ) (bm : Bool) :
    CResLe (eC Pt 1100 (E2E.Dsl.HaltedPrefixSubprogs.localStartBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b q bm))
      ⟨6827, 139961, 294122, 1, 6, 0, 6000⟩ := cresLe_of_leB (by cases bm <;> as_aux_lemma => kernel_rfl)

private theorem k12_prepLocalSmE2EE (a b c : ℕ) :
    UResLe (eU Pt (E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a b c))
      ⟨true, 888, 31253, 149966, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k13_finishLocalSmE2EE (a : ℕ) :
    UResLe (eU Pt (E2E.Dsl.HaltedDrSessionSimDispatch.finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a))
      ⟨true, 244, 2460, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k14_drTrSendStageC (a b c : ℕ) :
    CResLe (eC Pt 0 (E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC (ℓ := ℓ) P C K decT encT a b c))
      ⟨2315, 36070, 82640, 1, 8, 0, 13200⟩ :=
  cresLe_of_lit32_eq (zs := [0, 0, 0, 0, 0, 0]) (by decide) .B .A .A .B
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC,
          E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, E2E.Dsl.DrSessionSimSend.drSendC, E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]
        cases serializedPartyAddresses uuidTryParse .B .A <;> cases serializedPartyAddresses uuidTryParse .A .B <;> as_aux_lemma => kernel_rfl)
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC,
          E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, E2E.Dsl.DrSessionSimSend.drSendC, E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]
        rcases serializedPartyAddresses uuidTryParse .B .A with _ | (_ | ⟨_, _⟩) <;>
        rcases serializedPartyAddresses uuidTryParse .A .B with _ | (_ | ⟨_, _⟩) <;> as_aux_lemma => kernel_rfl)

private theorem k15_drChSendStageC (a b c : ℕ) :
    CResLe (eC Pt 0 (E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC (ℓ := ℓ) P C K decT encT a b c))
      ⟨2386, 36659, 82640, 1, 8, 0, 13200⟩ :=
  cresLe_of_lit32_eq (zs := [0, 0, 0, 0, 0, 0]) (by decide) .B .A .A .B
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC,
          E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, E2E.Dsl.DrSessionSimSend.drSendC, E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]
        cases serializedPartyAddresses uuidTryParse .B .A <;> cases serializedPartyAddresses uuidTryParse .A .B <;> as_aux_lemma => kernel_rfl)
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC,
          E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, E2E.Dsl.DrSessionSimSend.drSendC, E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]
        rcases serializedPartyAddresses uuidTryParse .B .A with _ | (_ | ⟨_, _⟩) <;>
        rcases serializedPartyAddresses uuidTryParse .A .B with _ | (_ | ⟨_, _⟩) <;> as_aux_lemma => kernel_rfl)

private theorem k16_dlCoreUnlifted (q : ℕ) :
    CResLe (eC Pt 0 (E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted ℓ P C K decT encT q))
      ⟨4931, 75606, 355410, 1, 18, 0, 28400⟩ :=
  cresLe_of_lit32_eq (zs := [0, 0]) (by decide) .A .B .B .A
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted, E2E.Dsl.DrSessionSim.drDlArmC, E2E.Dsl.DrSessionSimRecv.drReceiveC,
          E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.DrSessionSimHooks.expectedAddrsE]
        cases serializedPartyAddresses uuidTryParse .A .B <;> cases serializedPartyAddresses uuidTryParse .B .A <;> as_aux_lemma => kernel_rfl)
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted, E2E.Dsl.DrSessionSim.drDlArmC, E2E.Dsl.DrSessionSimRecv.drReceiveC,
          E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.DrSessionSimHooks.expectedAddrsE]
        rcases serializedPartyAddresses uuidTryParse .A .B with _ | (_ | ⟨_, _⟩) <;>
        rcases serializedPartyAddresses uuidTryParse .B .A with _ | (_ | ⟨_, _⟩) <;> as_aux_lemma => kernel_rfl)

private theorem k17_ijCoreUnlifted (q qep : ℕ) :
    CResLe (eC Pt 0 (E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted ℓ P C K decT encT q qep))
      ⟨5292, 78963, 359150, 1, 19, 0, 29400⟩ :=
  cresLe_of_lit32_eq (zs := [0, 0]) (by decide) .A .B .B .A
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted, E2E.Dsl.DrSessionSim.drIjArmC, E2E.Dsl.DrSessionSimRecv.drReceiveC,
          E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.DrSessionSimHooks.expectedAddrsE]
        cases serializedPartyAddresses uuidTryParse .A .B <;> cases serializedPartyAddresses uuidTryParse .B .A <;> as_aux_lemma => kernel_rfl)
    (by dsimp only [E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted, E2E.Dsl.DrSessionSim.drIjArmC, E2E.Dsl.DrSessionSimRecv.drReceiveC,
          E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.DrSessionSimHooks.expectedAddrsE]
        rcases serializedPartyAddresses uuidTryParse .A .B with _ | (_ | ⟨_, _⟩) <;>
        rcases serializedPartyAddresses uuidTryParse .B .A with _ | (_ | ⟨_, _⟩) <;> as_aux_lemma => kernel_rfl)

private theorem k18_crCoreUnlifted (q : ℕ) :
    CResLe (eC Pt 0 (E2E.Dsl.HaltedDrSessionSimRecvSteps.crCoreUnlifted ℓ P C K decT encT q))
      ⟨503, 4628, 0, 0, 0, 0, 0⟩ := cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k19_finishHaltedSendBodyC {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) (q : ℕ)
    {Δctx : List (Ty (atomicSig ℓ Pt))} :
    CResLe (aC 0 (E2E.Dsl.HaltedDrSessionSimSteps.finishHaltedSendBodyC (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I q (Δctx := Δctx)))
      ⟨1058, 13942, 35866, 0, 6, 0, 6000⟩ := cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k20_findRevHonestWireIdxAtomicE (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} :
    UResLe (aU (E2E.Dsl.HaltedDrTrackerDsl.findRevHonestWireIdxAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q
      (Γ := .prod (E2E.Dsl.HaltedDrSessionSimRecvSteps.gsAtomicTy ℓ Pt) (.prod (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))) :: Γ)
      (.snd (.fst (.snd .v0))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
      ⟨true, 57, 597, 16, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k21_kemOnDeliverPostAtomicE (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} :
    UResLe (aU (E2E.Dsl.HaltedDrTrackerDsl.kemOnDeliverPostAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q
      (Γ := .prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT) (E2E.Dsl.HaltedDrSessionSimRecvSteps.gsAtomicTy ℓ Pt) ::
        .opt .nat :: .prod (E2E.Dsl.HaltedDrSessionSimRecvSteps.gsAtomicTy ℓ Pt) (.prod (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))) :: Γ)
      (.fst (.snd (.snd .v2))) .v1 (.fst (.snd (.fst .v0))) (.fst (.fst (.snd .v2)))))
      ⟨false, 339, 4324, 19184, 1, 1000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k22_initTrackZeroE {Γ : List (Ty (atomicSig ℓ Pt))} :
    UResLe (aU (E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ)
      (Expr.op (O := atomicE2EOps ℓ P C K decT encT) (Sum.inl (Sum.inl (_root_.ReductionDsl.AtomicPureOp.bv256Lit 0#256))) .unit)))
      ⟨false, 172, 2026, 17532, 2, 2000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k23_initKemFailSessionTrack_start {Γ : List (Ty (atomicSig ℓ Pt))} :
    UResLe (aU (E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := _root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨false, 171, 1998, 15992, 2, 2000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k24_initKemFailSessionTrack_prefix {Γ : List (Ty (atomicSig ℓ Pt))} :
    UResLe (aU (E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := _root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨false, 171, 1998, 15992, 2, 2000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k25_atomicListGetOptE (n : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (lE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.list τ)) (iE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (hl : UResLe (aU lE) ⟨true, 3, 24, 0, 0, 0⟩) (hi : UResLe (aU iE) ⟨true, 3, 24, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE n lE iE)) ⟨true, 41, 448, 0, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, uExprG]
  simp only [hl.qf_eq, hi.qf_eq, Bool.and_self, ↓reduceIte]; ures_done [hl, hi]

private theorem k26_atomicListSetE (n : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (lE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.list τ)) (iE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (xE : Expr (atomicE2EOps ℓ P C K decT encT) Γ τ)
    (hl : UResLe (aU lE) ⟨true, 3, 24, 0, 0, 0⟩) (hi : UResLe (aU iE) ⟨true, 3, 24, 0, 0, 0⟩)
    (hx : UResLe (aU xE) ⟨true, 3, 24, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedDrSessionLifter.atomicListSetE n lE iE xE)) ⟨true, 49, 572, 0, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionLifter.atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, uExprG]
  simp only [hl.qf_eq, hi.qf_eq, hx.qf_eq, Bool.and_self, ↓reduceIte]; ures_done [hl, hi, hx]

private theorem k27_krIsDrKeyRespAtomicE {Γ : List (Ty (atomicSig ℓ Pt))} :
    UResLe (aU (E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE (ℓ := ℓ) (Pt := Pt) (O := atomicE2EOps ℓ P C K decT encT)
      (Γ := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨true, 28, 445, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

end SubprogramBounds

/-! ## §3. Shared `haltedStepLocalSmGenC` Bound (Valid for Both `kindRed` & `prefixRed`) -/

section SharedDrStep

variable {Pt : Type} (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private theorem uCompG_haltedDrTrStepC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt))
    (hgs : UResLe (aU gsE) ⟨true, 3, 24, 0, 0, 0⟩) (hsh : UResLe (aU shE) ⟨true, 3, 24, 0, 0, 0⟩)
    (harg : UResLe (aU argE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 0 (E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC I₀ hsmp q qep gsE shE argE)) ⟨3410, 50333, 118600, 1, 14, 0, 19200⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC, E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrArmC, E2E.Dsl.HaltedDrSessionSimAux.appLiftC, Expr.v0, Expr.v1, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftE2ECoinComp]
  have h1 := k14_drTrSendStageC (Pt := Pt) ℓ P C K decT encT q (2 + 1) qep
  have h2 := k19_finishHaltedSendBodyC (Pt := Pt) ℓ P C K decT encT I₀ q
    (Δctx := liftTy (Pt := Pt) (E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ) ::
      .prod (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt) (.prod (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt) (E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt)) :: Γ)
  dsimp only [uExprG]; simp only [hgs.qf_eq, hsh.qf_eq, harg.qf_eq, Bool.and_true, ↓reduceIte, URes.compN]
  cres_done [hgs, hsh, harg, h1, h2]

private theorem uCompG_haltedDrChStepC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt))
    (hgs : UResLe (aU gsE) ⟨true, 3, 24, 0, 0, 0⟩) (hsh : UResLe (aU shE) ⟨true, 3, 24, 0, 0, 0⟩)
    (harg : UResLe (aU argE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 0 (E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC I₀ hsmp q qep gsE shE argE)) ⟨3481, 50922, 118600, 1, 14, 0, 19200⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC, E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChArmC, E2E.Dsl.HaltedDrSessionSimAux.appLiftC, Expr.v0, Expr.v1, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftE2ECoinComp]
  have h1 := k15_drChSendStageC (Pt := Pt) ℓ P C K decT encT q (2 + 1) qep
  have h2 := k19_finishHaltedSendBodyC (Pt := Pt) ℓ P C K decT encT I₀ q
    (Δctx := liftTy (Pt := Pt) (E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ) ::
      .prod (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt) (.prod (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt) (E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt)) :: Γ)
  dsimp only [uExprG]; simp only [hgs.qf_eq, hsh.qf_eq, harg.qf_eq, Bool.and_true, ↓reduceIte, URes.compN]
  cres_done [hgs, hsh, harg, h1, h2]

private theorem uCompG_haltedDrRecvTailC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSimRecvSteps.gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))
    (tailE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSimRecvSteps.smRecvTailTy ℓ Pt))
    (hgs : UResLe (aU gsE) ⟨true, 3, 24, 0, 0, 0⟩) (hsh : UResLe (aU shE) ⟨true, 3, 24, 0, 0, 0⟩)
    (htail : UResLe (aU tailE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 0 (E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC I₀ hsmp q qep gsE shE tailE)) ⟨11343, 165973, 735000, 2, 38, 0, 58800⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC, E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrDlArmC,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC, E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedDlCore, E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummySmQE,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR1E, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR2E, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR3E,
    Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, uCompG]
  simp only [uCompG_renComp, uCompG_liftE2ECoinComp]
  let Γdl : List (Ty (atomicSig ℓ Pt)) :=
    .prod .bool (_root_.ReductionDsl.B 32) ::
    .prod (.prod (E2E.Dsl.HaltedDrSessionSimRecvSteps.gsAtomicTy ℓ Pt) (E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)) (E2E.Dsl.HaltedDrSessionSimRecvSteps.smRecvTailTy ℓ Pt) :: Γ
  have h16 := k16_dlCoreUnlifted (Pt := Pt) ℓ P C K decT encT q
  have h17 := k17_ijCoreUnlifted (Pt := Pt) ℓ P C K decT encT q qep
  have h18 := k18_crCoreUnlifted (Pt := Pt) ℓ P C K decT encT q
  have h20 := k20_findRevHonestWireIdxAtomicE (Pt := Pt) ℓ P C K decT encT q (Γ := Γdl)
  have h21 := k21_kemOnDeliverPostAtomicE (Pt := Pt) ℓ P C K decT encT q (Γ := Γdl)
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h20 h21; dsimp only [uExprG, URes.compN]
  simp only [hgs.qf_eq, hsh.qf_eq, htail.qf_eq, h20.qf_eq, h21.qf_eq, Bool.and, Bool.false_eq_true, ↓reduceIte]
  cres_done [hgs, hsh, htail, h16, h17, h18, h20, h21]

private theorem uExprG_appLift_prepLocalSm_le (a b c : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (arg : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ)))
    (harg : UResLe (aU arg) ⟨true, 10, 80, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedDrSessionSimAux.appLiftE (E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a b c) arg))
      ⟨true, 900, 31350, 149966, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionSimAux.appLiftE, uExprG]; rw [uExprG_wk1Expr, uExprG_liftE2EExpr_dr]
  have h12 := k12_prepLocalSmE2EE (Pt := Pt) S ℓ P C K decT encT a b c
  simp only [harg.qf_eq, h12.qf_eq, Bool.and_true, ↓reduceIte]; ures_done [harg, h12]

private theorem uExprG_appLift_finishLocalSm_le (a : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (arg : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (E2E.Dsl.HaltedDrSessionSimDispatch.finishLocalSmInTy S ℓ)))
    (harg : UResLe (aU arg) ⟨true, 30, 250, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedDrSessionSimAux.appLiftE (E2E.Dsl.HaltedDrSessionSimDispatch.finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a) arg))
      ⟨true, 276, 2730, 0, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedDrSessionSimAux.appLiftE, uExprG]; rw [uExprG_wk1Expr, uExprG_liftE2EExpr_dr]
  have h13 := k13_finishLocalSmE2EE (Pt := Pt) S ℓ P C K decT encT a
  simp only [harg.qf_eq, h13.qf_eq, Bool.and_true, ↓reduceIte]; ures_done [harg, h13]

private theorem uCompG_haltedStepLocalSmGenC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (gQ : ℕ) (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt))
    (hσ : UResLe (aU σHE) ⟨true, 3, 24, 0, 0, 0⟩) (hi : UResLe (aU idxE) ⟨true, 3, 24, 0, 0, 0⟩)
    (hsq : UResLe (aU sqE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC gQ (E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC (E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
      I₀ hsmp b qStart qInst qep σHE idxE sqE)) ⟨19778, 304920, 1150000, 4, 68, 0, 99200⟩ := by
  refine uCompG_gQ_eq_of_le_zero aIsC aOpL aOpW aOpQL aOpQW gQ ?_ rfl
  let topT : Ty (atomicSig ℓ Pt) := .prod (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))) (.prod .nat (E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt))
  let prepOutAT : Ty (atomicSig ℓ Pt) := liftTy (Pt := Pt) (E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ)
  let activeT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedDrSessionSim.gsAtomicTy ℓ Pt) (.prod (E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt) (liftTy (Pt := Pt) (E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmCtxTy S ℓ)))
  let stepOutT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedDrSessionSim.atomicSmRT ℓ Pt) (.prod (E2E.Dsl.HaltedDrSessionSim.gsAtomicTy ℓ Pt) (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))
  have hPrep := uExprG_appLift_prepLocalSm_le (Pt := Pt) S ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total
    (Γ := topT :: Γ) (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) u5_simp
  have hFin := uExprG_appLift_finishLocalSm_le (Pt := Pt) S ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := stepOutT :: E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
      (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
        (.pair (.snd (.snd (.var (.succ (.succ .zero)))))
          (.pair (.fst (.snd (.var (.succ (.succ .zero))))) (.pair (.fst (.var .zero)) (.fst (.snd (.var .zero)))))))) u5_simp
  have h22 := k22_initTrackZeroE (Pt := Pt) ℓ P C K decT encT (Γ := activeT :: prepOutAT :: topT :: Γ)
  have hGet := k25_atomicListGetOptE (Pt := Pt) ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := activeT :: prepOutAT :: topT :: Γ) (.snd (.fst (.var (.succ (.succ .zero))))) (.fst (.snd (.var (.succ (.succ .zero))))) u5_simp u5_simp
  have hSet := k26_atomicListSetE (Pt := Pt) ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := stepOutT :: E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.snd (.fst (.var (.succ (.succ (.succ (.succ .zero))))))) (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var .zero))) u5_simp u5_simp u5_simp
  have hTr := uCompG_haltedDrTrStepC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt :: E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ .zero)))) (.var (.succ .zero)) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  have hCh := uCompG_haltedDrChStepC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt :: .sum (E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt) (E2E.Dsl.HaltedDrSessionSimRecvSteps.smRecvTailTy ℓ Pt) ::
      E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  have hRv := uCompG_haltedDrRecvTailC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := E2E.Dsl.HaltedDrSessionSimRecvSteps.smRecvTailTy ℓ Pt :: .sum (E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt) (E2E.Dsl.HaltedDrSessionSimRecvSteps.smRecvTailTy ℓ Pt) ::
      E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  dsimp only [E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC, E2E.Dsl.CompositionHaltedReds.haltedDrStepOps, E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, uCompG, uExprG, URes.compN]
  simp only [hσ.qf_eq, hi.qf_eq, hsq.qf_eq, hPrep.qf_eq, hFin.qf_eq, h22.qf_eq, hGet.qf_eq, hSet.qf_eq, Bool.and, Bool.false_eq_true, ↓reduceIte]
  cres_done [hσ, hi, hsq, hPrep, hFin, h22, hGet, hSet, hTr, hCh, hRv]

end SharedDrStep

/-! ## §4. Total `uCompG` Bounds on `redsHalted.kindRed` & `redsHalted.prefixRed k` -/

section TotalRedBounds

variable {Pt : Type} (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private theorem uExprG_kiQueryOkClamped_le (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) ⟨true, 3, 24, 0, 0, 0⟩) (hkq : UResLe (aU kqE) ⟨true, 3, 24, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE b qStart σE kqE)) ⟨false, 896, 10540, 15490, 4, 4000⟩ := by
  dsimp only [E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE, E2E.Dsl.HaltedStartSessionSim.kiQueryOkE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h01 := k01_kiQueryOkE (Pt := Pt) S ℓ P C K decT encT b.q_total (min qStart (min b.q_total S.N_send_tot))
  dsimp only [URes.compN]; simp only [hσ.qf_eq, hkq.qf_eq, h01.qf_eq, Bool.and, Bool.false_eq_true, ↓reduceIte]
  ures_done [hσ, hkq, h01]

private theorem uExprG_mirrorClamped_le (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (krE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (hσ : UResLe (aU σE) ⟨true, 3, 24, 0, 0, 0⟩) (hkq : UResLe (aU kqE) ⟨true, 3, 24, 0, 0, 0⟩)
    (hkr : UResLe (aU krE) ⟨true, 3, 24, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedStartSessionSim.mirrorClampedE b σE kqE krE)) ⟨true, 998, 12180, 0, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedStartSessionSim.mirrorClampedE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h02 := k02_mirrorClampedBodyE (Pt := Pt) S ℓ P C K decT encT b
  simp only [hσ.qf_eq, hkq.qf_eq, hkr.qf_eq, h02.qf_eq, Bool.and_true, ↓reduceIte]; ures_done [hσ, hkq, hkr, h02]

private theorem uExprG_prepStartSpkClamped_le (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) ⟨true, 3, 24, 0, 0, 0⟩) (hsid : UResLe (aU sidE) ⟨true, 3, 24, 0, 0, 0⟩) :
    UResLe (aU (E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE b qStart σE sidE)) ⟨true, 1435, 30380, 64042, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h03 := k03_prepStartSpkE (Pt := Pt) S ℓ P C K decT encT
    (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
  simp only [hσ.qf_eq, hsid.qf_eq, h03.qf_eq, Bool.and_true, ↓reduceIte]; ures_done [hσ, hsid, h03]

private theorem uCompG_finishStartSpkHaltedClampedC_le (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (bmE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.opt .bool))
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S))
    (kr1E kr2E : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (acE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)))
    (hbm : UResLe (aU bmE) ⟨true, 20, 200, 0, 0, 0⟩) (hσH : UResLe (aU σHE) ⟨true, 3, 24, 0, 0, 0⟩)
    (hsid : UResLe (aU sidE) ⟨true, 3, 24, 0, 0, 0⟩) (hkr1 : UResLe (aU kr1E) ⟨true, 3, 24, 0, 0, 0⟩)
    (hkr2 : UResLe (aU kr2E) ⟨true, 3, 24, 0, 0, 0⟩) (hac : UResLe (aU acE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 16000 (E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC b qStart bmE σHE sidE kr1E kr2E acE))
      ⟨1965, 30330, 60100, 0, 8, 0, 8000⟩ := by
  let Γ23 : List (Ty (atomicSig ℓ Pt)) :=
    .nat :: liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ::
    .prod (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt)) :: Γ
  dsimp only [E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC, E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedE,
    E2E.Dsl.HaltedStartSessionSim.snocAtomicE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, E2E.Dsl.HaltedStartSessionSim.wk1E, Expr.wkTop1, uCompG, uExprG]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h04 := k04_finishSpkWithPqrClampedBodyE (Pt := Pt) S ℓ P C K decT encT b qStart
  have h23 := k23_initKemFailSessionTrack_start (Pt := Pt) ℓ P C K decT encT (Γ := Γ23)
  dsimp only [URes.compN]
  simp only [hbm.qf_eq, hσH.qf_eq, hsid.qf_eq, hkr1.qf_eq, hkr2.qf_eq, hac.qf_eq, h04.qf_eq, h23.qf_eq, Bool.and, Bool.false_eq_true, ↓reduceIte]
  cres_done [hbm, hσH, hsid, hkr1, hkr2, hac, h04, h23]

private theorem uCompG_kiStepHaltedClampedC_le (qStart : ℕ) (b : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) ⟨true, 3, 24, 0, 0, 0⟩) (hkq : UResLe (aU kqE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 1100 (E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC qStart b σE kqE)) ⟨19920, 316190, 951658, 25, 136, 0, 136000⟩ := by
  dsimp only [E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h10 := k10_kiStepBodyClampedC (Pt := Pt) S ℓ P C K decT encT qStart b
  dsimp only [uExprG, URes.compN]; simp only [hσ.qf_eq, hkq.qf_eq, Bool.and, ↓reduceIte]; cres_done [hσ, hkq, h10]

private theorem uCompG_promoteSlotKHaltedC_le (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat) (idxOptE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt))
    (hk : UResLe (aU kE) ⟨true, 3, 24, 0, 0, 0⟩) (hidx : UResLe (aU idxOptE) ⟨true, 3, 24, 0, 0, 0⟩)
    (hσ : UResLe (aU σE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 1100 (E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC qStart kE idxOptE σE)) ⟨354, 3602, 2332, 0, 0, 0, 0⟩ := by
  dsimp only [E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h07 := k07_promoteSlotKC (Pt := Pt) S ℓ P C K decT encT qStart; dsimp only [Expr.v0] at h07
  dsimp only [uExprG, URes.compN]; simp only [hk.qf_eq, hidx.qf_eq, hσ.qf_eq, Bool.and, ↓reduceIte]; cres_done [hk, hidx, hσ, h07]

private theorem uCompG_extSmStepHaltedC_le (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat) (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)))
    (hk : UResLe (aU kE) ⟨true, 3, 24, 0, 0, 0⟩) (hσ : UResLe (aU σE) ⟨true, 3, 24, 0, 0, 0⟩)
    (hsq : UResLe (aU sqE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 1100 (E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedC b qStart kE σE sqE)) ⟨1234, 35002, 151140, 0, 0, 5, 5500⟩ := by
  dsimp only [E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h08 := k08_extSmStepC (Pt := Pt) S ℓ P C K decT encT qStart b.q_total b.q_total; dsimp only [Expr.v0] at h08
  dsimp only [uExprG, URes.compN]; simp only [hk.qf_eq, hσ.qf_eq, hsq.qf_eq, Bool.and, ↓reduceIte]; cres_done [hk, hσ, hsq, h08]

private theorem uCompG_localStartHaltedClampedC_le (b : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedPrefixSubprogsAux.sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σHE) ⟨true, 3, 24, 0, 0, 0⟩) (hsid : UResLe (aU sidE) ⟨true, 3, 24, 0, 0, 0⟩) :
    CResLe (aC 1100 (E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC b qStart bm σHE sidE)) ⟨7080, 142533, 311000, 1, 8, 0, 8000⟩ := by
  let Γ24 : List (Ty (atomicSig ℓ Pt)) :=
    .nat :: liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ::
    .prod (.prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedPrefixSubprogsAux.sessHTy ℓ Pt))) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ
  dsimp only [E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, E2E.Dsl.HaltedPrefixSubprogsAux.snocAtomicE, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h11 := k11_localStartBodyClampedC (Pt := Pt) S ℓ P C K decT encT b qStart bm
  have h24 := k24_initKemFailSessionTrack_prefix (Pt := Pt) ℓ P C K decT encT (Γ := Γ24)
  dsimp only [uExprG, URes.compN]; simp only [hσ.qf_eq, hsid.qf_eq, h24.qf_eq, Bool.and, Bool.false_eq_true, ↓reduceIte]
  cres_done [hσ, hsid, h11, h24]

private theorem redsHalted_kindRed_uCompG_cresLe (qep : ℕ) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let rk := (E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    CResLe ((aC 16000 rk.init).add ((aC 16000 rk.handle).add (aC 16000 rk.finish)))
      ⟨26000, 393000, 1425000, 6, 80, 3, 159200⟩ := by
  intro rk; let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  have hu1 : CResLe (aC 16000 rk.init) ⟨54, 727, 0, 1, 0, 0, 0⟩ := by
    change CResLe (aC 16000 (.bind E2E.Dsl.HaltedStartSessionSim.initKindC (.ret (.pair .unit (.pair .v0 .nil))))) _
    exact cresLe_of_leB (by as_aux_lemma => kernel_rfl)
  have hu3 : CResLe (aC 16000 rk.finish) ⟨85, 760, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 16000 (.ret (E2E.Dsl.HaltedStartSessionSim.finishKindClampedE b_on qStart (.fst .v0) .v1))) _
    dsimp only [E2E.Dsl.HaltedStartSessionSim.finishKindClampedE, E2E.Dsl.HaltedStartSessionSim.finishKindE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, Expr.v0, Expr.v1, uCompG, uExprG]
    simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
    have h05 := k05_finishKindE (Pt := Pt) S ℓ P C K decT encT (min qStart (min b_on.q_total S.N_send_tot))
    simp only [h05.qf_eq, Bool.and_true, ↓reduceIte, URes.compN]; cres_done [h05]
  have hu2 : CResLe (aC 16000 rk.handle) ⟨25330, 390800, 1425000, 5, 80, 3, 159200⟩ := by
    change CResLe (aC 16000 (E2E.Dsl.KindRedHalted.kindHandleHalted _ b_on qStart qInst qep)) _
    let drvHT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))
    let qT : Ty (atomicSig ℓ Pt) := (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q
    let Γ_ki : List (Ty (atomicSig ℓ Pt)) := [_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
    let Γ_ctl : List (Ty (atomicSig ℓ Pt)) := [_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S, .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
    let Γ_s1 : List (Ty (atomicSig ℓ Pt)) := .prod drvHT (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ctl
    let Γ_s5 : List (Ty (atomicSig ℓ Pt)) := _root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) :: _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
      _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ_s1
    let Γ_sm : List (Ty (atomicSig ℓ Pt)) := [.prod .nat (E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt), drvHT, qT]
    have hKiOk := uExprG_kiQueryOkClamped_le (Pt := Pt) S ℓ P C K decT encT b_on qStart (Γ := Γ_ki) (.fst (.var (.succ (.succ .zero)))) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _)
    have hMir := uExprG_mirrorClamped_le (Pt := Pt) S ℓ P C K decT encT b_on (Γ := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ_ki)
      (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero)) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hPrep := uExprG_prepStartSpkClamped_le (Pt := Pt) S ℓ P C K decT encT b_on qStart (Γ := Γ_s1) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
    have hKr := k27_krIsDrKeyRespAtomicE (Pt := Pt) ℓ P C K decT encT
      (Γ := .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ_s1)
    have hFin := uCompG_finishStartSpkHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart (Γ := Γ_s5)
      (.some (E2E.Dsl.HaltedStartSessionSim.drvBitE (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)
      ⟨rfl, by simp [E2E.Dsl.HaltedStartSessionSim.drvBitE, uExprG], by simp [E2E.Dsl.HaltedStartSessionSim.drvBitE, uExprG], le_rfl, le_rfl, le_rfl⟩
      (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eKeyIndTargetIface S ℓ Pt) rfl 16000 b_on qStart qInst qep
      (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero)) (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    dsimp only [b_on] at hKiOk hMir hPrep hKr hFin hSM ⊢
    dsimp only [E2E.Dsl.KindRedHalted.kindHandleHalted, E2E.Dsl.KindRedHalted.kindStartStepHaltedC, E2E.Dsl.KindRedHalted.drvKindHaltedTy,
      E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
      _root_.ReductionDsl.AtomicBaseUnif.sort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, uCompG]
    simp only [uExprG, URes.compN, hKiOk.qf_eq, hMir.qf_eq, hPrep.qf_eq, hKr.qf_eq, Bool.and, Bool.false_eq_true, ↓reduceIte]
    cres_done [hKiOk, hMir, hPrep, hKr, hFin, hSM]
  exact CResLe.trans (CResLe.add hu1 (CResLe.add hu2 hu3)) ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem redsHalted_prefixRed_uCompG_cresLe (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let rp := (E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    CResLe ((aC 1100 rp.init).add ((aC 1100 rp.handlePre).add ((aC 1100 rp.chDone).add ((aC 1100 rp.resume).add ((aC 1100 rp.handlePost).add (aC 1100 rp.finish))))))
      ⟨98000, 1581000, 5300000, 61, 436, 5, 503900⟩ := by
  intro rp; let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let drvHT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedPrefixSubprogsAux.sessHTy ℓ Pt))
  let qT : Ty (atomicSig ℓ Pt) := (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q
  let Γ_ki : List (Ty (atomicSig ℓ Pt)) := [_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
  let Γ_st : List (Ty (atomicSig ℓ Pt)) := [_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S, .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
  let Γ_sm : List (Ty (atomicSig ℓ Pt)) := [.prod .nat (E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt), drvHT, qT]
  have hu1 : CResLe (aC 1100 rp.init) ⟨48, 650, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret (.pair .unit (.pair (E2E.Dsl.HaltedPrefixSubprogs.emptyDrvStateHaltedE (.bool false)) .nil)))) _
    exact cresLe_of_leB (by as_aux_lemma => kernel_rfl)
  have hu3 : CResLe (aC 1100 rp.chDone) ⟨15, 294, 3500, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret E2E.Dsl.HaltedPrefixSubprogs.defaultPrefixCtxHaltedE)) _
    exact cresLe_of_leB (by as_aux_lemma => kernel_rfl)
  have hu4 : CResLe (aC 1100 rp.resume) ⟨75, 700, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret (.pair (.inl (.inr .v1)) (.pair (E2E.Dsl.HaltedPrefixSubprogs.drvSetBitHaltedE (.fst .v0) .v2) (.snd .v0))))) _
    dsimp only [E2E.Dsl.HaltedPrefixSubprogs.drvSetBitHaltedE, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr, Expr.v0, Expr.v1, Expr.v2, uCompG, uExprG]
    simp only [uExprG_wk1Expr, uExprG_liftE2EExpr_aux]
    have h06 := k06_drvSetBitE (Pt := Pt) S ℓ P C K decT encT
    dsimp only [URes.compN]; simp only [h06.qf_eq, Bool.and, ↓reduceIte]; cres_done [h06]
  have hu6 : CResLe (aC 1100 rp.finish) ⟨1200, 11800, 45024, 1, 12, 0, 12000⟩ := by
    change CResLe (aC 1100 (E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC b_on qStart (.fst .v0) .v1 .v2)) _
    dsimp only [E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, Expr.v1, Expr.v2, uCompG]
    simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
    have h09 := k09_finishPrefixClampedC (Pt := Pt) S ℓ P C K decT encT qStart b_on.q_total
    dsimp only [Expr.v0] at h09; dsimp only [uExprG, URes.compN]; simp only [Bool.and, ↓reduceIte]; cres_done [h09]
  have hu2 : CResLe (aC 1100 rp.handlePre) ⟨47330, 768140, 2550000, 30, 212, 0, 243200⟩ := by
    change CResLe (aC 1100 (E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted _ b_on qStart qInst qep (min k (min qStart (min b_on.q_total S.N_send_tot))))) _
    have hKi := uCompG_kiStepHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT qStart b_on
      (Γ := .prod drvHT (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ki) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
    have hSt := uCompG_localStartHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart true (Γ := Γ_st) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hProm := uCompG_promoteSlotKHaltedC_le (Pt := Pt) S ℓ P C K decT encT (min qStart (min b_on.q_total S.N_send_tot))
      (Γ := .prod .nat (.prod (.opt .nat) (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) :: .prod (.opt .nat) drvHT :: Γ_st)
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))) (uExprG_fst_var_le5 _) u5_simp u5_simp
    have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eSessionTargetIface ℓ Pt) rfl 1100 b_on qStart qInst qep
      (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero)) (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    dsimp only [b_on] at hKi hSt hProm hSM ⊢
    dsimp only [E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted, E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC, E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted, Expr.v0, Expr.v1, Expr.v2, uCompG]
    simp only [uExprG, URes.compN, Bool.and, ↓reduceIte]; cres_done [hKi, hSt, hSM, hProm]
  have hu5 : CResLe (aC 1100 rp.handlePost) ⟨48230, 799370, 2700000, 30, 212, 5, 248700⟩ := by
    change CResLe (aC 1100 (E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted _ b_on qStart qInst qep (min k (min qStart (min b_on.q_total S.N_send_tot))))) _
    have hKi := uCompG_kiStepHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT qStart b_on
      (Γ := .prod drvHT (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ki) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
    have hSt := uCompG_localStartHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart false (Γ := Γ_st) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hExt := uCompG_extSmStepHaltedC_le (Pt := Pt) S ℓ P C K decT encT b_on (min qStart (min b_on.q_total S.N_send_tot))
      (Γ := Γ_sm) (.nat (min k (min qStart (min b_on.q_total S.N_send_tot)))) (.fst (.var (.succ .zero))) (.snd (.var .zero)) u5_simp (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eSessionTargetIface ℓ Pt) rfl 1100 b_on qStart qInst qep
      (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero)) (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    dsimp only [b_on] at hKi hSt hExt hSM ⊢
    dsimp only [E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted, E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC, E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted, Expr.v0, Expr.v1, Expr.v2, uCompG]
    simp only [uExprG, URes.compN, Bool.and, ↓reduceIte]; cres_done [hKi, hSt, hSM, hExt]
  exact CResLe.trans (CResLe.add hu1 (CResLe.add hu2 (CResLe.add hu3 (CResLe.add hu4 (CResLe.add hu5 hu6)))))
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end TotalRedBounds

/-! ## §5. Public Tight `descBits` Closers (`#66` `2 ^ 26` / `2 ^ 34` & `#67` `2 ^ 28` / `2 ^ 36`) -/

section PublicExports

/-- Public 7-field unlifted `uCompG` upper bounds for `redsHalted.kindRed`
(`nodes ≤ 26000`, `len ≤ 393000`, `opW ≤ 1425000`, `samps ≤ 6`, `mprimQ ≤ 80`, `gameQ ≤ 3`, `qLen ≤ 159200`). -/
theorem redsHalted_kindRed_cresLe {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT
      b qStart qDR qInst).kindRed
    let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
    let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
    let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
    let tot := u1.add (u2.add u3)
    tot.nodes ≤ 26000 ∧ tot.len ≤ 393000 ∧ tot.opW ≤ 1425000 ∧
    tot.samps ≤ 6 ∧ tot.mprimQ ≤ 80 ∧ tot.gameQ ≤ 3 ∧ tot.qLen ≤ 159200 := by
  have h := redsHalted_kindRed_uCompG_cresLe (Pt := Pt) S ℓ P C K decT encT qep b qStart qDR qInst
  exact ⟨h.nodes, h.len, h.opW, h.samps, h.mprimQ, h.gameQ, h.qLen⟩

/-- Public 7-field unlifted `uCompG` upper bounds for `redsHalted.prefixRed k`
(`nodes ≤ 98000`, `len ≤ 1581000`, `opW ≤ 5300000`, `samps ≤ 61`, `mprimQ ≤ 436`, `gameQ ≤ 5`, `qLen ≤ 503900`). -/
theorem redsHalted_prefixRed_cresLe {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let rp := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ P C K qep decT encT
      b qStart qDR qInst).prefixRed k
    let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init
    let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre
    let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone
    let u4 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume
    let u5 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost
    let u6 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish
    let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
    tot.nodes ≤ 98000 ∧ tot.len ≤ 1581000 ∧ tot.opW ≤ 5300000 ∧
    tot.samps ≤ 61 ∧ tot.mprimQ ≤ 436 ∧ tot.gameQ ≤ 5 ∧ tot.qLen ≤ 503900 := by
  have h := redsHalted_prefixRed_uCompG_cresLe (Pt := Pt) S ℓ P C K decT encT qep b qStart qDR qInst k
  exact ⟨h.nodes, h.len, h.opW, h.samps, h.mprimQ, h.gameQ, h.qLen⟩

/-- **Tight `#66` (`kindRed`) `descBits` closer:** proves `R_kind.descBits ≤ 2 ^ 26`,
`256 * R_kind.descBits ≤ 2 ^ 34`, `250 * R_kind.descBits + 2 ^ 18 ≤ 2 ^ 34`, and
`R_kind.descBits ≤ 2 ^ 50` unconditionally for all `ℓ : ℕ` and `64 ≤ w ≤ 192` under `RAMWidthOK`. -/
theorem haltedKindWideTransducer_descBits_tight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
    R_kind.descBits ≤ 2 ^ 26 ∧
    256 * R_kind.descBits ≤ 2 ^ 34 ∧
    250 * R_kind.descBits + 2 ^ 18 ≤ 2 ^ 34 ∧
    R_kind.descBits ≤ 2 ^ 50 := by
  dsimp only [haltedKindWideTransducer, haltedKindWideBaseTransducer]; rw [hrc]
  have h := redsHalted_kindRed_uCompG_cresLe (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K MP.sP.decT MP.sP.encT qep
    b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  exact kindTransducer_descBits_tight_of_uCompG S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW
    (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) res.f0 res.f1
    ⟨by have := h.nodes; dsimp only at this; omega, by have := h.len; have := h.qLen; dsimp only at *; omega,
     Nat.le_trans (by have := h.len; have := h.qLen; have := h.opW; have := h.samps; dsimp only at *; omega :
       _ ≤ 3 * 66 + 98 * (3 * 16000 + 393000 + 159200 + 3) + 3 * 1560 + 6 * 611760 + 1425000 + 6 * 18330) (by norm_num)⟩

/-- **Tight `#67` (`prefixRedG`) `descBits` closer:** proves `R.descBits ≤ 2 ^ 28`,
`256 * R.descBits ≤ 2 ^ 36`, `250 * R.descBits + 2 ^ 21 ≤ 2 ^ 36`, and `R.descBits ≤ 2 ^ 50`
unconditionally for all `ℓ : ℕ` and `64 ≤ w ≤ 192` under `RAMWidthOK`. -/
theorem haltedPrefixGuarded_descBits_tight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart)
    (xP xO xF a₁ b₁ a₂ b₂ : ℕ) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.descBits ≤ 2 ^ 28 ∧
    256 * R.descBits ≤ 2 ^ 36 ∧
    250 * R.descBits + 2 ^ 21 ≤ 2 ^ 36 ∧
    R.descBits ≤ 2 ^ 50 := by
  have h := redsHalted_prefixRed_uCompG_cresLe (Pt := Pt) S ℓ P C K decT encT qep
    b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
  exact prefixGuarded_descBits_tight_of_uCompG S ℓ P C K qep decT encT Dh encPt
    hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
    ⟨by have := h.nodes; dsimp only at this; omega, by have := h.len; have := h.qLen; dsimp only at *; omega,
     Nat.le_trans (by have := h.len; have := h.qLen; have := h.opW; have := h.gameQ; have := h.samps; dsimp only at *; omega :
       _ ≤ 6 * 66 + 98 * (6 * 16000 + 1581000 + 503900 + 2600 + 6) + 6 * 1560 + 6 * 1349600 + 5300000 + 5 * 236340 + 61 * 18330 + 1000) (by norm_num)⟩

end PublicExports

end Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
