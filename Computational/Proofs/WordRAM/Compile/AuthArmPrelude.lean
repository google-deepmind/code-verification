/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeDispatch  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeAuthTl  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AuthCkArmNorm  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (`sok_split` runs `sok_walk` and its lemmas at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCutTac
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit
-- proof-setup: allow-public-import (`auth_ucloseB` runs `sok_defer_goal` at the use site)
public import Computational.Proofs.WordRAM.Compile.AuthHmArmSplitSel
-- proof-setup: allow-public-import (`auth_unif_close` meta elaborator accesses `NatrUnif.Cfg`)
public meta import Computational.Proofs.WordRAM.Compile.NatRangeUnifTac
public meta import Lean

/-!
# Shared setup for the `NatRange` SOK arms of the Auth handlers (`AuthArmPrelude`)

Untrusted. The Auth counterpart of `SigArmPrelude`: the numeric side conditions `AuthArmHyp`
(fuels from `AuthKindFuels.ofBudget`) shared by the arms of the two-stage Auth kind reductions
over `pqAuthPrimIface`, and the leaf macros (`auth_wleaf`, `auth_wleaf3`, `auth_sexpr`,
`auth_uclose`) for their `sok_split` arm theorems.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.AuthArmPrelude

open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genIfHooks ofB)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pbW pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif Ty.maxW)
open Computational.Proofs.WordRAM.Compile.NatRangeDispatch (AOK)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl (tlAuthPrim_mapQuery mapSampCast_authPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface PB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)

/-- Numeric side conditions shared by every Auth arm. -/
structure AuthArmHyp (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bp Np Bk Nk δ Bm Nm Kio : Nat) : Prop where
  hn : Nm < 2 ^ w
  hw1 : 1 < 2 ^ w
  hm : ∀ x B B', B ≤ B' → cap x B ≤ cap x B'
  hBp : Bp ≤ Bk
  hNp : Np ≤ Nk
  hδ : 536870912 ≤ δ
  hBk : Bk + δ + 100000 ≤ Bm
  hNk : Nk + δ + 100000 ≤ Nm
  hBN : 16384 * Bm ≤ Nm
  hBk0 : 65536 ≤ Bk
  /-- Uniform caps, for types whose blob widths are at most `65536` bytes (an unrestricted `∀ t`
  is unsatisfiable: `ioCap (.pbytes n) W` grows with `n`). -/
  hCM : ∀ t, Ty.maxW pbW t ≤ 65536 → Caps w t (Shp.unif cap Bm Nm t)
  hL : ∀ k, k ≤ Kio → MainSecurity.Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (k + 1))
  hKio : 2048 * Bm ≤ Kio
  hBA : B_A ≤ Bk
  hBkNk : Bk ≤ Nk
  hNid : S.N_id ≤ Nk
  hNrecv : S.N_recv ≤ Nk
  hNopk : S.N_opk ≤ Nk
  hNnoopk : S.N_no_opk ≤ Nk
  hNso : S.N_send_opk ≤ Nk
  hNsno : S.N_send_no_opk ≤ Nk
  hKon : (AuthKindFuels.ofBudget S b).K_on ≤ Nk
  hKon1 : (AuthKindFuels.ofBudget S b).K_on1 ≤ Nk
  hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ Nk
  hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤ Nk
  hMon : (AuthKindFuels.ofBudget S b).M_on ≤ Nk
  hMoff : (AuthKindFuels.ofBudget S b).M_off ≤ Nk
  hMdh : (AuthKindFuels.ofBudget S b).M_dh ≤ Nk
  hMsess : (AuthKindFuels.ofBudget S b).M_sess ≤ Nk
  hAvlH : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤ Nk
  hAvl512 : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤ 512
  hbAvl : _root_.ReductionDsl.bits (AuthKindFuels.ofBudget S b).K_cap ≤ 256
  hbNp : _root_.ReductionDsl.bits Np ≤ Bk
  hbNk : _root_.ReductionDsl.bits Nk ≤ Bk

theorem bits32 : _root_.ReductionDsl.bits 32 = 6 := by decide
theorem bits1 : _root_.ReductionDsl.bits 1 = 1 := by decide
theorem bits2 : _root_.ReductionDsl.bits 2 = 2 := by decide
theorem bits4 : _root_.ReductionDsl.bits 4 = 3 := by decide
theorem bits8 : _root_.ReductionDsl.bits 8 = 4 := by decide
theorem bits16 : _root_.ReductionDsl.bits 16 = 5 := by decide
theorem bits64 : _root_.ReductionDsl.bits 64 = 7 := by decide
theorem bits96 : _root_.ReductionDsl.bits 96 = 7 := by decide
theorem bits128 : _root_.ReductionDsl.bits 128 = 8 := by decide
theorem bits160 : _root_.ReductionDsl.bits 160 = 8 := by decide
theorem bits192 : _root_.ReductionDsl.bits 192 = 8 := by decide
theorem bits224 : _root_.ReductionDsl.bits 224 = 8 := by decide
theorem bits256 : _root_.ReductionDsl.bits 256 = 9 := by decide
theorem bits512 : _root_.ReductionDsl.bits 512 = 10 := by decide
theorem bits33 : _root_.ReductionDsl.bits 33 = 6 := by decide
theorem authMaxMsgLen_coe : ((_root_.SignalPqxdh.authMaxMsgLen : ℕ+) : ℕ) = 4096 := rfl
theorem authMaxWireLen_coe : ((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) = 8192 := rfl
theorem bits4096 : _root_.ReductionDsl.bits 4096 = 13 := by decide
theorem bits8192 : _root_.ReductionDsl.bits 8192 = 14 := by decide
theorem bits8318 : _root_.ReductionDsl.bits 8318 = 14 := by decide
theorem sigF_len : SignalPqxdh.F_X25519.length = 32 := by decide
theorem fitB_unit' (x : Shp (S := pqAtomicSig) Ty.unit) : fitB Ty.unit x = 0 := rfl
theorem nat_max_le' {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c :=
  Nat.max_le.2 ⟨h1, h2⟩

theorem bits_succ_le' (m : Nat) : _root_.ReductionDsl.bits (m + 1) ≤ _root_.ReductionDsl.bits m + 1 := by
  unfold _root_.ReductionDsl.bits
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : Nat.log 2 (m + 1) ≤ Nat.log 2 (m * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base (by omega) (by omega)] at h1
    omega

theorem bits_add_le' (n : Nat) : ∀ k, _root_.ReductionDsl.bits (n + k) ≤ _root_.ReductionDsl.bits n + k
  | 0 => le_rfl
  | k + 1 => (bits_succ_le' (n + k)).trans (by have := bits_add_le' n k; omega)

/-- `bits` of a walk-shifted nat bound `N + E * k`, from `bits N ≤ B`. -/
theorem bits_addE_le {N B : Nat} (hb : _root_.ReductionDsl.bits N ≤ B) (E k : Nat) :
    _root_.ReductionDsl.bits (N + E * k) ≤ B + E * k :=
  (bits_add_le' N _).trans (by omega)

theorem fitB_unif_nat (cap : pqAtomicSig.Base → Nat → Nat) (B N : Nat) :
    fitB Ty.nat (Shp.unif cap B N (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy Ty.nat)) =
      _root_.ReductionDsl.bits N := rfl

open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_of_aok)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedVar mapComp tlAuthPrim
  mapAuthPrimQuery)
open Computational.Proofs.WordRAM.Compile.NatRange (aComp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks_ansShp genIfHooks_smpShp)
open Computational.Proofs.WordRAM.Compile.NatRangePq (isLenOp lenShp pqOpHooks_opIo pqOpHooks_opShp)
open Computational.Proofs.WordRAM.Compile.NatRangeRename (aComp_compRename aExpr_exprRename)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl (compRename_bind_eq compRename_ret_eq
  compRename_sample_eq)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthTl (compRename_query_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  dropShadow1)

namespace AuthUnifClose

open Lean Meta Elab Tactic
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (unif_mono ofB_le_unif zero_le_unif)
open Computational.Proofs.WordRAM.Compile.NatRangeUnifTac (le_unif_base le_unif_nat le_unif_unit
  le_unif_bool le_unif_opt le_unif_tbl le_unif_prod le_unif_sum le_unif_list caps_via_unif
  caps_via_unifW unif_mono' ofB_le_unif' cap_le)
open Computational.Proofs.WordRAM.Compile.NatRangeUnifTac.NatrUnif (Cfg normGoal applyC
  abstractBig runLeaf)

/-- Close a base blob-cap leaf `a ≤ cap b B`, splitting any `Nat` `max` tree on the left and
discharging `0 ≤ _` by `Nat.zero_le` and `cap b B' ≤ cap b B` by `cap_le` (`hm`). -/
meta partial def closeCapLe (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let g ← normGoal g
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat &&
      (ty.getArg! 2).isAppOfArity ``Max.max 4 then
    let gs ← g.apply (mkConst ``nat_max_le')
    gs.forM (closeCapLe cfg)
  else if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat &&
      (ty.getArg! 2).nat? == some 0 then
    let _ ← g.apply (mkConst ``Nat.zero_le)
  else
    let r ← observing? do
      let gs ← applyC g ``cap_le #[none, some cfg.cap, some cfg.hm]
      pure gs
    match r with
    | some gs => gs.forM (runLeaf cfg)
    | none => runLeaf cfg g

/-- Syntax-directed walk of `NatRangeUnifTac.NatrUnif.walk` with `closeCapLe` on base blob caps. -/
meta partial def walkA (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let g ← normGoal g
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  match fn.constName? with
  | some ``And =>
    let gs ← g.apply (mkConst ``And.intro)
    gs.forM (walkA cfg)
  | some ``True => g.assign (mkConst ``True.intro)
  | some ``Caps =>
    if cfg.hCMW then
      let gs ← applyC g ``caps_via_unifW
        #[none, some cfg.cap, some args[1]!, none, none, none, none, some cfg.hCM, some args[2]!,
          some args[3]!]
      for g' in gs do
        let ty' ← instantiateMVars (← g'.getType)
        if ty'.isAppOfArity ``LE.le 4 &&
            (ty'.getArg! 2).isAppOf ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Ty.maxW then
          let r ← try Term.withoutErrToSorry (Tactic.run g' (Tactic.withoutRecover
              (evalTactic (← `(tactic| decide))))) catch e =>
            throwError "auth_unif_close: width bound of a `Caps` type failed:{indentD (MessageData.ofGoal g')}\n{e.toMessageData}"
          unless r.isEmpty do throwError "auth_unif_close: width bound left goals"
        else walkA cfg g'
    else
      let gs ← applyC g ``caps_via_unif
        #[none, some cfg.cap, some args[1]!, none, none, some cfg.hCM, some args[2]!, some args[3]!]
      gs.forM (walkA cfg)
  | some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le => walkLeA cfg g args
  | some ``MainSecurity.Fits =>
    let e := args[1]!
    if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).isAppOfArity ``HMul.hMul 6 &&
        ((e.getArg! 4).getArg! 4).isConstOf ``Computational.Proofs.WordRAM.Compile.Interface.opFitsK then
      let gs ← g.apply cfg.hL
      gs.forM (runLeaf cfg)
    else runLeaf cfg g
  | _ => runLeaf cfg g
where
  walkLeA (cfg : Cfg) (g : MVarId) (args : Array Expr) : TacticM Unit := do
    let t := args[1]!
    let s ← instantiateMVars args[2]!
    let sF := s.getAppFn.constName?
    if sF == some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.max then
      if let some gs ← observing? (g.apply
          (← mkConstWithFreshMVarLevels ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.max_le)) then
        gs.forM (walkA cfg)
      else walkTyA cfg g t
    else if sF == some ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero then
      if let some gs ← observing? (g.apply (← mkConstWithFreshMVarLevels ``zero_le_unif)) then
        gs.forM (runLeaf cfg)
      else walkTyA cfg g t
    else if sF == some ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif then
      let sa := s.getAppArgs
      let u ← instantiateMVars args[3]!
      let gs? ← observing? do
        if u.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif 5 then
          let ua := u.getAppArgs
          applyC g ``unif_mono' #[none, some cfg.cap, some cfg.hm, some sa[2]!, some ua[2]!,
            some sa[3]!, some ua[3]!]
        else applyC g ``unif_mono' #[none, some cfg.cap, some cfg.hm]
      match gs? with
      | some gs => gs.forM (runLeaf cfg)
      | none => walkTyA cfg g t
    else if sF == some ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB then
      let r ← observing? do
        let gs ← applyC g ``ofB_le_unif' #[none, some cfg.cap, some cfg.hm]
        match gs with
        | gNF :: rest => gNF.refl; pure rest
        | [] => pure []
      match r with
      | some rest => rest.forM (runLeaf cfg)
      | none => walkTyA cfg g t
    else walkTyA cfg g t
  walkTyA (cfg : Cfg) (g : MVarId) (t : Expr) : TacticM Unit := do
    let t' ← whnfD t
    let c := t'.getAppFn.constName?
    let lem := match c with
      | some ``ReductionDsl.Ty.base => some ``le_unif_base
      | some ``ReductionDsl.Ty.nat => some ``le_unif_nat
      | some ``ReductionDsl.Ty.unit => some ``le_unif_unit
      | some ``ReductionDsl.Ty.bool => some ``le_unif_bool
      | some ``ReductionDsl.Ty.opt => some ``le_unif_opt
      | some ``ReductionDsl.Ty.tbl => some ``le_unif_tbl
      | some ``ReductionDsl.Ty.prod => some ``le_unif_prod
      | some ``ReductionDsl.Ty.sum => some ``le_unif_sum
      | some ``ReductionDsl.Ty.list => some ``le_unif_list
      | _ => none
    match lem with
    | none => runLeaf cfg g
    | some l =>
      let gs ← applyC g l #[none, some cfg.cap]
      for g' in gs do
        if ← g'.isAssigned then continue
        let g' ← normGoal g'
        let ty ← whnfR (← instantiateMVars (← g'.getType))
        if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le then walkA cfg g'
        else closeCapLe cfg g'

syntax "auth_unif_close " term:max term:max term:max term:max term:max term:max " [" ident,* "]" : tactic
elab_rules : tactic
  | `(tactic| auth_unif_close $cap $hm $hCM $Bm $Nm $hL [$ids,*]) => do
    let cfg0 : Cfg := {
      cap := ← elabTerm cap none, hm := ← elabTerm hm none, hCM := ← elabTerm hCM none,
      Bm := ← elabTerm Bm none, Nm := ← elabTerm Nm none, hL := ← elabTerm hL none,
      simpIds := ids.getElems, leafCache := ← IO.mkRef {}, leCache := ← IO.mkRef {} }
    let hCMW ← forallTelescopeReducing (← inferType cfg0.hCM) fun xs _ => pure (decide (xs.size ≥ 2))
    let cfg0 := { cfg0 with hCMW }
    for g in ← getUnsolvedGoals do
      let g ← abstractBig g
      let fvs := (← g.getDecl).lctx.getFVarIds
      let lc ← IO.mkRef {}
      let ec ← IO.mkRef {}
      let cfg : Cfg := { cfg0 with fvars := fvs, leafCache := lc, leCache := ec }
      walkA cfg g
    setGoals []

end AuthUnifClose

/-- Goal-local walker unfolding for Auth (`tlAuthPrim`) arms, including `wk1`, `wk2`, and
`AuthHs.Ext` / `AuthPrf.Ext` weakenings. -/
macro "auth_go" : tactic => `(tactic| natr_unfold_local [aComp, aExpr,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ,
    Computational.Proofs.WordRAM.Compile.NatRangeRename.AEnv.ofFn,
    aComp_compRename, aExpr_exprRename, embedVar, mapSampCast_authPrim, tlAuthPrim_mapQuery,
    dropShadow0, dropShadow1, pqOpHooks_opShp, pqOpHooks_opIo, genIfHooks_smpShp, genIfHooks_ansShp,
    isLenOp, lenShp,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2,
    eq_self_iff_true, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, and_self,
    _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.dom,
    _root_.ReductionDsl.AtomicPureOp.cost,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.step,
    SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Ext.wk,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Ext.step,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Ext.refl,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.step,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.refl])

section
variable (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
  (Bp Np Bk Nk δ Bm Nm Kio : Nat)
  (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
  (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)

theorem leaf_of_aokA (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {ε : AEnv Γ}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t} {U : Shp t}
    (h : AOK w (pqOpHooks cap) (genIfHooks pqAuthPrimIface cap B_A) ε c U) : SOK w enc A ε c U :=
  sok_of_aok _ _ hH hS hA h.1 h.2

macro "auth_uclose" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  auth_unif_close $cap ($h).hm ($h).hCM $Bm $Nm ($h).hL [fitB, Shp.unif, Shp.zero, Shp.max,
    _root_.SignalPqxdh.Costed.authCodec, _root_.SignalPqxdh.Costed.authRT,
    List.length_replicate, ReductionDsl.Ty.ioCap,
    ReductionDsl.AtomicSort.ioCap, ReductionDsl.AtomicBaseUnif.cost,
    ReductionDsl.AtomicBaseUnif.sort, ofB,
    Computational.Proofs.SignalPqxdh.AtomicLift.embedTy,
    Computational.Proofs.SignalPqxdh.AtomicLift.embedSort,
    SignalPqxdh.LegacyCosted.PTag.cod, SignalPqxdh.LegacyCosted.B,
    SignalPqxdh.LegacyCosted.msgKeysT, SignalPqxdh.LegacyCosted.drKeyT,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
    Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ,
    Computational.Proofs.WordRAM.Compile.AuthCkArmNorm.ck_max_add, Nat.max_le,
    bits32, PNat.val_ofNat, MainSecurity.Fits, ReductionDsl.PTag.cod, ReductionDsl.PB,
    PNat.add_coe, PNat.one_coe, Nat.add_eq, Nat.succ_eq_add_one, sigF_len, fitB_unit',
    SignalPqxdh.Costed.PB, bits1, bits2, bits4, bits8, bits16, bits64, bits96, bits128,
    bits160, bits192, bits224, bits256, bits512, bits33, bits4096, bits8192, bits8318,
    authMaxMsgLen_coe, authMaxWireLen_coe]))
macro "auth_wleaf" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  try ck_optNorm
  try ck_varNorm
  apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
  unfold AOK
  try (ck_headIn tlAuthPrim_mapQuery; repeat erw [tlAuthPrim_mapQuery])
  try (ck_headIn mapSampCast_authPrim; repeat erw [mapSampCast_authPrim])
  try (ck_headIn compRename_bind_eq; repeat erw [compRename_bind_eq])
  try (ck_headIn compRename_query_eq; repeat erw [compRename_query_eq])
  try (ck_headIn compRename_sample_eq; repeat erw [compRename_sample_eq])
  try (ck_headIn compRename_ret_eq; repeat erw [compRename_ret_eq])
  try simp only [mapAuthPrimQuery]
  try auth_go
  try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
  try auth_go
  bits_hint
  auth_uclose $h $cap $Bm $Nm))
macro "auth_sexpr" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| (
  try ck_optNorm
  try ck_varNorm
  try simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
  try auth_go
  bits_hint
  auth_uclose $h $cap $Bm $Nm))

open Lean Meta Elab Tactic in
/-- Succeeds iff the program of the `SOK` target is `Comp.ret`. -/
elab "auth_isRet" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.getAppArgs.any (·.isAppOf ``_root_.ReductionDsl.Comp.ret) do
    throwError "auth_isRet: program is not a ret"

open Lean Meta Elab Tactic in
/-- Succeeds iff the main goal is a scalar `Nat` inequality (`≤` / `<`) or `MainSecurity.Fits`
(never a `Shp.Le` or `Caps` goal over a compound shape). -/
elab "auth_guardScalar" : tactic => withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let ok := ((ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4) &&
      (ty.getArg! 0).isConstOf ``Nat) || ty.isAppOf ``MainSecurity.Fits
  unless ok do throwError "auth_guardScalar: not a scalar numeric/Fits goal"

open Lean Meta Elab Tactic in
/-- The arguments `t` of the closed `bits t` subterms of `e` (memoized on visited subterms). -/
meta partial def bitsArgs (e : Expr) : StateT (Std.HashSet Expr × Array Expr) MetaM Unit := do
  if (← get).1.contains e then return
  modify fun (v, a) => (v.insert e, a)
  if e.isAppOfArity ``_root_.ReductionDsl.bits 1 && !e.appArg!.hasLooseBVars then
    modify fun (v, a) => (v, a.push e.appArg!)
  match e with
  | .app f a => bitsArgs f; bitsArgs a
  | .lam _ t b _ | .forallE _ t b _ => bitsArgs t; bitsArgs b
  | .letE _ t v b _ => bitsArgs t; bitsArgs v; bitsArgs b
  | .mdata _ b | .proj _ _ b => bitsArgs b
  | _ => pure ()

open Lean Meta in
/-- Reduce `t` to a free variable when it is one up to `whnfD` (env projections), else keep it. -/
meta def normFV (t : Expr) : MetaM Expr := do
  let t' ← whnfD t
  return if t'.isFVar then t' else t

/-- The value of the read `ε.get v` when `ε` is an `AEnv.cons` chain and `v` a `Var` numeral. -/
meta partial def authEvalGet (ε v : Lean.Expr) : Option Lean.Expr :=
  if !ε.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRange.AEnv.cons 5 then none
  else if v.isAppOfArity ``_root_.ReductionDsl.Var.zero 3 then some (ε.getArg! 3)
  else if v.isAppOfArity ``_root_.ReductionDsl.Var.succ 5 then authEvalGet ε.appArg! v.appArg!
  else none

open Lean Meta in
/-- `authEvalGet` with the variable put in weak head normal form (`whnfD`) at each step, for reads
through `embedVar` / `Ext.wk` variables that are not syntactic `Var` numerals. -/
meta partial def authEvalGetM (ε v : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if !ε.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRange.AEnv.cons 5 then return none
  let v ← if v.isAppOfArity ``_root_.ReductionDsl.Var.zero 3 || v.isAppOfArity ``_root_.ReductionDsl.Var.succ 5
    then pure v else whnfD v
  if v.isAppOfArity ``_root_.ReductionDsl.Var.zero 3 then return some (ε.getArg! 3)
  else if v.isAppOfArity ``_root_.ReductionDsl.Var.succ 5 then authEvalGetM ε.appArg! v.appArg!
  else return none

open Lean Meta Elab Tactic in
/-- `auth_getEval`: replace every closed environment read `ε.get v` of the target, with `ε` an
`AEnv.cons` chain and `v` a `Var` numeral, by the selected entry (a definitional `change`,
innermost reads first). Fails if nothing changed. -/
elab "auth_getEval" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let n ← IO.mkRef 0
  let t' ← Lean.Meta.transform t (post := fun e => do
    if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get 5 && !e.hasLooseBVars then
      if let some e' := authEvalGet (e.getArg! 3) e.appArg! then
        n.modify (· + 1)
        return .done e'
      if let some e' ← authEvalGetM (e.getArg! 3) e.appArg! then
        n.modify (· + 1)
        return .done e'
    return .done e)
  if (← n.get) == 0 then throwError "auth_getEval: no environment read to evaluate"
  replaceMainGoal [← g.replaceTargetDefEq t']

open Lean Meta Elab Tactic in
/-- `auth_bits_facts`: on a scalar goal (`auth_guardScalar`), unfold `fitB` / legacy primitive
types and add linear upper bounds for every closed `bits t` subterm. Never runs on `Shp.Le` or
`Caps`, avoiding deep recursion over compound shapes. -/
elab "auth_bits_facts" : tactic => do
  evalTactic (← `(tactic| auth_guardScalar))
  evalTactic (← `(tactic| try dsimp only [
      Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
      Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ,
      SignalPqxdh.LegacyCosted.PTag.cod, SignalPqxdh.LegacyCosted.B,
      SignalPqxdh.LegacyCosted.msgKeysT, SignalPqxdh.LegacyCosted.drKeyT,
      Computational.Proofs.SignalPqxdh.AtomicLift.embedTy,
      Computational.Proofs.SignalPqxdh.AtomicLift.embedSort,
      _root_.ReductionDsl.PB, _root_.SignalPqxdh.Costed.PB,
      authMaxMsgLen_coe, authMaxWireLen_coe,
      Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif, fitB, ofB,
      PNat.val_ofNat, Nat.cast_ofNat, Nat.cast_id, bits32]))
  withMainContext do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let (_, (_, ts)) ← (bitsArgs ty).run ({}, #[])
    let mut seen : Std.HashSet Expr := {}
    let mut todo := ts.toList
    let mut hs : Array Hypothesis := #[]
    while !todo.isEmpty do
      let t := todo.head!
      todo := todo.tail!
      if seen.contains t then continue
      seen := seen.insert t
      if t.isAppOfArity ``HMul.hMul 6 then
        let a ← normFV (t.getArg! 4)
        let b ← normFV (t.getArg! 5)
        let pf ← mkAppM ``_root_.ReductionDsl.bits_mul #[a, b]
        hs := hs.push { userName := `hbitsM, type := ← inferType pf, value := pf }
        todo := a :: b :: todo
      else if t.isAppOfArity ``HAdd.hAdd 6 then
        let n ← normFV (t.getArg! 4)
        let k := t.getArg! 5
        let pf ← mkAppM ``bits_add_le' #[n, k]
        hs := hs.push { userName := `hbitsA, type := ← inferType pf, value := pf }
        todo := n :: todo
      else
        let t' ← whnfD t
        let t := if t'.isFVar then t' else t
        let pf ← mkAppM ``_root_.ReductionDsl.bits_le_succ #[t]
        hs := hs.push { userName := `hbitsS, type := ← inferType pf, value := pf }
    hs := hs.mapIdx fun i hy => { hy with userName := Name.mkSimple s!"hbits{i}" }
    let (_, g') ← g.assertHypotheses hs
    replaceMainGoal [g']
    unless hs.isEmpty do
      let locs : Array (TSyntax `term) := hs.map fun hy => ⟨mkIdent hy.userName⟩
      evalTactic (← `(tactic| try dsimp only [
        Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
        Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ,
        SignalPqxdh.LegacyCosted.PTag.cod, SignalPqxdh.LegacyCosted.B,
        SignalPqxdh.LegacyCosted.msgKeysT, SignalPqxdh.LegacyCosted.drKeyT,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedTy,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedSort,
        _root_.ReductionDsl.PB, _root_.SignalPqxdh.Costed.PB,
        authMaxMsgLen_coe, authMaxWireLen_coe,
        Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif, fitB, ofB,
        PNat.val_ofNat, bits32] at $locs*))

/-- The structure and field index of a `Prod` projection (`Expr.proj` or `Prod.fst`/`Prod.snd`). -/
meta def authProjOf? (e : Lean.Expr) : Option (Lean.Expr × Nat) :=
  match e with
  | .proj ``Prod i s => some (s, i)
  | _ =>
    if e.isAppOfArity ``Prod.fst 3 then some (e.appArg!, 0)
    else if e.isAppOfArity ``Prod.snd 3 then some (e.appArg!, 1)
    else none

/-- The X25519 filler length, for `omega` in `auth_ucloseB`'s cheap closer. -/
theorem auth_F_X25519_length : _root_.SignalPqxdh.F_X25519.length = 32 := by
  simp [_root_.SignalPqxdh.F_X25519]

open Lean Meta Elab Tactic in
/-- `auth_guardLe`: fail unless the main goal is syntactically a `Nat` `≤` (no unfolding). -/
elab "auth_guardLe" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Nat do
    throwError "auth_guardLe: not a `Nat` ≤ goal"

open Lean Elab Tactic in
/-- Runs `t`, turning any runtime exception into an ordinary catchable tactic failure. -/
elab "auth_tryRT " t:tactic : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun _ => do
    s.restore
    throwError "auth_tryRT: runtime exception"

open Lean Elab Tactic Meta in
/-- Split a goal that is syntactically a nested conjunction into its conjuncts without `whnf` or
recursive tactic elaboration (`refine`). -/
meta partial def authSplitAndS (g : MVarId) : MetaM (List MVarId) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← authSplitAndS ga.mvarId!) ++ (← authSplitAndS gb.mvarId!)
  else
    return [g]

open Lean Elab Tactic Meta in
elab "auth_andSplitS" : tactic => do
  let g ← getMainGoal
  let gs ← g.withContext (authSplitAndS g)
  replaceMainGoal gs

open Lean Meta Elab Tactic in
/-- `auth_projNormAll`: reduce each `Prod` projection of the target whose source is a uniform,
zero or `ofB` shape or a pair literal (innermost first, by `whnfD` of the source only, a
definitional `change`). Fails if nothing is reduced. -/
elab "auth_projNormAll" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let n ← IO.mkRef 0
  let heads : List Name := [``Computational.Proofs.WordRAM.Compile.NatRangeUnif.Shp.unif,
    ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero,
    ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB, ``Prod.mk]
  let t' ← Lean.Meta.transform t (post := fun e => do
    let some (s, i) := authProjOf? e | return .done e
    let some c := s.getAppFn.constName? | return .done e
    unless heads.contains c do return .done e
    let s' ← whnfD s
    if s'.isAppOfArity ``Prod.mk 4 then
      n.modify (· + 1)
      return .done (if i == 0 then s'.getArg! 2 else s'.getArg! 3)
    return .done e)
  if (← n.get) == 0 then throwError "auth_projNormAll: no shape projection"
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- `auth_cheapLe h`: close a `Nat` `≤` leaf by `omega`, or by splitting `max` on the left and
closing each `cap b B ≤ cap b B'` by monotonicity (`h.hm`) and `omega`. Fails unless the goal is a
`Nat` `≤` (checked syntactically, so it never unfolds a shape). -/
macro "auth_cheapLe" h:ident : tactic => `(tactic| (
  auth_guardLe
  try auth_projNormAll
  have _ := auth_F_X25519_length
  first
  | omega
  | (repeat' refine max_le ?_ ?_
     all_goals first
       | omega
       | (refine ($h).hm _ _ _ ?_
          try simp only [ReductionDsl.AtomicBaseUnif.cost, PNat.val_ofNat, PNat.add_coe]
          omega))))

/-- `auth_uclose` for arms whose responses carry a walk-shifted nat (`bits (Nk + E * k)` leaves). -/
macro "auth_ucloseB" h:ident cap:ident Bm:ident Nm:ident E:ident : tactic => `(tactic| all_goals sok_defer_goal (first
  | trivial
  | auth_cheapLe $h
  | (bits_hint; auth_uclose $h $cap $Bm $Nm)
  | (auth_guardScalar
     try (repeat erw [fitB_unif_nat])
     have _ := bits_addE_le ($h).hbNk $E 1
     have _ := bits_addE_le ($h).hbNk $E 2
     have _ := bits_addE_le ($h).hbNk $E 3
     have _ := bits_addE_le ($h).hbNk $E 4
     have _ := bits_addE_le ($h).hbNk $E 5
     have _ := bits_addE_le ($h).hbNk $E 6
     have _ := bits_addE_le ($h).hbNk $E 7
     have _ := bits_addE_le ($h).hbNk $E 8
     have _ := bits_addE_le ($h).hbNk $E 9
     have _ := bits_addE_le ($h).hbNk $E 10
     have _ := bits_addE_le ($h).hbNk $E 11
     have _ := bits_addE_le ($h).hbNk $E 12
     have _ := bits_addE_le ($h).hbNk $E 13
     have _ := bits_addE_le ($h).hbNk $E 14
     have _ := bits_addE_le ($h).hbNk $E 15
     have _ := bits_addE_le ($h).hbNk $E 16
     auth_uclose $h $cap $Bm $Nm)
  | (auth_guardScalar
     try (repeat erw [fitB_unif_nat])
     auth_bits_facts
     try ck_dedup
     try ck_maxResL 16
     auth_uclose $h $cap $Bm $Nm)))

open Lean Meta Elab Tactic in
/-- `auth_projNorm`: reduce each `Prod` projection of an `ofB` shape in the target (innermost first)
by `whnfD` of the projected `ofB` only (a definitional `change`), keeping just the projected
component. Fails if nothing is reduced. -/
elab "auth_projNorm" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let n ← IO.mkRef 0
  let t' ← Lean.Meta.transform t (post := fun e => do
    let some (s, i) := authProjOf? e | return .done e
    unless s.getAppFn.isConstOf ``Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB do return .done e
    let s' ← whnfD s
    if s'.isAppOfArity ``Prod.mk 4 then
      n.modify (· + 1)
      return .done (if i == 0 then s'.getArg! 2 else s'.getArg! 3)
    return .done e)
  if (← n.get) == 0 then throwError "auth_projNorm: no ofB projection"
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- Split the leaf obligation into its conjuncts via compiled `MetaM` (`auth_andSplitS`) and
normalize scalar conjuncts cheaply before `auth_ucloseB`. -/
macro "auth_preNorm" : tactic => `(tactic| (
  auth_andSplitS
  all_goals (try auth_getEval)
  all_goals (try (auth_guardScalar; dsimp only [fitB]))
  all_goals (try auth_projNorm)))

/-- Leaf tactic for a `Comp.ret` leaf: skips no-op query/sample `erw` passes over large targets. -/
macro "auth_wleafRetB" h:ident cap:ident Bm:ident Nm:ident E:ident : tactic => `(tactic| (
  try ck_optNorm
  try ck_varNorm
  apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
  unfold AOK
  try auth_go
  try auth_getEval
  try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
    Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
  try auth_go
  auth_preNorm
  auth_ucloseB $h $cap $Bm $Nm $E))

macro "auth_wleafB" h:ident cap:ident Bm:ident Nm:ident E:ident : tactic => `(tactic| first
  | ((fail_if_success sok_in_defer); auth_tryRT (auth_wleaf $h $cap $Bm $Nm))
  | (auth_isRet; auth_wleafRetB $h $cap $Bm $Nm $E)
  | (try ck_optNorm
     try ck_varNorm
     apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
     unfold AOK
     try (ck_headIn tlAuthPrim_mapQuery; repeat erw [tlAuthPrim_mapQuery])
     try (ck_headIn mapSampCast_authPrim; repeat erw [mapSampCast_authPrim])
     try (ck_headIn compRename_bind_eq; repeat erw [compRename_bind_eq])
     try (ck_headIn compRename_query_eq; repeat erw [compRename_query_eq])
     try (ck_headIn compRename_sample_eq; repeat erw [compRename_sample_eq])
     try (ck_headIn compRename_ret_eq; repeat erw [compRename_ret_eq])
     try simp only [mapAuthPrimQuery]
     try auth_go
     try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     auth_preNorm
     auth_ucloseB $h $cap $Bm $Nm $E)
  | (try ck_optNorm
     try ck_varNorm
     apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
     unfold AOK
     dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]
     try (ck_headIn tlAuthPrim_mapQuery; repeat erw [tlAuthPrim_mapQuery])
     dsimp only [mapAuthPrimQuery]
     try (ck_headIn compRename_query_eq; repeat erw [compRename_query_eq])
     try auth_go
     try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     auth_preNorm
     auth_ucloseB $h $cap $Bm $Nm $E))
macro "auth_sexprB" h:ident cap:ident Bm:ident Nm:ident E:ident : tactic => `(tactic| first
  | ((fail_if_success sok_in_defer); auth_tryRT (auth_sexpr $h $cap $Bm $Nm))
  | (try ck_optNorm
     try ck_varNorm
     try simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     auth_preNorm
     auth_ucloseB $h $cap $Bm $Nm $E))

end

end Computational.Proofs.WordRAM.Compile.AuthArmPrelude
