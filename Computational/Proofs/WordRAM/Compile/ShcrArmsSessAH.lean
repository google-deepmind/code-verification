/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

/-!
# `NatRange` SOK legs of the hoisted two-stage Auth handlers: session legs (`ShcrArmsSessAH`)

Untrusted. Per-leg `SOK` theorems (`sok_split_sel`) for the session legs of
`shcrAuth1KeyKindProgH`'s `handlePre` / `handlePost`, from a uniform input shape
`Shp.unif cap Bk Nk`, under `AuthArmHyp`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp leaf_of_aokA
  authMaxMsgLen_coe authMaxWireLen_coe bits32 bits4096 bits8192)
open Computational.Proofs.WordRAM.Compile.AuthCkArmNorm (ck_shpMax_base_fst)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp Caps)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genIfHooks ofB)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks pbW)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif Ty.maxW)
open Computational.Proofs.WordRAM.Compile.NatRangeDispatch (AOK)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl (tlAuthPrim_mapQuery
  mapSampCast_authPrim compRename_bind_eq compRename_ret_eq compRename_sample_eq)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthTl (compRename_query_eq)
open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy sendQTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shcrSendKC)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedSort mapComp tlAuthPrim mapAuthPrimQuery)

theorem bits33_eq : _root_.ReductionDsl.bits 33 = 6 := by decide

theorem maxBitsMulLe (c Y : Nat) :
    max (_root_.ReductionDsl.bits (c * Y)) Y ≤ Y + _root_.ReductionDsl.bits c + 1 := by
  have h1 := Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_mul_le c Y
  have h2 := Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_le_succ Y
  omega

theorem bitsMulLe' (c Z : Nat) :
    _root_.ReductionDsl.bits (c * Z) ≤ _root_.ReductionDsl.bits c + Z + 1 := by
  have h1 := Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_mul_le c Z
  have h2 := Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_le_succ Z
  omega

open Lean Meta in
meta def shcrInnerMax? (e : Expr) : Option Expr :=
  let isMax (x : Expr) := x.isAppOfArity ``Max.max 4 && (x.getArg! 0).isConstOf ``Nat && !x.hasLooseBVars
  e.find? fun x => isMax x && !((x.getArg! 2).find? isMax).isSome && !((x.getArg! 3).find? isMax).isSome

open Lean Meta Elab Tactic in
elab "shcr_genMax" : tactic => withMainContext do
  for _ in [0:64] do
    let g ← getMainGoal
    let found ← g.withContext do
      let mut found : Option Expr := shcrInnerMax? (← instantiateMVars (← g.getType))
      if found.isNone then
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if let some x := shcrInnerMax? (← instantiateMVars d.type) then found := some x; break
      return found
    let some e := found | return
    g.withContext do
      let a := e.getArg! 2
      let b := e.getArg! 3
      let pA ← mkAppM ``Nat.le_max_left #[a, b]
      let pB ← mkAppM ``Nat.le_max_right #[a, b]
      let pC ← mkAppM ``max_choice #[a, b]
      let tC := mkOr (← mkEq e a) (← mkEq e b)
      unless ← isDefEq tC (← inferType pC) do throwError "shcr_genMax: max_choice mismatch"
      let (_, g) ← (← g.assert `hmxC tC pC).intro1P
      let (_, g) ← (← g.assert `hmxB (← inferType pB) pB).intro1P
      let (_, g) ← (← g.assert `hmxA (← inferType pA) pA).intro1P
      g.withContext do
        let hs ← (← getLCtx).foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail then return acc
          if ((← instantiateMVars d.type).find? (· == e)).isSome then return acc.push d.fvarId
          return acc
        let (_, g) ← g.revert hs (preserveOrder := true)
        g.withContext do
          let ty ← instantiateMVars (← g.getType)
          let tNew ← withLocalDeclD `m (mkConst ``Nat) fun x => do
            mkForallFVars #[x] (ty.replace fun y => if y == e then some x else none)
          let gNew ← mkFreshExprSyntheticOpaqueMVar tNew (← g.getTag)
          g.assign (mkApp gNew e)
          let (_, g') ← gNew.mvarId!.introNP (1 + hs.size)
          replaceMainGoal [g']

elab "shcr_genMaxBits" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let isPat : Lean.Expr → Bool := fun e =>
    e.isAppOfArity ``Max.max 4 &&
      (e.getArg! 2).isAppOfArity ``_root_.ReductionDsl.bits 1 &&
      ((e.getArg! 2).getArg! 0).isAppOfArity ``HMul.hMul 6 &&
      ((e.getArg! 2).getArg! 0).getArg! 5 == e.getArg! 3
  let some e := t.find? isPat | Lean.throwError "shcr_genMaxBits: none"
  let cs ← Lean.Elab.Term.exprToSyntax (((e.getArg! 2).getArg! 0).getArg! 4)
  let ys ← Lean.Elab.Term.exprToSyntax (e.getArg! 3)
  let es ← Lean.Elab.Term.exprToSyntax e
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    have _hmb := maxBitsMulLe $cs $ys
    generalize $es = _M at _hmb ⊢
    try simp -failIfUnchanged only [authMaxWireLen_coe, authMaxMsgLen_coe, PNat.val_ofNat,
      bits8192, bits4096, bits33_eq, bits32] at _hmb)))

open Lean in
meta partial def shcrCollectBits (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``_root_.ReductionDsl.bits 1 then acc.push e else acc
    shcrCollectBits a (shcrCollectBits f acc)
  | .mdata _ b => shcrCollectBits b acc
  | _ => acc

elab "shcr_bitsMulHint" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let ms := (← Lean.getLCtx).foldl (init := #[]) fun acc d =>
    if d.userName.eraseMacroScopes == `_M then acc.push d.fvarId else acc
  if ms.isEmpty then Lean.throwError "shcr_bitsMulHint: no _M"
  let isPat : Lean.Expr → Bool := fun e =>
    e.isAppOfArity ``_root_.ReductionDsl.bits 1 && (e.getArg! 0).isAppOfArity ``HMul.hMul 6 &&
      ms.any fun m => ((e.getArg! 0).getArg! 5).containsFVar m
  let mut seen : Array Lean.Expr := #[]
  for b in shcrCollectBits t #[] do
    if isPat b && !seen.contains b then seen := seen.push b
  if seen.isEmpty then Lean.throwError "shcr_bitsMulHint: none"
  for e in seen do
    let cs ← Lean.Elab.Term.exprToSyntax ((e.getArg! 0).getArg! 4)
    let zs ← Lean.Elab.Term.exprToSyntax ((e.getArg! 0).getArg! 5)
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      have _hbm := bitsMulLe' $cs $zs
      try simp -failIfUnchanged only [authMaxWireLen_coe, authMaxMsgLen_coe, PNat.val_ofNat,
        bits8192, bits4096, bits33_eq, bits32] at _hbm)))

open Lean Elab Tactic Meta in
elab "shcr_genBitsAll" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let mut seen : Array Expr := #[]
  for b in shcrCollectBits t #[] do
    if !b.hasLooseBVars && !seen.contains b then seen := seen.push b
  for b in seen do
    let p ← if b.appArg!.isAppOfArity ``HMul.hMul 6 then
        mkAppM ``bitsMulLe' #[b.appArg!.appFn!.appArg!, b.appArg!.appArg!]
      else
        mkAppM ``Computational.Proofs.WordRAM.Compile.NatRangeAuthTl.bits_le_succ #[b.appArg!]
    let g ← getMainGoal
    let (_, g') ← (← g.assert `hbitsG (← inferType p) p).intro1P
    replaceMainGoal [g']
    evalTactic (← `(tactic| try simp -failIfUnchanged only [authMaxWireLen_coe, authMaxMsgLen_coe,
      PNat.val_ofNat, bits8192, bits4096, bits33_eq, bits32] at hbitsG))
    let bs ← Lean.Elab.Term.exprToSyntax b
    evalTactic (← `(tactic| generalize $bs:term = _Z at *))

macro "shcr_normWireArith" : tactic => `(tactic| (
  try dsimp only [fitB, ofB, embedTy, embedSort, SignalPqxdh.LegacyCosted.B,
    _root_.ReductionDsl.PB, _root_.SignalPqxdh.Costed.PB, ck_shpMax_base_fst,
    List.length_nil, List.length_cons]
  try simp -failIfUnchanged only [PNat.add_coe, PNat.mul_coe, PNat.one_coe, PNat.val_ofNat, authMaxMsgLen_coe]
  have _hw : ((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) = 8192 := authMaxWireLen_coe
  have _hbw : _root_.ReductionDsl.bits ((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) = 14 := by
    rw [_hw]; exact bits8192
  generalize ((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) = _W at _hw _hbw ⊢
  try (repeat shcr_genMaxBits)
  try shcr_bitsMulHint
  try shcr_genBitsAll
  try simp -failIfUnchanged only [_hbw, bits33_eq, bits32, bits4096, bits8192] at *
  subst _hw
  try ck_maxResL 32
  shcr_genMax))

open Lean Elab Tactic in
elab "shcr_pbCaps" h:ident : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Caps 4 &&
      ((t.getArg! 2).isAppOf ``_root_.ReductionDsl.PB ||
       (t.getArg! 2).isAppOf ``_root_.SignalPqxdh.Costed.PB ||
       (t.getArg! 2).isAppOf ``Ty.base) do
    throwError "shcr_pbCaps: not Caps w base s"
  let ts ← Term.exprToSyntax (t.getArg! 2)
  evalTactic (← `(tactic| (
    have _hc := ($h).hCM $ts (by
      try dsimp only [Ty.maxW, pbW, embedTy, embedSort, SignalPqxdh.LegacyCosted.B,
        _root_.ReductionDsl.PB, _root_.SignalPqxdh.Costed.PB]
      simp -failIfUnchanged only [PNat.add_coe, PNat.mul_coe, PNat.one_coe, PNat.val_ofNat,
        authMaxWireLen_coe, authMaxMsgLen_coe]
      omega)
    simp -failIfUnchanged only [Caps, Shp.unif, MainSecurity.Fits] at _hc ⊢
    refine Nat.lt_of_le_of_lt (($h).hm _ _ _ ?_) _hc
    clear _hc
    have _hBk := ($h).hBk
    shcr_normWireArith
    omega)))

open Lean Elab Tactic in
elab "shcr_scalarCaps" h:ident : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Caps 4 &&
      ((t.getArg! 2).isAppOf ``Ty.nat || (t.getArg! 2).isAppOf ``Ty.bool ||
       (t.getArg! 2).isAppOf ``Ty.unit) do
    throwError "shcr_scalarCaps: not scalar Caps"
  evalTactic (← `(tactic| (
    dsimp only [Caps, MainSecurity.Fits, Shp.unif, ofB]
    first
      | exact True.intro
      | (have _hn := ($h).hn; have _hBN := ($h).hBN; have _hBk := ($h).hBk; have _hNk := ($h).hNk
         shcr_normWireArith
         omega))))

open Lean Elab Tactic in
elab "shcr_pbFits" h:ident : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``MainSecurity.Fits 2 do throwError "shcr_pbFits: not Fits"
  evalTactic (← `(tactic| first
    | (refine ($h).hL _ ?_
       try dsimp only [fitB, ofB, _root_.ReductionDsl.Ty.ioCap, _root_.ReductionDsl.pqAtomicSig,
         _root_.ReductionDsl.atomicSig, _root_.ReductionDsl.AtomicSort.ioCap,
         embedTy, embedSort, SignalPqxdh.LegacyCosted.B,
         _root_.ReductionDsl.PB, _root_.SignalPqxdh.Costed.PB, ck_shpMax_base_fst,
         List.length_nil, List.length_cons]
       try dsimp only [_root_.ReductionDsl.AtomicSort.ioCap]
       have _hBk := ($h).hBk
       have _hKio := ($h).hKio
       shcr_normWireArith
       omega)
    | (simp -failIfUnchanged only [MainSecurity.Fits]
       have _hn := ($h).hn; have _hBN := ($h).hBN; have _hBk := ($h).hBk; have _hNk := ($h).hNk
       shcr_normWireArith
       omega)))

open Lean Elab Tactic Meta in
elab "shcr_isBaseLe" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  unless t.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le &&
      t.getAppArgs.any (·.isAppOf ``ofB) do
    throwError "shcr_isBaseLe: not ofB Shp.Le"

macro "shcr_sess_ucloseD" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| all_goals sok_defer_goal (first
  | exact True.intro
  | auth_cheapLe $h
  | shcr_pbCaps $h
  | shcr_scalarCaps $h
  | shcr_pbFits $h
  | (shcr_isBaseLe
     dsimp only [Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le,
       embedTy, embedSort, SignalPqxdh.LegacyCosted.B, _root_.ReductionDsl.PB,
       _root_.SignalPqxdh.Costed.PB, ofB, Shp.unif, ck_shpMax_base_fst,
       List.length_nil, List.length_cons]
     refine And.intro ?_ (($h).hm _ _ _ ?_)
     all_goals (have _hBk := ($h).hBk; have _hNk := ($h).hNk; shcr_normWireArith; omega))
  | (auth_guardScalar
     try dsimp only [Shp.unif]
     have _hn := ($h).hn; have _hNk := ($h).hNk; have _hBk := ($h).hBk; have _hBN := ($h).hBN
     try simp -failIfUnchanged only [MainSecurity.Fits]
     shcr_normWireArith
     omega)
  | auth_tryRT (bits_hint; auth_uclose $h $cap $Bm $Nm)
  | (auth_guardScalar
     auth_bits_facts
     try ck_dedup
     try ck_maxResL 16
     auth_uclose $h $cap $Bm $Nm)))

macro "shcr_sess_wleaf" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| first
  | ((fail_if_success sok_in_defer); auth_tryRT (auth_wleaf $h $cap $Bm $Nm))
  | (auth_isRet
     try ck_optNorm
     try ck_varNorm
     apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
     unfold AOK
     try auth_go
     try auth_getEval
     try auth_projNormAll
     try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     auth_andSplitS
     all_goals (try auth_getEval)
     all_goals (try dsimp only [fitB])
     all_goals (try auth_projNormAll)
     shcr_sess_ucloseD $h $cap $Bm $Nm)
  | (try ck_optNorm
     try ck_varNorm
     apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
     unfold AOK
     dsimp only [_root_.ReductionDsl.Comp.queryPrim,
       Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]
     repeat erw [tlAuthPrim_mapQuery]
     dsimp only [mapAuthPrimQuery]
     try (ck_headIn compRename_query_eq; repeat erw [compRename_query_eq])
     try auth_go
     try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     try dsimp only [Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_zero,
       Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get_succ] at *
     try dsimp only [SignalPqxdh.LegacyCosted.PTag.cod, SignalPqxdh.LegacyCosted.B,
       SignalPqxdh.LegacyCosted.msgKeysT, SignalPqxdh.LegacyCosted.drKeyT,
       embedTy, embedSort, _root_.ReductionDsl.PB, _root_.SignalPqxdh.Costed.PB,
       authMaxMsgLen_coe, authMaxWireLen_coe, fitB, Shp.unif, ofB] at *
     bits_hint
     auth_uclose $h $cap $Bm $Nm)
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
     try simp -failIfUnchanged only [mapAuthPrimQuery]
     try auth_go
     try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     auth_andSplitS
     all_goals (try auth_getEval)
     all_goals (try dsimp only [fitB])
     all_goals (try auth_projNormAll)
     shcr_sess_ucloseD $h $cap $Bm $Nm))

set_option sok_walk.wideCut true in
sok_split_sel sendOpkSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy sendQTy))) .nil)
      (mapComp tlAuthPrim
        ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) :
          Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS) :
        Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod shcrStTy sendQTy)] _)
      (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.SCS))
  sok_pre (have h' := h; cases h'; try ck_clearLitLB δ; have _hfh : _root_.SignalPqxdh.firstMsgHdrLen = 106 := rfl; have _hbfh : _root_.ReductionDsl.bits _root_.SignalPqxdh.firstMsgHdrLen = 7 := by show _root_.ReductionDsl.bits 106 = 7; decide; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using shcr_sess_wleaf h cap Bm Nm ; auth_sexprB h cap Bm Nm E ; auth_ucloseB h cap Bm Nm E sok_depth 1000 let_split sok_defer part101

end Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH
