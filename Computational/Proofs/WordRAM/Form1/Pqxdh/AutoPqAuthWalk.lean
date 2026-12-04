/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
public meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk  -- proof-setup: allow-public-import
public meta import Lean.Elab.Command
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev
import Computational.Proofs.WordRAM.Form1.SokS
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

/-!
# `#dxhybC`: Hybrid Structural Walker for `evalCompDXC` (`AutoPqAuthWalk`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Adapts `AuthMkSimDynXWalk`'s `#dxhyb` walker (same Proto-audited heartbeat guardrails: one
`withCurrHeartbeats` per walk step, `maxHeartbeats` untouched, `walkNodeCap = 8192`, private
per-node kernel-checked `addDecl` theorems, packed `Nat` literal normalisation + `resCB_sound … rfl`)
to `AutoPqAuthSigGdhDX.evalCompDXC` (which carries the 1-bit `PosCanon32` product flag).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk

open _root_.ReductionDsl (Comp Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin FuelPoly LoopCapTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk (blinB blinB_sound encPoly encTag
  pack polyEqB polyEqB_sound tagsB tagsB_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (CShp DXCRes EnvCShp asSndVar
  evalCompDXC evalExprDXC matchIsCanonBind refineSndVar)

/-! ## §1. Composition Lemmas for `evalCompDXC` -/

section Lemmas
variable {Γ : List (Ty pqAtomicSig)}

theorem wC_bind {a t : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvCShp Γ}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ a}
    {k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t}
    {r₁ : DXCRes a} {r₂ r : DXCRes t}
    (hnc : matchIsCanonBind c k cs sh = none)
    (h₁ : evalCompDXC cs sh c = some r₁)
    (h₂ : evalCompDXC r₁.2.2 (.cons r₁.2.1 sh) k = some r₂)
    (hr : (r₁.1.add r₂.1, r₂.2.1, r₂.2.2) = r) :
    evalCompDXC cs sh (.bind c k) = some r := by
  subst hr; unfold evalCompDXC; rw [hnc]; dsimp only; rw [h₁]; simp only [Option.bind_some, h₂]

theorem wC_ite {t : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvCShp Γ}
    {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {rb : DXCRes .bool} {rc rd r : DXCRes t}
    (hns : asSndVar b = none)
    (hb : evalExprDXC cs sh b = some rb)
    (hc : evalCompDXC rb.2.2 sh c = some rc)
    (hd : evalCompDXC rc.2.2 sh d = some rd)
    (hr : (rb.1.add (rc.1.max rd.1), CShp.join t rc.2.1 rd.2.1, rd.2.2) = r) :
    evalCompDXC cs sh (.ite b c d) = some r := by
  subst hr; unfold evalCompDXC
  have href : refineSndVar b sh = sh := by unfold refineSndVar; rw [hns]
  rw [href, hb]; simp only [Option.bind_some, hc, hd]

theorem wC_caseOpt {a u : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvCShp Γ}
    {e : Expr pqAtomicOps Γ (.opt a)}
    {n : Comp pqAtomicOps pqAuthSigAndDdhIface Γ u}
    {s : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) u}
    {re : DXCRes (.opt a)} {rn rs r : DXCRes u}
    (he : evalExprDXC cs sh e = some re)
    (hn : evalCompDXC re.2.2 sh n = some rn)
    (hs : evalCompDXC rn.2.2 (@EnvCShp.cons a _ re.2.1 sh) s = some rs)
    (hr : (re.1.add (rn.1.max rs.1), CShp.join u rn.2.1 rs.2.1, rs.2.2) = r) :
    evalCompDXC cs sh (.caseOpt e n s) = some r := by
  subst hr; unfold evalCompDXC; rw [he]; simp only [Option.bind_some, hn, hs]

theorem wC_caseSum {a b v : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvCShp Γ}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) v}
    {rr' : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: Γ) v}
    {re : DXCRes (.sum a b)} {rl rr r : DXCRes v}
    (he : evalExprDXC cs sh e = some re)
    (hl : evalCompDXC re.2.2 (.cons re.2.1.1 sh) l = some rl)
    (hr2 : evalCompDXC rl.2.2 (.cons re.2.1.2 sh) rr' = some rr)
    (hr : (re.1.add (rl.1.max rr.1), CShp.join v rl.2.1 rr.2.1, rr.2.2) = r) :
    evalCompDXC cs sh (.caseSum e l rr') = some r := by
  subst hr; unfold evalCompDXC; rw [he]; simp only [Option.bind_some, hl, hr2]

end Lemmas

/-! ## §2. Packed Encoding & Structural Checker for `DXCRes` -/

@[expose] def encCShp : (t : Ty pqAtomicSig) → CShp t → List Nat
  | .base _, b => [b.c, b.kq]
  | .nat, none => [0, 0, 0]
  | .nat, some b => [1, b.c, b.kq]
  | .prod t u, a => encCShp t a.1 ++ encCShp u a.2.1 ++ [if a.2.2 then 1 else 0]
  | .sum t u, a => encCShp t a.1 ++ encCShp u a.2
  | .opt t, a | .list t, a | .tbl t, a => encCShp t a
  | .unit, _ | .bool, _ => []

@[expose] def encCRes (t : Ty pqAtomicSig) (o : Option (DXCRes t)) : Nat :=
  match o with
  | none => 0
  | some r => pack (encPoly r.1 ++ encCShp t r.2.1 ++ (r.2.2.map encTag).flatten)

@[expose] def cshpB : (t : Ty pqAtomicSig) → CShp t → CShp t → Bool
  | .base _, a, b => blinB a b
  | .nat, none, none => true
  | .nat, some x, some y => blinB x y
  | .nat, _, _ => false
  | .prod t u, a, b => cshpB t a.1 b.1 && cshpB u a.2.1 b.2.1 && (a.2.2 == b.2.2)
  | .sum t u, a, b => cshpB t a.1 b.1 && cshpB u a.2 b.2
  | .opt t, a, b | .list t, a, b | .tbl t, a, b => cshpB t a b
  | .unit, _, _ | .bool, _, _ => true

theorem cshpB_sound : ∀ (t : Ty pqAtomicSig) (a b : CShp t), cshpB t a b = true → a = b
  | .base _, a, b, h => blinB_sound h
  | .nat, none, none, _ => rfl
  | .nat, some x, some y, h => by rw [blinB_sound (a := x) (b := y) h]
  | .nat, none, some _, h | .nat, some _, none, h => by simp [cshpB] at h
  | .prod t u, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, h => by
      simp only [cshpB, Bool.and_eq_true, beq_iff_eq] at h
      rw [cshpB_sound t a1 b1 h.1.1, cshpB_sound u a2 b2 h.1.2, h.2]
  | .sum t u, ⟨a1, a2⟩, ⟨b1, b2⟩, h => by
      simp only [cshpB, Bool.and_eq_true] at h
      rw [cshpB_sound t a1 b1 h.1, cshpB_sound u a2 b2 h.2]
  | .opt t, a, b, h | .list t, a, b, h | .tbl t, a, b, h => cshpB_sound t a b h
  | .unit, (), (), _ | .bool, (), (), _ => rfl

@[expose] def resCB (t : Ty pqAtomicSig) (o : Option (DXCRes t)) (r : DXCRes t) : Bool :=
  match o with
  | none => false
  | some x => polyEqB (some x.1) r.1 && cshpB t x.2.1 r.2.1 && tagsB x.2.2 r.2.2

theorem resCB_sound (t : Ty pqAtomicSig) (o : Option (DXCRes t)) (r : DXCRes t)
    (h : resCB t o r = true) : o = some r := by
  match o, r, h with
  | some ⟨p, s, c⟩, ⟨p', s', c'⟩, h =>
      simp only [resCB, Bool.and_eq_true] at h
      obtain ⟨⟨hp, hs⟩, hc⟩ := h
      cases polyEqB_sound _ _ hp
      rw [cshpB_sound t s s' hs, tagsB_sound _ _ hc]

/-! ## §3. Hybrid Walker `#dxhybC` -/

open Lean Meta Elab Tactic
open Lean.Elab.Command (liftTermElabM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk (DecM addAbbrev blinE childAt
  childRev compCtorS? countN decTags dxNS dxlog elabBody mkProj2 padd pmax pop rflTrue unSome
  unpack walkNodeCap whnfK)

meta def cDXNS : Name := `Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX
meta def cWNS : Name := `Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk

meta partial def decCShp (t : Expr) : DecM Expr := do
  let t ← whnfK t
  let some n := (match t.getAppFn with | .const n _ => some n | _ => none)
    | throwError "decCShp: not a Ty ctor"
  let as := t.getAppArgs
  let cshp (x : Expr) := mkApp (mkConst (cDXNS ++ `CShp)) x
  match n with
  | ``ReductionDsl.Ty.base => return blinE (← pop) (← pop)
  | ``ReductionDsl.Ty.nat =>
      let tg ← pop; let c ← pop; let kq ← pop
      let bl := mkConst (dxNS ++ `BLin)
      if tg == 0 then return mkApp (mkConst ``Option.none [.zero]) bl
      else return mkApp2 (mkConst ``Option.some [.zero]) bl (blinE c kq)
  | ``ReductionDsl.Ty.prod =>
      let a ← decCShp as[1]!; let b ← decCShp as[2]!; let flg ← pop
      let bt := mkConst ``Bool
      let bv := if flg == 0 then mkConst ``Bool.false else mkConst ``Bool.true
      let inner := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (cshp as[2]!) bt b bv
      let innerT := mkApp2 (mkConst ``Prod [.zero, .zero]) (cshp as[2]!) bt
      return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (cshp as[1]!) innerT a inner
  | ``ReductionDsl.Ty.sum =>
      let a ← decCShp as[1]!; let b ← decCShp as[2]!
      return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (cshp as[1]!) (cshp as[2]!) a b
  | ``ReductionDsl.Ty.opt | ``ReductionDsl.Ty.list | ``ReductionDsl.Ty.tbl => decCShp as[1]!
  | ``ReductionDsl.Ty.unit | ``ReductionDsl.Ty.bool => return mkConst ``Unit.unit
  | _ => throwError "decCShp: ctor {n}"

meta def evalCLit (t o : Expr) : MetaM Expr := do
  let v ← whnfK (mkApp2 (mkConst (cWNS ++ `encCRes)) t o)
  let some n := v.rawNatLit? | throwError "evalCLit: encoding did not reduce to a literal"
  if n == 0 then throwError "evalCLit: none"
  let (r, rest) ← (do
    let mut ps : Array Expr := #[]
    for _ in [0:11] do ps := ps.push (mkNatLit (← pop))
    let poly := mkAppN (mkConst (dxNS ++ `FuelPoly.mk)) ps
    let s ← decCShp t
    let cs ← decTags
    let cshp := mkApp (mkConst (cDXNS ++ `CShp)) t
    let tagL := mkApp (mkConst ``List [.zero]) (mkConst (dxNS ++ `LoopCapTag))
    let inner := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) cshp tagL s cs
    let innerT := mkApp2 (mkConst ``Prod [.zero, .zero]) cshp tagL
    let r := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst (dxNS ++ `FuelPoly)) innerT poly inner
    return mkApp2 (mkConst ``Option.some [.zero]) (mkApp (mkConst (cDXNS ++ `DXCRes)) t) r).run (unpack n)
  unless rest.isEmpty do throwError "evalCLit: leftover digits"
  return r

meta def cConsSh (t g s sh : Expr) : Expr :=
  mkAppN (mkConst (cDXNS ++ `EnvCShp.cons)) #[t, g, s, sh]

meta def cListCons (tyT g t : Expr) : Expr :=
  mkAppN (mkConst ``List.cons [.zero]) #[tyT, t, g]

meta def cDxResT (t : Expr) : Expr := mkApp (mkConst (cDXNS ++ `DXCRes)) t
meta def cOptT (t : Expr) : Expr := mkApp (mkConst ``Option [.zero]) (cDxResT t)
meta def cSomeE (t r : Expr) : Expr := mkApp2 (mkConst ``Option.some [.zero]) (cDxResT t) r
meta def cEqE (t o r : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) (cOptT t) o (cSomeE t r)

meta def mkCRes (t p s cs : Expr) : Expr :=
  let cshp := mkApp (mkConst (cDXNS ++ `CShp)) t
  let tagL := mkApp (mkConst ``List [.zero]) (mkConst (dxNS ++ `LoopCapTag))
  let innerT := mkApp2 (mkConst ``Prod [.zero, .zero]) cshp tagL
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst (dxNS ++ `FuelPoly)) innerT p
    (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) cshp tagL s cs)

meta def cJoinE (t a b : Expr) : Expr := mkApp3 (mkConst (cDXNS ++ `CShp.join)) t a b

meta structure HCCtx where
  xs : Array Expr
  pfx : Name
  cnt : IO.Ref Nat
  cap : Nat
  t0 : Nat
  tyT : Expr
  sig : Expr

meta def HCCtx.addThm (c : HCCtx) (ty pf : Expr) : MetaM Expr := do
  let k ← c.cnt.modifyGet fun k => (k, k + 1)
  if k ≥ walkNodeCap then
    throwError "#dxhybC: walk exceeded the node cap ({walkNodeCap})"
  let nm := mkPrivateName (← getEnv) (c.pfx ++ Name.mkSimple s!"n{k}")
  let ty' ← mkForallFVars c.xs ty
  let pf' ← mkLambdaFVars c.xs pf
  let lvls := (collectLevelParams {} ty').params.toList
  withoutExporting <| withOptions (fun o => Elab.async.set o false) <|
    addDecl (.thmDecl { name := nm, levelParams := lvls, type := ty', value := pf' })
  return mkAppN (mkConst nm (lvls.map mkLevelParam)) c.xs

/-- One walk step (identical audit guardrail to `AuthMkSimDynXWalk.HCtx.step`). -/
meta def HCCtx.step {α} (x : MetaM α) : MetaM α := withCurrHeartbeats x

meta def HCCtx.leaf (c : HCCtx) (t o : Expr) : MetaM (Expr × Expr) := HCCtx.step do
  let r ← unSome (← evalCLit t o)
  let p ← c.addThm (cEqE t o r) (mkApp4 (mkConst (cWNS ++ `resCB_sound)) t o r rflTrue)
  return (r, p)

meta def HCCtx.compO (g t cs sh C : Expr) : Expr :=
  mkAppN (mkConst (cDXNS ++ `evalCompDXC)) #[g, t, cs, sh, C]

meta def HCCtx.exprO (g t cs sh e : Expr) : Expr :=
  mkAppN (mkConst (cDXNS ++ `evalExprDXC)) #[g, t, cs, sh, e]

meta def isNoneWhnf (e : Expr) : MetaM Bool := do
  let v ← whnfK e
  return v.isAppOf ``Option.none

meta partial def hwC (c : HCCtx) (g t cs sh C0 : Expr) (path : Array Nat) :
    MetaM (Expr × Expr) := do
  if (← c.cnt.get) ≥ walkNodeCap then
    throwError "#dxhybC: walk exceeded the node cap ({walkNodeCap})"
  let C ← whnfK C0
  let n? := compCtorS? C
  let splittable ← match n? with
    | some "bind" => do
        let as := C.getAppArgs
        let u := as[as.size - 4]!; let c1 := as[as.size - 2]!; let k := as[as.size - 1]!
        if (← countN C c.cap) > c.cap then
          isNoneWhnf (mkAppN (mkConst (cDXNS ++ `matchIsCanonBind)) #[g, u, t, c1, k, cs, sh])
        else pure false
    | some "ite" => do
        let as := C.getAppArgs
        let b := as[as.size - 3]!
        if (← countN C c.cap) > c.cap then
          isNoneWhnf (mkApp2 (mkConst (cDXNS ++ `asSndVar)) g b)
        else pure false
    | some "caseOpt" | some "caseSum" => pure ((← countN C c.cap) > c.cap)
    | _ => pure false
  if !splittable then
    let t1 ← IO.monoMsNow
    let res ← c.leaf t (HCCtx.compO g t cs sh C0)
    dxlog s!"leafC {path} {n?} {(← IO.monoMsNow) - t1}ms"
    return res
  let as := C.getAppArgs
  let a (k : Nat) := as[as.size - k]!
  let (rsym, mkPf) ← match n? with
  | some "bind" => do
      let u := a 4; let c1 := a 2; let k := a 1
      let (r1, p1) ← hwC c g u cs sh c1 (path.push 0)
      let (q1, s1, t1) ← mkProj2 r1
      let (r2, p2) ← hwC c (cListCons c.tyT g u) t t1 (cConsSh u g s1 sh) k (path.push 1)
      let (q2, s2, t2) ← mkProj2 r2
      let hnc := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (cOptT t) (mkApp (mkConst ``Option.none [.zero]) (cDxResT t))
      pure (mkCRes t (padd q1 q2) s2 t2,
        fun r hr => mkAppN (mkConst (cWNS ++ `wC_bind)) #[g, u, t, cs, sh, c1, k, r1, r2, r, hnc, p1, p2, hr])
  | some "ite" => do
      let b := a 3; let c1 := a 2; let d := a 1
      let tb := mkApp (mkConst ``ReductionDsl.Ty.bool) c.sig
      let (rb, pb) ← c.leaf tb (HCCtx.exprO g tb cs sh b)
      let (qb, _, cb) ← mkProj2 rb
      let (rc, pc) ← hwC c g t cb sh c1 (path.push 0)
      let (qc, sc, cc) ← mkProj2 rc
      let (rd, pd) ← hwC c g t cc sh d (path.push 1)
      let (qd, sd, cd) ← mkProj2 rd
      let bT := mkApp (mkConst ``Option [.zero])
        (mkApp2 (mkConst ``Sigma [.zero, .zero]) c.tyT
          (Expr.lam `t1 c.tyT (mkAppN (mkConst ``ReductionDsl.Var) #[c.sig, g,
            mkApp3 (mkConst ``ReductionDsl.Ty.prod) c.sig (.bvar 0) tb]) .default))
      let hns := mkApp2 (mkConst ``Eq.refl [.succ .zero]) bT (mkApp2 (mkConst (cDXNS ++ `asSndVar)) g b)
      pure (mkCRes t (padd qb (pmax qc qd)) (cJoinE t sc sd) cd,
        fun r hr => mkAppN (mkConst (cWNS ++ `wC_ite)) #[g, t, cs, sh, b, c1, d, rb, rc, rd, r, hns, pb, pc, pd, hr])
  | some "caseOpt" => do
      let el := a 5; let e := a 3; let nn := a 2; let s := a 1
      let tOpt := mkApp2 (mkConst ``ReductionDsl.Ty.opt) c.sig el
      let (re, pe) ← c.leaf tOpt (HCCtx.exprO g tOpt cs sh e)
      let (qe, se, ce) ← mkProj2 re
      let (rn, pn) ← hwC c g t ce sh nn (path.push 0)
      let (qn, sn, cn) ← mkProj2 rn
      let (rs, ps) ← hwC c (cListCons c.tyT g el) t cn (cConsSh el g se sh) s (path.push 1)
      let (qs, ss, cs2) ← mkProj2 rs
      pure (mkCRes t (padd qe (pmax qn qs)) (cJoinE t sn ss) cs2,
        fun r hr => mkAppN (mkConst (cWNS ++ `wC_caseOpt)) #[g, el, t, cs, sh, e, nn, s, re, rn, rs, r, pe, pn, ps, hr])
  | some "caseSum" => do
      let ta := a 6; let tb := a 5; let e := a 3; let l := a 2; let rr := a 1
      let ts := mkApp3 (mkConst ``ReductionDsl.Ty.sum) c.sig ta tb
      let (re, pe) ← c.leaf ts (HCCtx.exprO g ts cs sh e)
      let (qe, se, ce) ← mkProj2 re
      unless se.isAppOfArity ``Prod.mk 4 do throwError "caseSumC: shape not Prod.mk"
      let sa := se.appFn!.appArg!; let sb := se.appArg!
      let (rl, pl) ← hwC c (cListCons c.tyT g ta) t ce (cConsSh ta g sa sh) l (path.push 0)
      let (ql, sl, cl) ← mkProj2 rl
      let (rr2, pr) ← hwC c (cListCons c.tyT g tb) t cl (cConsSh tb g sb sh) rr (path.push 1)
      let (qr, sr, cr) ← mkProj2 rr2
      pure (mkCRes t (padd qe (pmax ql qr)) (cJoinE t sl sr) cr,
        fun r hr => mkAppN (mkConst (cWNS ++ `wC_caseSum)) #[g, ta, tb, t, cs, sh, e, l, rr, re, rl, rr2, r, pe, pl, pr, hr])
  | _ => throwError "hwC: unreachable"
  HCCtx.step do
    let r ← unSome (← evalCLit t (cSomeE t rsym))
    let hr ← mkAppM ``Option.some.inj #[mkApp4 (mkConst (cWNS ++ `resCB_sound)) t (cSomeE t rsym) r rflTrue]
    let p ← (try c.addThm (cEqE t (HCCtx.compO g t cs sh C0) r) (mkPf r hr) catch ex =>
      throwError "hwC: kernel rejected node {path} {n?}: {ex.toMessageData}")
    return (r, p)

elab "#dxhybC " nm:ident capN:num t:term : command =>
  liftTermElabM do
    let e ← elabBody t
    lambdaTelescope e fun xs body => do
      unless body.isAppOfArity (cDXNS ++ `evalCompDXC) 5 do
        throwError "#dxhybC: body is not `evalCompDXC cs sh C`"
      let args := body.getAppArgs
      let base := (← getCurrNamespace) ++ nm.getId
      let t0 ← IO.monoMsNow
      let cntR ← IO.mkRef 0
      let tR := args[1]!
      let tyT ← inferType tR
      let c0 : HCCtx := ⟨xs, base ++ `blk, cntR, capN.getNat, t0, tyT, tyT.appArg!⟩
      let (r, p) ← hwC c0 args[0]! tR args[2]! args[3]! args[4]! #[]
      addAbbrev (base ++ `r) xs r
      let ty' ← mkForallFVars xs (cEqE tR body (mkAppN (mkConst (base ++ `r)) xs))
      let pf' ← mkLambdaFVars xs p
      withOptions (fun o => Elab.async.set o false) <|
        addDecl (.thmDecl { name := base ++ `cert, levelParams := [], type := ty', value := pf' })
      logInfo m!"{base}: {← c0.cnt.get} node theorems, {(← IO.monoMsNow) - t0} ms"

/-! ## §4. Shared Fixed-Point Shapes, Wire-Bound Lifting, & `dispatchAuthQ` Reduction -/

section SharedAuthDX

open _root_.MainSecurity (ramWireMax)
open _root_.ReductionDsl (Env PB Var)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2ShadowStTy a1s2ShadowStTy fgAuthShadowAuxTy)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (authQuery_wire_bytes_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (CShpOK EnvCShpOK
  auSigDdhRawAns auSigDdhRawSiteD evalCompDXC_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonAuthSigDdhQuery mapQueryComp tightWidths widenAeadDom widenDmkDom widenPBE widenSigDom
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (wireEval_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)

@[expose, reducible] def cW (t : Ty pqAtomicSig) : CShp t := CShp.bot ⟨116508, 0⟩ t

abbrev b0 : BLin := ⟨0, 0⟩
abbrev b32 : BLin := ⟨32, 0⟩
abbrev b64 : BLin := ⟨64, 0⟩
abbrev b1568 : BLin := ⟨1568, 0⟩
abbrev b1569 : BLin := ⟨1569, 0⟩
abbrev b3168 : BLin := ⟨3168, 0⟩
abbrev bW : BLin := ⟨116508, 0⟩

/-- Converged fixed-point `CShp` for `embedTy fgSimTy` (`wireMax = 116508 = 2 ^ 20 / 9`). -/
@[expose, reducible] def simShp :
    CShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) :=
  let n0 : Option BLin := none
  let optN := (n0, n0, false)
  let optN2 := (n0, (n0, n0, false), false)
  let sidS := (optN, (optN, (optN2, optN2)))
  let c32p := (b32, (), false)
  let peS := (c32p, (bW, (bW, (b32, b32, false), false), false))
  let drS := (b32, (b32, b32, false), false)
  let r32S := (b32, (b32, (b32, b32, false), false), false)
  let feS := (peS, (peS, (peS, (peS, r32S, false), false), false), false)
  let rtS := (b32, ((c32p, (bW, drS, false)), (b32, b32, false), false), false)
  let p0 := (b0, (b0, (b0, (b0, (b0, (b0, (b0, (b0, (), false), false), false), false), false), false), false), false)
  let p1 := (b0, (b0, (b0, (b0, (b0, (b0, (b0, (), false), false), false), false), false), false), false)
  let p2 := ((), (b0, (b0, (b0, (b0, (b0, (b0, (b0, b0, false), false), false), false), false), false), false), false)
  let p3 := ((), (b0, (b0, (b0, (b0, (b0, (b0, b0, false), false), false), false), false), false), false)
  let p4 := ((b0, (b0, (b0, b0, false), false), false), (((b0, b0, false), (b0, b0, false), false), (b32, b32, false), false), false)
  let sessV := (bW, (bW, (bW, (bW, ((), ((), ((), (b32, (b32, ((), (), false), false), false), false), false), false), false), false), false), false)
  let prinS := (n0, (b32, (b32, (b32, (b32, (), false), false), false), false), false)
  let spkS := (optN, (b32, (b32, (b64, (b3168, (b1568, (b64, (), false), false), false), false), false), false), false)
  let opkS := (optN2, (b32, (b32, (), false), false), false)
  let baseS := ((), ((), (prinS, (spkS, (opkS, ((sidS, sessV, false), (sidS, (optN2, (optN2, ((n0, (bW, (bW, bW, false), false), false), (p0, (p1, (p2, (p3, p4, false), false), false), false), false), false), false), false), false), false), false), false), false), false)
  (baseS, (feS, (rtS, ((bW, drS, false), (bW, ((optN, (bW, bW, false), false), (bW, b32, false), false), false), false), false), false), false)

/-- Converged fixed-point `CShp` for `fgAuthShadowAuxTy`. -/
@[expose, reducible] def auxShp : CShp fgAuthShadowAuxTy :=
  let n0 : Option BLin := none
  let optN := (n0, n0, false)
  let c32p := (b32, (), false)
  let peS := (c32p, (bW, (bW, (b32, b32, false), false), false))
  let drS := (b32, (b32, b32, false), false)
  let r32S := (b32, (b32, (b32, b32, false), false), false)
  let feS := (peS, (peS, (peS, (peS, r32S, false), false), false), false)
  let rtS := (b32, ((c32p, (bW, drS, false)), (b32, b32, false), false), false)
  let avlSh := (n0, optN, false)
  let avlRo := (n0, (n0, ((bW, (drS, n0, false), false), avlSh, false), false), false)
  let avlRoot := (n0, (n0, (((bW, bW, false), ((b32, b32, false), n0, false), false), avlSh, false), false), false)
  let avlRaw := (n0, (n0, ((bW, drS, false), avlSh, false), false), false)
  ((n0, feS, false), (n0, (avlRo, ((n0, rtS, false), (n0, (avlRoot, avlRaw, false), false), false), false), false), false)

/-- Converged fixed-point `CShp` for `a1s2ShadowStTy` (`Auth.sig`). -/
@[expose, reducible] def sigStShp : CShp a1s2ShadowStTy :=
  let n0 : Option BLin := none
  let optN := (n0, n0, false)
  let paS := (b32, (b32, ((), optN, false), false), false)
  let st0 := (((paS, simShp, false), n0, false), (n0, (b32, (b1569, b64, false), false), false), false)
  (st0, auxShp, false)

/-- Converged fixed-point `CShp` for `a1g2ShadowStTy` (`Auth.gdh`). -/
@[expose, reducible] def gdhStShp : CShp a1g2ShadowStTy :=
  let n0 : Option BLin := none
  let optN := (n0, n0, false)
  let paS := (b32, (b32, ((n0, (optN, optN)), optN, false), false), false)
  let st0 := ((paS, simShp, false), n0, false)
  (st0, auxShp, false)

theorem cShpOK_cW_bytes {k : ℕ+} {bs : Bytes} (h : bs.length ≤ 116508) :
    CShpOK 0 (PB k) (cW (PB k)) bs := by
  show bs.length ≤ 116508 + 0 * 0; omega

private theorem cShpOK_sum_inl {t u : Ty pqAtomicSig} {st : CShp t} {su : CShp u} {x : t.denote}
    (h : CShpOK 0 t st x) : CShpOK 0 (.sum t u) (st, su) (.inl x) :=
  ⟨fun _ hx => by cases hx; exact h, fun _ hx => by cases hx⟩

private theorem cShpOK_sum_inr {t u : Ty pqAtomicSig} {st : CShp t} {su : CShp u} {y : u.denote}
    (h : CShpOK 0 u su y) : CShpOK 0 (.sum t u) (st, su) (.inr y) :=
  ⟨fun _ hx => (by cases hx), fun _ hx => by cases hx; exact h⟩

theorem cShpOK_cW_send {n : ℕ} (hn : n ≤ ramWireMax)
    (u i : ℕ) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hB : 9 * (bu.ikB.length + bu.spkB.length + bu.spkSig.length +
      (bu.opkB?.map Prod.snd |>.getD []).length + bu.pqspkB.length +
      bu.pqspkSig.length + m0.length + m1.length) ≤ n) :
    CShpOK 0 authSendQAtomicTy (cW authSendQAtomicTy)
      (u, (i, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) := by
  have hn' : n ≤ 1048576 := hn
  have h1 : bu.ikB.length ≤ 116508 := by omega
  have h2 : bu.spkB.length ≤ 116508 := by omega
  have h3 : bu.spkSig.length ≤ 116508 := by omega
  have h4 : (bu.opkB?.map Prod.snd |>.getD []).length ≤ 116508 := by omega
  have h5 : bu.pqspkB.length ≤ 116508 := by omega
  have h6 : bu.pqspkSig.length ≤ 116508 := by omega
  have h7 : m0.length ≤ 116508 := by omega
  have h8 : m1.length ≤ 116508 := by omega
  refine ⟨trivial, ⟨trivial, ⟨⟨cShpOK_cW_bytes h1, ⟨trivial, ⟨cShpOK_cW_bytes h2,
    ⟨cShpOK_cW_bytes h3, ⟨?_, ⟨trivial, ⟨cShpOK_cW_bytes h5,
      cShpOK_cW_bytes h6, fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩,
      fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩,
    ⟨cShpOK_cW_bytes h7, cShpOK_cW_bytes h8, fun h => nomatch h⟩,
    fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩
  intro p hp
  have hopk : p.2.length ≤ 116508 := by
    have hpe : bu.opkB? = some p := hp
    simpa [hpe] using h4
  exact ⟨trivial, cShpOK_cW_bytes hopk, fun h => nomatch h⟩

theorem cShpOK_cW_recv {n : ℕ} (hn : n ≤ ramWireMax) (k j o : ℕ) (m : PreKeyMsg)
    (hB : 9 * (m.hdr.ikAPk.length + m.hdr.ekAPk.length + m.hdr.kemCt.length +
      m.ephAPk.length + m.pqRatchetMsg.length + m.aeadCt.length) ≤ n) :
    CShpOK 0 authRecvQAtomicTy (cW authRecvQAtomicTy)
      (k, (j, (o, _root_.SignalPqxdh.Costed.preKeyMsgV m))) := by
  have hn' : n ≤ 1048576 := hn
  have h1 : m.hdr.ikAPk.length ≤ 116508 := by omega
  have h2 : m.hdr.ekAPk.length ≤ 116508 := by omega
  have h3 : m.hdr.kemCt.length ≤ 116508 := by omega
  have h4 : m.ephAPk.length ≤ 116508 := by omega
  have h5 : m.pqRatchetMsg.length ≤ 116508 := by omega
  have h6 : m.aeadCt.length ≤ 116508 := by omega
  exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨cShpOK_cW_bytes h1, ⟨cShpOK_cW_bytes h2,
    ⟨trivial, ⟨fun _ _ => trivial, ⟨trivial, cShpOK_cW_bytes h3, fun h => nomatch h⟩,
      fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩,
    ⟨cShpOK_cW_bytes h4, ⟨cShpOK_cW_bytes h5, cShpOK_cW_bytes h6,
      fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩,
    fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩

theorem cShpOK_cW_qenc {S : Setup} {n : ℕ} (hn : n ≤ ramWireMax) (t : AuthQuery S)
    (hWire : ((authGame S).encQ t).length ≤ n) :
    CShpOK 0 authQueryAtomicTy (cW authQueryAtomicTy) ((authCodec S).qenc t) := by
  have hn' : n ≤ 1048576 := hn
  have hw := authQuery_wire_bytes_le (S := S) (n := n)
  cases t with
  | initPrin _ => exact cShpOK_sum_inl trivial
  | corruptIK _ => exact cShpOK_sum_inr (cShpOK_sum_inl trivial)
  | genSPK _ _ =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inl ⟨trivial, trivial, fun h => nomatch h⟩))
  | genOPK _ _ _ =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inl
        ⟨trivial, ⟨trivial, trivial, fun h => nomatch h⟩, fun h => nomatch h⟩)))
  | sendOPK u i bu m0 m1 =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inl
        (cShpOK_cW_send hn u.val i.val bu m0 m1 (hw.1 u i bu m0 m1 hWire))))))
  | sendNoOPK u i bu m0 m1 =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inl (cShpOK_cW_send hn u.val i.val bu m0 m1 (hw.2.1 u i bu m0 m1 hWire)))))))
  | recvOPK k j o m =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inr (cShpOK_sum_inl (cShpOK_cW_recv hn k.val j.val o.val m (hw.2.2.1 k j o m hWire))))))))
  | recvNoOPK k j l m =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inl
          (cShpOK_cW_recv hn k.val j.val l.val m (hw.2.2.2.1 k j l m hWire)))))))))
  | roQuery sec =>
      have hL := hw.2.2.2.2.1 sec hWire
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inl
          (cShpOK_cW_bytes (by omega))))))))))
  | roRootQuery rk dh =>
      have hL := hw.2.2.2.2.2.1 rk dh hWire
      have hrk : rk.length ≤ 116508 := by omega
      have hdh : dh.length ≤ 116508 := by omega
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inl
          ⟨cShpOK_cW_bytes hrk, cShpOK_cW_bytes hdh, fun h => nomatch h⟩)))))))))
  | revealDhSecrets =>
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
          (cShpOK_sum_inl trivial))))))))))
  | registerKey sk =>
      have hL := hw.2.2.2.2.2.2 sk hWire
      exact cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
        (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr (cShpOK_sum_inr
          (cShpOK_sum_inr (cShpOK_cW_bytes (by omega))))))))))))

private theorem exprRename_truncE_loc {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    ∀ (t : Ty pqAtomicSig) (e : _root_.ReductionDsl.Expr pqAtomicOps Γ t),
      exprRename ξ (truncE t e) = truncE t (exprRename ξ e)
  | .opt t, e => by
      simp only [truncE, exprRename, liftRen, exprRename_truncE_loc (liftRen ξ) t]
  | .prod t u, e => by
      simp only [truncE, exprRename, exprRename_truncE_loc ξ t, exprRename_truncE_loc ξ u]
  | .base b, _ => by cases b <;> rfl
  | .nat, _ | .unit, _ | .bool, _ | .sum _ _, _ | .list _, _ | .tbl _, _ => rfl

private theorem exprRename_castPB_loc {a b : ℕ+} (h : a = b) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Γ t → Var Δ t) (e : _root_.ReductionDsl.Expr pqAtomicOps Γ (PB a)) :
    exprRename ξ (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.castPB h e) =
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.castPB h (exprRename ξ e) := by
  subst h; rfl

private theorem exprRename_widenPBE_loc (k M : ℕ+) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : _root_.ReductionDsl.Expr pqAtomicOps Γ (PB k)) :
    exprRename ξ (widenPBE k M e) = widenPBE k M (exprRename ξ e) := by
  unfold widenPBE; split_ifs with h1 h2
  · subst h1; rfl
  · exact exprRename_castPB_loc _ ξ _
  · rfl

private theorem compRename_truncQ_loc {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compRename ξ (truncQ c) = truncQ (compRename ξ c) := by
  simp only [truncQ, compRename, exprRename_truncE_loc, exprRename, liftRen]

private theorem canonAuTruncQuery_compRename (W : CanonWidths) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (g : pqAuthSigAndDdhIface.Tag)
    (e : _root_.ReductionDsl.Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    canonAuTruncQuery W g (exprRename ξ e) = compRename ξ (canonAuTruncQuery W g e) := by
  have hFalse : canonAuthSigDdhQuery W g (exprRename ξ e) =
      compRename ξ (canonAuthSigDdhQuery W g e) := by
    rcases g with (pt | fm) | (m | ⟨⟩)
    · cases pt with
      | sigSign m | sigVerify m =>
          dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery, widenSigDom]
          split_ifs with h
          · subst h; rfl
          · simp only [compRename, exprRename, exprRename_widenPBE_loc, liftRen]
      | hkdfDerive96 w =>
          dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery, compRename]
          simp only [exprRename_widenPBE_loc]
      | _ => rfl
    · cases fm with
      | spqrInitSend p c =>
          dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; rfl
          · simp only [compRename, exprRename, exprRename_widenPBE_loc, liftRen]
      | spqrInitRecv p c =>
          have hS : exprRename ξ (widenSpqrRecvDom c W.spqrRecvC e) =
              widenSpqrRecvDom c W.spqrRecvC (exprRename ξ e) := by
            unfold widenSpqrRecvDom; split_ifs with h
            · subst h; rfl
            · simp only [exprRename, exprRename_widenPBE_loc, liftRen]
          dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          rw [← hS]; split_ifs with h
          · subst h; rfl
          · simp only [compRename, exprRename, exprRename_widenPBE_loc, liftRen]
      | deriveMsgKeys s =>
          have hD : exprRename ξ (widenDmkDom s W.dmk e) =
              widenDmkDom s W.dmk (exprRename ξ e) := by
            unfold widenDmkDom; split_ifs with h
            · subst h; rfl
            · simp only [exprRename, exprRename_widenPBE_loc, liftRen]
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery, ← hD, compRename]
      | aeadEnc a m c =>
          have hA : exprRename ξ (widenAeadDom a m W.encA W.encM e) =
              widenAeadDom a m W.encA W.encM (exprRename ξ e) := by
            unfold widenAeadDom; split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [exprRename, exprRename_widenPBE_loc, liftRen]
          dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          rw [← hA]; split_ifs with h
          · subst h; rfl
          · simp only [compRename, exprRename, exprRename_widenPBE_loc, liftRen]
      | aeadDec a c m =>
          have hA : exprRename ξ (widenAeadDom a c W.decA W.decC e) =
              widenAeadDom a c W.decA W.decC (exprRename ξ e) := by
            unfold widenAeadDom; split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [exprRename, exprRename_widenPBE_loc, liftRen]
          dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          rw [← hA]; split_ifs with h
          · subst h; rfl
          · simp only [compRename, exprRename, exprRename_widenPBE_loc, liftRen]
      | _ => rfl
    · dsimp only [canonAuthSigDdhQuery, compRename]
      exact congrArg (Comp.query _) (exprRename_widenPBE_loc m W.sig ξ e).symm
    · rfl
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
        simp only [canonAuTruncQuery, compRename, exprRename, _root_.ReductionDsl.Expr.v0,
          _root_.ReductionDsl.Expr.v1, liftRen]
    | _ =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery]
        rw [hFalse, compRename_truncQ_loc]
  · exact hFalse
  · dsimp only [canonAuTruncQuery, canonKiTruncQuery]
    rw [hFalse, compRename_truncQ_loc]
  · simp only [canonAuTruncQuery, compRename, exprRename, _root_.ReductionDsl.Expr.v0,
      _root_.ReductionDsl.Expr.v1, liftRen]
    rfl

theorem canonAuTruncC_compRename (W : CanonWidths) {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    canonAuTruncC W (compRename ξ c) = compRename ξ (canonAuTruncC W c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query g e => exact canonAuTruncQuery_compRename W ξ g e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [canonAuTruncC] at *
      simp only [compRename, mapQueryComp, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [canonAuTruncC] at *
      simp only [compRename, mapQueryComp, ih]

private theorem dynX_caseSum_v1_inl {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    {a b d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: d :: .sum a b :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: d :: .sum a b :: Γ) t)
    (y : d.denote) (x : a.denote) (ρ : Env Γ) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths (.caseSum .v1 l r))
        (.cons y (.cons (.inl x) ρ)) =
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths l)
        (.cons x (.cons y (.cons (.inl x) ρ))) ∧
    wireEval (canonAuTruncC tightWidths (.caseSum .v1 l r)) (.cons y (.cons (.inl x) ρ)) =
      wireEval (canonAuTruncC tightWidths l) (.cons x (.cons y (.cons (.inl x) ρ))) :=
  ⟨Nat.zero_add _, rfl⟩

private theorem dynX_caseSum_v1_inr {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    {a b d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: d :: .sum a b :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: d :: .sum a b :: Γ) t)
    (y : d.denote) (x : b.denote) (ρ : Env Γ) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths (.caseSum .v1 l r))
        (.cons y (.cons (.inr x) ρ)) =
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths r)
        (.cons x (.cons y (.cons (.inr x) ρ))) ∧
    wireEval (canonAuTruncC tightWidths (.caseSum .v1 l r)) (.cons y (.cons (.inr x) ρ)) =
      wireEval (canonAuTruncC tightWidths r) (.cons x (.cons y (.cons (.inr x) ρ))) :=
  ⟨Nat.zero_add _, rfl⟩

private theorem dynX_caseSum_v0_inl {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: .sum a b :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: .sum a b :: Γ) t)
    (x : a.denote) (ρ : Env Γ) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths (.caseSum .v0 l r))
        (.cons (.inl x) ρ) =
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths l)
        (.cons x (.cons (.inl x) ρ)) ∧
    wireEval (canonAuTruncC tightWidths (.caseSum .v0 l r)) (.cons (.inl x) ρ) =
      wireEval (canonAuTruncC tightWidths l) (.cons x (.cons (.inl x) ρ)) :=
  ⟨Nat.zero_add _, rfl⟩

private theorem dynX_caseSum_v0_inr {w : ℕ} {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: .sum a b :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: .sum a b :: Γ) t)
    (x : b.denote) (ρ : Env Γ) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths (.caseSum .v0 l r))
        (.cons (.inr x) ρ) =
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths r)
        (.cons x (.cons (.inr x) ρ)) ∧
    wireEval (canonAuTruncC tightWidths (.caseSum .v0 l r)) (.cons (.inr x) ρ) =
      wireEval (canonAuTruncC tightWidths r) (.cons x (.cons (.inr x) ρ)) :=
  ⟨Nat.zero_add _, rfl⟩

private theorem pair_trans {a b c : ℕ} {α : Type} {x y z : α}
    (h1 : a = b ∧ x = y) (h2 : b = c ∧ y = z) : a = c ∧ x = z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem ren_pair {w : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (ρ : Env Γ) (ρ' : Env Δ) (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths (compRename ξ c)) ρ' =
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths c) ρ ∧
    wireEval (canonAuTruncC tightWidths (compRename ξ c)) ρ' =
      wireEval (canonAuTruncC tightWidths c) ρ := by
  rw [canonAuTruncC_compRename]
  exact ⟨dynX_rename auSigDdhRawAns (auSigDdhRawSiteD w) _ ξ ρ ρ' hρ,
    wireEval_compRename _ ξ ρ ρ' hρ⟩

/-- Simultaneous `dynX` and `wireEval` dispatch across all 12 `AuthQuery S` arms for
`canonAuTruncC tightWidths (dispatchAuthQ .v1 a0 … a11)`. -/
theorem dynX_and_wireEval_dispatch {S : Setup} {w : ℕ} {σ out : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, σ, authQueryAtomicTy] out)
    (a2 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, σ, authQueryAtomicTy] out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), σ, authQueryAtomicTy] out)
    (a4 a5 : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, σ, authQueryAtomicTy] out)
    (a6 a7 : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, σ, authQueryAtomicTy] out)
    (a8 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, σ, authQueryAtomicTy] out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), σ, authQueryAtomicTy] out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, σ, authQueryAtomicTy] out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, σ, authQueryAtomicTy] out)
    (s : σ.denote) :
    let D := canonAuTruncC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    let f (q : authQueryAtomicTy.denote) :=
      (dynX auSigDdhRawAns (auSigDdhRawSiteD w) D (.cons s (.cons q .nil)),
       wireEval D (.cons s (.cons q .nil)))
    (∀ u : Fin S.N_id,
      let q := (authCodec S).qenc (.initPrin u)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a0) (.cons u.val (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a0) (.cons u.val (.cons s (.cons q .nil)))) ∧
    (∀ u : Fin S.N_id,
      let q := (authCodec S).qenc (.corruptIK u)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a1) (.cons u.val (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a1) (.cons u.val (.cons s (.cons q .nil)))) ∧
    (∀ u j,
      let q := (authCodec S).qenc (.genSPK u j)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a2) (.cons (u.val, j.val) (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a2) (.cons (u.val, j.val) (.cons s (.cons q .nil)))) ∧
    (∀ u j o,
      let q := (authCodec S).qenc (.genOPK u j o)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a3) (.cons (u.val, (j.val, o.val)) (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a3) (.cons (u.val, (j.val, o.val)) (.cons s (.cons q .nil)))) ∧
    (∀ u i bu m0 m1,
      let q := (authCodec S).qenc (.sendOPK u i bu m0 m1)
      let p : authSendQAtomicTy.denote := (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a4) (.cons p (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a4) (.cons p (.cons s (.cons q .nil)))) ∧
    (∀ u i bu m0 m1,
      let q := (authCodec S).qenc (.sendNoOPK u i bu m0 m1)
      let p : authSendQAtomicTy.denote := (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a5) (.cons p (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a5) (.cons p (.cons s (.cons q .nil)))) ∧
    (∀ k j o m,
      let q := (authCodec S).qenc (.recvOPK k j o m)
      let p : authRecvQAtomicTy.denote := (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV m)))
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a6) (.cons p (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a6) (.cons p (.cons s (.cons q .nil)))) ∧
    (∀ k j l m,
      let q := (authCodec S).qenc (.recvNoOPK k j l m)
      let p : authRecvQAtomicTy.denote := (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV m)))
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a7) (.cons p (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a7) (.cons p (.cons s (.cons q .nil)))) ∧
    (∀ sec,
      let q := (authCodec S).qenc (.roQuery sec)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a8) (.cons sec (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a8) (.cons sec (.cons s (.cons q .nil)))) ∧
    (∀ rk dh,
      let q := (authCodec S).qenc (.roRootQuery rk dh)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a9) (.cons (rk, dh) (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a9) (.cons (rk, dh) (.cons s (.cons q .nil)))) ∧
    (let q := (authCodec S).qenc (.revealDhSecrets : AuthQuery S);
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a10) (.cons () (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a10) (.cons () (.cons s (.cons q .nil)))) ∧
    (∀ sk,
      let q := (authCodec S).qenc (.registerKey sk)
      (f q).1 = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths a11) (.cons sk (.cons s (.cons q .nil))) ∧
      (f q).2 = wireEval (canonAuTruncC tightWidths a11) (.cons sk (.cons s (.cons q .nil)))) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ => ?_, fun _ _ => ?_, ?_, fun _ => ?_⟩
  · exact dynX_caseSum_v1_inl _ _ _ _ _
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inl _ _ _ _)
      (ren_pair _ _ _ _ fun v => by cases v <;> rfl))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inl _ _ _ _) (ren_pair _ _ _ _ fun v => by cases v <;> rfl)))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inl _ _ _ _)
        (ren_pair _ _ _ _ fun v => by cases v <;> rfl))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inl _ _ _ _) (ren_pair _ _ _ _ fun v => by cases v <;> rfl)))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inl _ _ _ _)
          (ren_pair _ _ _ _ fun v => by cases v <;> rfl))))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
          (pair_trans (dynX_caseSum_v0_inl _ _ _ _) (ren_pair _ _ _ _ fun v => by cases v <;> rfl)))))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
          (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inl _ _ _ _)
            (ren_pair _ _ _ _ fun v => by cases v <;> rfl))))))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
          (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
            (pair_trans (dynX_caseSum_v0_inl _ _ _ _) (ren_pair _ _ _ _ fun v => by cases v <;> rfl)))))))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
          (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
            (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inl _ _ _ _)
              (ren_pair _ _ _ _ fun v => by cases v <;> rfl))))))))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
          (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
            (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
              (pair_trans (dynX_caseSum_v0_inl _ _ _ _) (ren_pair _ _ _ _ fun v => by cases v <;> rfl)))))))))))
  · refine pair_trans (dynX_caseSum_v1_inr _ _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
      (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
        (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
          (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
            (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (pair_trans (dynX_caseSum_v0_inr _ _ _ _)
              (pair_trans (dynX_caseSum_v0_inr _ _ _ _) (ren_pair _ _ _ _ fun v => by cases v <;> rfl)))))))))))

/-- Arm-level `dynX` + state-preservation closer from a `#dxhybC` certificate. -/
theorem auSigDdh_arm_of_cert {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M : ℕ) {a st : Ty pqAtomicSig}
    (stShp : CShp st)
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface [a, st, authQueryAtomicTy] (.prod authRespAtomicTy st))
    {cs : List LoopCapTag} {r : DXCRes (.prod authRespAtomicTy st)}
    (hEval : evalCompDXC cs (.cons (cW a) (.cons stShp (.cons (cW authQueryAtomicTy) .nil))) c = some r)
    (hCaps : CapsOK F M (compLoopCaps c) cs)
    (hle : CShp.le st r.2.1.2.1 stShp = true)
    {x : a.denote} {s : st.denote} {q : authQueryAtomicTy.denote}
    (hx : CShpOK 0 a (cW a) x) (hs : CShpOK 0 st stShp s)
    (hq : CShpOK 0 authQueryAtomicTy (cW authQueryAtomicTy) q) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths c) (.cons x (.cons s (.cons q .nil))) ≤
      r.1.eval F M 0 ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncC tightWidths c) (.cons x (.cons s (.cons q .nil)))),
      CShpOK 0 st stShp y.2 := by
  have hS := (evalCompDXC_sound hw64 hw192 F M 0 c cs _ r hEval [] (by simpa using hCaps)).2
    (.cons x (.cons s (.cons q .nil))) ⟨hx, hs, hq, trivial⟩
  exact ⟨hS.1, fun y hy => CShp.le_ok st r.2.1.2.1 stShp y.2 hle (hS.2 y hy).2.1⟩

end SharedAuthDX

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk
