/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk
public meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk  -- proof-setup: allow-public-import (public meta defs use `whnfK`, `walkNodeCap`)
public meta import Lean.Elab.Command

/-!
# `#capswalk`: per-node certificates for `compLoopCaps` (`AuthMkSimCapsWalk`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`#capswalk N n fun xs => compLoopCaps C = R` proves the loop-cap list of a (large) program by a
structural walk instead of one monolithic `rfl`: a sub-program whose constructor tree has at
most `n` nodes is a *leaf*, closed by `Eq.refl` against its cap list (computed by kernel `whnf`
along the list spine); a larger `bind`/`ite`/`caseOpt`/`caseSum`/`iter`/`findM`/`anyM`/`mapM`/
`consumeFirstM`/`foldM` node is split with the matching `cl_*` lemma (proved below), its
expression parts closed as leaves and the concatenation normalised to a literal list by
`Eq.refl`. Every node is its own private kernel-checked theorem `N.blk.n<k>` (`addDecl`; nothing
bypasses the kernel; kept `private` so only `N.cert` is exported into `.olean`). The final
`N.cert : ∀ xs, compLoopCaps C = R` closes with one kernel `Eq.refl` of the assembled literal list
against `R`.

Heartbeats: exactly one `withCurrHeartbeats` per walk step (one leaf, or one node's
normalisation plus its `addDecl`), `maxHeartbeats` unchanged, the command and the final `cert`
check not wrapped, and the walk bounded by `walkNodeCap` (same guardrails as `#dxhyb`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsWalk

open _root_.ReductionDsl (Comp Expr Ty pqAtomicOps pqAtomicSig Iface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps exprLoopCaps)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}

/-! ## §1. Per-constructor composition lemmas -/

theorem cl_bind {t u : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    {k : Comp pqAtomicOps I (t :: Γ) u} {L₁ L₂ L : List ℕ}
    (h₁ : compLoopCaps c = L₁) (h₂ : compLoopCaps k = L₂) (h : L₁ ++ L₂ = L) :
    compLoopCaps (.bind c k) = L := by
  subst h₁ h₂ h; rfl

theorem cl_ite {t : Ty pqAtomicSig} {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps I Γ t} {Lb L₁ L₂ L : List ℕ}
    (hb : exprLoopCaps b = Lb) (h₁ : compLoopCaps c = L₁) (h₂ : compLoopCaps d = L₂)
    (h : Lb ++ L₁ ++ L₂ = L) : compLoopCaps (.ite b c d) = L := by
  subst hb h₁ h₂ h; rfl

theorem cl_caseOpt {t u : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ (.opt t)}
    {n : Comp pqAtomicOps I Γ u} {s : Comp pqAtomicOps I (t :: Γ) u} {Le L₁ L₂ L : List ℕ}
    (he : exprLoopCaps e = Le) (h₁ : compLoopCaps n = L₁) (h₂ : compLoopCaps s = L₂)
    (h : Le ++ L₁ ++ L₂ = L) : compLoopCaps (.caseOpt e n s) = L := by
  subst he h₁ h₂ h; rfl

theorem cl_caseSum {t u v : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ (.sum t u)}
    {l : Comp pqAtomicOps I (t :: Γ) v} {r : Comp pqAtomicOps I (u :: Γ) v}
    {Le L₁ L₂ L : List ℕ}
    (he : exprLoopCaps e = Le) (h₁ : compLoopCaps l = L₁) (h₂ : compLoopCaps r = L₂)
    (h : Le ++ L₁ ++ L₂ = L) : compLoopCaps (.caseSum e l r) = L := by
  subst he h₁ h₂ h; rfl

theorem cl_iter {t : Ty pqAtomicSig} {n : ℕ} {e : Expr pqAtomicOps Γ t}
    {body : Comp pqAtomicOps I (t :: Γ) t} {Le Lb L : List ℕ}
    (he : exprLoopCaps e = Le) (hb : compLoopCaps body = Lb) (h : n :: (Le ++ Lb) = L) :
    compLoopCaps (.iter n e body) = L := by
  subst he hb h; rfl

theorem cl_findM {t : Ty pqAtomicSig} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {p : Comp pqAtomicOps I (t :: Γ) .bool} {Ll Lp L : List ℕ}
    (hl : exprLoopCaps l = Ll) (hp : compLoopCaps p = Lp) (h : K :: (Ll ++ Lp) = L) :
    compLoopCaps (.findM K l p) = L := by
  subst hl hp h; rfl

theorem cl_anyM {t : Ty pqAtomicSig} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {p : Comp pqAtomicOps I (t :: Γ) .bool} {Ll Lp L : List ℕ}
    (hl : exprLoopCaps l = Ll) (hp : compLoopCaps p = Lp) (h : K :: (Ll ++ Lp) = L) :
    compLoopCaps (.anyM K l p) = L := by
  subst hl hp h; rfl

theorem cl_mapM {t u : Ty pqAtomicSig} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {f : Comp pqAtomicOps I (t :: Γ) u} {Ll Lf L : List ℕ}
    (hl : exprLoopCaps l = Ll) (hf : compLoopCaps f = Lf) (h : K :: (Ll ++ Lf) = L) :
    compLoopCaps (.mapM K l f) = L := by
  subst hl hf h; rfl

theorem cl_consumeFirstM {t : Ty pqAtomicSig} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {p : Comp pqAtomicOps I (t :: Γ) .bool} {mk : Expr pqAtomicOps (t :: Γ) t}
    {Ll Lp Lm L : List ℕ}
    (hl : exprLoopCaps l = Ll) (hp : compLoopCaps p = Lp) (hm : exprLoopCaps mk = Lm)
    (h : K :: (Ll ++ Lp ++ Lm) = L) : compLoopCaps (.consumeFirstM K l p mk) = L := by
  subst hl hp hm h; rfl

theorem cl_foldM {t u : Ty pqAtomicSig} {K : ℕ} {l : Expr pqAtomicOps Γ (.list t)}
    {z : Expr pqAtomicOps Γ u} {f : Comp pqAtomicOps I (t :: u :: Γ) u} {Ll Lz Lf L : List ℕ}
    (hl : exprLoopCaps l = Ll) (hz : exprLoopCaps z = Lz) (hf : compLoopCaps f = Lf)
    (h : K :: (Ll ++ Lz ++ Lf) = L) : compLoopCaps (.foldM K l z f) = L := by
  subst hl hz hf h; rfl

/-! ## §2. The walker -/

open Lean Meta Elab
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk (whnfK compCtorS? countN
  fomatch walkNodeCap dxlog childRev childAt)

meta def clNS : Name := `Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsWalk

meta def clLemma? : String → Option Name
  | "bind" => some (clNS ++ `cl_bind)
  | "ite" => some (clNS ++ `cl_ite)
  | "caseOpt" => some (clNS ++ `cl_caseOpt)
  | "caseSum" => some (clNS ++ `cl_caseSum)
  | "iter" => some (clNS ++ `cl_iter)
  | "findM" => some (clNS ++ `cl_findM)
  | "anyM" => some (clNS ++ `cl_anyM)
  | "mapM" => some (clNS ++ `cl_mapM)
  | "consumeFirstM" => some (clNS ++ `cl_consumeFirstM)
  | "foldM" => some (clNS ++ `cl_foldM)
  | _ => none

/-- The literal list `[h₁, …, hₙ] : List ℕ` that `X : List ℕ` reduces to, obtained by kernel
`whnf` along the spine only (heads are left as they are). Untrusted: re-checked by `Eq.refl`. -/
meta def spineLit (X : Expr) : MetaM Expr := do
  let mut hs : Array Expr := #[]
  let mut x := X
  repeat
    let v ← whnfK x
    if v.isAppOfArity ``List.cons 3 then
      hs := hs.push v.appFn!.appArg!; x := v.appArg!
    else if v.isAppOfArity ``List.nil 1 then break
    else throwError "#capswalk: cap list did not reduce to a literal (head {v.getAppFn})"
  let natT := mkConst ``Nat
  return hs.foldr (init := mkApp (mkConst ``List.nil [.zero]) natT)
    fun h acc => mkApp3 (mkConst ``List.cons [.zero]) natT h acc

meta def listEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) a b

meta def listRefl (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) a

meta structure CCtx where
  xs : Array Expr
  pfx : Name
  cnt : IO.Ref Nat
  cap : Nat
  /-- memo: kernel `whnf` of sub-programs (untrusted cache; results are re-checked by the kernel) -/
  whnfC : IO.Ref (Std.HashMap Expr Expr)
  /-- memo: capped constructor-tree size of (whnf'd) sub-programs -/
  sizeC : IO.Ref (Std.HashMap Expr Nat)

meta def CCtx.whnf (c : CCtx) (e : Expr) : MetaM Expr := do
  if let some v := (← c.whnfC.get)[e]? then return v
  let v ← whnfK e
  c.whnfC.modify (·.insert e v)
  return v

/-- Capped constructor-tree size (memoised; same semantics as `countN`). -/
meta partial def CCtx.size (c : CCtx) (C : Expr) (cap : Nat) : MetaM Nat := do
  let C ← c.whnf C
  if let some n := (← c.sizeC.get)[C]? then
    if n ≤ cap then return n
  let some k := compCtorS? C | return 1
  let mut acc := 1
  let mut exact := true
  for r in childRev k do
    if acc > cap then exact := false; break
    let m ← c.size (childAt C r) (cap + 1 - acc)
    acc := acc + m
  if exact && acc ≤ cap then c.sizeC.modify (·.insert C acc)
  return acc

/-- One walk step (the only `withCurrHeartbeats` here; see the guardrails in `#dxhyb`'s
`HCtx.step`): one leaf, or one node's normalisation and `addDecl`. -/
meta def CCtx.step {α} (x : MetaM α) : MetaM α := withCurrHeartbeats x

/-- Add one private node theorem `∀ xs, ty` (kernel-checked `addDecl`, default `maxHeartbeats`). -/
meta def CCtx.addThm (c : CCtx) (ty pf : Expr) : MetaM Expr := do
  let k ← c.cnt.modifyGet fun k => (k, k + 1)
  if k ≥ walkNodeCap then
    throwError "#capswalk: walk exceeded the node cap ({walkNodeCap}); split the program"
  let nm := mkPrivateName (← getEnv) (c.pfx ++ Name.mkSimple s!"n{k}")
  let ty' ← mkForallFVars c.xs ty
  let pf' ← mkLambdaFVars c.xs pf
  let lvls := (collectLevelParams {} ty').params.toList
  withoutExporting <| withOptions (fun o => Elab.async.set o false) <|
    addDecl (.thmDecl { name := nm, levelParams := lvls, type := ty', value := pf' })
  return mkAppN (mkConst nm (lvls.map mkLevelParam)) c.xs

meta def CCtx.leafCore (c : CCtx) (lhs : Expr) : MetaM (Expr × Expr) := do
  let t1 ← IO.monoMsNow
  let L ← spineLit lhs
  let t2 ← IO.monoMsNow
  let p ← c.addThm (listEq lhs L) (listRefl L)
  dxlog s!"caps leaf {lhs.getAppFn.constName?} spine {t2 - t1}ms kernel {(← IO.monoMsNow) - t2}ms"
  return (L, p)

/-- A leaf as its own walk step. -/
meta def CCtx.leaf (c : CCtx) (lhs : Expr) : MetaM (Expr × Expr) := CCtx.step (c.leafCore lhs)

/-- First-order matching that only descends into applications with the same head constant and
arity (so a pattern `.list ?t` never matches inside an unreduced `embedTy x`); first assignment
wins. Untrusted: every instance is re-checked by the kernel. -/
meta partial def fomatchS (pat e : Expr) : MetaM Unit := do
  let pat ← instantiateMVars pat
  if pat.isMVar then
    unless ← pat.mvarId!.isAssigned do pat.mvarId!.assign e
    return
  match pat.consumeMData, e.consumeMData with
  | p@(.app ..), e'@(.app ..) =>
    let (pf, pa) := (p.getAppFn, p.getAppArgs)
    let (ef, ea) := (e'.getAppFn, e'.getAppArgs)
    if pa.size != ea.size then return
    match pf, ef with
    | .const n ls, .const n' ls' =>
      if n != n' then return
      for l in ls, l' in ls' do discard <| isLevelDefEq l l'
    | .mvar _, _ => fomatchS pf ef
    | _, _ => return
    for a in pa, b in ea do fomatchS a b
  | _, _ => pure ()

/-- The node split of `lhs = compLoopCaps C` (`C` whnf'd, `lem` its `cl_*` lemma): the lemma
instance, its metavariables, its conclusion's right side and its explicit hypotheses (the last
one is the concatenation equation). -/
meta def nodeSplit (lhs C : Expr) (lem : Name) :
    MetaM (Expr × Array Expr × Expr × Array Expr) := do
  let lemE ← mkConstWithFreshMVarLevels lem
  let (ms, bis, concl) ← forallMetaTelescope (← inferType lemE)
  let some (_, cl, cr) := concl.eq? | throwError "#capswalk: bad lemma {lem}"
  -- the program first: its constructor arguments carry the exact (type-correct) indices
  fomatchS cl.appArg! C
  fomatchS cl (mkApp lhs.appFn! C)
  let hyps := (ms.zip bis).filter (·.2.isExplicit) |>.map (·.1)
  return (lemE, ms, cr, hyps)

/-- The `i`-th part (`compLoopCaps _` / `exprLoopCaps _`) of the node `lhs`; the same
computation `cw` performs, so a cut taken here is syntactically the term `cw` meets. -/
meta def descend (c : CCtx) (lhs : Expr) (i : Nat) : MetaM Expr := do
  unless lhs.getAppFn.constName? == some ``compLoopCaps do
    throwError "#capswalk: cut path enters a leaf expression"
  let C ← c.whnf lhs.appArg!
  let some lem := (compCtorS? C).bind clLemma? | throwError "#capswalk: cut path enters a leaf"
  let (_, _, _, hyps) ← nodeSplit lhs C lem
  let some m := hyps.pop[i]? | throwError "#capswalk: cut path index {i} out of range"
  let some (_, x, _) := (← instantiateMVars (← inferType m)).eq? |
    throwError "#capswalk: bad hypothesis in {lem}"
  return x

/-- Prove `lhs = L` (`lhs` is `compLoopCaps C` or `exprLoopCaps e`), returning `(L, proof)`.
`path` is the reversed part-index path from the walk root; at a path listed in `cuts` the
imported cut certificate `M.cert xs : lhs = L` is used instead of walking. -/
meta partial def cw (c : CCtx) (cuts : Array (List Nat × Name)) (path : List Nat) (lhs : Expr) :
    MetaM (Expr × Expr) := do
  if (← c.cnt.get) ≥ walkNodeCap then
    throwError "#capswalk: walk exceeded the node cap ({walkNodeCap}); split the program"
  if let some (_, m) := cuts.find? (·.1 == path) then
    let p := mkAppN (mkConst (m ++ `cert)) c.xs
    let some (_, l, L) := (← inferType p).eq? | throwError "#capswalk: bad cut certificate {m}"
    unless l == lhs do throwError "#capswalk: cut {m} does not match the program at its path"
    return (L, p)
  unless lhs.getAppFn.constName? == some ``compLoopCaps do return ← c.leaf lhs
  let C ← c.whnf lhs.appArg!
  let some lem := (compCtorS? C).bind clLemma? | return ← c.leaf lhs
  if cuts.isEmpty && (← c.size C c.cap) ≤ c.cap then return ← c.leaf lhs
  if !cuts.isEmpty && !(cuts.any fun (q, _) => path.isSuffixOf q) &&
      (← c.size C c.cap) ≤ c.cap then return ← c.leaf lhs
  let (lemE, ms, cr, hyps) ← nodeSplit lhs C lem
  let mut i := 0
  for m in hyps.pop do
    let ty ← instantiateMVars (← inferType m)
    let some (_, x, l) := ty.eq? | throwError "#capswalk: bad hypothesis in {lem}"
    let (L, p) ← cw c cuts (i :: path) x
    fomatch l L
    m.mvarId!.assign p
    i := i + 1
  CCtx.step do
    let hm := hyps.back!
    let ty ← instantiateMVars (← inferType hm)
    let some (_, comb, _) := ty.eq? | throwError "#capswalk: bad final hypothesis in {lem}"
    let L ← spineLit comb
    fomatch cr L
    hm.mvarId!.assign (listRefl L)
    let pf ← instantiateMVars (mkAppN lemE ms)
    if pf.hasExprMVar then throwError "#capswalk: unassigned argument of {lem}"
    let p ← (try c.addThm (listEq lhs L) pf catch ex =>
      throwError "#capswalk: kernel rejected {lem} node: {ex.toMessageData}")
    return (L, p)

syntax capsCut := &"cut" ident "[" num,* "]"

/-- `#capswalk N n (cut M [p])* fun xs => compLoopCaps C = R`: proves `N.cert : ∀ xs,
compLoopCaps C = R`, using the imported `M.cert` (from `#capscut M n [p] …` on the same
program) for the sub-program at part path `p`. -/
syntax (name := capswalkCmd) "#capswalk " ident num capsCut* term : command

/-- `#capscut M n [p] (cut M' [q])* fun xs => compLoopCaps C`: proves
`M.cert : ∀ xs, compLoopCaps C' = L` for the sub-program `C'` of `C` at part path `p` (`L` the
computed literal list; `p = []` is the whole program), using imported cuts at the (root-relative)
paths `q`, which must extend `p`. -/
syntax (name := capscutCmd) "#capscut " ident num "[" num,* "]" capsCut* term : command

meta def mkCCtx (xs : Array Expr) (base : Name) (cap : Nat) : MetaM CCtx := do
  return { xs, pfx := base ++ `blk, cnt := ← IO.mkRef 0, cap,
           whnfC := ← IO.mkRef {}, sizeC := ← IO.mkRef {} }

meta def addCert (xs : Array Expr) (nm : Name) (ty p : Expr) : MetaM Unit := do
  let ty' ← mkForallFVars xs ty
  let pf' ← mkLambdaFVars xs p
  withOptions (fun o => Elab.async.set o false) <|
    addDecl (.thmDecl { name := nm, levelParams := [], type := ty', value := pf' })

/-- The `cut M [p]` specs: (reversed path, certificate namespace `M`). -/
meta def parseCuts (stx : Syntax) : TermElabM (Array (List Nat × Name)) := do
  let mut cuts : Array (List Nat × Name) := #[]
  for cs in stx.getArgs do
    let m ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom cs[1] (cs[1].getId ++ `cert))
    let p := cs[3].getSepArgs.toList.map fun n => (⟨n⟩ : TSyntax `num).getNat
    cuts := cuts.push (p.reverse, m.getPrefix)
  return cuts

open Lean.Elab.Command (liftTermElabM) in
@[command_elab capswalkCmd] meta def elabCapswalk : Command.CommandElab := fun stx => do
  let nm : Ident := ⟨stx[1]⟩
  let capN : TSyntax `num := ⟨stx[2]⟩
  liftTermElabM do
    let cuts ← parseCuts stx[3]
    let e ← instantiateMVars (← Term.elabTermAndSynthesize stx[4] none)
    if e.hasExprMVar then throwError "#capswalk: statement has metavariables"
    lambdaTelescope e fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "#capswalk: expected `compLoopCaps C = R`"
      unless lhs.getAppFn.constName? == some ``compLoopCaps do
        throwError "#capswalk: lhs is not `compLoopCaps _`"
      let base := (← getCurrNamespace) ++ nm.getId
      let t0 ← IO.monoMsNow
      let c ← mkCCtx xs base capN.getNat
      let (_, p) ← cw c cuts [] lhs
      -- final check: the assembled literal list against `R`, by kernel defeq (`p : lhs = L`
      -- is accepted at type `lhs = R`)
      addCert xs (base ++ `cert) body p
      logInfo m!"{base}: {← c.cnt.get} node theorems, {(← IO.monoMsNow) - t0} ms"

open Lean.Elab.Command (liftTermElabM) in
@[command_elab capscutCmd] meta def elabCapscut : Command.CommandElab := fun stx => do
  let nm : Ident := ⟨stx[1]⟩
  let capN : TSyntax `num := ⟨stx[2]⟩
  let path := stx[4].getSepArgs.toList.map fun n => (⟨n⟩ : TSyntax `num).getNat
  liftTermElabM do
    let cuts ← parseCuts stx[6]
    let e ← instantiateMVars (← Term.elabTermAndSynthesize stx[7] none)
    if e.hasExprMVar then throwError "#capscut: statement has metavariables"
    lambdaTelescope e fun xs lhs0 => do
      unless lhs0.getAppFn.constName? == some ``compLoopCaps do
        throwError "#capscut: expected `fun xs => compLoopCaps C`"
      let base := (← getCurrNamespace) ++ nm.getId
      let t0 ← IO.monoMsNow
      let c ← mkCCtx xs base capN.getNat
      let mut lhs := lhs0
      for i in path do lhs ← descend c lhs i
      let (L, p) ← cw c cuts path.reverse lhs
      addCert xs (base ++ `cert) (listEq lhs L) p
      logInfo m!"{base}: {← c.cnt.get} node theorems, {(← IO.monoMsNow) - t0} ms"

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimCapsWalk
