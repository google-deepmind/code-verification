/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.IPM.Core
public import ProofLib.Core.IPM.Memory
public import ProofLib.Core.Auto.SL.Rules
public meta import Lean
public meta import ProofLib.Core.IPM.Engine

/-!
# Scoped Hint Registries for Diaframe-Style SL Automation (`ProofLib.Core.Auto.SL.Hints`)

- **Layer / Role**: Untrusted ISA-agnostic metaprogramming registry (`ProofLibCoreAuto`, zero extra
  axioms).
- **Attributes** (all support `local`, `scoped`, and global scopes):
  - `@[sl_unfold]` / `@[sl_unfold_lhs]` / `@[sl_unfold_rhs]`: mark a user-defined separation-logic
    predicate (e.g. `WidgetOwn`) for on-demand unfolding on LHS (opening), RHS (packing), or both.
  - `@[sl_split]`: register a forward/focus entailment lemma `P ⊢ R` or `P ⊢ |==> R` (including
    `P ⊢ Q ∗ (Q -∗ P)` and `P ⊢ ∃ₛ x, ⌜φ⌝ ∗ Q ∗ ...`), indexed by the head constant of `P`.
  - `@[sl_merge]`: register a backward/packing entailment lemma `P ⊢ Q` or `P ⊢ |==> Q`, indexed by
    the head constant of `Q`.
  - `@[sl_pers]`: register a non-consuming persistent extraction lemma `P ⊢ Q` (e.g. extracting a
    `.discarded` `ptsTo` slice from a read-only data-atom predicate), indexed by the head of `P`.
  - `@[sl_call_unfold]`: register a `CallSpec` / `V4CallSpec` wrapper constant to unfold
    automatically during `v5_call!`.
- **Memory-alias registry**: `registerPtsToScalarAlias` lets ISA backends register typed scalar
  wrappers (`ptsToU8`/`ptsToU16`/`ptsToU32`/`ptsToU64`/`ptsToU128`) so `matchMemAtom?` inspects
  them in `O(1)` without unfolding user predicates.
-/

set_option autoImplicit false

/-- Pre-indexed simp set for `CallSpec` / `V4CallSpec` / ABI wrapper normalization inside
    `v5_call!` (loaded in `O(1)` without rebuilding a `DiscrTree` per call site). -/
register_simp_attr sl_call_simp

public meta section

namespace ProofLib.Core.Auto.SL

open Lean Meta
open AtomSep.IPM AtomSep.IPM.Engine

/-- Projection-aware head constant name: maps both named projection applications (`S.f x ...`) and
    raw `Expr.proj S idx x ...` (`x.idx ...`) to `S.f` so head-key filtering stays `O(1)` and never
    misses projection-reduced predicates. -/
def projAwareHeadName? (env : Environment) (e : Expr) : Option Name :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const nm _ => some nm
  | .proj sName idx _ =>
    let fields := getStructureFields env sName
    if h : idx < fields.size then
      getProjFnForField? env sName fields[idx]
    else none
  | _ => none

/-- Direction in which an `@[sl_unfold*]` predicate may be unfolded on demand. -/
inductive UnfoldDir where
  | both | lhs | rhs
  deriving BEq, Repr, Inhabited

/-- Entry in the `@[sl_unfold*]` registry. -/
structure UnfoldEntry where
  declName : Name
  dir : UnfoldDir
  prio : Nat := 1000
  deriving BEq, Repr, Inhabited

/-- Kind of an entailment hint lemma. -/
inductive HintKind where
  | split | merge | pers
  deriving BEq, Repr, Inhabited

/-- Entry in the `@[sl_split]` / `@[sl_merge]` / `@[sl_pers]` registry. -/
structure HintEntry where
  declName : Name
  kind : HintKind
  /-- Head constant of the premise `P` (for `split`/`pers`) or conclusion `Q` (for `merge`).
      `Name.anonymous` means wildcard (matched as fallback). -/
  keyHead : Name
  prio : Nat := 1000
  deriving BEq, Repr, Inhabited

/-- Descriptor for a typed scalar `ptsTo` alias `fn addr dq val ≡ ptsTo addr dq (encode val)`. -/
structure PtsToScalarAlias where
  constName : Name
  /-- Total arity of `constName` (last 3 args are `addr`, `dq`, `val`). -/
  arity : Nat
  /-- Width in bits: `8`, `16`, `32`, `64`, or `128`. -/
  widthBits : Nat
  deriving BEq, Repr, Inhabited

/-- Descriptor for an ISA-specific `CallSpec` / `V4CallSpec` normalization hook. -/
structure CallNormEntry where
  /-- Constant names to unfold when reducing `spec.pre` / `spec.post`. -/
  unfoldConsts : Array Name := #[]
  /-- Optional `matchGprList` elimination lemmas `(nRets, lemmaName)` where
      `lemmaName : matchGprList n rets k ⊢ ∃ₛ r0 ..., ⌜rets = [...]⌝ ∗ k [...]`. -/
  matchGprListName? : Option Name := none
  matchGprElims : Array (Nat × Name) := #[]
  /-- Optional `matchGprList_map_int64_eq` lemma name. -/
  matchGprMapEq? : Option Name := none
  deriving Inhabited

/-- Combined scoped state for SL hints. -/
structure SlHintState where
  unfolds : Array UnfoldEntry := #[]
  hints : Array HintEntry := #[]
  callUnfolds : Array Name := #[]
  deriving Inhabited

/-- Scoped entry persisted into `.olean`s. -/
inductive SlHintAction where
  | addUnfold (e : UnfoldEntry)
  | addHint (e : HintEntry)
  | addCallUnfold (nm : Name)
  deriving Inhabited

private def insertSortedByPrio {α : Type} (getPrio : α → Nat) (xs : Array α) (x : α) : Array α :=
  let p := getPrio x
  match xs.findIdx? (fun y => getPrio y < p) with
  | some i => xs.insertIdx! i x
  | none => xs.push x

initialize slHintExt : SimpleScopedEnvExtension SlHintAction SlHintState ←
  registerSimpleScopedEnvExtension {
    addEntry := fun st act =>
      match act with
      | .addUnfold e =>
        let xs := st.unfolds.filter (fun u => !(u.declName == e.declName && u.dir == e.dir))
        { st with unfolds := insertSortedByPrio (·.prio) xs e }
      | .addHint e =>
        let xs := st.hints.filter (fun h => !(h.declName == e.declName && h.kind == e.kind))
        { st with hints := insertSortedByPrio (·.prio) xs e }
      | .addCallUnfold nm =>
        if st.callUnfolds.contains nm then st
        else { st with callUnfolds := st.callUnfolds.push nm }
    initial := {}
  }

initialize ptsToAliasExt : SimplePersistentEnvExtension PtsToScalarAlias (Array PtsToScalarAlias) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := fun s e =>
      if s.any (·.constName == e.constName) then s else s.push e
  }

initialize callNormExt : SimplePersistentEnvExtension CallNormEntry (Array CallNormEntry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := fun s e => s.push e
  }

/-- Register a typed scalar `ptsTo` alias (e.g. `ptsToU64`). -/
def registerPtsToScalarAlias (a : PtsToScalarAlias) : CoreM Unit :=
  modifyEnv (ptsToAliasExt.addEntry · a)

/-- Register an ISA-specific `CallSpec` / `V4CallSpec` normalization descriptor. -/
def registerCallNorm (e : CallNormEntry) : CoreM Unit :=
  modifyEnv (callNormExt.addEntry · e)

def getSlHintState : CoreM SlHintState := return slHintExt.getState (← getEnv)
def getPtsToAliases : CoreM (Array PtsToScalarAlias) := return ptsToAliasExt.getState (← getEnv)
def getCallNormEntries : CoreM (Array CallNormEntry) := return callNormExt.getState (← getEnv)

/-- Return the optional `UnfoldEntry` for `declName` matching direction `wantLhs`. -/
def canUnfoldConst (st : SlHintState) (extraUnfolds : Array Name) (nm : Name) (wantLhs : Bool) :
    Bool :=
  if extraUnfolds.contains nm then true
  else st.unfolds.any fun u =>
    u.declName == nm && match u.dir with
      | .both => true
      | .lhs => wantLhs
      | .rhs => !wantLhs

/-- Return all registered `HintEntry`s of `kind` matching `headName` (plus wildcard entries),
    in descending priority order. -/
def getHintsFor (st : SlHintState) (kind : HintKind) (headName : Name) : Array HintEntry :=
  st.hints.filter fun h =>
    h.kind == kind && (h.keyHead == headName || h.keyHead == .anonymous)

/-- Inspect a lemma's type `∀ ..., P ⊢ Q` (or `P ⊢ |==> Q`) to extract `(lhsHead, rhsHead)`. -/
private def extractEntailsHeads (declName : Name) : MetaM (Name × Name) := do
  let info ← getConstInfo declName
  forallTelescopeReducing info.type fun _ body => do
    let b := body.consumeMData
    let args := b.getAppArgs
    let fn := b.getAppFn.constName?.getD .anonymous
    let pair? : Option (Expr × Expr) :=
      if fn == ``IpmLogic.Entails && args.size == 4 then some (args[2]!, args[3]!)
      else if fn.toString.endsWith ".Entails" && args.size >= 2 then
        some (args[args.size - 2]!, args[args.size - 1]!)
      else if fn == ``Eq && args.size == 3 then some (args[1]!, args[2]!)
      else none
    let some (lhs, rhs0) := pair?
      | throwError "SL hint `{declName}` must conclude in an entailment `P ⊢ Q` (got `{b}`)"
    let rhs :=
      let r := rhs0.consumeMData
      let rfn := r.getAppFn.constName?.getD .anonymous
      if rfn == ``IpmLogic.bupd && r.getAppNumArgs == 3 then r.getArg! 2
      else if rfn.toString.endsWith ".bupd" && r.getAppNumArgs >= 1 then
        r.getArg! (r.getAppNumArgs - 1)
      else r
    let lHead := lhs.consumeMData.getAppFn.constName?.getD .anonymous
    let rHead := rhs.consumeMData.getAppFn.constName?.getD .anonymous
    return (lHead, rHead)

private def parseOptPrio (stx : Syntax) : AttrM Nat := do
  if stx.getNumArgs >= 2 && !stx[1].isNone then
    if let some n := stx[1].isNatLit? then return n
    if stx[1].getNumArgs >= 1 then
      if let some n := stx[1][0].isNatLit? then return n
  return 1000

private def registerUnfoldAttr (attrName : Name) (dir : UnfoldDir) (descr : String) : IO Unit :=
  registerBuiltinAttribute {
    name := attrName
    descr := descr
    applicationTime := .afterTypeChecking
    add := fun declName stx kind => do
      let prio ← parseOptPrio stx
      slHintExt.add (.addUnfold { declName, dir, prio }) kind
  }

private def registerHintAttr (attrName : Name) (hkind : HintKind) (descr : String) : IO Unit :=
  registerBuiltinAttribute {
    name := attrName
    descr := descr
    applicationTime := .afterTypeChecking
    add := fun declName stx kind => do
      let prio ← parseOptPrio stx
      let (lh, rh) ← (extractEntailsHeads declName).run'
      let keyHead := match hkind with
        | .split | .pers => lh
        | .merge => rh
      slHintExt.add (.addHint { declName, kind := hkind, keyHead, prio }) kind
  }

initialize
  registerUnfoldAttr `sl_unfold .both
    "Mark a separation-logic predicate for on-demand unfolding (both LHS opening and RHS packing)."
  registerUnfoldAttr `sl_unfold_lhs .lhs
    "Mark a separation-logic predicate for on-demand LHS opening only."
  registerUnfoldAttr `sl_unfold_rhs .rhs
    "Mark a separation-logic predicate for on-demand RHS packing only."
  registerHintAttr `sl_split .split
    "Register a forward/focus entailment lemma `P ⊢ R` (or `P ⊢ |==> R`) for on-demand LHS opening."
  registerHintAttr `sl_merge .merge
    "Register a backward/packing entailment lemma `P ⊢ Q` (or `P ⊢ |==> Q`) for RHS packing."
  registerHintAttr `sl_pers .pers
    "Register a non-consuming persistent extraction lemma `P ⊢ Q`."
  registerBuiltinAttribute {
    name := `sl_call_unfold
    descr := "Mark a `CallSpec` / `V4CallSpec` wrapper definition for unfolding during `v5_call!`."
    applicationTime := .afterTypeChecking
    add := fun declName _ kind => slHintExt.add (.addCallUnfold declName) kind
  }

/-! ## Memory Atom Recognition (`ptsTo`, `ptsToUninit`, and `ptsToU*` aliases) -/

/-- Parsed memory atom (either initialized `ptsTo` or uninitialized `ptsToUninit`). -/
inductive MemAtom where
  | ptsTo (addr dq bs : Expr) (isScalarAlias : Bool)
  | uninit (addr len : Expr)
  deriving Inhabited

/-- Build the canonical byte list for a scalar width `8/16/32/64/128` and value `v`. -/
private def mkScalarBytes (widthBits : Nat) (v : Expr) : Option Expr :=
  match widthBits with
  | 8 =>
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    some (mkApp3 (mkConst ``List.cons [Level.zero]) bv8 v
      (mkApp (mkConst ``List.nil [Level.zero]) bv8))
  | 16 => some (mkApp (mkConst ``AsmCore.leBytes16) v)
  | 32 => some (mkApp (mkConst ``AsmCore.leBytes32) v)
  | 64 => some (mkApp (mkConst ``AsmCore.leBytes64) v)
  | 128 => some (mkApp (mkConst ``AsmCore.leBytes128) v)
  | _ => none

/-- Recognize `ptsTo`, `ptsToUninit`, `ptsToU{8,16,32,64,128}G`, or any registered
    `PtsToScalarAlias` (such as `AtomSep.ptsToU64`) in `O(1)` without unfolding user predicates. -/
def matchMemAtom? (ctx : IpmCtx) (e : Expr) : MetaM (Option MemAtom) := do
  let eC := (← instantiateMVars e).consumeMData
  if let some (a, dq, bs) := ctx.isPtsTo? eC then
    return some (.ptsTo a dq bs false)
  if let some (a, n) := ctx.isPtsToUninit? eC then
    return some (.uninit a n)
  let fn := eC.getAppFn
  let some nm := fn.constName? | return none
  let args := eC.getAppArgs
  -- Generic `IpmLogic` scalar wrappers (`ProofLib.Core.IPM.Memory`).
  if args.size == 5 then
    let w? :=
      if nm == ``AtomSep.IPM.ptsToU8G then some 8
      else if nm == ``AtomSep.IPM.ptsToU16G then some 16
      else if nm == ``AtomSep.IPM.ptsToU32G then some 32
      else if nm == ``AtomSep.IPM.ptsToU64G then some 64
      else if nm == ``AtomSep.IPM.ptsToU128G then some 128
      else none
    if let some w := w? then
      if let some bs := mkScalarBytes w args[4]! then
        return some (.ptsTo args[2]! args[3]! bs true)
  -- Registered ISA-specific scalar aliases (e.g. `AtomSep.ptsToU64`).
  for al in (← getPtsToAliases) do
    if al.constName == nm && args.size == al.arity && al.arity >= 3 then
      if let some bs := mkScalarBytes al.widthBits args[al.arity - 1]! then
        return some (.ptsTo args[al.arity - 3]! args[al.arity - 2]! bs true)
  return none

/-- Return `true` iff `dq` is `Dfrac.full` (syntactically or at reducible transparency). -/
def isDfracFull (dq : Expr) : MetaM Bool := do
  let d := (← instantiateMVars dq).consumeMData
  if d.isConstOf ``AtomSep.Dfrac.full then return true
  if d.hasExprMVar then return false
  return (← whnfR d).isConstOf ``AtomSep.Dfrac.full

/-- Return `true` iff `dq` is `Dfrac.discarded` (syntactically or at reducible transparency). -/
def isDfracDiscarded (dq : Expr) : MetaM Bool := do
  let d := (← instantiateMVars dq).consumeMData
  if d.isConstOf ``AtomSep.Dfrac.discarded then return true
  if d.hasExprMVar then return false
  return (← whnfR d).isConstOf ``AtomSep.Dfrac.discarded

/-- Return `true` iff `e` is `SlCont _`. -/
def isSlCont? (e : Expr) : Option Expr :=
  let eC := e.consumeMData
  if eC.isAppOfArity ``SlCont 2 then some (eC.getArg! 1) else none

end ProofLib.Core.Auto.SL
