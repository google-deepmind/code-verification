/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

import Lean

/-!
# Transitive Constant-Cone Symbolic Specification Isolation Checker

Checks whether target symbolic specification declarations are isolated from machine-level and
non-specification modules with respect to defining-module forbidden lists
(`Symbolic/scripts/symbolic_spec_forbidden_modules.txt`) and exact per-constant allow-lists
(`Symbolic/scripts/symbolic_spec_allowed_asmcore_consts.txt`). Traverses outgoing dependencies
across declaration types, values, proof terms, inductive/recursor rules, and primitive
`Expr.proj` projections, attributing compiler-generated and `_simp_` auxiliary lemmas to their
parent declarations and failing closed on unattributed local constants.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SymbolicSpecIsolation

open Lean System

inductive DenyPattern where
  | exact (modName : String)
  | prefixWildcard (modPrefix : String)
  deriving Repr, Inhabited, BEq

def DenyPattern.matchesMod (pat : DenyPattern) (modStr : String) : Bool :=
  match pat with
  | .exact m => modStr == m
  | .prefixWildcard p => modStr == p || modStr.startsWith (p ++ ".")

def DenyPattern.render (pat : DenyPattern) : String :=
  match pat with
  | .exact m => m
  | .prefixWildcard p => p ++ ".*"

def validModSegments (s : String) : Bool :=
  let segs := s.splitOn "."
  !s.isEmpty && !segs.isEmpty && segs.all (fun seg =>
    !seg.isEmpty && !seg.any (fun c => c.isWhitespace || c == '[' || c == ']'))

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg =>
    if !seg.isEmpty && seg.all Char.isDigit then
      match seg.toNat? with
      | some n => Name.mkNum acc n
      | none   => Name.mkStr acc seg
    else
      Name.mkStr acc seg) Name.anonymous

def dispConst (c : Name) : String :=
  match Lean.privateToUserName? c with
  | some u => s!"{u} [priv]"
  | none   => c.toString

def sortNames (s : NameSet) : Array Name :=
  let keyed := s.toArray.map (fun n => (n.toString, n))
  (keyed.qsort (fun a b => a.1 < b.1)).map (·.2)

/-- Load defining-module forbidden patterns from `--deny-file` paths. Fails closed on malformed
lines or an empty resulting deny set. -/
def loadDenyPatternsFromFiles (paths : Array FilePath) : IO (Array DenyPattern) := do
  if paths.isEmpty then
    throw <| IO.userError "no --deny-file specified (fail-closed)"
  let mut out : Array DenyPattern := #[]
  for path in paths do
    unless (← path.pathExists) do
      throw <| IO.userError s!"deny file does not exist: {path}"
    let raw ← IO.FS.readFile path
    let mut lineNo : Nat := 0
    for rawLine in raw.splitOn "\n" do
      lineNo := lineNo + 1
      let code := ((rawLine.splitOn "#").head!).trimAscii.toString
      if code.isEmpty then continue
      let pat ←
        if code.endsWith ".*" then
          let pre := (code.dropEnd 2).toString
          if !validModSegments pre then
            throw <| IO.userError s!"{path}:{lineNo}: invalid wildcard pattern '{code}'"
          else
            pure (DenyPattern.prefixWildcard pre)
        else
          if !(validModSegments code && !code.contains '*') then
            throw <| IO.userError s!"{path}:{lineNo}: invalid module pattern '{code}'"
          else
            pure (DenyPattern.exact code)
      unless out.contains pat do
        out := out.push pat
  if out.isEmpty then
    throw <| IO.userError s!"deny list is empty (fail-closed)"
  return out

def validExactConstSyntax (s : String) : Bool :=
  !s.isEmpty &&
  !s.startsWith "." &&
  !s.endsWith "." &&
  !s.contains '*' &&
  !s.contains '?' &&
  !s.contains '/' &&
  validModSegments s

def loadAllowMapFromFiles (paths : Array FilePath) (denyPats : Array DenyPattern) :
    IO (Std.HashMap Name String) := do
  let mut out : Std.HashMap Name String := {}
  for path in paths do
    unless (← path.pathExists) do
      throw <| IO.userError s!"allow file does not exist: {path}"
    let raw ← IO.FS.readFile path
    let mut lineNo : Nat := 0
    let mut inHeader : Bool := true
    let mut reqTag? : Option String := none
    for rawLine in raw.splitOn "\n" do
      lineNo := lineNo + 1
      let trimmed := rawLine.trimAscii.toString
      if trimmed.isEmpty then continue
      if trimmed.startsWith "#" then
        let rest := (trimmed.drop 1).trimAscii.toString
        if rest.startsWith "require-tag:" then
          unless inHeader do
            throw <| IO.userError s!"{path}:{lineNo}: `# require-tag:` must appear in leading header"
          let tag := (rest.drop 12).trimAscii.toString
          if tag.isEmpty || tag.any Char.isWhitespace then
            throw <| IO.userError s!"{path}:{lineNo}: malformed `# require-tag:` directive '{trimmed}'"
          if let some prev := reqTag? then
            if prev != tag then
              throw <| IO.userError s!"{path}:{lineNo}: conflicting `# require-tag:` ('{prev}' vs '{tag}')"
          reqTag? := some tag
        continue
      inHeader := false
      let parts := trimmed.splitOn ":"
      if parts.length < 2 then
        throw <| IO.userError s!"{path}:{lineNo}: allow entry must be '<FullConstName> : <reason>', got '{trimmed}'"
      let cStr := parts[0]!.trimAscii.toString
      let reason := (String.intercalate ":" (parts.drop 1)).trimAscii.toString
      unless validExactConstSyntax cStr && !reason.isEmpty do
        throw <| IO.userError s!"{path}:{lineNo}: invalid allow entry '{cStr}' (exact constant name and non-empty reason required; wildcards/prefixes forbidden)"
      if let some tag := reqTag? then
        unless reason.startsWith tag && !((reason.drop tag.length).trimAscii.toString.isEmpty) do
          throw <| IO.userError s!"{path}:{lineNo}: allow entry '{cStr}' must start reason with required tag '{tag}' followed by non-empty explanation"
      if !(cStr.contains '.') then
        throw <| IO.userError s!"{path}:{lineNo}: allow entry '{cStr}' looks like a top-level package/prefix, not a qualified constant"
      for dp in denyPats do
        match dp with
        | .exact modStr =>
            if cStr == modStr then
              throw <| IO.userError s!"{path}:{lineNo}: allow entry '{cStr}' matches denied module '{modStr}'; module-level allow entries are forbidden"
        | .prefixWildcard pre =>
            if cStr == pre then
              throw <| IO.userError s!"{path}:{lineNo}: allow entry '{cStr}' matches denied module prefix '{pre}.*'; prefix allow entries are forbidden"
      let parsed := parseName cStr
      if out.contains parsed then
        throw <| IO.userError s!"{path}:{lineNo}: duplicate allow entry '{cStr}'"
      out := out.insert parsed reason
  return out

/-- Reject allow entries that name a module, module prefix, or namespace prefix in `env` rather than
an exact constant declaration. -/
def validateAllowMapInEnv (env : Environment) (allowMap : Std.HashMap Name String) : IO Unit := do
  if allowMap.isEmpty then return
  for (allowName, _) in allowMap.toArray do
    if env.contains allowName then continue
    let allowStr := allowName.toString
    let allowDot := allowStr ++ "."
    for modName in env.header.moduleNames do
      let modStr := modName.toString
      if modName == allowName || modStr.startsWith allowDot then
        throw <| IO.userError s!"allow entry '{allowStr}' names a module or module prefix ('{modStr}'), not a constant"
    for md in env.header.moduleData do
      for k in md.constNames do
        let u := (Lean.privateToUserName? k).getD k
        if allowName != u && allowName.isPrefixOf u then
          throw <| IO.userError s!"allow entry '{allowStr}' is a namespace/prefix of '{u}', not an exact constant name"

def isCoreModName (m : Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Lean" || s.startsWith "Lean." ||
  s == "Mathlib" || s.startsWith "Mathlib." ||
  s == "Batteries" || s.startsWith "Batteries." ||
  s == "Qq" || s.startsWith "Qq." ||
  s == "Aesop" || s.startsWith "Aesop." ||
  s == "ProofWidgets" || s.startsWith "ProofWidgets." ||
  s == "Plausible" || s.startsWith "Plausible." ||
  s == "ImportGraph" || s.startsWith "ImportGraph." ||
  s == "Cli" || s.startsWith "Cli."

def isDigitsNonEmpty (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

def isGeneratedChildSeg (seg : String) : Bool :=
  seg == "eq_def" || seg == "eq_unfold" || seg == "induct" || seg == "fun_cases" ||
  seg == "mutual_induct" || seg == "congr_simp" || seg == "splitter" ||
  (seg.startsWith "eq_" && isDigitsNonEmpty (seg.drop 3).toString) ||
  (seg.startsWith "match_" && isDigitsNonEmpty (seg.drop 6).toString) ||
  (seg.startsWith "proof_" && isDigitsNonEmpty (seg.drop 6).toString) ||
  (seg.startsWith "_proof_" && isDigitsNonEmpty (seg.drop 7).toString)

/-- For compiler-synthesized declarations (`(declRangeExt.find? env c).isNone`), strip trailing
generated suffixes (`eq_<n>`, `eq_def`, `induct`, `match_<n>`, `proof_<n>`, etc.) while the parent
exists in `env`. Checks suffix syntax before consulting `declRangeExt`. -/
def generatedAncestor? (env : Environment) (c : Name) : Option Name := Id.run do
  let okFirst := match c with
    | .str _ seg => isGeneratedChildSeg seg
    | _ => false
  if !okFirst then return none
  let mut cur := c
  while true do
    match cur with
    | .str p seg =>
        if isGeneratedChildSeg seg && env.contains p then
          cur := p
        else
          break
    | _ => break
  if cur == c then return none
  if (Lean.declRangeExt.find? env c).isSome then return none
  return some cur

def rawModuleOf? (env : Environment) (c : Name) : IO (Option Name) := do
  match env.getModuleIdxFor? c with
  | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some m => return some m
      | none   => throw <| IO.userError s!"moduleIdx {idx.toNat} out of bounds for {c}"
  | none => return none

def isSimpAuxSeg (seg : String) : Bool :=
  seg.startsWith "_simp_" && isDigitsNonEmpty (seg.drop 6).toString

/-- Return the parent declaration of a compiler-synthesized `<parent>._simp_<digits>` theorem
emitted by `mkSimpTheoremFromConst` (when `c` has no source range and `parent` exists in `env`). -/
def simpAuxParent? (env : Environment) (c : Name) : Option Name :=
  let u := (Lean.privateToUserName? c).getD c
  match u with
  | .str userParent seg =>
      if !isSimpAuxSeg seg then
        none
      else if (Lean.declRangeExt.find? env c).isSome then
        none
      else
        match env.find? c with
        | some (.thmInfo _) =>
            if env.contains userParent then
              some userParent
            else
              match c with
              | .str rawParent rawSeg =>
                  if isSimpAuxSeg rawSeg && env.contains rawParent then some rawParent else none
              | _ => none
        | _ => none
  | _ => none

/-- Resolve the defining module of `c`, attributing `_simp_<digits>` and non-core generated
auxiliaries to their parent declarations and failing closed with `E3_LOCAL_CONST` when `none`
outside `--gk-control`. -/
partial def definingModWithPolicy? (env : Environment) (allowLocalControl : Bool) (c : Name) :
    IO (Option Name) := do
  let rawSelf ← rawModuleOf? env c
  if rawSelf.isSome then
    if let some simpParent := simpAuxParent? env c then
      return (← definingModWithPolicy? env allowLocalControl simpParent)
  if let some anc := generatedAncestor? env c then
    if let some ancMod ← rawModuleOf? env anc then
      if !isCoreModName ancMod && rawSelf != some ancMod then
        return some ancMod
  match rawSelf with
  | some m => return some m
  | none =>
      match c with
      | .str parent seg =>
          if seg.startsWith "_raw_proj_" then
            return (← definingModWithPolicy? env allowLocalControl parent)
          else
            pure ()
      | _ => pure ()
      if allowLocalControl then
        if (`Arm64.TestStandIn).isPrefixOf c then
          return some `Arm64.Trusted.ISA.State
        return none
      else
        throw <| IO.userError s!"E3_LOCAL_CONST:{dispConst c}"

def modLabel (m? : Option Name) : String :=
  match m? with
  | some m => m.toString
  | none   => "<local>"

def isModDenied (pats : Array DenyPattern) (m? : Option Name) : Bool :=
  match m? with
  | none   => false
  | some m =>
      let ms := m.toString
      pats.any (fun p => p.matchesMod ms)

/-- True on forbidden projections, recursors, and auxiliaries of inert environment types (`Oracle`,
`Timespec`, `MremapRefusal`, `SchedAffinityResult`, `AuxvConfig`, `ProcessInit`, and unsigned
`ProcessInputs` fields). Only the type constructors, `.mk` / inert constructors, and
`ProcessInputs.{files,dirs,stdin}` are permitted. -/
def isForbiddenInertConst (c : Name) : Bool :=
  let u := (Lean.privateToUserName? c).getD c
  if (`Arm64.Oracle).isPrefixOf u then
    u != `Arm64.Oracle && u != `Arm64.Oracle.mk
  else if (`Arm64.Timespec).isPrefixOf u then
    u != `Arm64.Timespec && u != `Arm64.Timespec.mk
  else if (`Arm64.MremapRefusal).isPrefixOf u then
    u != `Arm64.MremapRefusal &&
    u != `Arm64.MremapRefusal.enomem &&
    u != `Arm64.MremapRefusal.efault
  else if (`Arm64.SchedAffinityResult).isPrefixOf u then
    u != `Arm64.SchedAffinityResult &&
    u != `Arm64.SchedAffinityResult.singleCpu0 &&
    u != `Arm64.SchedAffinityResult.hostMask &&
    u != `Arm64.SchedAffinityResult.refuseEnomem &&
    u != `Arm64.SchedAffinityResult.refuseEperm
  else if (`Arm64.Process.AuxvConfig).isPrefixOf u then
    u != `Arm64.Process.AuxvConfig && u != `Arm64.Process.AuxvConfig.mk
  else if (`Arm64.Process.ProcessInit).isPrefixOf u then
    u != `Arm64.Process.ProcessInit && u != `Arm64.Process.ProcessInit.mk
  else if (`Arm64.Process.ProcessInputs).isPrefixOf u then
    u != `Arm64.Process.ProcessInputs &&
    u != `Arm64.Process.ProcessInputs.mk &&
    u != `Arm64.Process.ProcessInputs.files &&
    u != `Arm64.Process.ProcessInputs.dirs &&
    u != `Arm64.Process.ProcessInputs.stdin
  else
    false

structure ModBuckets where
  mathlib : Nat := 0
  std     : Nat := 0
  initMod : Nat := 0
  leanMod : Nat := 0
  other   : Nat := 0
  deriving Inhabited

def ModBuckets.add (b : ModBuckets) (m? : Option Name) : ModBuckets :=
  match m? with
  | none => { b with other := b.other + 1 }
  | some m =>
      let s := m.toString
      if s == "Mathlib" || s.startsWith "Mathlib." then { b with mathlib := b.mathlib + 1 }
      else if s == "Std" || s.startsWith "Std." then { b with std := b.std + 1 }
      else if s == "Init" || s.startsWith "Init." then { b with initMod := b.initMod + 1 }
      else if s == "Lean" || s.startsWith "Lean." then { b with leanMod := b.leanMod + 1 }
      else { b with other := b.other + 1 }

def ModBuckets.fmt (b : ModBuckets) : String :=
  s!"Mathlib={b.mathlib}, Std={b.std}, Init={b.initMod}, Lean={b.leanMod}, Other={b.other}"

def addSet (acc add : NameSet) : NameSet := Id.run do
  let mut out := acc
  for n in add do
    out := out.insert n
  return out

/-- Collect structure type names and `idx`-th field projection functions from primitive `Expr.proj`
nodes, pointer-memoized over the `Expr` DAG so shared subterms are visited once. -/
unsafe def collectProjRefsWithMode (env : Environment) (useBuggyFieldInfoIdx : Bool) (e : Expr) : NameSet := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut out : NameSet := {}
  let mut work : Array Expr := #[e]
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    match cur with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => continue
    | _ => pure ()
    let addr := ptrAddrUnsafe cur
    if seen.contains addr then continue
    seen := seen.insert addr
    match cur with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => pure ()
    | .app fn arg =>
        work := work.push fn
        work := work.push arg
    | .lam _ d b _ | .forallE _ d b _ =>
        work := work.push d
        work := work.push b
    | .letE _ t v b _ =>
        work := work.push t
        work := work.push v
        work := work.push b
    | .mdata _ b =>
        work := work.push b
    | .proj typeName idx structExpr =>
        out := out.insert typeName
        let projFn? : Option Name := do
          let si ← getStructureInfo? env typeName
          if useBuggyFieldInfoIdx then
            let fi ← si.fieldInfo[idx]?
            guard (env.contains fi.projFn)
            return fi.projFn
          else
            let fn ← si.fieldNames[idx]?
            let pf ← getProjFnForField? env typeName fn
            guard (env.contains pf)
            return pf
        match projFn? with
        | some pf => out := out.insert pf
        | none    => out := out.insert (Name.mkStr typeName s!"_raw_proj_{idx}")
        work := work.push structExpr
  return out

unsafe def collectProjRefs (env : Environment) (e : Expr) : NameSet :=
  collectProjRefsWithMode env false e

unsafe def collectExprConsts (env : Environment) (e : Expr) : NameSet :=
  addSet e.getUsedConstantsAsSet (collectProjRefs env e)

structure ConstEdges where
  kind      : String := "missing"
  typeDeps  : Array Name := #[]
  valueDeps : Array Name := #[]
  hasValue  : Bool := false
  deriving Inhabited

unsafe def computeConstEdges (env : Environment) (synthInductAux : Bool) (c : Name) :
    ConstEdges := Id.run do
  let some info := env.find? c | return { kind := "missing" }
  let tSet := collectExprConsts env info.type
  match info with
  | .axiomInfo _ =>
      return { kind := "axiom", typeDeps := sortNames tSet, valueDeps := #[], hasValue := false }
  | .quotInfo _ =>
      return { kind := "quot", typeDeps := sortNames tSet, valueDeps := #[], hasValue := false }
  | .thmInfo v =>
      let vSet := collectExprConsts env v.value
      return { kind := "theorem", typeDeps := sortNames tSet, valueDeps := sortNames vSet, hasValue := true }
  | .opaqueInfo v =>
      let vSet := collectExprConsts env v.value
      return { kind := "opaque", typeDeps := sortNames tSet, valueDeps := sortNames vSet, hasValue := true }
  | .defnInfo v =>
      let vSet := collectExprConsts env v.value
      let kind := if (env.getProjectionFnInfo? c).isSome then "projection" else "def"
      return { kind, typeDeps := sortNames tSet, valueDeps := sortNames vSet, hasValue := true }
  | .inductInfo v =>
      let kind := if isStructure env c then "structure" else "inductive"
      let mut vSet : NameSet := {}
      for ctor in v.ctors do
        if env.contains ctor then vSet := vSet.insert ctor
      for indName in v.all do
        if env.contains indName then vSet := vSet.insert indName
      if synthInductAux then
        for indName in v.all do
          let recN := mkRecName indName
          if env.contains recN then vSet := vSet.insert recN
        if let some si := getStructureInfo? env c then
          for fi in si.fieldInfo do
            if env.contains fi.projFn then vSet := vSet.insert fi.projFn
      return { kind, typeDeps := sortNames tSet, valueDeps := sortNames vSet, hasValue := true }
  | .ctorInfo v =>
      let mut vSet : NameSet := {}
      if env.contains v.induct then vSet := vSet.insert v.induct
      return { kind := "ctor", typeDeps := sortNames tSet, valueDeps := sortNames vSet, hasValue := true }
  | .recInfo v =>
      let mut vSet : NameSet := {}
      for indName in v.all do
        if env.contains indName then vSet := vSet.insert indName
      for rule in v.rules do
        vSet := addSet vSet (collectExprConsts env rule.rhs)
      return { kind := "recursor", typeDeps := sortNames tSet, valueDeps := sortNames vSet, hasValue := true }

unsafe def getEdgesCached (env : Environment) (synthInductAux : Bool)
    (cache : IO.Ref (Std.HashMap Name ConstEdges)) (c : Name) : IO ConstEdges := do
  if let some e := (← cache.get)[c]? then
    return e
  let e := computeConstEdges env synthInductAux c
  cache.modify (·.insert c e)
  return e

structure DenyHit where
  constName : Name
  defMod    : String
  hops      : Nat
  deriving Inhabited

structure AllowHit where
  constName : Name
  defMod    : String
  reason    : String
  hops      : Nat
  deriving Inhabited

structure ConeResult where
  visited         : Nat := 0
  enqueued        : Nat := 0
  processed       : Nat := 0
  maxHops         : Nat := 0
  layerCounts     : Array Nat := #[]
  unexpandedEdges : Nat := 0
  seenSet         : NameSet := {}
  buckets         : ModBuckets := {}
  parent          : Std.HashMap Name Name := {}
  denyHits        : Array DenyHit := #[]
  allowHits       : Array AllowHit := #[]
  deriving Inhabited

/-- Transitive BFS cone walk from `seeds`. An `allowMap` entry suppresses only `c`'s own deny hit
while still traversing `c`'s `typeDeps` and `valueDeps`. -/
unsafe def runConeBFS (env : Environment) (allowLocalControl synthInductAux : Bool)
    (cache : IO.Ref (Std.HashMap Name ConstEdges))
    (denyPats : Array DenyPattern) (allowMap : Std.HashMap Name String)
    (seeds : Array Name) (seedParent? : Option Name) : IO ConeResult := do
  let mut seen : NameSet := {}
  if let some r := seedParent? then
    seen := seen.insert r
  let mut parent : Std.HashMap Name Name := {}
  let mut dist : Std.HashMap Name Nat := {}
  let mut queue : Array Name := #[]
  let initHops := if seedParent?.isSome then 1 else 0
  for s in seeds do
    unless seen.contains s do
      seen := seen.insert s
      dist := dist.insert s initHops
      if let some p := seedParent? then
        parent := parent.insert s p
      queue := queue.push s
  let mut visited : Nat := 0
  let mut maxHops : Nat := 0
  let mut layerMap : Std.HashMap Nat Nat := {}
  let mut buckets : ModBuckets := {}
  let mut denyHits : Array DenyHit := #[]
  let mut allowHits : Array AllowHit := #[]
  let mut idx : Nat := 0
  while idx < queue.size do
    let c := queue[idx]!
    idx := idx + 1
    let d := dist.getD c 0
    if d > maxHops then maxHops := d
    layerMap := layerMap.insert d ((layerMap.getD d 0) + 1)
    let m? ← definingModWithPolicy? env allowLocalControl c
    visited := visited + 1
    buckets := buckets.add m?
    if isModDenied denyPats m? then
      if let some reason := allowMap[c]? then
        allowHits := allowHits.push { constName := c, defMod := modLabel m?, reason, hops := d }
      else
        denyHits := denyHits.push { constName := c, defMod := modLabel m?, hops := d }
    let edges ← getEdgesCached env synthInductAux cache c
    for next in edges.typeDeps do
      unless seen.contains next do
        seen := seen.insert next
        dist := dist.insert next (d + 1)
        if let some r := seedParent? then
          if next != r then parent := parent.insert next c
        else
          parent := parent.insert next c
        queue := queue.push next
    for next in edges.valueDeps do
      unless seen.contains next do
        seen := seen.insert next
        dist := dist.insert next (d + 1)
        if let some r := seedParent? then
          if next != r then parent := parent.insert next c
        else
          parent := parent.insert next c
        queue := queue.push next

  -- Verify fixed-point closure: no outgoing edge escapes `seen`.
  let mut unexpanded : Nat := 0
  for c in queue do
    let edges ← getEdgesCached env synthInductAux cache c
    for next in edges.typeDeps do
      unless seen.contains next do unexpanded := unexpanded + 1
    for next in edges.valueDeps do
      unless seen.contains next do unexpanded := unexpanded + 1

  let mut layerCounts : Array Nat := #[]
  if queue.size > 0 then
    for h in [:maxHops + 1] do
      layerCounts := layerCounts.push (layerMap.getD h 0)

  let sortedDeny := denyHits.qsort (fun a b =>
    a.hops < b.hops || (a.hops == b.hops && a.constName.toString < b.constName.toString))
  let sortedAllow := allowHits.qsort (fun a b =>
    a.hops < b.hops || (a.hops == b.hops && a.constName.toString < b.constName.toString))
  return {
    visited,
    enqueued := queue.size,
    processed := idx,
    maxHops,
    layerCounts,
    unexpandedEdges := unexpanded,
    seenSet := seen,
    buckets,
    parent,
    denyHits := sortedDeny,
    allowHits := sortedAllow
  }

def reconstructChain (parent : Std.HashMap Name Name) (target : Name) : Array Name := Id.run do
  let mut rev : Array Name := #[target]
  let mut cur := target
  let mut fuel : Nat := parent.size + 2
  while fuel > 0 do
    fuel := fuel - 1
    match parent[cur]? with
    | some p =>
        if p == cur then break
        rev := rev.push p
        cur := p
    | none => break
  return rev.reverse

def renderTruncatedNodes (nodes : Array Name) (maxChainHops : Nat) : (Nat × String) :=
  let hops := if nodes.size > 0 then nodes.size - 1 else 0
  let s :=
    if maxChainHops == 0 || hops <= maxChainHops then
      String.intercalate " -> " (nodes.toList.map dispConst)
    else
      let headKeep := (maxChainHops + 1) / 2
      let tailKeep := (maxChainHops + 1) - headKeep
      let headPart := (nodes.extract 0 headKeep).toList.map dispConst
      let tailPart := (nodes.extract (nodes.size - tailKeep) nodes.size).toList.map dispConst
      let omitted := nodes.size - headKeep - tailKeep
      String.intercalate " -> " headPart ++
        s!" -> ... ({omitted} intermediate constants omitted; {hops} hops) -> " ++
        String.intercalate " -> " tailPart
  (hops, s)

def formatChainRaw (parent : Std.HashMap Name Name) (target : Name) (defMod : String)
    (maxChainHops : Nat) : String :=
  let chain := reconstructChain parent target
  let (hops, renderedNodes) := renderTruncatedNodes chain maxChainHops
  s!"[hops={hops}] {renderedNodes} [{defMod}]"

def formatChain (parent : Std.HashMap Name Name) (hit : DenyHit) (maxChainHops : Nat) : String :=
  formatChainRaw parent hit.constName hit.defMod maxChainHops

def printHitList (indent : String) (parent : Std.HashMap Name Name) (hits : Array DenyHit)
    (maxChainHops maxHits : Nat) : IO Unit := do
  let limit := if maxHits == 0 || hits.size <= maxHits then hits.size else maxHits
  for i in [:limit] do
    let h := hits[i]!
    IO.println s!"{indent}- {formatChain parent h maxChainHops}"
  if hits.size > limit then
    IO.println s!"{indent}... ({hits.size - limit} more deny hits omitted; pass --max-hits 0 for all {hits.size})"

structure CliConfig where
  denyFiles               : Array FilePath := #[]
  allowFiles              : Array FilePath := #[]
  noAllow                 : Bool := false
  subsetAllow             : Bool := false
  extraImports            : Array Name := #[]
  maxChainHops            : Nat := 10
  maxHits                 : Nat := 0
  allModuleConsts         : Bool := false
  nonInternalModuleConsts : Bool := false
  summaryOnly             : Bool := false
  synthInductAux          : Bool := false
  gkControl               : Option String := none
  primaryMod              : Option Name := none
  targets                 : Array String := #[]
  showHelp                : Bool := false
  deriving Inhabited

def validGkControls : Array String :=
  #["neg1", "neg1-standin", "neg2", "neg3", "neg3-bug-demo", "neg4", "neg5", "neg5b", "arch1", "arch2", "arch3"]

def usageText : String :=
  "Usage: lean --run Symbolic/scripts/SymbolicSpecIsolation.lean [OPTIONS] <Module.Name> [<Const1> <Const2> ...]\n" ++
  "\n" ++
  "Options:\n" ++
  "  --deny-file PATH                 Defining-module forbidden list (repeatable; default: Symbolic/scripts/symbolic_spec_forbidden_modules.txt)\n" ++
  "  --allow-file PATH                Exact per-constant allow-list (repeatable; default: Symbolic/scripts/symbolic_spec_allowed_asmcore_consts.txt)\n" ++
  "  --no-allow                       Ignore allow-list (check with 0 allowed constants)\n" ++
  "  --subset-allow                   Permit unreached allow-list entries\n" ++
  "  --import MOD                     Additional module to import (repeatable)\n" ++
  "  --all-module-consts              Audit ALL constants in <Module.Name> (and --import modules), incl. internals\n" ++
  "  --non-internal-module-consts     Audit !Name.isInternal constants in <Module.Name> (and --import modules)\n" ++
  "  --summary-only                   Print concise per-root one-liners + aggregate summary\n" ++
  "  --synth-induct-aux               Also traverse unused projections/recursors on .inductInfo (comparison mode)\n" ++
  "  --gk-control ID                  Inject negative control in-memory via addDeclCore\n" ++
  "  --max-chain-hops N               Truncate shortest BFS chains longer than N hops (default: 10; 0 = unlimited)\n" ++
  "  --max-hits N                     Cap printed chains per section to N (default: 0 = print all)\n" ++
  "  -h, --help                       Show this help and exit 0"

partial def parseCliArgs (cfg : CliConfig) : List String → Except String CliConfig
  | [] => .ok cfg
  | "-h" :: _ | "--help" :: _ => .ok { cfg with showHelp := true }
  | "--deny-file" :: p :: rest => parseCliArgs { cfg with denyFiles := cfg.denyFiles.push p } rest
  | "--deny-file" :: [] => .error "--deny-file requires a PATH argument"
  | "--allow-file" :: p :: rest => parseCliArgs { cfg with allowFiles := cfg.allowFiles.push p } rest
  | "--allow-file" :: [] => .error "--allow-file requires a PATH argument"
  | "--no-allow" :: rest => parseCliArgs { cfg with noAllow := true } rest
  | "--subset-allow" :: rest => parseCliArgs { cfg with subsetAllow := true } rest
  | "--import" :: m :: rest =>
      if validModSegments m then
        parseCliArgs { cfg with extraImports := cfg.extraImports.push (parseName m) } rest
      else
        .error s!"invalid module name for --import: '{m}'"
  | "--import" :: [] => .error "--import requires a MODULE argument"
  | "--all-module-consts" :: rest => parseCliArgs { cfg with allModuleConsts := true } rest
  | "--non-internal-module-consts" :: rest => parseCliArgs { cfg with nonInternalModuleConsts := true } rest
  | "--summary-only" :: rest => parseCliArgs { cfg with summaryOnly := true } rest
  | "--synth-induct-aux" :: rest => parseCliArgs { cfg with synthInductAux := true } rest
  | "--gk-control" :: cid :: rest =>
      if validGkControls.contains cid then
        parseCliArgs { cfg with gkControl := some cid } rest
      else
        .error s!"unknown --gk-control '{cid}' (expected one of {validGkControls})"
  | "--gk-control" :: [] => .error "--gk-control requires an ID argument"
  | "--max-chain-hops" :: n :: rest =>
      match n.toNat? with
      | some k => parseCliArgs { cfg with maxChainHops := k } rest
      | none   => .error s!"--max-chain-hops expects a non-negative integer, got '{n}'"
  | "--max-chain-hops" :: [] => .error "--max-chain-hops requires an integer argument"
  | "--max-hits" :: n :: rest =>
      match n.toNat? with
      | some k => parseCliArgs { cfg with maxHits := k } rest
      | none   => .error s!"--max-hits expects a non-negative integer, got '{n}'"
  | "--max-hits" :: [] => .error "--max-hits requires an integer argument"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}'"
      else
        match cfg.primaryMod with
        | none =>
            if validModSegments arg then
              parseCliArgs { cfg with primaryMod := some (parseName arg) } rest
            else
              .error s!"invalid module name '{arg}'"
        | some _ =>
            if validModSegments arg then
              parseCliArgs { cfg with targets := cfg.targets.push arg } rest
            else
              .error s!"invalid constant name '{arg}'"

def resolveTargetConst (env : Environment) (importedMods : Array Name) (raw : String) :
    Except String Name := Id.run do
  let cand := parseName raw
  if env.contains cand then
    return .ok cand
  let mut privMatches : Array Name := #[]
  for m in importedMods do
    if let some idx := env.header.moduleNames.idxOf? m then
      for c in env.header.moduleData[idx]!.constNames do
        if Lean.privateToUserName? c == some cand then
          privMatches := privMatches.push c
  if privMatches.size == 1 then
    return .ok privMatches[0]!
  else if privMatches.size > 1 then
    return .error s!"ambiguous private constant '{raw}' ({privMatches.size} matches in imported modules)"
  else
    return .error s!"constant '{raw}' not found in imported environment"

/-- Inject `--gk-control` negative-control declarations in memory via `Environment.addDeclCore`. -/
unsafe def applyGkControl (cid : String) (env : Environment) (allowMap : Std.HashMap Name String)
    (roots : Array Name) : IO (Environment × Std.HashMap Name String × Array Name) := do
  match cid with
  | "neg1" =>
      let rootName := `Arm64.State.setFs
      unless env.contains rootName do
        throw <| IO.userError s!"gk-control neg1 requires {rootName} in imported environment (pass --import Arm64.Trusted.ISA.State)"
      let allowMap' := allowMap.insert rootName "[TEST-NEG1] allowed root in Arm64.Trusted.ISA.State mentioning Arm64.State"
      IO.println s!"# GK_CONTROL=neg1: added {rootName} [Arm64.Trusted.ISA.State] to allowMap and roots"
      return (env, allowMap', roots.push rootName)
  | "neg1-standin" =>
      unless env.contains `Arm64.State && env.contains `Arm64.State.regs && env.contains `Arm64.RegFile do
        throw <| IO.userError "gk-control neg1-standin requires Arm64.Trusted.ISA.State (--import Arm64.Trusted.ISA.State)"
      let declName := `Arm64.TestStandIn.allowedStandInReadsRegs
      let sTy := Expr.const `Arm64.State []
      let rTy := Expr.const `Arm64.RegFile []
      let declTy := Expr.forallE `s sTy rTy .default
      let declVal := Expr.lam `s sTy (Expr.app (Expr.const `Arm64.State.regs []) (Expr.bvar 0)) .default
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] declTy declVal (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          let allowMap' := allowMap.insert declName "[TEST-NEG1-STANDIN] allow-listed stand-in whose body reads Arm64.State.regs"
          IO.println s!"# GK_CONTROL=neg1-standin: kernel-checked `def {declName} (s : Arm64.State) : Arm64.RegFile := s.regs`, added `{declName}` to allowMap and roots"
          return (env', allowMap', roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control neg1-standin: kernel rejected stand-in declaration"
  | "neg2" =>
      let declName := `GkControl.readExclFails
      let pTy := Expr.const `Arm64.Process.ProcessInputs []
      let retTy := Expr.app (Expr.const `List [Level.zero]) (Expr.const `Bool [])
      let declTy := Expr.forallE `p pTy retTy .default
      let body := Expr.app (Expr.const `Arm64.Process.ProcessInputs.exclFails []) (Expr.bvar 0)
      let declVal := Expr.lam `p pTy body .default
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] declTy declVal (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=neg2: kernel-checked `def {declName} (p : ProcessInputs) : List Bool := p.exclFails` via addDeclCore"
          return (env', allowMap, roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control neg2: kernel rejected GkControl.readExclFails"
  | "neg3" =>
      let pTy := Expr.const `Arm64.Process.ProcessInputs []
      let iTy := Expr.const `Arm64.Process.ProcessInit []
      let eTy := Expr.app (Expr.const `List [Level.zero]) (Expr.const `Bool [])
      let declTyPI := Expr.forallE `p pTy iTy .default
      let val7 := Expr.lam `p pTy (Expr.proj `Arm64.Process.ProcessInputs 7 (Expr.bvar 0)) .default
      let decl7 := Declaration.defnDecl
        (mkDefinitionValEx `GkControl.rawProjIdx7 [] declTyPI val7 (.regular 1) .safe [`GkControl.rawProjIdx7])
      match env.addDeclCore 0 4096 decl7 none (doCheck := true) with
      | .ok _ =>
          throw <| IO.userError "gk-control neg3: unexpected kernel acceptance of out-of-bounds Expr.proj ProcessInputs idx=7"
      | .error _ =>
          IO.println "# GK_CONTROL=neg3: kernel addDeclCore (doCheck := true) REJECTED out-of-bounds `Expr.proj Arm64.Process.ProcessInputs 7 p` (ProcessInputs has 7 fields, 0-based indices 0..6; 7th field `init` = idx 6)"
      let declTyIE := Expr.forallE `q iTy eTy .default
      let val4 := Expr.lam `q iTy (Expr.proj `Arm64.Process.ProcessInit 5 (Expr.bvar 0)) .default
      let decl4 := Declaration.defnDecl
        (mkDefinitionValEx `GkControl.rawProjInitIdx4 [] declTyIE val4 (.regular 1) .safe [`GkControl.rawProjInitIdx4])
      match env.addDeclCore 0 4096 decl4 none (doCheck := true) with
      | .ok _ =>
          throw <| IO.userError "gk-control neg3: unexpected kernel acceptance of out-of-bounds Expr.proj ProcessInit idx=5"
      | .error _ =>
          IO.println "# GK_CONTROL=neg3: kernel addDeclCore (doCheck := true) REJECTED out-of-bounds `Expr.proj Arm64.Process.ProcessInit 5 q` (5 fields, 0..4; exclFails = idx 4)"
      let declName := `GkControl.rawProjInit
      let val6 := Expr.lam `p pTy (Expr.proj `Arm64.Process.ProcessInputs 6 (Expr.bvar 0)) .default
      let decl6 := Declaration.defnDecl
        (mkDefinitionValEx declName [] declTyPI val6 (.regular 1) .safe [declName])
      let env1 ← match env.addDeclCore 0 4096 decl6 none (doCheck := true) with
        | .ok env' =>
            IO.println s!"# GK_CONTROL=neg3: kernel addDeclCore ACCEPTED `def {declName} : ProcessInputs -> ProcessInit := fun p => Expr.proj Arm64.Process.ProcessInputs 6 p` (getUsedConstants type={declTyPI.getUsedConstants}, value={val6.getUsedConstants})"
            pure env'
        | .error _ =>
            throw <| IO.userError "gk-control neg3: kernel rejected valid Expr.proj ProcessInputs idx=6 (init)"
      let declName2 := `GkControl.rawProjInitExclFails
      let val3 := Expr.lam `q iTy (Expr.proj `Arm64.Process.ProcessInit 4 (Expr.bvar 0)) .default
      let decl3 := Declaration.defnDecl
        (mkDefinitionValEx declName2 [] declTyIE val3 (.regular 1) .safe [declName2])
      match env1.addDeclCore 0 4096 decl3 none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=neg3: kernel addDeclCore ACCEPTED `def {declName2} : ProcessInit -> List Bool := fun q => Expr.proj Arm64.Process.ProcessInit 4 q` (getUsedConstants type={declTyIE.getUsedConstants}, value={val3.getUsedConstants})"
          return (env', allowMap, (roots.push declName).push declName2)
      | .error _ =>
          throw <| IO.userError "gk-control neg3: kernel rejected valid Expr.proj ProcessInit idx=4 (exclFails)"
  | "neg3-bug-demo" =>
      let pTy := Expr.const `Arm64.Process.ProcessInputs []
      let iTy := Expr.const `Arm64.Process.ProcessInit []
      let aTy := Expr.const `Arm64.Process.AuxvConfig []
      let valInit := Expr.lam `p pTy (Expr.proj `Arm64.Process.ProcessInputs 6 (Expr.bvar 0)) .default
      let valAuxv := Expr.lam `q iTy (Expr.proj `Arm64.Process.ProcessInit 0 (Expr.bvar 0)) .default
      let buggy6 := sortNames (collectProjRefsWithMode env true valInit)
      let fixed6 := sortNames (collectProjRefsWithMode env false valInit)
      let buggy0 := sortNames (collectProjRefsWithMode env true valAuxv)
      let fixed0 := sortNames (collectProjRefsWithMode env false valAuxv)
      let buggy0Denied := buggy0.filter (fun c => allowMap[c]?.isNone)
      let fixed0Denied := fixed0.filter (fun c => allowMap[c]?.isNone)
      let buggy6Denied := buggy6.filter (fun c => allowMap[c]?.isNone)
      let fixed6Denied := fixed6.filter (fun c => allowMap[c]?.isNone)
      IO.println s!"# GK_CONTROL=neg3-bug-demo (ProcessInputs idx=6 `init`): legacy_fieldInfo_refs={buggy6} vs fixed_fieldNames_refs={fixed6} => {if buggy6 == fixed6 then "SAME" else "DIFFERENT (legacy resolves the wrong field)"}"
      IO.println s!"# GK_CONTROL=neg3-bug-demo (ProcessInputs idx=6 `init`): legacy_unallowed={buggy6Denied} => LEGACY_BUGGY_STATUS={if buggy6Denied.isEmpty then "PASS (MISSED!)" else "FAIL"}; fixed_unallowed={fixed6Denied} => FIXED_STATUS={if fixed6Denied.isEmpty then "PASS" else "FAIL (CAUGHT!)"}"
      IO.println s!"# GK_CONTROL=neg3-bug-demo (ProcessInit idx=0 `auxv`): legacy_fieldInfo_refs={buggy0}, legacy_unallowed={buggy0Denied} => LEGACY_BUGGY_STATUS={if buggy0Denied.isEmpty then "PASS (MISSED!)" else "FAIL"}"
      IO.println s!"# GK_CONTROL=neg3-bug-demo (ProcessInit idx=0 `auxv`): fixed_fieldNames_refs={fixed0}, fixed_unallowed={fixed0Denied} => FIXED_STATUS={if fixed0Denied.isEmpty then "PASS" else "FAIL (CAUGHT!)"}"
      let declName := `GkControl.rawProjInitAuxv
      let declTy := Expr.forallE `q iTy aTy .default
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] declTy valAuxv (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          return (env', allowMap, roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control neg3-bug-demo: kernel rejected valid Expr.proj ProcessInit idx=0 (auxv)"
  | "neg5" =>
      let some stInfo := env.find? `Arm64.Process.ProcessInit.stackTop
        | throw <| IO.userError "gk-control neg5: Arm64.Process.ProcessInit.stackTop not in env"
      let retTy := stInfo.type.bindingBody!
      let pTy := Expr.const `Arm64.Process.ProcessInputs []
      let iTy := Expr.const `Arm64.Process.ProcessInit []
      let declName := `GkControl.readInitStackTop
      let projInit := Expr.app (Expr.const `Arm64.Process.ProcessInputs.init []) (Expr.bvar 0)
      let val := Expr.lam `p pTy (Expr.app (Expr.const `Arm64.Process.ProcessInit.stackTop []) projInit) .default
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] (Expr.forallE `p pTy retTy .default) val (.regular 1) .safe [declName])
      let env1 ← match env.addDeclCore 0 4096 decl none (doCheck := true) with
        | .ok env' =>
            IO.println s!"# GK_CONTROL=neg5: kernel-checked `def {declName} (p : ProcessInputs) := p.init.stackTop` via addDeclCore"
            pure env'
        | .error _ =>
            throw <| IO.userError "gk-control neg5: kernel rejected GkControl.readInitStackTop"
      let declName2 := `GkControl.readBareInitStackTop
      let val2 := Expr.lam `q iTy (Expr.app (Expr.const `Arm64.Process.ProcessInit.stackTop []) (Expr.bvar 0)) .default
      let decl2 := Declaration.defnDecl
        (mkDefinitionValEx declName2 [] (Expr.forallE `q iTy retTy .default) val2 (.regular 1) .safe [declName2])
      match env1.addDeclCore 0 4096 decl2 none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=neg5: kernel-checked `def {declName2} (q : ProcessInit) := q.stackTop` via addDeclCore"
          return (env', allowMap, (roots.push declName).push declName2)
      | .error _ =>
          throw <| IO.userError "gk-control neg5: kernel rejected GkControl.readBareInitStackTop"
  | "neg5b" =>
      -- Simulate allow-listing `ProcessInit.stackTop` on a bare `ProcessInit` so only
      -- `isForbiddenInertConst` rejects the declaration.
      let wrongAllow := `Arm64.Process.ProcessInit.stackTop
      let some stInfo := env.find? wrongAllow
        | throw <| IO.userError "gk-control neg5b: Arm64.Process.ProcessInit.stackTop not in env"
      let retTy := stInfo.type.bindingBody!
      let iTy := Expr.const `Arm64.Process.ProcessInit []
      let allowMap' := allowMap.insert wrongAllow "[TEST-NEG5B] simulated wrong allow entry; the inert guard must still FAIL"
      IO.println s!"# GK_CONTROL=neg5b: inserted allow entry `{wrongAllow}` into allowMap (simulated wrong sign-off)"
      let declName := `GkControl.readBareInitStackTopAllowed
      let val := Expr.lam `q iTy (Expr.app (Expr.const wrongAllow []) (Expr.bvar 0)) .default
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] (Expr.forallE `q iTy retTy .default) val (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=neg5b: kernel-checked `def {declName} (q : ProcessInit) := q.stackTop` via addDeclCore; expect SUMMARY_INERT_GUARD=FAIL listing {wrongAllow} although it is allow-listed"
          return (env', allowMap', roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control neg5b: kernel rejected GkControl.readBareInitStackTopAllowed"
  | "neg4" =>
      let staleConst := `Arm64.FdAccessMode.canRead
      let allowMap' := allowMap.insert staleConst "[TEST-NEG4] stale allow entry never reached by statement"
      IO.println s!"# GK_CONTROL=neg4: inserted unreached allow entry `{staleConst}` into allowMap"
      return (env, allowMap', roots)
  | "arch1" =>
      let some argvInfo := env.find? `Arm64.Process.ProcessInputs.argv
        | throw <| IO.userError "gk-control arch1: Arm64.Process.ProcessInputs.argv not in env"
      let declName := `GkControl.readArgv
      let pTy := Expr.const `Arm64.Process.ProcessInputs []
      let declTy := argvInfo.type
      let declVal := Expr.lam `p pTy (Expr.app (Expr.const `Arm64.Process.ProcessInputs.argv []) (Expr.bvar 0)) .default
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] declTy declVal (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=arch1: kernel-checked `def {declName} (p : ProcessInputs) := p.argv` via addDeclCore"
          return (env', allowMap, roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control arch1: kernel rejected GkControl.readArgv"
  | "arch2" =>
      unless env.contains `Arm64.State do
        throw <| IO.userError "gk-control arch2 requires Arm64.State in env (pass --import Arm64.Trusted.ISA.State)"
      let declName := `GkControl.mentionsArm64State
      let declTy := Expr.sort (Level.succ Level.zero)
      let declVal := Expr.const `Arm64.State []
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] declTy declVal (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=arch2: kernel-checked `def {declName} : Type := Arm64.State` via addDeclCore"
          return (env', allowMap, roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control arch2: kernel rejected GkControl.mentionsArm64State"
  | "arch3" =>
      let some stInfo := env.find? `Arm64.Process.ProcessInit.stackTop
        | throw <| IO.userError "gk-control arch3: Arm64.Process.ProcessInit.stackTop not in env"
      let declName := `GkControl.readProcessInitStackTop
      let declVal := Expr.const `Arm64.Process.ProcessInit.stackTop []
      let decl := Declaration.defnDecl
        (mkDefinitionValEx declName [] stInfo.type declVal (.regular 1) .safe [declName])
      match env.addDeclCore 0 4096 decl none (doCheck := true) with
      | .ok env' =>
          IO.println s!"# GK_CONTROL=arch3: kernel-checked `def {declName} := Arm64.Process.ProcessInit.stackTop` via addDeclCore"
          return (env', allowMap, roots.push declName)
      | .error _ =>
          throw <| IO.userError "gk-control arch3: kernel rejected GkControl.readProcessInitStackTop"
  | _ => throw <| IO.userError s!"unsupported gk-control '{cid}'"

/-- Audit the direct, type, value, and combined dependency cones of `root`. -/
unsafe def auditRoot (env : Environment) (cache : IO.Ref (Std.HashMap Name ConstEdges))
    (denyPats : Array DenyPattern) (allowMap : Std.HashMap Name String)
    (cfg : CliConfig) (root : Name) : IO (Bool × Array DenyHit × Array AllowHit) := do
  let allowLocal := cfg.gkControl.isSome
  let rootEdges ← getEdgesCached env cfg.synthInductAux cache root
  let rootMod? ← definingModWithPolicy? env allowLocal root

  let mut directOrigin : Std.HashMap Name String := {}
  directOrigin := directOrigin.insert root "self"
  let mut directOrder : Array Name := #[root]
  for c in rootEdges.typeDeps do
    if !directOrigin.contains c then
      directOrigin := directOrigin.insert c "type"
      directOrder := directOrder.push c
  for c in rootEdges.valueDeps do
    match directOrigin[c]? with
    | none =>
        directOrigin := directOrigin.insert c "value"
        directOrder := directOrder.push c
    | some "type" =>
        directOrigin := directOrigin.insert c "type+value"
    | some _ => pure ()

  let mut directDeny : Array (Name × String × String) := #[]
  for c in directOrder do
    let m? ← definingModWithPolicy? env allowLocal c
    if isModDenied denyPats m? && allowMap[c]?.isNone then
      let tag := directOrigin.getD c "direct"
      directDeny := directDeny.push (c, modLabel m?, tag)

  let combinedCone ← runConeBFS env allowLocal cfg.synthInductAux cache denyPats allowMap #[root] none
  let fixedPointOk := combinedCone.processed == combinedCone.enqueued && combinedCone.unexpandedEdges == 0
  let isClean := combinedCone.denyHits.isEmpty && fixedPointOk
  let mfStr := if isClean then "yes" else "no"
  let stStr := if isClean then "PASS" else "FAIL"

  if cfg.summaryOnly then
    IO.println s!"ROOT_RESULT: {dispConst root} [{modLabel rootMod?}] STATUS={stStr} MACHINE_FREE={mfStr} visited={combinedCone.visited} direct_deny={directDeny.size} transitive_deny={combinedCone.denyHits.size} allow_hits={combinedCone.allowHits.size}"
    return (isClean, combinedCone.denyHits, combinedCone.allowHits)

  let typeCone ← runConeBFS env allowLocal cfg.synthInductAux cache denyPats allowMap rootEdges.typeDeps (some root)
  let valueCone ← runConeBFS env allowLocal cfg.synthInductAux cache denyPats allowMap rootEdges.valueDeps (some root)

  IO.println s!"=== ROOT: {dispConst root} ==="
  IO.println s!"DEFINING_MODULE={modLabel rootMod?} KIND={rootEdges.kind}"
  IO.println s!"MACHINE_FREE={mfStr}"
  IO.println s!"STATUS={stStr}"
  IO.println s!"TOTAL_VISITED={combinedCone.visited} ({combinedCone.buckets.fmt})"
  IO.println s!"BFS_FIXED_POINT={fixedPointOk} (processed={combinedCone.processed}, enqueued={combinedCone.enqueued}, max_hops={combinedCone.maxHops}, unexpanded_edges={combinedCone.unexpandedEdges})"
  IO.println s!"DIRECT: checked={directOrder.size}, deny_hits={directDeny.size}"
  for (c, modStr, via) in directDeny do
    let hopStr := if c == root then "hops=0, self" else s!"hops=1, via {via}"
    if c == root then
      IO.println s!"  - [{hopStr}] {dispConst root} [{modStr}]"
    else
      IO.println s!"  - [{hopStr}] {dispConst root} -> {dispConst c} [{modStr}]"

  IO.println s!"TYPE_CONE: visited={typeCone.visited} ({typeCone.buckets.fmt}), deny_hits={typeCone.denyHits.size}"
  printHitList "  " typeCone.parent typeCone.denyHits cfg.maxChainHops cfg.maxHits

  IO.println s!"VALUE_CONE: visited={valueCone.visited} ({valueCone.buckets.fmt}), deny_hits={valueCone.denyHits.size}"
  printHitList "  " valueCone.parent valueCone.denyHits cfg.maxChainHops cfg.maxHits

  IO.println s!"TRANSITIVE_DENY_HITS={combinedCone.denyHits.size}"
  printHitList "  " combinedCone.parent combinedCone.denyHits cfg.maxChainHops cfg.maxHits

  if !combinedCone.allowHits.isEmpty then
    let allowLimit := if cfg.maxHits == 0 || combinedCone.allowHits.size ≤ cfg.maxHits then
        combinedCone.allowHits.size
      else
        cfg.maxHits
    IO.println s!"ALLOW_HITS={combinedCone.allowHits.size}"
    for i in [:allowLimit] do
      let ah := combinedCone.allowHits[i]!
      IO.println s!"  - {formatChainRaw combinedCone.parent ah.constName ah.defMod cfg.maxChainHops} ({ah.reason})"
    if combinedCone.allowHits.size > allowLimit then
      IO.println s!"  ... ({combinedCone.allowHits.size - allowLimit} more allow hits omitted; pass --max-hits 0 for all {combinedCone.allowHits.size})"

  return (isClean, combinedCone.denyHits, combinedCone.allowHits)

end SymbolicSpecIsolation

open SymbolicSpecIsolation Lean in
unsafe def main (args : List String) : IO UInt32 := do
  let cfg0 ← match parseCliArgs {} args with
    | .ok c => pure c
    | .error e =>
        IO.eprintln s!"[symbolic-spec-isolation] error: {e}\n\n{usageText}"
        return 2
  if cfg0.showHelp then
    IO.println usageText
    return 0

  let denyFiles := if cfg0.denyFiles.isEmpty then
      #[System.FilePath.mk "Symbolic/scripts/symbolic_spec_forbidden_modules.txt"]
    else
      cfg0.denyFiles
  let allowFiles := if cfg0.noAllow then
      #[]
    else if cfg0.allowFiles.isEmpty then
      #[System.FilePath.mk "Symbolic/scripts/symbolic_spec_allowed_asmcore_consts.txt"]
    else
      cfg0.allowFiles
  let cfg := { cfg0 with denyFiles, allowFiles }

  if cfg.primaryMod.isNone then
    IO.eprintln s!"[symbolic-spec-isolation] error: missing <Module.Name>\n\n{usageText}"
    return 2
  if cfg.targets.isEmpty && !cfg.allModuleConsts && !cfg.nonInternalModuleConsts && cfg.gkControl.isNone then
    IO.eprintln s!"[symbolic-spec-isolation] error: provide target constants or --all-module-consts / --non-internal-module-consts\n\n{usageText}"
    return 2

  let denyPats ← try
      loadDenyPatternsFromFiles cfg.denyFiles
    catch e =>
      IO.eprintln s!"[symbolic-spec-isolation] error loading deny list: {e}"
      return 2
  let allowMap0 ← if cfg.noAllow then
      pure ({} : Std.HashMap Name String)
    else
      try
        loadAllowMapFromFiles cfg.allowFiles denyPats
      catch e =>
        IO.eprintln s!"[symbolic-spec-isolation] error loading allow list: {e}"
        return 2

  let sysroot ← findSysroot
  initSearchPath sysroot
  enableInitializersExecution

  let some primaryMod := cfg.primaryMod | return 2
  let allMods := (#[primaryMod] ++ cfg.extraImports).toList.eraseDups.toArray
  for m in allMods do
    let existsOlean ← try
        discard <| findOLean m
        pure true
      catch _ =>
        pure false
    unless existsOlean do
      IO.eprintln s!"[symbolic-spec-isolation] error: no compiled .olean found for module '{m}' on LEAN_PATH"
      return 2

  let env0 ← try
      importModules (allMods.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true)
    catch e =>
      IO.eprintln s!"[symbolic-spec-isolation] error importing modules {allMods}: {e}"
      return 2

  try
    validateAllowMapInEnv env0 allowMap0
  catch e =>
    IO.eprintln s!"[symbolic-spec-isolation] error validating allow list against environment: {e}"
    return 2

  let mut resolvedRoots0 : Array Name := #[]
  if cfg.allModuleConsts || cfg.nonInternalModuleConsts then
    let mut modRoots : Array Name := #[]
    for m in allMods do
      if let some idx := env0.header.moduleNames.idxOf? m then
        for c in env0.header.moduleData[idx]!.constNames do
          if cfg.allModuleConsts || !c.isInternal then
            modRoots := modRoots.push c
    resolvedRoots0 := modRoots.qsort (fun a b => a.toString < b.toString)
  for raw in cfg.targets do
    match resolveTargetConst env0 allMods raw with
    | .ok c => resolvedRoots0 := resolvedRoots0.push c
    | .error msg =>
        IO.eprintln s!"[symbolic-spec-isolation] error: {msg}"
        return 2

  let (env, allowMap, resolvedRoots) ← match cfg.gkControl with
    | none => pure (env0, allowMap0, resolvedRoots0)
    | some cid =>
        try
          applyGkControl cid env0 allowMap0 resolvedRoots0
        catch e =>
          IO.eprintln s!"[symbolic-spec-isolation] error applying --gk-control {cid}: {e}"
          return 2

  if resolvedRoots.isEmpty then
    IO.eprintln s!"[symbolic-spec-isolation] error: resolved 0 target constants"
    return 2

  IO.println s!"# symbolic-spec-isolation: modules={allMods.map Name.toString}, roots={resolvedRoots.size}, deny_patterns={denyPats.size}, allow_entries={allowMap.size}, subset_allow={cfg.subsetAllow}, synth_induct_aux={cfg.synthInductAux}"
  let cache ← IO.mkRef ({} : Std.HashMap Name ConstEdges)
  let runAuditAndUnion : IO
      (Bool × Array (Name × Nat) × Nat × Nat × Std.HashMap Name String × Std.HashMap Name (String × String) × ConeResult) := do
    let mut allRootsClean := true
    let mut failingRoots : Array (Name × Nat) := #[]
    let mut nonInternalTotal : Nat := 0
    let mut nonInternalFailing : Nat := 0
    let mut distinctDenied : Std.HashMap Name String := {}
    let mut distinctAllowed : Std.HashMap Name (String × String) := {}
    for r in resolvedRoots do
      let isNonInt := !r.isInternal
      if isNonInt then
        nonInternalTotal := nonInternalTotal + 1
      let (clean, dHits, aHits) ← auditRoot env cache denyPats allowMap cfg r
      if !clean then
        allRootsClean := false
        failingRoots := failingRoots.push (r, dHits.size)
        if isNonInt then
          nonInternalFailing := nonInternalFailing + 1
      for dh in dHits do
        distinctDenied := distinctDenied.insert dh.constName dh.defMod
      for ah in aHits do
        distinctAllowed := distinctAllowed.insert ah.constName (ah.defMod, ah.reason)
    let uc ← runConeBFS env cfg.gkControl.isSome cfg.synthInductAux cache denyPats allowMap resolvedRoots none
    return (allRootsClean, failingRoots, nonInternalTotal, nonInternalFailing, distinctDenied, distinctAllowed, uc)

  let auditResOpt ← try
      some <$> runAuditAndUnion
    catch e =>
      let msg := toString e
      if msg.contains "E3_LOCAL_CONST:" then
        IO.println "=== SUMMARY ==="
        IO.println "SUMMARY_STATUS=FAIL"
        IO.println "SUMMARY_MACHINE_FREE=no"
        IO.println s!"SUMMARY_E3_LOCAL_CONST_FAIL={msg}"
        return 1
      IO.eprintln s!"[symbolic-spec-isolation] error during cone walk: {e}"
      return 2
  let some (allRootsClean, failingRoots, nonInternalTotal, nonInternalFailing, distinctDenied, distinctAllowed, unionCone) := auditResOpt
    | return 2
  let unionFixedPoint := unionCone.processed == unionCone.enqueued && unionCone.unexpandedEdges == 0

  let mut inertViolations : Array Name := #[]
  for c in sortNames unionCone.seenSet do
    if isForbiddenInertConst c then
      inertViolations := inertViolations.push c
  let inertOk := inertViolations.isEmpty

  let mut unreachedAllow : Array (Name × String) := #[]
  for (ac, reason) in allowMap.toArray do
    unless distinctAllowed.contains ac do
      unreachedAllow := unreachedAllow.push (ac, reason)
  let sortedUnreached := unreachedAllow.qsort (fun a b => a.1.toString < b.1.toString)
  let staleFailure := !cfg.subsetAllow && !sortedUnreached.isEmpty
  let overallClean := allRootsClean && unionFixedPoint && inertOk && !staleFailure

  let mut layerParts : List String := []
  for h in [:unionCone.layerCounts.size] do
    layerParts := layerParts ++ [s!"L{h}={unionCone.layerCounts[h]!}"]
  layerParts := layerParts ++ [s!"L{unionCone.layerCounts.size}=0"]
  let layerHistStr := String.intercalate ", " layerParts

  IO.println "=== SUMMARY ==="
  IO.println s!"SUMMARY_STATUS={if overallClean then "PASS" else "FAIL"}"
  IO.println s!"SUMMARY_MACHINE_FREE={if overallClean then "yes" else "no"}"
  IO.println s!"SUMMARY_ROOTS_CHECKED={resolvedRoots.size}"
  IO.println s!"SUMMARY_ROOTS_FAILING={failingRoots.size}"
  if cfg.allModuleConsts || cfg.nonInternalModuleConsts then
    IO.println s!"SUMMARY_NONINTERNAL_ROOTS_CHECKED={nonInternalTotal}"
    IO.println s!"SUMMARY_NONINTERNAL_ROOTS_FAILING={nonInternalFailing}"
  IO.println s!"SUMMARY_UNION_VISITED={unionCone.visited} ({unionCone.buckets.fmt})"
  IO.println s!"SUMMARY_BFS_MAX_HOPS={unionCone.maxHops}"
  IO.println s!"SUMMARY_BFS_LAYERS={layerHistStr}"
  IO.println s!"SUMMARY_BFS_FIXED_POINT={unionFixedPoint} (processed={unionCone.processed}, enqueued={unionCone.enqueued}, frontier_at_termination=0, unexpanded_edges={unionCone.unexpandedEdges})"
  IO.println s!"SUMMARY_INERT_GUARD={if inertOk then "PASS (0 forbidden projections/recursors of ProcessInputs/ProcessInit/Oracle/AuxvConfig/Timespec in closure)" else s!"FAIL ({inertViolations.map dispConst})"}"
  for (fr, cnt) in failingRoots do
    IO.println s!"  - {dispConst fr} (deny_hits={cnt})"
  IO.println s!"SUMMARY_DISTINCT_DENIED={distinctDenied.size}"
  let mut byMod : Std.HashMap String Nat := {}
  for (_, mStr) in distinctDenied.toArray do
    byMod := byMod.insert mStr (byMod.getD mStr 0 + 1)
  let sortedMods := byMod.toArray.qsort (fun a b =>
    a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  if !sortedMods.isEmpty then
    IO.println "SUMMARY_DENIED_BY_MODULE:"
    for (mStr, cnt) in sortedMods do
      IO.println s!"  - {mStr}: {cnt}"
    let sortedConsts := distinctDenied.toArray.qsort (fun a b =>
      a.2 < b.2 || (a.2 == b.2 && a.1.toString < b.1.toString))
    IO.println "SUMMARY_DISTINCT_DENIED_CONSTANTS:"
    for (c, mStr) in sortedConsts do
      IO.println s!"  - {formatChainRaw unionCone.parent c mStr 0}"
  IO.println s!"SUMMARY_ALLOW_ENTRIES={allowMap.size}"
  IO.println s!"SUMMARY_DISTINCT_ALLOWED={distinctAllowed.size}"
  if !distinctAllowed.isEmpty then
    let sortedAllowConsts := distinctAllowed.toArray.qsort (fun a b =>
      a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.1.toString < b.1.toString))
    IO.println "SUMMARY_ALLOWED_PATHS:"
    for (c, (mStr, reason)) in sortedAllowConsts do
      IO.println s!"  - {formatChainRaw unionCone.parent c mStr 0} ({reason})"
  IO.println s!"SUMMARY_UNREACHED_ALLOW={sortedUnreached.size}{if cfg.subsetAllow && !sortedUnreached.isEmpty then " (permitted by --subset-allow)" else ""}"
  for (uc, reason) in sortedUnreached do
    IO.println s!"  - [UNREACHED] {dispConst uc} : {reason}"

  return if overallClean then 0 else 1
