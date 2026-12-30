/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64CtBridge
public import ProofLib.Core.V5.Tier1.Mem2Reg

import ProofLib.Arm64.Sep.Tactics

/-!
# V5 Certified Functional-to-Constant-Time Lifter (`ProofLib.Arm64.V5.CtLift`)

- **Layer / Role**: Untrusted AArch64 ProofLib V5 constant-time metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Upgrades an existing `.erased` ProofLib V5 functional proof (`wpFnTerm .erased`
  or Tier-1 `BufReaches` over `Mem2RegPlan.empty`) directly into `wpTracedFn` and `CtFnSpecAt`
  via a single `by decide` call to `checkV4FnCt`, with **zero body re-proof** and **zero manual
  IR trace delta (`irDelta`) construction**.
- **Exports**:
  1. Decidable SSA taint analyzer & certified checker: `checkV4CtInv`, `inferV4CtInv`,
     `checkV4FnCt`.
  2. Deterministic public-only trace relation: `evalPubOps`, `evalPubTerm`, `V4PubBlockTrace`,
     `V4PubBlockTrace.det`.
  3. Lifter A (general `.erased` `wpFnTerm` → `wpTracedFn` → `CtFnSpecAt`, load-free):
     `wpFnTerm_to_wpTracedFn_ct`, `ctFnSpecAt_of_wpFnTerm_ct`.
  4. Lifter B (Tier-1 `BufReaches` → `wpTracedFn` → `CtFnSpecAt`, full load/store/raw/loop):
     `bufReaches_to_wpTracedFn_ct`, `ctFnSpecAt_of_bufReaches_ct`.
-/

set_option autoImplicit false

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

namespace ProofLib.Arm64.V5

public section

/-! ## 1. Decidable V4 SSA Taint Checker (`checkV4CtInv`, `inferV4CtInv`, `checkV4FnCt`) -/

/-- Query whether SSA variable `v` is public in the reversed taint environment `tenv`. -/
@[inline, expose] def tenvGet (tenv : List Bool) (v : VarId) : Bool :=
  (tenv[v]?).getD false

/-- True iff all variables in `vs` are public in `tenv`. -/
@[inline, expose] def tenvAllPub (tenv : List Bool) (vs : List VarId) : Bool :=
  vs.all (tenvGet tenv)

/-- Lattice ordering on per-block parameter taint masks (`a` is at least as public as `b`). -/
@[expose] def maskLe : List Bool → List Bool → Bool
  | [], [] => true
  | a :: ar, b :: br => (!b || a) && maskLe ar br
  | _, _ => false

/-- Lattice join (greatest lower bound of publicness = pointwise `&&`) on parameter taint masks. -/
@[expose] def maskJoin : List Bool → List Bool → List Bool
  | a :: ar, b :: br => (a && b) :: maskJoin ar br
  | _, _ => []

/-- Abstract transfer for a single V4 IR `Op`. Returns `none` if the op leaks a secret or is
    outside the single-function CT subset (e.g. `.varTime`, calls, syscalls, atomics). -/
@[expose] def checkV4Op (allowLoad : Bool) (tenv : List Bool) (op : Op) : Option (List Bool) :=
  match op with
  | .pure pop args =>
      let allP := tenvAllPub tenv args
      match pop with
      | .bin bop _ =>
          if bop.isDiv then
            if allP then some (true :: tenv) else none
          else
            some (allP :: tenv)
      | _ => some (allP :: tenv)
  | .undef _ => some (false :: tenv)
  | .assert _ => some tenv
  | .load _ addr =>
      if allowLoad && tenvGet tenv addr then some (false :: tenv) else none
  | .store _ addr _ =>
      if tenvGet tenv addr then some tenv else none
  | .isaRaw id args =>
      match arm64V4Arch.rawTable id with
      | none => none
      | some (_eff, timing, retTys) =>
          match timing with
          | .ditSafe => some (List.replicate retTys.length false ++ tenv)
          | .leakInputs =>
              if tenvAllPub tenv args then
                some (List.replicate retTys.length false ++ tenv)
              else none
          | .varTime => none
  | _ => none

/-- Abstract transfer for a list of V4 IR `Op`s. -/
@[expose] def checkV4Ops (allowLoad : Bool) : List Op → List Bool → Option (List Bool)
  | [], tenv => some tenv
  | op :: rest, tenv =>
      match checkV4Op allowLoad tenv op with
      | none => none
      | some tenv' => checkV4Ops allowLoad rest tenv'

/-- Check that edge to `tgt` with argument taint mask `argMask` is covered by `inv[tgt]?`. -/
@[inline, expose] def checkV4Edge (inv : Array (Option (List Bool))) (tgt : BlockId)
    (argMask : List Bool) : Bool :=
  match inv[tgt]? with
  | some (some m) => maskLe argMask m
  | _ => false

/-- Check one reachable block `blkId` under parameter taint mask `pmask`. -/
@[expose] def checkV4Block (allowLoad : Bool) (fn : V4Fn) (inv : Array (Option (List Bool)))
    (blkId : BlockId) (pmask : List Bool) : Bool :=
  match fn.blocks[blkId]? with
  | none => false
  | some blk =>
      decide (blk.params.length = pmask.length) &&
      match checkV4Ops allowLoad blk.ops pmask.reverse with
      | none => false
      | some tenv' =>
          match blk.term with
          | .br tgt args =>
              checkV4Edge inv tgt (args.map (tenvGet tenv'))
          | .condBr cond tBlk tArgs eBlk eArgs =>
              tenvGet tenv' cond &&
              checkV4Edge inv tBlk (tArgs.map (tenvGet tenv')) &&
              checkV4Edge inv eBlk (eArgs.map (tenvGet tenv'))
          | .switch scrut arms defTgt =>
              tenvGet tenv' scrut &&
              arms.all (fun (tgt, args) => checkV4Edge inv tgt (args.map (tenvGet tenv'))) &&
              match defTgt with
              | none => true
              | some (tgt, args) => checkV4Edge inv tgt (args.map (tenvGet tenv'))
          | .ret _ | .unreachable => true
          | .tailCall .. | .tailCallInd .. => false

/-- Tail-recursive checker over blocks `0..k-1`. -/
@[expose] def checkV4BlocksAux (allowLoad : Bool) (fn : V4Fn)
    (inv : Array (Option (List Bool))) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let ok :=
        match inv[k]? with
        | some (some m) => checkV4Block allowLoad fn inv k m
        | _ => true
      ok && checkV4BlocksAux allowLoad fn inv k

/-- Certified O(N) checker verifying that `inv` is an inductive V4 SSA constant-time invariant. -/
@[expose] def checkV4CtInv (allowLoad : Bool) (fn : V4Fn) (entryPub : List Bool)
    (inv : Array (Option (List Bool))) : Bool :=
  decide (inv.size = fn.blocks.length) &&
  decide (fn.entry < fn.blocks.length) &&
  (match inv[fn.entry]? with
   | some (some m0) => maskLe entryPub m0
   | _ => false) &&
  checkV4BlocksAux allowLoad fn inv fn.blocks.length

/-- Push a taint mask `argMask` onto block `tgt` in the Kildall worklist. -/
@[inline, expose] def pushV4Edge (inv : Array (Option (List Bool))) (wl : List BlockId)
    (tgt : BlockId) (argMask : List Bool) : Array (Option (List Bool)) × List BlockId :=
  if h : tgt < inv.size then
    match inv[tgt] with
    | none => (inv.set tgt (some argMask), tgt :: wl)
    | some old =>
        if maskLe argMask old then (inv, wl)
        else (inv.set tgt (some (maskJoin old argMask)), tgt :: wl)
  else (inv, wl)

/-- Bounded Kildall worklist inference for V4 SSA parameter taint masks. -/
@[expose] def inferV4Loop (allowLoad : Bool) (fn : V4Fn) :
    Nat → Array (Option (List Bool)) → List BlockId → Array (Option (List Bool))
  | 0, inv, _ => inv
  | _, inv, [] => inv
  | fuel + 1, inv, bid :: wl =>
      match inv[bid]?, fn.blocks[bid]? with
      | some (some pmask), some blk =>
          match checkV4Ops allowLoad blk.ops pmask.reverse with
          | none => inferV4Loop allowLoad fn fuel inv wl
          | some tenv' =>
              match blk.term with
              | .br tgt args =>
                  let (inv1, wl1) := pushV4Edge inv wl tgt (args.map (tenvGet tenv'))
                  inferV4Loop allowLoad fn fuel inv1 wl1
              | .condBr _ tBlk tArgs eBlk eArgs =>
                  let (inv1, wl1) := pushV4Edge inv wl tBlk (tArgs.map (tenvGet tenv'))
                  let (inv2, wl2) := pushV4Edge inv1 wl1 eBlk (eArgs.map (tenvGet tenv'))
                  inferV4Loop allowLoad fn fuel inv2 wl2
              | .switch _ arms defTgt =>
                  let (inv1, wl1) := arms.foldl
                    (fun (acc : Array (Option (List Bool)) × List BlockId) (tgt, args) =>
                      pushV4Edge acc.1 acc.2 tgt (args.map (tenvGet tenv')))
                    (inv, wl)
                  let (inv2, wl2) := match defTgt with
                    | none => (inv1, wl1)
                    | some (tgt, args) => pushV4Edge inv1 wl1 tgt (args.map (tenvGet tenv'))
                  inferV4Loop allowLoad fn fuel inv2 wl2
              | _ => inferV4Loop allowLoad fn fuel inv wl
      | _, _ => inferV4Loop allowLoad fn fuel inv wl

/-- Untrusted automatic Kildall fixpoint inference computing per-block parameter taint masks. -/
@[expose] def inferV4CtInv (allowLoad : Bool) (fn : V4Fn) (entryPub : List Bool) :
    Array (Option (List Bool)) :=
  let init := Array.replicate fn.blocks.length none
  if h : fn.entry < init.size then
    let totalParams := fn.blocks.foldl (fun acc b => acc + b.params.length + 1) 1
    inferV4Loop allowLoad fn (totalParams * 2 + fn.blocks.length + 4)
      (init.set fn.entry (some entryPub)) [fn.entry]
  else init

/-- One-call decidable constant-time checker for any `V4Fn` (`by decide`).
    Set `allowLoad := true` (default) for Tier-1 `BufReaches` lifting, or `allowLoad := false`
    for direct `.erased` `wpFnTerm` lifting on load-free functions. -/
@[expose] def checkV4FnCt (fn : V4Fn) (entryPub : List Bool) (allowLoad : Bool := true) : Bool :=
  let inv := inferV4CtInv allowLoad fn entryPub
  checkV4CtInv allowLoad fn entryPub inv

theorem checkV4FnCt_sound {fn : V4Fn} {entryPub : List Bool} {allowLoad : Bool}
    (h : checkV4FnCt fn entryPub allowLoad = true) :
    ∃ inv, checkV4CtInv allowLoad fn entryPub inv = true :=
  ⟨inferV4CtInv allowLoad fn entryPub, h⟩

/-! ## 2. Public-Only Value Agreement & Deterministic Public Trace Semantics -/

/-- A concrete value list `vs` agrees with a public-only value list `pvs : List (Option Val)`
    against taint mask `mask : List Bool`: every public slot holds `some v` matching `vs`. -/
def PubAgree : List Bool → List (Option Val) → List Val → Prop
  | [], [], [] => True
  | b :: br, pv :: pvr, v :: vr =>
      (b = true → pv = some v) ∧ PubAgree br pvr vr
  | _, _, _ => False

theorem PubAgree.cons_pub {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    {v : Val} (h : PubAgree tenv penv env) :
    PubAgree (true :: tenv) (some v :: penv) (v :: env) :=
  ⟨fun _ => rfl, h⟩

theorem PubAgree.cons_sec {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    {pv : Option Val} {v : Val} (h : PubAgree tenv penv env) :
    PubAgree (false :: tenv) (pv :: penv) (v :: env) :=
  ⟨(fun hc => by cases hc), h⟩

theorem PubAgree.cons_bool {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    {b : Bool} {pv : Option Val} {v : Val} (hb : b = true → pv = some v)
    (h : PubAgree tenv penv env) :
    PubAgree (b :: tenv) (pv :: penv) (v :: env) :=
  ⟨hb, h⟩

/-- Construct the public projection of concrete arguments `args` under taint mask `mask`. -/
@[expose] def projectPubVals : List Bool → List Val → List (Option Val)
  | b :: br, v :: vr => (if b then some v else none) :: projectPubVals br vr
  | _, _ => []

theorem pubAgree_projectPubVals {mask : List Bool} {vs : List Val} (hlen : mask.length = vs.length) :
    PubAgree mask (projectPubVals mask vs) vs := by
  induction mask generalizing vs with
  | nil => cases vs with | nil => trivial | cons _ _ => simp at hlen
  | cons b br ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vr =>
      simp only [projectPubVals, PubAgree]
      refine ⟨fun hb => by simp [hb], ih (by simp at hlen; exact hlen)⟩

theorem pubAgree_weaken {m₁ m₂ : List Bool} {pvs : List (Option Val)} {vs : List Val}
    (hle : maskLe m₁ m₂ = true) (h : PubAgree m₁ pvs vs) :
    PubAgree m₂ pvs vs := by
  induction m₁ generalizing m₂ pvs vs with
  | nil =>
    cases m₂ with
    | nil => exact h
    | cons _ _ => simp [maskLe] at hle
  | cons a ar ih =>
    cases m₂ with
    | nil => simp [maskLe] at hle
    | cons b br =>
      cases pvs with
      | nil => cases h
      | cons pv pvr =>
        cases vs with
        | nil => cases h
        | cons v vr =>
          simp only [maskLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hle
          refine ⟨fun hb => h.1 (hle.1.resolve_left (by simp [hb])), ih hle.2 h.2⟩

theorem pubAgree_reverse {mask : List Bool} {pvs : List (Option Val)} {vs : List Val}
    (h : PubAgree mask pvs vs) :
    PubAgree mask.reverse pvs.reverse vs.reverse := by
  have happ : ∀ {m1 m2 p1 p2 v1 v2}, PubAgree m1 p1 v1 → PubAgree m2 p2 v2 →
      PubAgree (m1 ++ m2) (p1 ++ p2) (v1 ++ v2) := by
    intro m1; induction m1 with
    | nil =>
      intro m2 p1 p2 v1 v2 h1 h2
      cases p1 with
      | nil => cases v1 with | nil => exact h2 | cons _ _ => cases h1
      | cons _ _ => cases h1
    | cons b br ih =>
      intro m2 p1 p2 v1 v2 h1 h2
      cases p1 with
      | nil => cases h1
      | cons pv pvr =>
        cases v1 with
        | nil => cases h1
        | cons v vr => exact ⟨h1.1, ih h1.2 h2⟩
  induction mask generalizing pvs vs with
  | nil =>
    cases pvs with
    | nil => cases vs with | nil => trivial | cons _ _ => cases h
    | cons _ _ => cases h
  | cons b br ih =>
    cases pvs with
    | nil => cases h
    | cons pv pvr =>
      cases vs with
      | nil => cases h
      | cons v vr =>
        simp only [List.reverse_cons]
        exact happ (ih h.2) ⟨h.1, trivial⟩

theorem pubAgree_get {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    (h : PubAgree tenv penv env) {v : VarId} (hp : tenvGet tenv v = true) :
    (penv[v]?).join = some (envGet env v) := by
  induction tenv generalizing penv env v with
  | nil => simp [tenvGet] at hp
  | cons b br ih =>
    cases penv with
    | nil => cases h
    | cons pv pvr =>
      cases env with
      | nil => cases h
      | cons val vr =>
        cases v with
        | zero =>
          simp only [tenvGet, List.getElem?_cons_zero, Option.getD_some] at hp
          simp only [List.getElem?_cons_zero, Option.join, envGet]
          exact h.1 hp
        | succ k =>
          simp only [tenvGet, List.getElem?_cons_succ] at hp
          simp only [List.getElem?_cons_succ, envGet]
          exact ih h.2 hp

/-- Lookup a public value list from `penv` (returns `none` if any variable is secret/missing). -/
@[expose] def penvGetList (penv : List (Option Val)) (vs : List VarId) : Option (List Val) :=
  vs.mapM (fun v => (penv[v]?).join)

/-- Project a variable list from `penv` preserving secret `none` slots. -/
@[expose] def penvProject (penv : List (Option Val)) (vs : List VarId) : List (Option Val) :=
  vs.map (fun v => (penv[v]?).join)

theorem penvGetList_eq {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    (h : PubAgree tenv penv env) {vs : List VarId} (hp : tenvAllPub tenv vs = true) :
    penvGetList penv vs = some (envGetList env vs) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [tenvAllPub, List.all_cons, Bool.and_eq_true] at hp
    simp only [penvGetList, List.mapM_cons, envGetList, List.map_cons, pubAgree_get h hp.1]
    have hrest := ih hp.2
    simp only [penvGetList] at hrest
    simp [hrest]

theorem pubAgree_project {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    (h : PubAgree tenv penv env) (vs : List VarId) :
    PubAgree (vs.map (tenvGet tenv)) (penvProject penv vs) (envGetList env vs) := by
  induction vs with
  | nil => trivial
  | cons v rest ih =>
    simp only [List.map_cons, penvProject, envGetList, PubAgree]
    exact ⟨fun hp => pubAgree_get h hp, ih⟩

theorem pubAgree_append_sec {tenv : List Bool} {penv : List (Option Val)} {env : List Val}
    (h : PubAgree tenv penv env) (xs : List Val) :
    PubAgree (List.replicate xs.length false ++ tenv)
      (List.replicate xs.length none ++ penv) (xs ++ env) := by
  induction xs with
  | nil => exact h
  | cons _ rest ih => exact PubAgree.cons_sec ih

/-- Pure public-only evaluator for a single V4 IR `Op`, producing the updated public environment
    and exact deterministic hardware/IR effect list (without ever reading memory or secrets). -/
@[expose] def evalPubOp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (penv : List (Option Val)) (op : Op) :
    Option (List (Option Val) × List _root_.Arm64.Effect) :=
  match op with
  | .pure pop args =>
      match penvGetList penv args with
      | some argVals =>
          let v := evalCorePureOp symAddr ab tls pop argVals
          match pop with
          | .bin bop w =>
              if bop.isDiv then
                let a64 := ((argAt argVals 0).asInt w).zeroExtend 64
                let b64 := ((argAt argVals 1).asInt w).zeroExtend 64
                some (some v :: penv, [.divOp (arm64DivWidth w) bop.isSignedDiv a64 b64])
              else
                some (some v :: penv, [])
          | _ => some (some v :: penv, [])
      | none =>
          match pop with
          | .bin bop _ =>
              if bop.isDiv then none else some (none :: penv, [])
          | _ => some (none :: penv, [])
  | .undef _ => some (none :: penv, [])
  | .assert _ => some (penv, [])
  | .load w addr =>
      match (penv[addr]?).join with
      | some av => some (none :: penv, [.memRead av.as64 w.bytes])
      | none => none
  | .store w addr _ =>
      match (penv[addr]?).join with
      | some av => some (penv, [.memWrite av.as64 w.bytes])
      | none => none
  | .isaRaw id args =>
      match arm64V4Arch.rawTable id with
      | none => none
      | some (_eff, timing, retTys) =>
          match timing with
          | .ditSafe => some (List.replicate retTys.length none ++ penv, [])
          | .leakInputs =>
              match penvGetList penv args with
              | some argVals =>
                  some (List.replicate retTys.length none ++ penv,
                    [.nonDit (arm64RawSimdLeakWords id argVals)])
              | none => none
          | .varTime => none
  | _ => none

/-- Pure public-only evaluator for a list of V4 IR `Op`s. -/
@[expose] def evalPubOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List (Option Val) →
    Option (List (Option Val) × List _root_.Arm64.Effect)
  | [], penv => some (penv, [])
  | op :: rest, penv =>
      match evalPubOp symAddr ab tls penv op with
      | none => none
      | some (penv1, eff1) =>
          match evalPubOps symAddr ab tls rest penv1 with
          | none => none
          | some (penv2, eff2) => some (penv2, eff1 ++ eff2)

/-- Result of pure public-only terminator evaluation. -/
inductive PubTermOutcome where
  | ret (effs : List _root_.Arm64.Effect)
  | jump (tgt : BlockId) (pargs : List (Option Val)) (effs : List _root_.Arm64.Effect)

/-- Pure public-only evaluator for a basic-block terminator `t` in block `blkId`. -/
@[expose] def evalPubTerm (blkId : BlockId) (t : Term) (penv : List (Option Val)) :
    Option PubTermOutcome :=
  match t with
  | .br tgt args =>
      some (.jump tgt (penvProject penv args) [])
  | .condBr cond tBlk tArgs eBlk eArgs =>
      match (penv[cond]?).join with
      | none => none
      | some cv =>
          let taken := cv.asBool
          let effs := [.pc (BitVec.ofNat 64 blkId), .pc (if taken then 1#64 else 0#64)]
          if taken then
            some (.jump tBlk (penvProject penv tArgs) effs)
          else
            some (.jump eBlk (penvProject penv eArgs) effs)
  | .switch scrut arms defTgt =>
      match (penv[scrut]?).join with
      | none => none
      | some sv =>
          let idx := sv.asNat
          let effs := [.pc (BitVec.ofNat 64 blkId), .pc (BitVec.ofNat 64 idx)]
          match arms[idx]? with
          | some (tgt, args) => some (.jump tgt (penvProject penv args) effs)
          | none =>
              match defTgt with
              | some (tgt, args) => some (.jump tgt (penvProject penv args) effs)
              | none => none
  | .ret _ => some (.ret [])
  | _ => none

/-- Deterministic big-step public-only IR trace relation for `fn` starting at `(blkId, pargs)`.
    Depends **only** on public values `pargs` (zero dependence on secrets or memory contents). -/
inductive V4PubBlockTrace (fn : V4Fn) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    BlockId → List (Option Val) → List _root_.Arm64.Effect → Prop where
  | ret {blkId : BlockId} {blk : V4Block} {pargs penv' : List (Option Val)}
      {eOps eTerm : List _root_.Arm64.Effect}
      (hBlk : fn.blocks[blkId]? = some blk)
      (hOps : evalPubOps symAddr ab tls blk.ops pargs.reverse = some (penv', eOps))
      (hTerm : evalPubTerm blkId blk.term penv' = some (.ret eTerm)) :
      V4PubBlockTrace fn symAddr ab tls blkId pargs
        ([.pc (BitVec.ofNat 64 blkId)] ++ eOps ++ eTerm)
  | jump {blkId tgt : BlockId} {blk : V4Block} {pargs penv' nextPargs : List (Option Val)}
      {eOps eTerm eRest : List _root_.Arm64.Effect}
      (hBlk : fn.blocks[blkId]? = some blk)
      (hOps : evalPubOps symAddr ab tls blk.ops pargs.reverse = some (penv', eOps))
      (hTerm : evalPubTerm blkId blk.term penv' = some (.jump tgt nextPargs eTerm))
      (hRest : V4PubBlockTrace fn symAddr ab tls tgt nextPargs eRest) :
      V4PubBlockTrace fn symAddr ab tls blkId pargs
        ([.pc (BitVec.ofNat 64 blkId)] ++ eOps ++ eTerm ++ eRest)

/-- Determinism of `V4PubBlockTrace`: for fixed public inputs `pargs`, the IR trace is unique. -/
theorem V4PubBlockTrace.det {fn : V4Fn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {blkId : BlockId} {pargs : List (Option Val)} {d₁ d₂ : List _root_.Arm64.Effect}
    (h1 : V4PubBlockTrace fn symAddr ab tls blkId pargs d₁)
    (h2 : V4PubBlockTrace fn symAddr ab tls blkId pargs d₂) :
    d₁ = d₂ := by
  induction h1 generalizing d₂ with
  | ret hBlk₁ hOps₁ hTerm₁ =>
    cases h2 with
    | ret hBlk₂ hOps₂ hTerm₂ =>
      rw [hBlk₁] at hBlk₂; injection hBlk₂ with hB; subst hB
      rw [hOps₁] at hOps₂; injection hOps₂ with hO; injection hO with hP hE; subst hP hE
      rw [hTerm₁] at hTerm₂; injection hTerm₂ with hT; injection hT with hET; subst hET
      rfl
    | jump hBlk₂ hOps₂ hTerm₂ _ =>
      rw [hBlk₁] at hBlk₂; injection hBlk₂ with hB; subst hB
      rw [hOps₁] at hOps₂; injection hOps₂ with hO; injection hO with hP _; subst hP
      rw [hTerm₁] at hTerm₂; cases hTerm₂
  | jump hBlk₁ hOps₁ hTerm₁ _ ih =>
    cases h2 with
    | ret hBlk₂ hOps₂ hTerm₂ =>
      rw [hBlk₁] at hBlk₂; injection hBlk₂ with hB; subst hB
      rw [hOps₁] at hOps₂; injection hOps₂ with hO; injection hO with hP _; subst hP
      rw [hTerm₁] at hTerm₂; cases hTerm₂
    | jump hBlk₂ hOps₂ hTerm₂ hRest₂ =>
      rw [hBlk₁] at hBlk₂; injection hBlk₂ with hB; subst hB
      rw [hOps₁] at hOps₂; injection hOps₂ with hO; injection hO with hP hE; subst hP hE
      rw [hTerm₁] at hTerm₂; injection hTerm₂ with hT; injection hT with hTgt hNP hET
      subst hTgt hNP hET
      rw [ih hRest₂]

open Classical in
/-- Canonical public IR trace function chosen from `V4PubBlockTrace` (purely a function of public
    inputs `pargs`; equals any `delta` satisfying `V4PubBlockTrace` by `V4PubBlockTrace.det`). -/
noncomputable def canonicalV4IrDelta (fn : V4Fn) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (pargs : List (Option Val)) :
    List _root_.Arm64.Effect :=
  if h : ∃ d, V4PubBlockTrace fn symAddr ab tls fn.entry pargs d then Classical.choose h else []

theorem canonicalV4IrDelta_eq {fn : V4Fn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {pargs : List (Option Val)}
    {d : List _root_.Arm64.Effect}
    (h : V4PubBlockTrace fn symAddr ab tls fn.entry pargs d) :
    d = canonicalV4IrDelta fn symAddr ab tls pargs := by
  classical
  unfold canonicalV4IrDelta
  have hex : ∃ d', V4PubBlockTrace fn symAddr ab tls fn.entry pargs d' := ⟨d, h⟩
  simp only [hex, ↓reduceDIte]
  exact V4PubBlockTrace.det h (Classical.choose_spec hex)

/-! ## 3. Shared Invariant Extraction & Resource Helpers -/

private theorem checkV4BlocksAux_sound {allowLoad : Bool} {fn : V4Fn}
    {inv : Array (Option (List Bool))} :
    ∀ {k i : Nat} {m : List Bool},
      checkV4BlocksAux allowLoad fn inv k = true → i < k → inv[i]? = some (some m) →
      checkV4Block allowLoad fn inv i m = true
  | 0, _, _, _, hi, _ => by omega
  | k + 1, i, m, hchk, hi, hinv => by
    simp only [checkV4BlocksAux, Bool.and_eq_true] at hchk
    by_cases heq : i = k
    · subst heq; rw [hinv] at hchk; exact hchk.1
    · exact checkV4BlocksAux_sound hchk.2 (by omega) hinv

private theorem checkV4CtInv_spec {allowLoad : Bool} {fn : V4Fn} {entryPub : List Bool}
    {inv : Array (Option (List Bool))}
    (h : checkV4CtInv allowLoad fn entryPub inv = true) :
    inv.size = fn.blocks.length ∧
    fn.entry < fn.blocks.length ∧
    (∃ m0, inv[fn.entry]? = some (some m0) ∧ maskLe entryPub m0 = true) ∧
    (∀ i m, i < fn.blocks.length → inv[i]? = some (some m) →
      checkV4Block allowLoad fn inv i m = true) := by
  simp only [checkV4CtInv, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hsz, hentry⟩, h0⟩, hblks⟩
  refine ⟨hsz, hentry, ?_, fun i m hi hm => checkV4BlocksAux_sound hblks hi hm⟩
  cases he : inv[fn.entry]? with
  | none => rw [he] at h0; cases h0
  | some opt0 =>
    cases opt0 with
    | none => rw [he] at h0; cases h0
    | some m0 => rw [he] at h0; exact ⟨m0, rfl, h0⟩

private theorem checkV4Edge_spec {inv : Array (Option (List Bool))} {tgt : BlockId}
    {argMask : List Bool} (h : checkV4Edge inv tgt argMask = true) :
    ∃ mTgt, tgt < inv.size ∧ inv[tgt]? = some (some mTgt) ∧ maskLe argMask mTgt = true := by
  simp only [checkV4Edge] at h
  cases ht : inv[tgt]? with
  | none => rw [ht] at h; cases h
  | some opt =>
    cases opt with
    | none => rw [ht] at h; cases h
    | some mTgt =>
      rw [ht] at h
      have hlt : tgt < inv.size := by
        cases Nat.lt_or_ge tgt inv.size with
        | inl hlt => exact hlt
        | inr hge =>
          have hnone : inv[tgt]? = none := Array.getElem?_eq_none_iff.mpr hge
          rw [hnone] at ht; cases ht
      exact ⟨mTgt, hlt, rfl, h⟩

private abbrev ctRes : SepProp := ctUnboundedCtx ∗ ditOwn .discarded true

private theorem ctRes_mint (ev : LeakEvent) (hCt : ev.preservesCT) :
    ctRes ⊢ (arm64TracedArch.leakRes ev ∗ ctRes) := by
  have h := arm64EmitLeak_traced_unbounded_mint ev hCt
  dsimp only [ctRes, arm64TracedArch]
  exact Entails.trans h (by sep_perm)

private theorem ctRes_effStep {ev : LeakEvent} {effs : List _root_.Arm64.Effect}
    (hCt : ev.preservesCT) (hProj : arm64TracedArch.leakToEffects? ev = some effs)
    {tr : List _root_.Arm64.Effect} {P : SepProp} {K : List _root_.Arm64.Effect → SepProp}
    (hK : (ctRes ∗ P) ⊢ K (tr ++ effs)) :
    (ctRes ∗ P) ⊢ effStep arm64TracedArch ev tr K := by
  unfold effStep
  rw [hProj]
  refine Entails.trans (sepConj_mono (ctRes_mint ev hCt) (Entails.refl P)) ?_
  refine Entails.trans (by sep_perm :
    ((arm64TracedArch.leakRes ev ∗ ctRes) ∗ P) ⊢ (arm64TracedArch.leakRes ev ∗ (ctRes ∗ P))) ?_
  exact sepConj_mono (Entails.refl _) hK

private theorem sepImp_elim_pure' {φ : Prop} {P : SepProp} (h : φ) :
    (⌜φ⌝ -∗ P) ⊢ P :=
  Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono (Entails.refl _) (pure_intro h)) (sepImp_elim (Entails.refl _)))

private theorem wpTracedBlock_mono_post
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post1 post2 tailPost1 tailPost2 : List Val → List _root_.Arm64.Effect → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {blkId : BlockId} {args : List Val} {tr : List _root_.Arm64.Effect}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hPost : ∀ vs tr', post1 vs tr' ⊢ post2 vs tr')
    (hTail : ∀ vs tr', tailPost1 vs tr' ⊢ tailPost2 vs tr') :
    wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post1 tailPost1 onExit blkId args tr ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post2 tailPost2 onExit blkId args tr :=
  wpTracedBlock_mono (T := arm64TracedArch) hCallMono hCallMono (fun _ _ h => h) hPost hTail blkId args tr

private theorem list_append4_assoc {α : Type} (a b c d e : List α) :
    (((a ++ b) ++ c) ++ d) ++ e = a ++ (((b ++ c) ++ d) ++ e) := by
  simp only [List.append_assoc]

private def pureOpIsDiv : CorePureOp → Bool
  | .bin bop _ => bop.isDiv
  | _ => false

private theorem checkV4Op_pure_nonDiv {allowLoad : Bool} {tenv : List Bool}
    {pop : CorePureOp} {args : List VarId} (h : pureOpIsDiv pop = false) :
    checkV4Op allowLoad tenv (.pure pop args) = some (tenvAllPub tenv args :: tenv) := by
  cases pop with
  | bin bop w =>
    simp only [pureOpIsDiv] at h
    simp only [checkV4Op, h, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

private theorem wpTracedOp_pure_nonDiv {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pop : CorePureOp} {args : List VarId} {env : List Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp}
    (h : pureOpIsDiv pop = false) :
    wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.pure pop args) env tr k =
      k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop
        (envGetList env args) :: env) tr := by
  cases pop with
  | bin bop w =>
    simp only [pureOpIsDiv] at h
    simp only [wpTracedOp, arm64TracedArch_arch, h, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

private theorem evalPubOp_pure_nonDiv_some (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (penv : List (Option Val)) {pop : CorePureOp} {args : List VarId}
    {avs : List Val} (h : pureOpIsDiv pop = false) (hget : penvGetList penv args = some avs) :
    evalPubOp symAddr ab tls penv (.pure pop args) =
      some (some (evalCorePureOp symAddr ab tls pop avs) :: penv, []) := by
  cases pop with
  | bin bop w =>
    simp only [pureOpIsDiv] at h
    simp only [evalPubOp, hget, h, Bool.false_eq_true, ↓reduceIte]
  | _ => simp only [evalPubOp, hget]

private theorem evalPubOp_pure_nonDiv_none (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (penv : List (Option Val)) {pop : CorePureOp} {args : List VarId}
    (h : pureOpIsDiv pop = false) (hget : penvGetList penv args = none) :
    evalPubOp symAddr ab tls penv (.pure pop args) = some (none :: penv, []) := by
  cases pop with
  | bin bop w =>
    simp only [pureOpIsDiv] at h
    simp only [evalPubOp, hget, h, Bool.false_eq_true, ↓reduceIte]
  | _ => simp only [evalPubOp, hget]

private theorem arm64V4Arch_emitLeak_erased (ev : LeakEvent) :
    arm64V4Arch.emitLeak .erased ev = AtomSep.emp := rfl

/-! ## 4. Lifter A: Load-Free `.erased` `wpFnTerm` → `wpTracedFn` → `CtFnSpecAt` -/

private theorem liftOp_erased_noLoad
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {op : Op} {tenv tenv' : List Bool} {penv : List (Option Val)} {env : List Val}
    {tr : List _root_.Arm64.Effect}
    {kE : List Val → SepProp} {kT : List Val → List _root_.Arm64.Effect → SepProp}
    (hChk : checkV4Op false tenv op = some tenv')
    (hAgree : PubAgree tenv penv env)
    (hCont : ∀ penv' effs,
      evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv op = some (penv', effs) →
      ∀ env', PubAgree tenv' penv' env' →
        (ctRes ∗ kE env') ⊢ kT env' (tr ++ effs)) :
    (ctRes ∗ wpOp arm64V4Arch .erased envCtx cfg ab onExit op env kE) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit op env tr kT := by
  cases op with
  | pure pop args =>
    simp only [checkV4Op] at hChk
    cases hpop : pop with
    | bin bop w =>
      rw [hpop] at hChk
      by_cases hdiv : bop.isDiv = true
      · simp only [hdiv, ↓reduceIte] at hChk
        cases hall : tenvAllPub tenv args with
        | false => simp [hall] at hChk
        | true =>
          simp only [hall, ↓reduceIte, Option.some.injEq] at hChk; subst hChk
          have hget := penvGetList_eq hAgree hall
          simp only [wpOp, wpTracedOp, arm64TracedArch_arch, hdiv, ↓reduceIte,
            arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj, emp_sepConj]
          refine ctRes_effStep rfl rfl ?_
          have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
              (.pure (.bin bop w) args) =
              some (some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.bin bop w) (envGetList env args)) :: penv,
                [.divOp (arm64DivWidth w) bop.isSignedDiv
                  (((argAt (envGetList env args) 0).asInt w).zeroExtend 64)
                  (((argAt (envGetList env args) 1).asInt w).zeroExtend 64)]) := by
            simp [evalPubOp, hget, hdiv]
          rw [← hpop] at heval
          simpa only [hpop] using hCont _ _ heval _ (PubAgree.cons_pub hAgree)
      · have hdivF : bop.isDiv = false := by cases hb : bop.isDiv <;> simp_all
        simp only [hdivF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hChk; subst hChk
        simp only [wpOp, wpTracedOp, arm64TracedArch_arch, hdivF, Bool.false_eq_true, ↓reduceIte]
        cases hget : penvGetList penv args with
        | some avs =>
          have hAll : tenvAllPub tenv args = true → avs = envGetList env args := fun hall => by
            rw [penvGetList_eq hAgree hall] at hget; exact Option.some.inj hget.symm
          have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
              (.pure (.bin bop w) args) =
              some (some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.bin bop w) avs) :: penv, []) := by
            simp [evalPubOp, hget, hdivF]
          have hAg' : PubAgree (tenvAllPub tenv args :: tenv)
              (some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.bin bop w) avs) :: penv)
              (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.bin bop w) (envGetList env args) :: env) :=
            PubAgree.cons_bool (fun hall => by rw [hAll hall]) hAgree
          rw [← hpop] at heval hAg'
          simpa [List.append_nil, hpop] using hCont _ _ heval _ hAg'
        | none =>
          have hNotAll : tenvAllPub tenv args = false := by
            cases hall : tenvAllPub tenv args with
            | false => rfl
            | true => rw [penvGetList_eq hAgree hall] at hget; cases hget
          have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
              (.pure (.bin bop w) args) = some (none :: penv, []) := by
            simp [evalPubOp, hget, hdivF]
          have hAg' : PubAgree (tenvAllPub tenv args :: tenv) (none :: penv)
              (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.bin bop w) (envGetList env args) :: env) :=
            PubAgree.cons_bool (fun hc => by rw [hNotAll] at hc; cases hc) hAgree
          rw [← hpop] at heval hAg'
          simpa [List.append_nil, hpop] using hCont _ _ heval _ hAg'
    | _ =>
      rw [hpop] at hChk
      simp only [Option.some.injEq] at hChk; subst hChk
      simp only [wpOp, wpTracedOp, arm64TracedArch_arch]
      cases hget : penvGetList penv args with
      | some avs =>
        have hAll : tenvAllPub tenv args = true → avs = envGetList env args := fun hall => by
          rw [penvGetList_eq hAgree hall] at hget; exact Option.some.inj hget.symm
        have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
            (.pure pop args) =
            some (some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              pop avs) :: penv, []) := by
          simp [evalPubOp, hget, hpop]
        have hAg' : PubAgree (tenvAllPub tenv args :: tenv)
            (some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              pop avs) :: penv)
            (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              pop (envGetList env args) :: env) :=
          PubAgree.cons_bool (fun hall => by rw [hAll hall]) hAgree
        rw [← hpop]; simpa [List.append_nil] using hCont _ _ heval _ hAg'
      | none =>
        have hNotAll : tenvAllPub tenv args = false := by
          cases hall : tenvAllPub tenv args with
          | false => rfl
          | true => rw [penvGetList_eq hAgree hall] at hget; cases hget
        have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
            (.pure pop args) = some (none :: penv, []) := by
          simp [evalPubOp, hget, hpop]
        have hAg' : PubAgree (tenvAllPub tenv args :: tenv) (none :: penv)
            (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              pop (envGetList env args) :: env) :=
          PubAgree.cons_bool (fun hc => by rw [hNotAll] at hc; cases hc) hAgree
        rw [← hpop]; simpa [List.append_nil] using hCont _ _ heval _ hAg'
  | undef ty =>
    simp only [checkV4Op, Option.some.injEq] at hChk; subst hChk
    simp only [wpOp, wpTracedOp, arm64V4Arch_logic_sepForallT,
      arm64V4Arch_logic_sepImp, arm64V4Arch_logic_pure]
    refine sepForall_intro fun v => ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepForall_elim _ v)) ?_
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm :
      ((ctRes ∗ (⌜v.ty = ty⌝ -∗ kE (v :: env))) ∗ ⌜v.ty = ty⌝) ⊢
      (ctRes ∗ ((⌜v.ty = ty⌝ -∗ kE (v :: env)) ∗ ⌜v.ty = ty⌝))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepImp_elim (Entails.refl _))) ?_
    simpa [List.append_nil] using hCont (none :: penv) [] rfl (v :: env) (PubAgree.cons_sec hAgree)
  | assert cond =>
    simp only [checkV4Op, Option.some.injEq] at hChk; subst hChk
    simp only [wpOp, wpTracedOp, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_pure]
    refine Entails.trans (by sep_perm :
      (ctRes ∗ (⌜(envGet env cond).asBool = true⌝ ∗ kE env)) ⊢
      (⌜(envGet env cond).asBool = true⌝ ∗ (ctRes ∗ kE env))) ?_
    refine pure_sepConj_elim_left fun hc => pure_sepConj_intro_left hc ?_
    simpa [List.append_nil] using hCont penv [] rfl env hAgree
  | store w addr val =>
    simp only [checkV4Op] at hChk
    cases haddr : tenvGet tenv addr with
    | false => simp [haddr] at hChk
    | true =>
      simp only [haddr, ↓reduceIte, Option.some.injEq] at hChk; subst hChk
      have hget := pubAgree_get hAgree haddr
      have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
          (.store w addr val) = some (penv, [.memWrite (envGet env addr).as64 w.bytes]) := by
        simp [evalPubOp, hget]
      simp only [wpOp, wpTracedOp, arm64TracedArch_arch, arm64V4Arch_emitLeak_erased,
        arm64V4Arch_logic_sepConj, arm64V4Arch_logic_bupd, arm64V4Arch_logic_sepImp,
        arm64V4Arch_logic_ptsTo, emp_sepConj]
      refine ctRes_effStep rfl rfl ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
      refine Entails.trans (by sep_perm :
        (ctRes ∗ (wpWritable arm64V4Arch.logic (envGet env addr).as64 w.bytes ∗
          (ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val)) -∗ kE env))) ⊢
        (wpWritable arm64V4Arch.logic (envGet env addr).as64 w.bytes ∗
          (ctRes ∗ (ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val)) -∗ kE env)))) ?_
      refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
      refine Entails.trans (by sep_perm :
        ((ctRes ∗ (ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val)) -∗ kE env)) ∗
          ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))) ⊢
        (ctRes ∗ ((ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val)) -∗ kE env) ∗
          ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))))) ?_
      exact Entails.trans (sepConj_mono (Entails.refl _) (sepImp_elim (Entails.refl _)))
        (hCont penv _ heval env hAgree)
  | isaRaw id args =>
    simp only [checkV4Op] at hChk
    cases htab : arm64V4Arch.rawTable id with
    | none => simp [htab] at hChk
    | some spec =>
      rcases spec with ⟨eff, timing, retTys⟩
      rw [htab] at hChk
      cases timing with
      | ditSafe =>
        simp only [Option.some.injEq] at hChk; subst hChk
        simp only [wpOp, wpTracedOp, arm64TracedArch_arch, htab, arm64V4Arch_logic_sepConj,
          arm64V4Arch_logic_emp, arm64V4Arch_logic_sepForallT, arm64V4Arch_logic_sepImp,
          arm64V4Arch_logic_pure, emp_sepConj]
        refine sepForall_intro fun outs => ?_
        refine Entails.trans (sepConj_mono (Entails.refl _) (sepForall_elim _ outs)) ?_
        refine sepImp_intro ?_
        refine Entails.trans (by sep_perm :
          ((ctRes ∗ (⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ -∗
            kE (outs.reverse ++ env))) ∗
            ⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝) ⊢
          (⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ ∗
            (ctRes ∗ (⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ -∗
              kE (outs.reverse ++ env))))) ?_
        refine pure_sepConj_elim_left fun hrel => ?_
        refine Entails.trans (sepConj_mono (Entails.refl _) (sepImp_elim_pure' hrel)) ?_
        have hlenRev : outs.reverse.length = retTys.length := by simp [hrel.2]
        have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
            (.isaRaw id args) = some (List.replicate retTys.length none ++ penv, []) := by
          simp [evalPubOp, htab]
        have hAg' := pubAgree_append_sec hAgree outs.reverse
        rw [hlenRev] at hAg'
        simpa [List.append_nil] using hCont _ _ heval _ hAg'
      | leakInputs =>
        cases hall : tenvAllPub tenv args with
        | false => simp [hall] at hChk
        | true =>
          simp only [hall, ↓reduceIte, Option.some.injEq] at hChk; subst hChk
          have hget := penvGetList_eq hAgree hall
          simp only [wpOp, wpTracedOp, arm64TracedArch_arch, htab, arm64V4Arch_emitLeak_erased,
            arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepForallT,
            arm64V4Arch_logic_sepImp, arm64V4Arch_logic_pure, emp_sepConj]
          refine ctRes_effStep rfl rfl ?_
          refine sepForall_intro fun outs => ?_
          refine Entails.trans (sepConj_mono (Entails.refl _) (sepForall_elim _ outs)) ?_
          refine sepImp_intro ?_
          refine Entails.trans (by sep_perm :
            ((ctRes ∗ (⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ -∗
              kE (outs.reverse ++ env))) ∗
              ⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝) ⊢
            (⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ ∗
              (ctRes ∗ (⌜arm64V4Arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ -∗
                kE (outs.reverse ++ env))))) ?_
          refine pure_sepConj_elim_left fun hrel => ?_
          refine Entails.trans (sepConj_mono (Entails.refl _) (sepImp_elim_pure' hrel)) ?_
          have hlenRev : outs.reverse.length = retTys.length := by simp [hrel.2]
          have heval : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
              (.isaRaw id args) = some (List.replicate retTys.length none ++ penv,
                [.nonDit (arm64RawSimdLeakWords id (envGetList env args))]) := by
            simp [evalPubOp, htab, hget]
          have hAg' := pubAgree_append_sec hAgree outs.reverse
          rw [hlenRev] at hAg'
          exact hCont _ _ heval _ hAg'
      | varTime => simp at hChk
  | _ => simp [checkV4Op] at hChk

private theorem liftOps_erased_noLoad
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop} :
    ∀ {ops : List Op} {tenv tenv' : List Bool} {penv : List (Option Val)} {env : List Val}
      {tr : List _root_.Arm64.Effect}
      {kE : List Val → SepProp} {kT : List Val → List _root_.Arm64.Effect → SepProp},
      checkV4Ops false ops tenv = some tenv' →
      PubAgree tenv penv env →
      (∀ penv' effs,
        evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) ops penv = some (penv', effs) →
        ∀ env', PubAgree tenv' penv' env' →
          (ctRes ∗ kE env') ⊢ kT env' (tr ++ effs)) →
      (ctRes ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env kE) ⊢
        wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit ops env tr kT
  | [], _, _, penv, env, tr, _, _, hChk, hAgree, hCont => by
    simp only [checkV4Ops, Option.some.injEq] at hChk; subst hChk
    simpa [wpOps, wpTracedOps, List.append_nil] using hCont penv [] rfl env hAgree
  | op :: rest, tenv, tenv', penv, env, tr, kE, kT, hChk, hAgree, hCont => by
    simp only [checkV4Ops] at hChk
    cases hop : checkV4Op false tenv op with
    | none => rw [hop] at hChk; cases hChk
    | some tenv1 =>
      rw [hop] at hChk
      simp only [wpOps, wpTracedOps]
      refine liftOp_erased_noLoad hop hAgree fun penv1 eff1 hev1 env1 hAg1 => ?_
      refine liftOps_erased_noLoad hChk hAg1 fun penv2 eff2 hev2 env2 hAg2 => ?_
      have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          (op :: rest) penv = some (penv2, eff1 ++ eff2) := by
        simp [evalPubOps, hev1, hev2]
      simpa [List.append_assoc] using hCont penv2 (eff1 ++ eff2) hevAll env2 hAg2

/-- Lifter A (core): upgrades any load-free `.erased` `wpFnTerm` proof + `checkV4FnCt fn entryPub false = true`
    directly into `wpTracedFn` pinned to `canonicalV4IrDelta` (purely a function of public arguments). -/
theorem wpFnTerm_to_wpTracedFn_ct
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {entryPub : List Bool} {args : List Val}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hChk : checkV4FnCt fn entryPub false = true)
    (hLen : entryPub.length = args.length) :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit args) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab
        (fun rets delta => ⌜delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab
            (arm64V4Arch.tlsBase cfg) (projectPubVals entryPub args)⌝ ∗ post rets)
        (fun rets delta => ⌜delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab
            (arm64V4Arch.tlsBase cfg) (projectPubVals entryPub args)⌝ ∗ tailPost rets)
        onExit args [] := by
  obtain ⟨inv, hInvOk⟩ := checkV4FnCt_sound hChk
  obtain ⟨hSz, hEntLt, ⟨m0, hInv0, hLe0⟩, hBlocks⟩ := checkV4CtInv_spec hInvOk
  let symAddr := arm64V4Arch.symAddr envCtx
  let tls := arm64V4Arch.tlsBase cfg
  let Φ : BlockId → List Val → SepProp := fun b vs =>
    ∀ₛ m : List Bool, ∀ₛ pvs : List (Option Val), ∀ₛ tr : List _root_.Arm64.Effect,
      ⌜b < fn.blocks.length ∧ inv[b]? = some (some m) ∧ PubAgree m pvs vs⌝ -∗
      ctRes -∗
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab
        (fun rets tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ post rets)
        (fun rets tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ tailPost rets)
        onExit b vs tr
  have hStep : ∀ b vs,
      (wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit Φ b vs) ⊢ Φ b vs := by
    intro b vs
    refine sepForall_intro fun m => sepForall_intro fun pvs => sepForall_intro fun tr => ?_
    refine sepImp_intro (Entails.trans (by rw [sepConj_comm]; exact Entails.refl _)
      (pure_sepConj_elim_left fun hcond => ?_))
    rcases hcond with ⟨hbLt, hInvB, hAg⟩
    refine sepImp_intro (Entails.trans (by rw [sepConj_comm]; exact Entails.refl _) ?_)
    have hBlkChk := hBlocks b m hbLt hInvB
    simp only [checkV4Block] at hBlkChk
    cases hBlk : fn.blocks[b]? with
    | none => rw [hBlk] at hBlkChk; cases hBlkChk
    | some blk =>
      rw [hBlk] at hBlkChk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBlkChk
      obtain ⟨_, hOpsChk⟩ := hBlkChk
      cases hOps : checkV4Ops false blk.ops m.reverse with
      | none => rw [hOps] at hOpsChk; cases hOpsChk
      | some tenv' =>
        rw [hOps] at hOpsChk
        dsimp only at hOpsChk
        refine Entails.trans ?_ (wpTracedBlock_unfold (T := arm64TracedArch) hCallMono b vs tr)
        simp only [wpBlockStep, wpTracedBlockStep, arm64TracedArch_arch, hBlk,
          arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj, emp_sepConj]
        refine ctRes_effStep rfl rfl ?_
        refine liftOps_erased_noLoad hOps (pubAgree_reverse hAg) fun penv' eOps hevOps env' hAg' => ?_
        -- Discharge terminator
        have hJumpStep : ∀ (tgt : BlockId) (tArgs : List VarId) (eTerm : List _root_.Arm64.Effect),
            checkV4Edge inv tgt (tArgs.map (tenvGet tenv')) = true →
            evalPubTerm b blk.term penv' = some (.jump tgt (penvProject penv' tArgs) eTerm) →
            (ctRes ∗ Φ tgt (envGetList env' tArgs)) ⊢
              wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab
                (fun rets tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ post rets)
                (fun rets tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ tailPost rets)
                onExit tgt (envGetList env' tArgs) (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm) := by
          intro tgt tArgs eTerm hedge hterm
          obtain ⟨mTgt, hTgtLt, hInvTgt, hLeTgt⟩ := checkV4Edge_spec hedge
          have hTgtLt' : tgt < fn.blocks.length := hSz ▸ hTgtLt
          have hAgTgt : PubAgree mTgt (penvProject penv' tArgs) (envGetList env' tArgs) :=
            pubAgree_weaken hLeTgt (pubAgree_project hAg' tArgs)
          have hSpec : (ctRes ∗ Φ tgt (envGetList env' tArgs)) ⊢
              wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab
                (fun rets tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls tgt (penvProject penv' tArgs) d ∧
                  tr' = (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm) ++ d⌝ ∗ post rets)
                (fun rets tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls tgt (penvProject penv' tArgs) d ∧
                  tr' = (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm) ++ d⌝ ∗ tailPost rets)
                onExit tgt (envGetList env' tArgs) (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm) := by
            refine Entails.trans (sepConj_mono (Entails.refl _)
              (Entails.trans (sepForall_elim _ mTgt)
                (Entails.trans (sepForall_elim _ (penvProject penv' tArgs))
                  (sepForall_elim _ (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm))))) ?_
            refine Entails.trans (sepConj_mono (Entails.refl _)
              (sepImp_elim_pure' ⟨hTgtLt', hInvTgt, hAgTgt⟩)) ?_
            rw [sepConj_comm]
            exact sepImp_elim (Entails.refl _)
          refine Entails.trans hSpec (wpTracedBlock_mono_post hCallMono ?_ ?_)
          · intro rets tr'
            refine sepExists_elim fun dRest => pure_sepConj_elim_left fun hcond => ?_
            rcases hcond with ⟨hRest, hTr⟩
            have hTr' : tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) :=
              hTr.trans (list_append4_assoc tr [.pc (BitVec.ofNat 64 b)] eOps eTerm dRest)
            refine Entails.trans (pure_sepConj_intro_left
              (⟨V4PubBlockTrace.jump hBlk hevOps hterm hRest, hTr'⟩ :
                V4PubBlockTrace fn symAddr ab tls b pvs ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) ∧
                  tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
              (Entails.refl _))
              (sepExists_intro (fun d => ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ post rets)
                ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
          · intro rets tr'
            refine sepExists_elim fun dRest => pure_sepConj_elim_left fun hcond => ?_
            rcases hcond with ⟨hRest, hTr⟩
            have hTr' : tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) :=
              hTr.trans (list_append4_assoc tr [.pc (BitVec.ofNat 64 b)] eOps eTerm dRest)
            refine Entails.trans (pure_sepConj_intro_left
              (⟨V4PubBlockTrace.jump hBlk hevOps hterm hRest, hTr'⟩ :
                V4PubBlockTrace fn symAddr ab tls b pvs ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) ∧
                  tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
              (Entails.refl _))
              (sepExists_intro (fun d => ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ tailPost rets)
                ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
        cases hterm : blk.term with
        | br tgt tArgs =>
          rw [hterm] at hOpsChk; dsimp only at hOpsChk
          simp only [wpTerm, wpTracedTerm]
          have hpt : evalPubTerm b blk.term penv' = some (.jump tgt (penvProject penv' tArgs) []) := by
            simp only [evalPubTerm, hterm]
          have hRes := hJumpStep tgt tArgs [] hOpsChk hpt
          have hNil : (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ []) =
              ((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) := List.append_nil _
          exact hNil ▸ hRes
        | condBr cond tBlk tArgs eBlk eArgs =>
          rw [hterm] at hOpsChk
          simp only [Bool.and_eq_true] at hOpsChk
          obtain ⟨⟨hCondPub, hEdgeT⟩, hEdgeE⟩ := hOpsChk
          have hCondGet := pubAgree_get hAg' hCondPub
          simp only [wpTerm, wpTracedTerm, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj,
            emp_sepConj]
          refine ctRes_effStep rfl rfl ?_
          cases htaken : (envGet env' cond).asBool with
          | true =>
            simp only [↓reduceIte]
            have hpt : evalPubTerm b blk.term penv' =
                some (.jump tBlk (penvProject penv' tArgs)
                  [.pc (BitVec.ofNat 64 b), .pc 1#64]) := by
              simp only [evalPubTerm, hterm, hCondGet, htaken, ↓reduceIte]
            exact hJumpStep tBlk tArgs _ hEdgeT hpt
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hpt : evalPubTerm b blk.term penv' =
                some (.jump eBlk (penvProject penv' eArgs)
                  [.pc (BitVec.ofNat 64 b), .pc 0#64]) := by
              simp only [evalPubTerm, hterm, hCondGet, htaken, Bool.false_eq_true, ↓reduceIte]
            exact hJumpStep eBlk eArgs _ hEdgeE hpt
        | switch scrut arms defTgt =>
          rw [hterm] at hOpsChk
          simp only [Bool.and_eq_true] at hOpsChk
          obtain ⟨⟨hScrPub, hArmsChk⟩, hDefChk⟩ := hOpsChk
          have hScrGet := pubAgree_get hAg' hScrPub
          simp only [wpTerm, wpTracedTerm, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj,
            arm64V4Arch_logic_pure]
          cases harm : arms[(envGet env' scrut).asNat]? with
          | some pair =>
            rcases pair with ⟨tgt, tArgs⟩
            simp only [emp_sepConj]
            refine ctRes_effStep rfl rfl ?_
            have hmem : (tgt, tArgs) ∈ arms := List.mem_of_getElem? harm
            have hedge : checkV4Edge inv tgt (tArgs.map (tenvGet tenv')) = true :=
              List.all_eq_true.mp hArmsChk (tgt, tArgs) hmem
            have hpt : evalPubTerm b blk.term penv' =
                some (.jump tgt (penvProject penv' tArgs)
                  [.pc (BitVec.ofNat 64 b), .pc (BitVec.ofNat 64 (envGet env' scrut).asNat)]) := by
              simp only [evalPubTerm, hterm, hScrGet, harm]
            exact hJumpStep tgt tArgs _ hedge hpt
          | none =>
            cases hdef : defTgt with
            | none =>
              rw [sepConj_comm]
              exact pure_sepConj_elim_left False.elim
            | some pair =>
              rcases pair with ⟨tgt, tArgs⟩
              rw [hdef] at hDefChk
              simp only [emp_sepConj]
              refine ctRes_effStep rfl rfl ?_
              have hpt : evalPubTerm b blk.term penv' =
                  some (.jump tgt (penvProject penv' tArgs)
                    [.pc (BitVec.ofNat 64 b), .pc (BitVec.ofNat 64 (envGet env' scrut).asNat)]) := by
                simp only [evalPubTerm, hterm, hScrGet, harm, hdef]
              exact hJumpStep tgt tArgs _ hDefChk hpt
        | ret vals =>
          simp only [wpTerm, wpTracedTerm]
          have hpt : evalPubTerm b blk.term penv' = some (.ret []) := by simp only [evalPubTerm, hterm]
          have htr := V4PubBlockTrace.ret hBlk hevOps hpt
          refine Entails.trans (sepConj_elim_left_swap ctRes _) ?_
          exact Entails.trans
            (pure_sepConj_intro_left
              (⟨htr, by simp [List.append_assoc]⟩ :
                V4PubBlockTrace fn symAddr ab tls b pvs ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ []) ∧
                  (tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ []))
              (Entails.refl _))
            (sepExists_intro
              (fun d => ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧
                (tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps = tr ++ d⌝ ∗ post (envGetList env' vals))
              ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ []))
        | unreachable =>
          simp only [wpTerm, wpTracedTerm, arm64V4Arch_logic_pure]
          rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
        | tailCall _ _ _ => rw [hterm] at hOpsChk; cases hOpsChk
        | tailCallInd _ _ _ => rw [hterm] at hOpsChk; cases hOpsChk
  -- Apply Knaster-Tarski induction on `wpBlockTerm`
  have hind := wpBlockTerm_ind arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit Φ hStep fn.entry args
  have hAg0 : PubAgree m0 (projectPubVals entryPub args) args :=
    pubAgree_weaken hLe0 (pubAgree_projectPubVals hLen)
  refine Entails.trans (by dsimp only [ctRes, wpFnTerm]; sep_perm :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit args) ⊢
    (ctRes ∗ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit fn.entry args)) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) hind) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (Entails.trans (sepForall_elim _ m0)
      (Entails.trans (sepForall_elim _ (projectPubVals entryPub args))
        (sepForall_elim _ [])))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepImp_elim_pure' ⟨hEntLt, hInv0, hAg0⟩)) ?_
  refine Entails.trans (by rw [sepConj_comm]; exact sepImp_elim (Entails.refl _)) ?_
  refine wpTracedBlock_mono_post hCallMono ?_ ?_
  · intro rets delta
    refine sepExists_elim fun d => pure_sepConj_elim_left fun hcond => ?_
    rcases hcond with ⟨hpt, hEq⟩
    simp only [List.nil_append] at hEq
    exact pure_sepConj_intro_left (hEq.trans (canonicalV4IrDelta_eq hpt)) (Entails.refl _)
  · intro rets delta
    refine sepExists_elim fun d => pure_sepConj_elim_left fun hcond => ?_
    rcases hcond with ⟨hpt, hEq⟩
    simp only [List.nil_append] at hEq
    exact pure_sepConj_intro_left (hEq.trans (canonicalV4IrDelta_eq hpt)) (Entails.refl _)
where
  sepConj_elim_left_swap (P Q : SepProp) : (P ∗ Q) ⊢ Q :=
    Entails.trans (Entails.of_eq (sepConj_comm P Q)) (sepConj_elim_left Q P)

/-- One-call `CtFnSpecAt` lifter from a load-free `.erased` `wpFnTerm` proof + `checkV4FnCt fn entryPub false = true`
    (`by decide`) + `Arm64FnLowerSoundTraced` (zero body re-proof, zero manual `irDelta`). -/
theorem ctFnSpecAt_of_wpFnTerm_ct {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} {sig : CallSig}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {fn : V4Fn} {spec : Pub → Sec → CallSpec}
    {entryPub : List Bool}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCtxUnb : ctx ⊢ ctUnboundedCtx)
    (hSig : ∀ pub sec, (spec pub sec).sig = sig)
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry sig abPred hwTrace fn)
    (hChk : checkV4FnCt fn entryPub false = true)
    (hPubLen : entryPub.length = sig.argLocs.length)
    (hPubArgs : ∀ pub : Pub, ∃ pubPargs : List (Option Val),
      ∀ (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        (spec pub sec).pre args ⊢
          ⌜projectPubVals entryPub (args.map ctAbiValToV4Val) = pubPargs⌝ ∗ (spec pub sec).pre args)
    (hAbConst : ∀ pub : Pub, ∃ ab0 : AllocaId → BitVec 64,
      ∀ (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        (spec pub sec).pre args ⊢
          ⌜canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              (projectPubVals entryPub (args.map ctAbiValToV4Val)) =
            canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0 (arm64V4Arch.tlsBase cfg)
              (projectPubVals entryPub (args.map ctAbiValToV4Val))⌝ ∗ (spec pub sec).pre args)
    (hErased : ∀ (pub : Pub) (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        (ctx ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec pub sec).pre args) ⊢
          wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              (spec pub sec).post args (rets.map ctV4ValToAbiVal)))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              (spec pub sec).post args (rets.map ctV4ValToAbiVal)))
            onExit (args.map ctAbiValToV4Val)) :
    ctx ⊢ CtFnSpecAt onExit entry (fun pub sec ct0 ctDelta => CallSpec.withCt (spec pub sec) ct0 ctDelta) := by
  refine ctFnSpecAt_of_wpTracedFn hSig hLower fun pub => ?_
  obtain ⟨pubPargs, hPA⟩ := hPubArgs pub
  obtain ⟨ab0, hAb0⟩ := hAbConst pub
  refine ⟨canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0 (arm64V4Arch.tlsBase cfg) pubPargs,
    fun sec args ab hLen hab => ?_⟩
  have hCtxDup : ctx ⊢ (ctx ∗ ctx) := Entails.of_eq (pers_dup ctx)
  have hPre1 :
      (ctx ∗ ditOwn .discarded true ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec pub sec).pre args) ⊢
      (⌜projectPubVals entryPub (args.map ctAbiValToV4Val) = pubPargs⌝ ∗
        ⌜canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (projectPubVals entryPub (args.map ctAbiValToV4Val)) =
          canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0 (arm64V4Arch.tlsBase cfg)
            (projectPubVals entryPub (args.map ctAbiValToV4Val))⌝ ∗
        ctUnboundedCtx ∗ ditOwn .discarded true ∗
        (ctx ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec pub sec).pre args)) := by
    refine Entails.trans (sepConj_mono hCtxDup (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (hPA sec args ab hLen hab)))) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono hCtxUnb (Entails.refl _))
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (hAb0 sec args ab hLen hab))))) ?_
    sep_perm
  refine Entails.trans hPre1 (pure_sepConj_elim_left fun hPargsEq =>
    pure_sepConj_elim_left fun hAbEq => ?_)
  have hLift := wpFnTerm_to_wpTracedFn_ct (envCtx := envCtx) (cfg := cfg)
    (callRec := callRec) (callInd := callInd) (fn := fn) (ab := ab)
    (args := args.map ctAbiValToV4Val)
    (post := fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
      (spec pub sec).post args (rets.map ctV4ValToAbiVal)))
    (tailPost := fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
      (spec pub sec).post args (rets.map ctV4ValToAbiVal)))
    (onExit := onExit) hCallMono hChk (by rw [hPubLen, List.length_map, hLen])
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (hErased pub sec args ab hLen hab))) ?_
  refine Entails.trans hLift (wpTracedBlock_mono_post hCallMono ?_ ?_)
  · intro rets delta
    refine pure_sepConj_elim_left fun hD => ?_
    have hD' : delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0
        (arm64V4Arch.tlsBase cfg) pubPargs := by
      rw [hD, hAbEq, hPargsEq]
    refine bupd_mono ?_
    exact Entails.trans (pure_sepConj_intro_left hD' (Entails.refl _)) (by sep_perm)
  · intro rets delta
    refine pure_sepConj_elim_left fun hD => ?_
    have hD' : delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0
        (arm64V4Arch.tlsBase cfg) pubPargs := by
      rw [hD, hAbEq, hPargsEq]
    refine bupd_mono ?_
    exact Entails.trans (pure_sepConj_intro_left hD' (Entails.refl _)) (by sep_perm)

/-! ## 5. Lifter B: Tier-1 `BufReaches` (`Mem2RegPlan.empty`, Full Load/Store/Raw/Loop) → `wpTracedFn` → `CtFnSpecAt` -/

private theorem bufCell_read_traced_load
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {c : BufCell} {w : MemW} {addrVar : VarId} {env : List Val} {v : Val}
    {tr : List _root_.Arm64.Effect} {Rest : SepProp}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    (hRd : c.read (envGet env addrVar).as64 w = some v)
    (hCont : (ctRes ∗ interpBufCell arm64V4Arch.logic c ∗ Rest) ⊢
      k (v :: env) (tr ++ [.memRead (envGet env addrVar).as64 w.bytes])) :
    (ctRes ∗ interpBufCell arm64V4Arch.logic c ∗ Rest) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.load w addrVar) env tr k := by
  cases c with
  | uninit _ _ => simp [BufCell.read] at hRd
  | init base dq bs =>
    simp only [BufCell.read] at hRd
    split at hRd
    · rename_i hCond
      rcases hCond with ⟨hBound, hRange⟩
      injection hRd with hv; subst hv
      have hoff : (envGet env addrVar).as64 = base + BitVec.ofNat 64 ((envGet env addrVar).as64 - base).toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
        have hb := base.isLt; have ha := (envGet env addrVar).as64.isLt; omega
      have hRes := arm64WpTracedOps_load_slice_unbounded (envCtx := envCtx) (cfg := cfg)
        (callRec := callRec) (callInd := callInd) (ab := ab) (onExit := onExit)
        (rest := []) (env := env) (tr := tr) (k := k) (base := base) (dq := dq) (bs := bs)
        (off := ((envGet env addrVar).as64 - base).toNat) (Rest := Rest)
        hoff hRange
      simp only [wpTracedOps, ← hoff] at hRes
      refine Entails.trans (by dsimp only [ctRes, interpBufCell, arm64V4Arch_logic_ptsTo]; sep_perm :
        (ctRes ∗ interpBufCell arm64V4Arch.logic (.init base dq bs) ∗ Rest) ⊢
        (ptsTo base dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest)) ?_
      refine hRes (Entails.trans ?_ hCont)
      dsimp only [ctRes, interpBufCell, arm64V4Arch_logic_ptsTo]; sep_perm
    · cases hRd

private theorem interpBufMem_append_arm64 (m₁ m₂ : BufMem) :
    interpBufMem arm64V4Arch.logic (m₁ ++ m₂) =
      (interpBufMem arm64V4Arch.logic m₁ ∗ interpBufMem arm64V4Arch.logic m₂) := by
  induction m₁ with
  | nil => simp only [List.nil_append, interpBufMem, arm64V4Arch_logic_emp, emp_sepConj]
  | cons c cs ih =>
    simp only [List.cons_append, interpBufMem, arm64V4Arch_logic_sepConj, ih]
    exact (sepConj_assoc _ _ _).symm

private theorem bufCell_read_uninit_traced_load
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {base : BitVec 64} {len off : Nat} {w : MemW} {addrVar : VarId} {env : List Val}
    {tr : List _root_.Arm64.Effect} {Rest : SepProp}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : len ≤ 2 ^ 64) (hRange : off + w.bytes ≤ len)
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      (ctRes ∗ interpBufMem arm64V4Arch.logic (BufCell.uninitMaterialize base len off w bs) ∗ Rest) ⊢
        k (Val.decodeLE w bs :: env) (tr ++ [.memRead (envGet env addrVar).as64 w.bytes])) :
    (ctRes ∗ interpBufCell arm64V4Arch.logic (.uninit base len) ∗ Rest) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.load w addrVar) env tr k := by
  simp only [wpTracedOp]
  refine ctRes_effStep rfl rfl ?_
  simp only [
    arm64V4Arch_logic_ptsToUninit, 
    interpBufCell]
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  have hSplit1 : ptsToUninit base len =
      (ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 off) (len - off)) := by
    have h1 := ptsToUninit_add (addr := base) (m := off) (n := len - off) (by omega)
    simpa [Nat.add_sub_cancel' (by omega : off ≤ len)] using h1
  have hSplit2 : ptsToUninit (base + BitVec.ofNat 64 off) (len - off) =
      (ptsToUninit (base + BitVec.ofNat 64 off) w.bytes ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes))) := by
    have h2 := ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (m := w.bytes)
      (n := len - (off + w.bytes)) (by omega)
    have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 w.bytes =
        base + BitVec.ofNat 64 (off + w.bytes) := by
      rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off w.bytes).symm
    rw [hAdd] at h2
    have hSub : w.bytes + (len - (off + w.bytes)) = len - off := by omega
    rw [hSub] at h2
    exact h2
  rw [hAddr, hSplit1, hSplit2]
  refine Entails.trans (by sep_perm :
    (ctRes ∗ (ptsToUninit base off ∗ (ptsToUninit (base + BitVec.ofNat 64 off) w.bytes ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes)))) ∗ Rest) ⊢
    (ptsToUninit (base + BitVec.ofNat 64 off) w.bytes ∗
      (ctRes ∗ ptsToUninit base off ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes)) ∗ Rest))) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun bs => sepImp_intro ?_)
  refine Entails.trans (by rw [sepConj_comm]; exact Entails.refl _)
    (pure_sepConj_elim_left fun hBsLen => sepImp_intro ?_)
  refine Entails.trans ?_ (by rw [← hAddr]; exact hK bs hBsLen)
  have hPre : interpBufMem arm64V4Arch.logic (if off = 0 then [] else [.uninit base off]) =
      ptsToUninit base off := by
    split
    · next h => subst h; simp only [interpBufMem, arm64V4Arch_logic_emp, ptsToUninit_zero]
    · simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp,
        arm64V4Arch_logic_ptsToUninit, sepConj_emp]
  have hSuf : interpBufMem arm64V4Arch.logic
      (if off + w.bytes = len then []
       else [.uninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes))]) =
      ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes)) := by
    split
    · next h => simp only [h, Nat.sub_self, interpBufMem, arm64V4Arch_logic_emp, ptsToUninit_zero]
    · simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp,
        arm64V4Arch_logic_ptsToUninit, sepConj_emp]
  have hMat : interpBufMem arm64V4Arch.logic (BufCell.uninitMaterialize base len off w bs) =
      (ptsToUninit base off ∗ ptsTo (base + BitVec.ofNat 64 off) .full bs ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes))) := by
    simp only [BufCell.uninitMaterialize, interpBufMem_append_arm64, interpBufMem, interpBufCell,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp, arm64V4Arch_logic_ptsTo,
      sepConj_emp, beq_iff_eq]
    rw [hPre, hSuf]
    exact sepConj_assoc _ _ _
  rw [hMat]
  change ((ctRes ∗ ptsToUninit base off ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes)) ∗ Rest) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full bs) ⊢ _
  sep_perm

private theorem bufCell_write_traced_store
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {c : BufCell} {w : MemW} {addrVar valVar : VarId} {env : List Val}
    {cs' : List BufCell} {tr : List _root_.Arm64.Effect} {Rest : SepProp}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    (hWr : c.write (envGet env addrVar).as64 w (envGet env valVar) = some cs')
    (hCont : (ctRes ∗ interpBufMem arm64V4Arch.logic cs' ∗ Rest) ⊢
      k env (tr ++ [.memWrite (envGet env addrVar).as64 w.bytes])) :
    (ctRes ∗ interpBufCell arm64V4Arch.logic c ∗ Rest) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.store w addrVar valVar) env tr k := by
  simp only [wpTracedOp, arm64TracedArch_arch, 
    
    ]
  refine ctRes_effStep rfl rfl ?_
  have hSnd := BufCell.write_sound arm64V4Arch envCtx cfg onExit
    (post := fun (_ : Unit) => k env (tr ++ [.memWrite (envGet env addrVar).as64 w.bytes]))
    (tailPost := fun _ => emp) (k := fun _ => .ret ()) hWr
    (P := ctRes ∗ Rest)
    (by
      simp only [wpFuncM]
      refine Entails.trans (by sep_perm :
        (interpBufMem arm64V4Arch.logic cs' ∗ (ctRes ∗ Rest)) ⊢
        (ctRes ∗ interpBufMem arm64V4Arch.logic cs' ∗ Rest)) hCont)
  simp only [wpFuncM, arm64V4Arch_logic_sepConj] at hSnd
  exact Entails.trans (by sep_perm :
    (ctRes ∗ interpBufCell arm64V4Arch.logic c ∗ Rest) ⊢
    (interpBufCell arm64V4Arch.logic c ∗ (ctRes ∗ Rest))) hSnd

private theorem bufFuncM_liftOps_traced
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {raw : BufRawSem} [BufRawSound raw arm64V4Arch cfg]
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {α : Type} {Q : α → BufMem → Prop}
    {contF : List Val → RegEnv → FuncM α}
    {kT : List Val → List _root_.Arm64.Effect → SepProp}
    {F : SepProp} :
    ∀ {ops : List Op} {tenv tenv' : List Bool} {penv : List (Option Val)} {env : List Val}
      {rs : RegEnv} {m : BufMem} {tr : List _root_.Arm64.Effect},
      checkV4Ops true ops tenv = some tenv' →
      PubAgree tenv penv env →
      BufFuncMReachesAux raw m
        (evalPromotedOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          (ops.map PromotedOp.orig) env rs contF) Q →
      (∀ penv' effs,
        evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) ops penv = some (penv', effs) →
        ∀ env' m', PubAgree tenv' penv' env' →
          BufFuncMReachesAux raw m' (contF env' rs) Q →
          (ctRes ∗ interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ kT env' (tr ++ effs)) →
      (ctRes ∗ interpBufMem arm64V4Arch.logic m ∗ F) ⊢
        wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit ops env tr kT
  | [], _, _, penv, env, _, m, tr, hChk, hAg, hReach, hCont => by
    simp only [checkV4Ops, Option.some.injEq] at hChk; subst hChk
    simp only [List.map_nil, evalPromotedOps] at hReach
    simpa [wpTracedOps, List.append_nil] using hCont penv [] rfl env m hAg hReach
  | op :: rest, tenv, tenv', penv, env, rs, m, tr, hChk, hAg, hReach, hCont => by
    simp only [checkV4Ops] at hChk
    cases hop : checkV4Op true tenv op with
    | none => rw [hop] at hChk; cases hChk
    | some tenv1 =>
      rw [hop] at hChk
      dsimp only at hChk
      simp only [List.map_cons, evalPromotedOps, wpTracedOps] at hReach ⊢
      cases op with
      | pure pop args =>
        cases hpd : pureOpIsDiv pop with
        | false =>
          rw [checkV4Op_pure_nonDiv hpd] at hop
          simp only [Option.some.injEq] at hop; subst hop
          refine Entails.trans ?_ (Entails.of_eq (wpTracedOp_pure_nonDiv hpd).symm)
          cases hget : penvGetList penv args with
          | some avs =>
            have hAll : tenvAllPub tenv args = true → avs = envGetList env args := fun hall => by
              rw [penvGetList_eq hAg hall] at hget; exact Option.some.inj hget.symm
            have hev1 := evalPubOp_pure_nonDiv_some (arm64V4Arch.symAddr envCtx) ab
              (arm64V4Arch.tlsBase cfg) penv hpd hget
            refine bufFuncM_liftOps_traced hChk
              (PubAgree.cons_bool (pv := some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab
                (arm64V4Arch.tlsBase cfg) pop avs))
                (fun hall => by rw [hAll hall]) hAg) hReach fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
            have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.pure pop args :: rest) penv = some (penv2, eff2) := by
              simp only [evalPubOps, hev1, hev2, List.nil_append]
            exact hCont penv2 eff2 hevAll env2 m2 hAg2 hR2
          | none =>
            have hNotAll : tenvAllPub tenv args = false := by
              cases hall : tenvAllPub tenv args with
              | false => rfl
              | true => rw [penvGetList_eq hAg hall] at hget; cases hget
            have hev1 := evalPubOp_pure_nonDiv_none (arm64V4Arch.symAddr envCtx) ab
              (arm64V4Arch.tlsBase cfg) penv hpd hget
            refine bufFuncM_liftOps_traced hChk
              (PubAgree.cons_bool (pv := none)
                (fun hc => by rw [hNotAll] at hc; cases hc) hAg) hReach fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
            have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.pure pop args :: rest) penv = some (penv2, eff2) := by
              simp only [evalPubOps, hev1, hev2, List.nil_append]
            exact hCont penv2 eff2 hevAll env2 m2 hAg2 hR2
        | true =>
          cases pop with
          | bin bop w =>
            simp only [pureOpIsDiv] at hpd
            simp only [checkV4Op, hpd, ↓reduceIte] at hop
            cases hall : tenvAllPub tenv args with
            | false => simp [hall] at hop
            | true =>
              simp only [hall, ↓reduceIte, Option.some.injEq] at hop; subst hop
              have hget := penvGetList_eq hAg hall
              simp only [wpTracedOp, arm64TracedArch_arch, hpd, ↓reduceIte]
              refine ctRes_effStep rfl rfl ?_
              have hev1 : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
                  (.pure (.bin bop w) args) =
                  some (some (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                    (.bin bop w) (envGetList env args)) :: penv,
                    [.divOp (arm64DivWidth w) bop.isSignedDiv
                      (((argAt (envGetList env args) 0).asInt w).zeroExtend 64)
                      (((argAt (envGetList env args) 1).asInt w).zeroExtend 64)]) := by
                simp [evalPubOp, hget, hpd]
              refine bufFuncM_liftOps_traced hChk (PubAgree.cons_pub hAg) hReach fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
              have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                  (.pure (.bin bop w) args :: rest) penv =
                  some (penv2, [.divOp (arm64DivWidth w) bop.isSignedDiv
                    (((argAt (envGetList env args) 0).asInt w).zeroExtend 64)
                    (((argAt (envGetList env args) 1).asInt w).zeroExtend 64)] ++ eff2) := by
                simp only [evalPubOps, hev1, hev2]
              simpa only [List.append_assoc] using hCont penv2 _ hevAll env2 m2 hAg2 hR2
          | _ => simp [pureOpIsDiv] at hpd
      | undef ty =>
        simp only [checkV4Op, Option.some.injEq] at hop; subst hop
        cases hReach with
        | undef hK =>
          simp only [wpTracedOp, 
            ]
          refine sepForall_intro fun v => sepImp_intro ?_
          refine Entails.trans (by rw [sepConj_comm]; exact Entails.refl _)
            (pure_sepConj_elim_left fun hty => ?_)
          refine bufFuncM_liftOps_traced hChk (PubAgree.cons_sec (pv := none) hAg) (hK v hty)
            fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
          have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              (.undef ty :: rest) penv = some (penv2, eff2) := by simp [evalPubOps, evalPubOp, hev2]
          exact hCont penv2 eff2 hevAll env2 m2 hAg2 hR2
      | assert cond =>
        simp only [checkV4Op, Option.some.injEq] at hop; subst hop
        cases hReach with
        | assert hC hK =>
          simp only [wpTracedOp]
          refine pure_sepConj_intro_left hC ?_
          refine bufFuncM_liftOps_traced hChk hAg hK fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
          have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              (.assert cond :: rest) penv = some (penv2, eff2) := by simp [evalPubOps, evalPubOp, hev2]
          exact hCont penv2 eff2 hevAll env2 m2 hAg2 hR2
      | load w addr =>
        simp only [checkV4Op, Bool.true_and] at hop
        cases haddr : tenvGet tenv addr with
        | false => simp [haddr] at hop
        | true =>
          simp only [haddr, ↓reduceIte, Option.some.injEq] at hop; subst hop
          have hget := pubAgree_get hAg haddr
          have hev1 : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
              (.load w addr) = some (none :: penv, [.memRead (envGet env addr).as64 w.bytes]) := by
            simp [evalPubOp, hget]
          cases hReach with
          | load_at hIdx hRd hK =>
            have hFoc := interpBufMem_focusAt arm64V4Arch.logic m _ hIdx
            rw [hFoc, arm64V4Arch_logic_sepConj, sepConj_assoc (interpBufCell _ _)]
            refine bufCell_read_traced_load hRd ?_
            rw [← sepConj_assoc (interpBufCell _ _), ← arm64V4Arch_logic_sepConj (interpBufCell _ _), ← hFoc]
            refine bufFuncM_liftOps_traced hChk (PubAgree.cons_sec (pv := none) hAg) hK
              fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
            have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.load w addr :: rest) penv = some (penv2, [.memRead (envGet env addr).as64 w.bytes] ++ eff2) := by
              simp only [evalPubOps, hev1, hev2]
            simpa [List.append_assoc] using hCont penv2 _ hevAll env2 m2 hAg2 hR2
          | load_uninit_at hIdx hAddr hBound hRange hK =>
            have hFoc := interpBufMem_focusAt arm64V4Arch.logic m _ hIdx
            rw [hFoc, arm64V4Arch_logic_sepConj, sepConj_assoc (interpBufCell _ _)]
            refine bufCell_read_uninit_traced_load hAddr hBound hRange fun bs hBsLen => ?_
            rw [← sepConj_assoc (interpBufMem _ _), ← arm64V4Arch_logic_sepConj (interpBufMem _ _),
              ← interpBufMem_replaceAt arm64V4Arch.logic m]
            refine bufFuncM_liftOps_traced hChk (PubAgree.cons_sec (pv := none) hAg) (hK bs hBsLen)
              fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
            have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.load w addr :: rest) penv = some (penv2, [.memRead (envGet env addr).as64 w.bytes] ++ eff2) := by
              simp only [evalPubOps, hev1, hev2]
            simpa [List.append_assoc] using hCont penv2 _ hevAll env2 m2 hAg2 hR2
      | store w addr val =>
        simp only [checkV4Op] at hop
        cases haddr : tenvGet tenv addr with
        | false => simp [haddr] at hop
        | true =>
          simp only [haddr, ↓reduceIte, Option.some.injEq] at hop; subst hop
          have hget := pubAgree_get hAg haddr
          have hev1 : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
              (.store w addr val) = some (penv, [.memWrite (envGet env addr).as64 w.bytes]) := by
            simp [evalPubOp, hget]
          cases hReach with
          | store_at hIdx hWr hK =>
            have hFoc := interpBufMem_focusAt arm64V4Arch.logic m _ hIdx
            rw [hFoc, arm64V4Arch_logic_sepConj, sepConj_assoc (interpBufCell _ _)]
            refine bufCell_write_traced_store hWr ?_
            rw [← sepConj_assoc (interpBufMem _ _), ← arm64V4Arch_logic_sepConj (interpBufMem _ _),
              ← interpBufMem_replaceAt arm64V4Arch.logic m]
            refine bufFuncM_liftOps_traced hChk hAg hK fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
            have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.store w addr val :: rest) penv = some (penv2, [.memWrite (envGet env addr).as64 w.bytes] ++ eff2) := by
              simp only [evalPubOps, hev1, hev2]
            simpa [List.append_assoc] using hCont penv2 _ hevAll env2 m2 hAg2 hR2
      | isaRaw id args =>
        simp only [checkV4Op] at hop
        cases hReach with
        | isaRaw hTabR hK =>
          obtain ⟨effA, timingA, retTysA, hTabA, hRetLenEq⟩ :=
            BufRawSound.rawTable_ok (raw := raw) (A := arm64V4Arch) (cfg := cfg) _ _ _ _ hTabR
          rw [hTabA] at hop
          cases timingA with
          | ditSafe =>
            simp only [Option.some.injEq] at hop; subst hop
            simp only [wpTracedOp, arm64TracedArch_arch, hTabA, 
              ]
            refine sepForall_intro fun outs => sepImp_intro ?_
            refine Entails.trans (by rw [sepConj_comm]; exact Entails.refl _)
              (pure_sepConj_elim_left fun hcond => ?_)
            rcases hcond with ⟨hRelA, hLenO⟩
            have hRelR := BufRawSound.rawRel_ok (raw := raw) (A := arm64V4Arch) (cfg := cfg)
              _ _ _ _ hTabR _ _ hRelA
            have hev1 : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
                (.isaRaw id args) = some (List.replicate retTysA.length none ++ penv, []) := by
              simp [evalPubOp, hTabA]
            have hAg' := pubAgree_append_sec hAg outs.reverse
            have hLenRev : outs.reverse.length = retTysA.length := by simp [hLenO]
            rw [hLenRev] at hAg'
            refine bufFuncM_liftOps_traced hChk hAg' (hK outs hRelR (hLenO.trans hRetLenEq))
              fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
            have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                (.isaRaw id args :: rest) penv = some (penv2, eff2) := by
              simp only [evalPubOps, hev1, hev2, List.nil_append]
            exact hCont penv2 eff2 hevAll env2 m2 hAg2 hR2
          | leakInputs =>
            cases hall : tenvAllPub tenv args with
            | false => simp [hall] at hop
            | true =>
              simp only [hall, ↓reduceIte, Option.some.injEq] at hop; subst hop
              have hget := penvGetList_eq hAg hall
              simp only [wpTracedOp, arm64TracedArch_arch, hTabA]
              refine ctRes_effStep rfl rfl ?_
              refine sepForall_intro fun outs => sepImp_intro ?_
              refine Entails.trans (by rw [sepConj_comm]; exact Entails.refl _)
                (pure_sepConj_elim_left fun hcond => ?_)
              rcases hcond with ⟨hRelA, hLenO⟩
              have hRelR := BufRawSound.rawRel_ok (raw := raw) (A := arm64V4Arch) (cfg := cfg)
                _ _ _ _ hTabR _ _ hRelA
              have hev1 : evalPubOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) penv
                  (.isaRaw id args) = some (List.replicate retTysA.length none ++ penv,
                    [.nonDit (arm64RawSimdLeakWords id (envGetList env args))]) := by
                simp [evalPubOp, hTabA, hget]
              have hAg' := pubAgree_append_sec hAg outs.reverse
              have hLenRev : outs.reverse.length = retTysA.length := by simp [hLenO]
              rw [hLenRev] at hAg'
              refine bufFuncM_liftOps_traced hChk hAg' (hK outs hRelR (hLenO.trans hRetLenEq))
                fun penv2 eff2 hev2 env2 m2 hAg2 hR2 => ?_
              have hevAll : evalPubOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                  (.isaRaw id args :: rest) penv =
                  some (penv2, [.nonDit (arm64RawSimdLeakWords id (envGetList env args))] ++ eff2) := by
                simp only [evalPubOps, hev1, hev2]
              simpa [List.append_assoc] using hCont penv2 _ hevAll env2 m2 hAg2 hR2
          | varTime => simp at hop
      | _ => simp [checkV4Op] at hop

/-- Lifter B (core): upgrades any Tier-1 `BufReaches (promoteFn fn Mem2RegPlan.empty)` functional
    proof (supporting loads, stores, undef, assert, pure, `isaRaw`, branches, switches, and loops)
    + `checkV4FnCt fn entryPub true = true` directly into `wpTracedFn` pinned to `canonicalV4IrDelta`. -/
theorem bufReaches_to_wpTracedFn_ct
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {raw : BufRawSem} [BufRawSound raw arm64V4Arch cfg]
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {entryPub : List Bool} {args rets : List Val}
    {m₀ m₁ : BufMem} {F : SepProp}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hChk : checkV4FnCt fn entryPub true = true)
    (hLen : entryPub.length = args.length)
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty)
        (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
        (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁)
        fn.entry args (initRegs Mem2RegPlan.empty) m₀ raw)
    (hPost : (interpBufMem arm64V4Arch.logic m₁ ∗ F) ⊢ post rets) :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ interpBufMem arm64V4Arch.logic m₀ ∗ F) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab
        (fun rs delta => ⌜delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab
            (arm64V4Arch.tlsBase cfg) (projectPubVals entryPub args)⌝ ∗ post rs)
        (fun rs delta => ⌜delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab
            (arm64V4Arch.tlsBase cfg) (projectPubVals entryPub args)⌝ ∗ tailPost rs)
        onExit args [] := by
  obtain ⟨inv, hInvOk⟩ := checkV4FnCt_sound hChk
  obtain ⟨hSz, hEntLt, ⟨m0, hInv0, hLe0⟩, hBlocks⟩ := checkV4CtInv_spec hInvOk
  let symAddr := arm64V4Arch.symAddr envCtx
  let tls := arm64V4Arch.tlsBase cfg
  have hMain : ∀ {b vs rs m},
      BufReachesAux raw (promoteFn fn Mem2RegPlan.empty) symAddr ab tls
        (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) b vs rs m →
      ∀ {pm pvs tr},
        b < fn.blocks.length → inv[b]? = some (some pm) → PubAgree pm pvs vs →
        (ctRes ∗ interpBufMem arm64V4Arch.logic m ∗ F) ⊢
          wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab
            (fun r (tr' : List _root_.Arm64.Effect) => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ post r)
            (fun r (tr' : List _root_.Arm64.Effect) => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ tailPost r)
            onExit b vs tr := by
    intro b vs rs m hR
    induction hR with
    | done b vs rs m hStop => rcases hStop.1 with ⟨_, h⟩; cases h
    | stepMid b vs rs m Mid hStep hRet hJump ih =>
      intro pm pvs tr hbLt hInvB hAg
      have hBlkChk := hBlocks b pm hbLt hInvB
      simp only [checkV4Block] at hBlkChk
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hBlkChk; cases hBlkChk
      | some blk =>
        rw [hBlk] at hBlkChk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hBlkChk
        obtain ⟨_, hOpsChk⟩ := hBlkChk
        cases hOps : checkV4Ops true blk.ops pm.reverse with
        | none => rw [hOps] at hOpsChk; cases hOpsChk
        | some tenv' =>
          rw [hOps] at hOpsChk
          dsimp only at hOpsChk
          rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls b hBlk,
              promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl] at hStep
          refine Entails.trans ?_ (wpTracedBlock_unfold (T := arm64TracedArch) hCallMono b vs tr)
          simp only [wpTracedBlockStep, arm64TracedArch_arch, hBlk]
          refine ctRes_effStep rfl rfl ?_
          refine bufFuncM_liftOps_traced hOps (pubAgree_reverse hAg) hStep
            fun penv' eOps hevOps env' m' hAg' hTermStep => ?_
          have hJumpStep : ∀ (tgt : BlockId) (tArgs : List VarId) (eTerm : List _root_.Arm64.Effect),
              checkV4Edge inv tgt (tArgs.map (tenvGet tenv')) = true →
              evalPubTerm b blk.term penv' = some (.jump tgt (penvProject penv' tArgs) eTerm) →
              Mid (.jump tgt (envGetList env' tArgs) rs) m' →
              (ctRes ∗ interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
                wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab
                  (fun r tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ post r)
                  (fun r tr' => ∃ₛ d, ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ tailPost r)
                  onExit tgt (envGetList env' tArgs) (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm) := by
            intro tgt tArgs eTerm hedge hpt hMid
            obtain ⟨mTgt, hTgtLt, hInvTgt, hLeTgt⟩ := checkV4Edge_spec hedge
            have hTgtLt' : tgt < fn.blocks.length := hSz ▸ hTgtLt
            have hAgTgt := pubAgree_weaken hLeTgt (pubAgree_project hAg' tArgs)
            refine Entails.trans (ih tgt (envGetList env' tArgs) rs m' hMid
              (tr := (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ eTerm)) hTgtLt' hInvTgt hAgTgt) ?_
            refine wpTracedBlock_mono_post hCallMono ?_ ?_
            · intro r tr'
              refine sepExists_elim fun dRest => pure_sepConj_elim_left fun hcond => ?_
              rcases hcond with ⟨hRest, hTr⟩
              have hTr' : tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) :=
                hTr.trans (list_append4_assoc tr [.pc (BitVec.ofNat 64 b)] eOps eTerm dRest)
              exact Entails.trans (pure_sepConj_intro_left
                (⟨V4PubBlockTrace.jump hBlk hevOps hpt hRest, hTr'⟩ :
                  V4PubBlockTrace fn symAddr ab tls b pvs ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) ∧
                    tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
                (Entails.refl _))
                (sepExists_intro (fun d => ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ post r)
                  ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
            · intro r tr'
              refine sepExists_elim fun dRest => pure_sepConj_elim_left fun hcond => ?_
              rcases hcond with ⟨hRest, hTr⟩
              have hTr' : tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) :=
                hTr.trans (list_append4_assoc tr [.pc (BitVec.ofNat 64 b)] eOps eTerm dRest)
              exact Entails.trans (pure_sepConj_intro_left
                (⟨V4PubBlockTrace.jump hBlk hevOps hpt hRest, hTr'⟩ :
                  V4PubBlockTrace fn symAddr ab tls b pvs ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest) ∧
                    tr' = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
                (Entails.refl _))
                (sepExists_intro (fun d => ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧ tr' = tr ++ d⌝ ∗ tailPost r)
                  ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ eTerm ++ dRest))
          cases hterm : blk.term with
          | br tgt tArgs =>
            rw [hterm] at hOpsChk hTermStep; dsimp only at hOpsChk
            cases hTermStep with
            | ret hMid =>
              simp only [wpTracedTerm]
              have hRes := hJumpStep tgt tArgs [] hOpsChk (by simp only [evalPubTerm, hterm]) hMid
              have hNil : (((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) ++ []) =
                  ((tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps) := List.append_nil _
              exact hNil ▸ hRes
          | condBr cond tBlk tArgs eBlk eArgs =>
            rw [hterm] at hOpsChk hTermStep
            simp only [Bool.and_eq_true] at hOpsChk
            obtain ⟨⟨hCondPub, hEdgeT⟩, hEdgeE⟩ := hOpsChk
            have hCondGet := pubAgree_get hAg' hCondPub
            simp only [wpTracedTerm]
            refine ctRes_effStep rfl rfl ?_
            cases htaken : (envGet env' cond).asBool with
            | true =>
              simp only [evalPromotedTerm, htaken, ↓reduceIte] at hTermStep ⊢
              cases hTermStep with
              | ret hMid =>
                exact hJumpStep tBlk tArgs _ hEdgeT
                  (by simp only [evalPubTerm, hterm, hCondGet, htaken, ↓reduceIte]) hMid
            | false =>
              simp only [evalPromotedTerm, htaken, Bool.false_eq_true, ↓reduceIte] at hTermStep ⊢
              cases hTermStep with
              | ret hMid =>
                exact hJumpStep eBlk eArgs _ hEdgeE
                  (by simp only [evalPubTerm, hterm, hCondGet, htaken, Bool.false_eq_true, ↓reduceIte]) hMid
          | switch scrut arms defTgt =>
            rw [hterm] at hOpsChk hTermStep
            simp only [Bool.and_eq_true] at hOpsChk
            obtain ⟨⟨hScrPub, hArmsChk⟩, hDefChk⟩ := hOpsChk
            have hScrGet := pubAgree_get hAg' hScrPub
            simp only [wpTracedTerm]
            simp only [evalPromotedTerm] at hTermStep
            cases harm : arms[(envGet env' scrut).asNat]? with
            | some pair =>
              rcases pair with ⟨tgt, tArgs⟩
              rw [harm] at hTermStep
              cases hTermStep with
              | ret hMid =>
                refine ctRes_effStep rfl rfl ?_
                have hedge := List.all_eq_true.mp hArmsChk (tgt, tArgs) (List.mem_of_getElem? harm)
                exact hJumpStep tgt tArgs _ hedge (by simp only [evalPubTerm, hterm, hScrGet, harm]) hMid
            | none =>
              rw [harm] at hTermStep
              cases hdef : defTgt with
              | none => rw [hdef] at hTermStep; cases hTermStep
              | some pair =>
                rcases pair with ⟨tgt, tArgs⟩
                rw [hdef] at hTermStep hDefChk
                cases hTermStep with
                | ret hMid =>
                  refine ctRes_effStep rfl rfl ?_
                  exact hJumpStep tgt tArgs _ hDefChk (by simp only [evalPubTerm, hterm, hScrGet, harm, hdef]) hMid
          | ret vals =>
            rw [hterm] at hTermStep
            cases hTermStep with
            | ret hMid =>
              obtain ⟨⟨nrs, hRetEq⟩, hmEq⟩ := hRet _ _ _ hMid
              injection hRetEq with hValsEq _; subst hValsEq; subst hmEq
              simp only [wpTracedTerm]
              have hpt := V4PubBlockTrace.ret (eTerm := []) hBlk hevOps (by simp only [evalPubTerm, hterm])
              refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_comm ctRes _))
                (sepConj_elim_left _ ctRes)) ?_
              refine Entails.trans hPost ?_
              exact Entails.trans (pure_sepConj_intro_left
                (⟨hpt, by simp [List.append_assoc]⟩ :
                  V4PubBlockTrace fn symAddr ab tls b pvs ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ []) ∧
                    (tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps = tr ++ ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ []))
                (Entails.refl _))
                (sepExists_intro
                  (fun d => ⌜V4PubBlockTrace fn symAddr ab tls b pvs d ∧
                    (tr ++ [.pc (BitVec.ofNat 64 b)]) ++ eOps = tr ++ d⌝ ∗ post (envGetList env' vals))
                  ([.pc (BitVec.ofNat 64 b)] ++ eOps ++ []))
          | unreachable => rw [hterm] at hTermStep; cases hTermStep
          | tailCall _ _ _ => rw [hterm] at hOpsChk; cases hOpsChk
          | tailCallInd _ _ _ => rw [hterm] at hOpsChk; cases hOpsChk
  have hAg0 := pubAgree_weaken hLe0 (pubAgree_projectPubVals hLen)
  refine Entails.trans (by dsimp only [ctRes]; sep_perm :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ interpBufMem arm64V4Arch.logic m₀ ∗ F) ⊢
    (ctRes ∗ interpBufMem arm64V4Arch.logic m₀ ∗ F)) ?_
  refine Entails.trans (hMain hReach (tr := []) hEntLt hInv0 hAg0) ?_
  refine wpTracedBlock_mono_post hCallMono ?_ ?_
  · intro rs delta
    refine sepExists_elim fun d => pure_sepConj_elim_left fun hcond => ?_
    rcases hcond with ⟨hpt, hEq⟩
    simp only [List.nil_append] at hEq
    exact pure_sepConj_intro_left (hEq.trans (canonicalV4IrDelta_eq hpt)) (Entails.refl _)
  · intro rs delta
    refine sepExists_elim fun d => pure_sepConj_elim_left fun hcond => ?_
    rcases hcond with ⟨hpt, hEq⟩
    simp only [List.nil_append] at hEq
    exact pure_sepConj_intro_left (hEq.trans (canonicalV4IrDelta_eq hpt)) (Entails.refl _)

/-- One-call `CtFnSpecAt` lifter from a Tier-1 `BufReaches (promoteFn fn Mem2RegPlan.empty)` proof
    + `checkV4FnCt fn entryPub true = true` (`by decide`) + `Arm64FnLowerSoundTraced`
    (zero body re-proof, zero manual `irDelta`). -/
theorem ctFnSpecAt_of_bufReaches_ct {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {raw : BufRawSem} [BufRawSound raw arm64V4Arch cfg]
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} {sig : CallSig}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {fn : V4Fn} {spec : Pub → Sec → CallSpec}
    {entryPub : List Bool}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hCtxUnb : ctx ⊢ ctUnboundedCtx)
    (hSig : ∀ pub sec, (spec pub sec).sig = sig)
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry sig abPred hwTrace fn)
    (hChk : checkV4FnCt fn entryPub true = true)
    (hPubLen : entryPub.length = sig.argLocs.length)
    (hPubArgs : ∀ pub : Pub, ∃ pubPargs : List (Option Val),
      ∀ (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        (spec pub sec).pre args ⊢
          ⌜projectPubVals entryPub (args.map ctAbiValToV4Val) = pubPargs⌝ ∗ (spec pub sec).pre args)
    (hAbConst : ∀ pub : Pub, ∃ ab0 : AllocaId → BitVec 64,
      ∀ (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        (spec pub sec).pre args ⊢
          ⌜canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              (projectPubVals entryPub (args.map ctAbiValToV4Val)) =
            canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0 (arm64V4Arch.tlsBase cfg)
              (projectPubVals entryPub (args.map ctAbiValToV4Val))⌝ ∗ (spec pub sec).pre args)
    (hBuf : ∀ (pub : Pub) (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        ∃ (rets : List Val) (m₀ m₁ : BufMem) (F : SepProp),
          ((ctx ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec pub sec).pre args) ⊢
            (interpBufMem arm64V4Arch.logic m₀ ∗ F)) ∧
          BufReaches (promoteFn fn Mem2RegPlan.empty)
            (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁)
            fn.entry (args.map ctAbiValToV4Val) (initRegs Mem2RegPlan.empty) m₀ raw ∧
          ((interpBufMem arm64V4Arch.logic m₁ ∗ F) ⊢
            |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              (spec pub sec).post args (rets.map ctV4ValToAbiVal)))) :
    ctx ⊢ CtFnSpecAt onExit entry (fun pub sec ct0 ctDelta => CallSpec.withCt (spec pub sec) ct0 ctDelta) := by
  refine ctFnSpecAt_of_wpTracedFn hSig hLower fun pub => ?_
  obtain ⟨pubPargs, hPA⟩ := hPubArgs pub
  obtain ⟨ab0, hAb0⟩ := hAbConst pub
  refine ⟨canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0 (arm64V4Arch.tlsBase cfg) pubPargs,
    fun sec args ab hLen hab => ?_⟩
  obtain ⟨rets, m₀, m₁, F, hPreM, hReach, hPostM⟩ := hBuf pub sec args ab hLen hab
  have hCtxDup : ctx ⊢ (ctx ∗ ctx) := Entails.of_eq (pers_dup ctx)
  have hPre1 :
      (ctx ∗ ditOwn .discarded true ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec pub sec).pre args) ⊢
      (⌜projectPubVals entryPub (args.map ctAbiValToV4Val) = pubPargs⌝ ∗
        ⌜canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (projectPubVals entryPub (args.map ctAbiValToV4Val)) =
          canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0 (arm64V4Arch.tlsBase cfg)
            (projectPubVals entryPub (args.map ctAbiValToV4Val))⌝ ∗
        ctUnboundedCtx ∗ ditOwn .discarded true ∗
        (ctx ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ (spec pub sec).pre args)) := by
    refine Entails.trans (sepConj_mono hCtxDup (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (hPA sec args ab hLen hab)))) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono hCtxUnb (Entails.refl _))
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (hAb0 sec args ab hLen hab))))) ?_
    sep_perm
  refine Entails.trans hPre1 (pure_sepConj_elim_left fun hPargsEq =>
    pure_sepConj_elim_left fun hAbEq => ?_)
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) hPreM)) ?_
  refine Entails.trans (by sep_perm :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ (interpBufMem arm64V4Arch.logic m₀ ∗ F)) ⊢
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ interpBufMem arm64V4Arch.logic m₀ ∗ F)) ?_
  have hLift := bufReaches_to_wpTracedFn_ct (envCtx := envCtx) (cfg := cfg) (raw := raw)
    (callRec := callRec) (callInd := callInd) (fn := fn) (ab := ab)
    (args := args.map ctAbiValToV4Val)
    (post := fun rs => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
      (spec pub sec).post args (rs.map ctV4ValToAbiVal)))
    (tailPost := fun rs => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
      (spec pub sec).post args (rs.map ctV4ValToAbiVal)))
    (onExit := onExit) hCallMono hChk (by rw [hPubLen, List.length_map, hLen]) hReach hPostM
  refine Entails.trans hLift (wpTracedBlock_mono_post hCallMono ?_ ?_)
  · intro rs delta
    refine pure_sepConj_elim_left fun hD => ?_
    have hD' : delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0
        (arm64V4Arch.tlsBase cfg) pubPargs := by
      rw [hD, hAbEq, hPargsEq]
    refine bupd_mono ?_
    exact Entails.trans (pure_sepConj_intro_left hD' (Entails.refl _)) (by sep_perm)
  · intro rs delta
    refine pure_sepConj_elim_left fun hD => ?_
    have hD' : delta = canonicalV4IrDelta fn (arm64V4Arch.symAddr envCtx) ab0
        (arm64V4Arch.tlsBase cfg) pubPargs := by
      rw [hD, hAbEq, hPargsEq]
    refine bupd_mono ?_
    exact Entails.trans (pure_sepConj_intro_left hD' (Entails.refl _)) (by sep_perm)

end

end ProofLib.Arm64.V5
