/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval  -- proof-setup: allow-public-import
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Command

/-!
# `dxwalk`: structural split certificates for `evalCompDXG` (`AuthMkSimDynXWalk`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`dxwalk` proves `evalCompDXG H CH cs sh c = some ?r` by walking the program `c` structurally:
at each `bind`/`ite`/`caseOpt`/`caseSum`/`iter`/`foldM` node it applies the composition lemma
`w_*` (proved below), recursing into the sub-programs with *literal* intermediate shapes; at a
leaf it normalises the result with `Kernel.whnf` (skipping implicit constructor fields, so the
`Ty` indices are never unfolded) and closes it with `dxL_sound … rfl`, a flat `Bool` check
(`Nat.beq` on the polynomial, `BShp.le` both ways on the shape, `tagB` on the caps). Every
composite node is added as its own theorem with `addDecl` (kernel-checked; nothing bypasses
the kernel), so no single kernel check evaluates the whole program.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk

open _root_.ReductionDsl (Comp Expr Ty pqAtomicOps pqAtomicSig Iface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (evalCompDXG evalCompDXG_bind
  evalCompDXG_ite evalCompDXG_caseOpt evalCompDXG_caseSum evalExprDXG BLin BShp DXRes EnvBShp FuelPoly
  LoopCapTag OpHook CompHooks guardB natLe popCap)

/-! ## §1. Composition lemmas -/

section Lemmas
variable {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
  {H : OpHook} {CH : CompHooks I} {Γ : List (Ty pqAtomicSig)}

theorem w_bind {a t : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvBShp Γ}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) t} {r₁ : DXRes a} {r₂ r : DXRes t}
    (h₁ : evalCompDXG H CH cs sh c = some r₁)
    (h₂ : evalCompDXG H CH r₁.2.2 (.cons r₁.2.1 sh) k = some r₂)
    (hr : (r₁.1.add r₂.1, r₂.2.1, r₂.2.2) = r) :
    evalCompDXG H CH cs sh (.bind c k) = some r := by
  subst hr; rw [evalCompDXG_bind, h₁]; simp only [Option.bind_some, h₂]

theorem w_ite {t : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvBShp Γ}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t} {rb : DXRes .bool}
    {rc rd r : DXRes t}
    (hb : evalExprDXG H cs sh b = some rb)
    (hc : evalCompDXG H CH rb.2.2 sh c = some rc)
    (hd : evalCompDXG H CH rc.2.2 sh d = some rd)
    (hr : (rb.1.add (rc.1.max rd.1), BShp.join t rc.2.1 rd.2.1, rd.2.2) = r) :
    evalCompDXG H CH cs sh (.ite b c d) = some r := by
  subst hr; rw [evalCompDXG_ite, hb]; simp only [Option.bind_some, hc, hd]

theorem w_caseOpt {a u : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvBShp Γ}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ u}
    {s : Comp pqAtomicOps I (a :: Γ) u} {re : DXRes (.opt a)} {rn rs r : DXRes u}
    (he : evalExprDXG H cs sh e = some re)
    (hn : evalCompDXG H CH re.2.2 sh n = some rn)
    (hs : evalCompDXG H CH rn.2.2 (@EnvBShp.cons a _ re.2.1 sh) s = some rs)
    (hr : (re.1.add (rn.1.max rs.1), BShp.join u rn.2.1 rs.2.1, rs.2.2) = r) :
    evalCompDXG H CH cs sh (.caseOpt e n s) = some r := by
  subst hr; rw [evalCompDXG_caseOpt, he]; simp only [Option.bind_some, hn, hs]

theorem w_caseSum {a b v : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvBShp Γ}
    {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) v}
    {rr' : Comp pqAtomicOps I (b :: Γ) v} {re : DXRes (.sum a b)} {rl rr r : DXRes v}
    (he : evalExprDXG H cs sh e = some re)
    (hl : evalCompDXG H CH re.2.2 (.cons re.2.1.1 sh) l = some rl)
    (hr2 : evalCompDXG H CH rl.2.2 (.cons re.2.1.2 sh) rr' = some rr)
    (hr : (re.1.add (rl.1.max rr.1), BShp.join v rl.2.1 rr.2.1, rr.2.2) = r) :
    evalCompDXG H CH cs sh (.caseSum e l rr') = some r := by
  subst hr; rw [evalCompDXG_caseSum, he]; simp only [Option.bind_some, hl, hr2]

theorem w_iter {t : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvBShp Γ} {n : ℕ}
    {e : Expr pqAtomicOps Γ t} {body : Comp pqAtomicOps I (t :: Γ) t}
    {pc : LoopCapTag × List LoopCapTag} {re rb0 rb r : DXRes t} {m : FuelPoly}
    (hpc : popCap cs = some pc)
    (he : evalExprDXG H pc.2 sh e = some re)
    (h0 : evalCompDXG H CH re.2.2 (.cons re.2.1 sh) body = some rb0)
    (h1 : evalCompDXG H CH re.2.2 (.cons (BShp.join t re.2.1 rb0.2.1) sh) body = some rb)
    (hg : BShp.le t rb.2.1 (BShp.join t re.2.1 rb0.2.1) = true)
    (hm : rb.1.mulTag pc.1 = some m)
    (hr : (re.1.add m, BShp.join t re.2.1 rb0.2.1, rb.2.2) = r) :
    evalCompDXG H CH cs sh (.iter n e body) = some r := by
  subst hr
  show ((popCap cs).bind fun pc => (evalExprDXG H pc.2 sh e).bind fun re =>
      (evalCompDXG H CH re.2.2 (.cons re.2.1 sh) body).bind fun rb0 =>
      (evalCompDXG H CH re.2.2 (.cons (BShp.join t re.2.1 rb0.2.1) sh) body).bind fun rb =>
        (guardB (BShp.le t rb.2.1 (BShp.join t re.2.1 rb0.2.1))).bind fun _ =>
          (rb.1.mulTag pc.1).bind fun m => some (re.1.add m, BShp.join t re.2.1 rb0.2.1, rb.2.2)) = _
  rw [hpc]; simp only [Option.bind_some, he, h0, h1, hg, guardB, ↓reduceIte, hm]

theorem w_foldM {a u : Ty pqAtomicSig} {cs : List LoopCapTag} {sh : EnvBShp Γ} {K : ℕ}
    {l : Expr pqAtomicOps Γ (.list a)} {z : Expr pqAtomicOps Γ u}
    {f : Comp pqAtomicOps I (a :: u :: Γ) u}
    {pc : LoopCapTag × List LoopCapTag} {rl : DXRes (.list a)} {rz rf0 rf r : DXRes u}
    {m : FuelPoly}
    (hpc : popCap cs = some pc)
    (hl : evalExprDXG H pc.2 sh l = some rl)
    (hz : evalExprDXG H rl.2.2 sh z = some rz)
    (h0 : evalCompDXG H CH rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh)) f = some rf0)
    (h1 : evalCompDXG H CH rz.2.2
      (@EnvBShp.cons a _ rl.2.1 (.cons (BShp.join u rz.2.1 rf0.2.1) sh)) f = some rf)
    (hg : BShp.le u rf.2.1 (BShp.join u rz.2.1 rf0.2.1) = true)
    (hm : rf.1.mulTag pc.1 = some m)
    (hr : ((rl.1.add rz.1).add m, BShp.join u rz.2.1 rf0.2.1, rf.2.2) = r) :
    evalCompDXG H CH cs sh (.foldM K l z f) = some r := by
  subst hr
  show ((popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalExprDXG H rl.2.2 sh z).bind fun rz =>
        (evalCompDXG H CH rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh)) f).bind fun rf0 =>
        (evalCompDXG H CH rz.2.2
          (@EnvBShp.cons a _ rl.2.1 (.cons (BShp.join u rz.2.1 rf0.2.1) sh)) f).bind fun rf =>
          (guardB (BShp.le u rf.2.1 (BShp.join u rz.2.1 rf0.2.1))).bind fun _ =>
            (rf.1.mulTag pc.1).bind fun m =>
              some ((rl.1.add rz.1).add m, BShp.join u rz.2.1 rf0.2.1, rf.2.2)) = _
  rw [hpc]; simp only [Option.bind_some, hl, hz, h0, h1, hg, guardB, ↓reduceIte, hm]

end Lemmas

/-! ## §2. Flat leaf check -/

@[expose] def polyEqB : Option FuelPoly → FuelPoly → Bool
  | none, _ => false
  | some p, q => p.c.beq q.c && p.kOn.beq q.kOn && p.kOn2.beq q.kOn2 && p.kDh.beq q.kDh &&
      p.kDh2.beq q.kDh2 && p.kRo.beq q.kRo && p.kH.beq q.kH && p.kL.beq q.kL &&
      p.kHL.beq q.kHL && p.kOnL.beq q.kOnL && p.kDhL.beq q.kDhL

theorem polyEqB_sound : ∀ (o : Option FuelPoly) (q : FuelPoly), polyEqB o q = true → o = some q
  | none, _, h => by simp [polyEqB] at h
  | some ⟨_, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _⟩, h => by
      simp only [polyEqB, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
      subst_vars; rfl

theorem BShp.le_antisymm : ∀ (t : Ty pqAtomicSig) (a b : BShp t),
    BShp.le t a b = true → BShp.le t b a = true → a = b
  | .base _, ⟨a1, a2⟩, ⟨b1, b2⟩, h1, h2 => by
      simp only [BShp.le, BLin.le, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rw [Nat.le_antisymm h1.1 h2.1, Nat.le_antisymm h1.2 h2.2]
  | .nat, none, none, _, _ => rfl
  | .nat, none, some _, h1, _ => by simp [BShp.le, natLe] at h1
  | .nat, some _, none, _, h2 => by simp [BShp.le, natLe] at h2
  | .nat, some ⟨a1, a2⟩, some ⟨b1, b2⟩, h1, h2 => by
      simp only [BShp.le, natLe, BLin.le, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rw [Nat.le_antisymm h1.1 h2.1, Nat.le_antisymm h1.2 h2.2]
  | .prod t u, a, b, h1, h2 => by
      simp only [BShp.le, Bool.and_eq_true] at h1 h2
      exact Prod.ext (BShp.le_antisymm t _ _ h1.1 h2.1) (BShp.le_antisymm u _ _ h1.2 h2.2)
  | .sum t u, a, b, h1, h2 => by
      simp only [BShp.le, Bool.and_eq_true] at h1 h2
      exact Prod.ext (BShp.le_antisymm t _ _ h1.1 h2.1) (BShp.le_antisymm u _ _ h1.2 h2.2)
  | .opt t, a, b, h1, h2 => BShp.le_antisymm t a b h1 h2
  | .list t, a, b, h1, h2 => BShp.le_antisymm t a b h1 h2
  | .tbl t, a, b, h1, h2 => BShp.le_antisymm t a b h1 h2
  | .unit, (), (), _, _ => rfl
  | .bool, (), (), _, _ => rfl

@[expose] def tagB : LoopCapTag → LoopCapTag → Bool
  | .const a, .const b => a.beq b
  | .kOn, .kOn | .kDh, .kDh | .kDh4, .kDh4 | .kRo, .kRo | .hCap, .hCap => true
  | _, _ => false

theorem tagB_sound : ∀ a b : LoopCapTag, tagB a b = true → a = b
  | .const a, .const b, h => by rw [Nat.eq_of_beq_eq_true h]
  | .kOn, .kOn, _ | .kDh, .kDh, _ | .kDh4, .kDh4, _ | .kRo, .kRo, _ | .hCap, .hCap, _ => rfl
  | .const _, .kOn, h | .const _, .kDh, h | .const _, .kDh4, h | .const _, .kRo, h
  | .const _, .hCap, h | .kOn, .const _, h | .kOn, .kDh, h | .kOn, .kDh4, h | .kOn, .kRo, h
  | .kOn, .hCap, h | .kDh, .const _, h | .kDh, .kOn, h | .kDh, .kDh4, h | .kDh, .kRo, h
  | .kDh, .hCap, h | .kDh4, .const _, h | .kDh4, .kOn, h | .kDh4, .kDh, h | .kDh4, .kRo, h
  | .kDh4, .hCap, h | .kRo, .const _, h | .kRo, .kOn, h | .kRo, .kDh, h | .kRo, .kDh4, h
  | .kRo, .hCap, h | .hCap, .const _, h | .hCap, .kOn, h | .hCap, .kDh, h | .hCap, .kDh4, h
  | .hCap, .kRo, h => by simp [tagB] at h

@[expose] def tagsB : List LoopCapTag → List LoopCapTag → Bool
  | [], [] => true
  | a :: as, b :: bs => tagB a b && tagsB as bs
  | _, _ => false

theorem tagsB_sound : ∀ l l' : List LoopCapTag, tagsB l l' = true → l = l'
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [tagsB, Bool.and_eq_true] at h
      rw [tagB_sound a b h.1, tagsB_sound as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tagsB] at h

/-- Projected (flat `&&`) result check: poly, shape both ways, caps. -/
@[expose] def dxL (t : Ty pqAtomicSig) (o : Option (DXRes t)) (r : DXRes t) : Bool :=
  match o with
  | some r' => polyEqB (some r'.1) r.1 && BShp.le t r'.2.1 r.2.1 && BShp.le t r.2.1 r'.2.1 &&
      tagsB r'.2.2 r.2.2
  | none => false

theorem dxL_sound (t : Ty pqAtomicSig) (o : Option (DXRes t)) (r : DXRes t)
    (h : dxL t o r = true) : o = some r := by
  cases o with
  | none => simp [dxL] at h
  | some r' =>
    obtain ⟨p, s, c⟩ := r'
    obtain ⟨p', s', c'⟩ := r
    simp only [dxL, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp, h1⟩, h2⟩, hc⟩ := h
    cases polyEqB_sound _ _ hp
    cases BShp.le_antisymm t _ _ h1 h2
    cases tagsB_sound _ _ hc; rfl

/-! ## §2b. Packed encoding of a result (one kernel `whnf` to a `Nat` literal)

`encRes t o` packs `o : Option (DXRes t)` into a single `Nat` (base `2^256` digits: poly
coefficients, then the shape, then the tags). The hybrid walker (§4) evaluates it with one kernel
`whnf` and decodes the literal back to a literal `DXRes`; `resB_sound` then closes the leaf
with a flat `Bool` check (structural equality on every component). -/

@[expose] def encShp : (t : Ty pqAtomicSig) → BShp t → List Nat
  | .base _, b => [b.c, b.kq]
  | .nat, o => match o with | none => [0, 0, 0] | some b => [1, b.c, b.kq]
  | .prod t u, a => encShp t a.1 ++ encShp u a.2
  | .sum t u, a => encShp t a.1 ++ encShp u a.2
  | .opt t, a => encShp t a
  | .list t, a => encShp t a
  | .tbl t, a => encShp t a
  | .unit, _ => []
  | .bool, _ => []

@[expose] def encTag : LoopCapTag → List Nat
  | .const k => [0, k] | .kOn => [1, 0] | .kDh => [2, 0] | .kDh4 => [3, 0]
  | .kRo => [4, 0] | .hCap => [5, 0]

@[expose] def encPoly (p : FuelPoly) : List Nat :=
  [p.c, p.kOn, p.kOn2, p.kDh, p.kDh2, p.kRo, p.kH, p.kL, p.kHL, p.kOnL, p.kDhL]

@[expose] def pack (l : List Nat) : Nat := l.foldr (fun a acc => a + 2 ^ 256 * acc) 1

@[expose] def encRes (t : Ty pqAtomicSig) (o : Option (DXRes t)) : Nat :=
  match o with
  | none => 0
  | some r => pack (encPoly r.1 ++ encShp t r.2.1 ++ (r.2.2.map encTag).flatten)

@[expose] def blinB (a b : BLin) : Bool := a.c.beq b.c && a.kq.beq b.kq

theorem blinB_sound {a b : BLin} (h : blinB a b = true) : a = b := by
  cases a; cases b; simp only [blinB, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

@[expose] def shpB : (t : Ty pqAtomicSig) → BShp t → BShp t → Bool
  | .base _, a, b => blinB a b
  | .nat, a, b => match a, b with
    | none, none => true
    | some x, some y => blinB x y
    | _, _ => false
  | .prod t u, a, b => shpB t a.1 b.1 && shpB u a.2 b.2
  | .sum t u, a, b => shpB t a.1 b.1 && shpB u a.2 b.2
  | .opt t, a, b => shpB t a b
  | .list t, a, b => shpB t a b
  | .tbl t, a, b => shpB t a b
  | .unit, _, _ => true
  | .bool, _, _ => true

theorem shpB_sound : ∀ (t : Ty pqAtomicSig) (a b : BShp t), shpB t a b = true → a = b
  | .base _, a, b, h => blinB_sound h
  | .nat, none, none, _ => rfl
  | .nat, some x, some y, h => by rw [blinB_sound (a := x) (b := y) h]
  | .nat, none, some _, h => by simp [shpB] at h
  | .nat, some _, none, h => by simp [shpB] at h
  | .prod t u, ⟨a1, a2⟩, ⟨b1, b2⟩, h => by
    simp only [shpB, Bool.and_eq_true] at h
    rw [shpB_sound t a1 b1 h.1, shpB_sound u a2 b2 h.2]
  | .sum t u, ⟨a1, a2⟩, ⟨b1, b2⟩, h => by
    simp only [shpB, Bool.and_eq_true] at h
    rw [shpB_sound t a1 b1 h.1, shpB_sound u a2 b2 h.2]
  | .opt t, a, b, h => shpB_sound t a b h
  | .list t, a, b, h => shpB_sound t a b h
  | .tbl t, a, b, h => shpB_sound t a b h
  | .unit, (), (), _ => rfl
  | .bool, (), (), _ => rfl

/-- Flat structural result check (equality on poly, shape and tags). -/
@[expose] def resB (t : Ty pqAtomicSig) (o : Option (DXRes t)) (r : DXRes t) : Bool :=
  match o with
  | none => false
  | some x => polyEqB (some x.1) r.1 && shpB t x.2.1 r.2.1 && tagsB x.2.2 r.2.2

theorem resB_sound (t : Ty pqAtomicSig) (o : Option (DXRes t)) (r : DXRes t)
    (h : resB t o r = true) : o = some r := by
  match o, r, h with
  | some ⟨p, s, c⟩, ⟨p', s', c'⟩, h =>
    simp only [resB, Bool.and_eq_true] at h
    obtain ⟨⟨hp, hs⟩, hc⟩ := h
    cases polyEqB_sound _ _ hp
    rw [shpB_sound t s s' hs, tagsB_sound _ _ hc]

/-! ## §3. The walking tactic -/

open Lean Meta Elab Tactic

meta partial def knfC (env : Environment) (lctx : LocalContext) (e : Expr) :
    StateT (Std.HashMap Expr Expr) (Except String) Expr := do
  if let some v := (← get).get? e then return v
  let r ← match Kernel.whnf env lctx e with
  | .error _ => throw "kernel error"
  | .ok v =>
    let f := v.getAppFn
    match f with
    | .const n _ =>
      if let some (.ctorInfo ci) := env.find? n then
        let args := v.getAppArgs
        let mut out := args
        let mut ty := ci.type
        let mut bis : Array BinderInfo := #[]
        repeat
          match ty with
          | .forallE _ _ b bi => bis := bis.push bi; ty := b
          | _ => break
        for i in [ci.numParams:args.size] do
          if (bis[i]?.map (·.isExplicit)).getD true then
            out := out.set! i (← knfC env lctx args[i]!)
        pure (mkAppN f out)
      else pure v
    | _ => pure v
  modify (·.insert e r)
  return r

meta def knfK (env : Environment) (lctx : LocalContext) (e : Expr) : Except String Expr :=
  (knfC env lctx e).run' {}

meta def knfM (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then
    let ms ← getMVars e
    let tys ← ms.mapM fun m => do return m!"{mkMVar m} : {← inferType (mkMVar m)}"
    throwError "knfM: term has mvars {e.hasLevelMVar} {MessageData.joinSep tys.toList ", "}"
  match knfK (← getEnv) (← getLCtx) e with
  | .ok v => pure v
  | .error s => throwError "knfM: {s}"


/-- First-order matching without defeq checks: assign telescope mvars in `pat` from `e`. -/
meta partial def fomatch (pat e : Expr) : MetaM Unit := do
  let pat ← instantiateMVars pat
  if pat.isMVar then
    let mv := pat.mvarId!
    unless ← mv.isAssigned do mv.assign e
    return
  match pat, e with
  | .app f a, .app g b => fomatch f g; fomatch a b
  | .const _ ls, .const _ ls' =>
    for l in ls, l' in ls' do discard <| isLevelDefEq l l'
  | .mdata _ p, e => fomatch p e
  | p, .mdata _ e => fomatch p e
  | _, _ => pure ()

/-- Solve `lhs = rhs` by kernel normalisation of `lhs`, assigning `rhs` the normal form. -/
meta def ph {α} (n : String) (x : MetaM α) : MetaM α :=
  tryCatchRuntimeEx x fun ex => throwError "[{n}] {ex.toMessageData}"

meta def addThmRaw (pfx : Name) (ty pf : Expr) : MetaM Expr := do
  let lctx ← getLCtx
  let fvs := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.toExpr
  let ty' ← mkForallFVars fvs ty
  let pf' ← mkLambdaFVars fvs pf
  let n := mkPrivateName (← getEnv) (pfx ++ (← mkFreshId))
  let lvls := (collectLevelParams {} ty').params.toList
  withoutExporting <|
    addDecl (.thmDecl { name := n, levelParams := lvls, type := ty', value := pf' })
  return mkAppN (mkConst n (lvls.map mkLevelParam)) fvs

meta def leafSolve (g : MVarId) : MetaM Unit := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some (α0, lhs, rhs) := tgt.eq? | throwError "leaf: not an eq{indentExpr tgt}"
  unless lhs.isAppOfArity ``evalCompDXG 10 || lhs.isAppOfArity ``evalExprDXG 6 do
    let lvl ← getLevel α0
    if rhs.isMVar && lhs.isAppOf ``Prod.mk then
      -- tuple-assembly obligation `hr`: keep it symbolic
      unless ← rhs.mvarId!.isAssigned do rhs.mvarId!.assign lhs
    else if rhs.hasMVar then
      -- side obligations (`popCap`, `mulTag`, …): normalise and match
      let v ← ph "knf-side" (knfM lhs)
      ph "fomatch-side" (fomatch rhs v)
      if (← instantiateMVars rhs).hasMVar then
        throwError "leaf: side obligation not matched"
    g.assign (mkApp2 (mkConst ``Eq.refl [lvl]) α0 lhs)
    return
  let v ← ph "knf-lhs" (knfM lhs)
  if rhs.hasMVar then
    ph "fomatch-rhs" (fomatch rhs v)
    let rhs' ← ph "inst-rhs" (instantiateMVars rhs)
    if rhs'.hasMVar then
      throwError "leaf: could not match{indentExpr rhs}\nwith{indentExpr v}"
  else
    let rhs' ← knfM rhs
    unless rhs' == v do
      throwError "leaf: mismatch{indentExpr lhs}\n=>{indentExpr v}\nvs{indentExpr rhs'}"
  let tgt ← ph "inst-tgt2" (instantiateMVars (← g.getType))
  let some (_, a, b) := tgt.eq? | throwError "leaf: not eq"
  let t ← if a.isAppOfArity ``evalCompDXG 10 then pure a.getAppArgs[6]!
    else if a.isAppOfArity ``evalExprDXG 6 then pure a.getAppArgs[2]!
    else throwError "leaf: unknown lhs head {a.getAppFn}"
  let some (_, r) := b.app2? ``Option.some |>.map (fun x => x) | throwError "leaf: rhs not some"
  g.assign (mkApp4 (mkConst ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.dxL_sound) t a r (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))

meta def compCtorName? (C : Expr) : Option Name :=
  match C.getAppFn with
  | .const n _ =>
    if n.getPrefix == `ReductionDsl.Comp then some n else none
  | _ => none

meta partial def walk (pfx : Name) (walkNodes : IO.Ref Nat) (g : MVarId) : MetaM Unit := g.withContext do
  let gOrig := g
  walkNodes.modify (· + 1)
  if (← walkNodes.get) > 8192 then throwError "dxwalk: walk exceeded the node cap (8192)"
  let tgt ← ph "inst-tgt" (instantiateMVars (← g.getType))
  let some (ty, lhs, rhs) := tgt.eq? | throwError "walk: not an eq"
  unless lhs.isAppOfArity ``evalCompDXG 10 do
    leafSolve g; return
  let args := lhs.getAppArgs
  let cs ← ph "knf-cs" (knfM args[7]!)
  let sh ← ph "knf-sh" (knfM args[8]!)
  let C ← match Kernel.whnf (← getEnv) (← getLCtx) args[9]! with
    | .ok v => pure v
    | .error _ => throwError "walk: kernel whnf C failed"
  let lhs' := mkAppN lhs.getAppFn (args.set! 7 cs |>.set! 8 sh |>.set! 9 C)
  pure ()
  let lemName? : Option Name := match compCtorName? C with
    | some n =>
      match n.getString! with
      | "bind" => some ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.w_bind
      | "ite" => some ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.w_ite
      | "caseOpt" => some ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.w_caseOpt
      | "caseSum" => some ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.w_caseSum
      | "iter" => some ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.w_iter
      | "foldM" => some ``Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk.w_foldM
      | _ => none
    | none => none
  match lemName? with
  | none =>
    let g' ← ph "mkleaf" (mkFreshExprMVar (mkApp3 (mkConst ``Eq [← getLevel ty]) ty lhs' rhs))
    ph "leafSolve" (leafSolve g'.mvarId!)
    g.assign g'
  | some ln =>
    let ty0 ← instantiateMVars (← g.getType)
    let g0 ← mkFreshExprMVar ty0
    let g := g0.mvarId!
    let lem ← mkConstWithFreshMVarLevels ln
    let (ms, bis, concl) ← forallMetaTelescope (← inferType lem)
    let some (_, cl, cr) := concl.eq? | throwError "walk: bad lemma"
    ph "fomatch-cl" (fomatch cl lhs')
    ph "fomatch-cr" (fomatch cr rhs)
    g.assign (mkAppN lem ms)
    for m in ms, bi in bis do
      if bi.isExplicit then
        let mv := m.mvarId!
        unless ← mv.isAssigned do walk pfx walkNodes mv
    for m in ms do
      if !(← m.mvarId!.isAssigned) then
        throwError "walk: unassigned lemma arg {← inferType m} in {ln}"
    let tyF ← ph "inst-tyF" (instantiateMVars ty0)
    let pf ← ph "inst-pf" (instantiateMVars g0)
    let aux ← try ph "aux" (addThmRaw pfx tyF pf) catch ex =>
      throwError "walk: kernel rejected node {ln} (depth {(← walkNodes.get)}): {ex.toMessageData}"
    gOrig.assign aux

elab "dxleaf" : tactic => do
  let g ← getMainGoal
  leafSolve g
  replaceMainGoal []

elab "dxwalk" : tactic => do
  let walkNodes ← IO.mkRef 0
  let pfx := ((← Term.getDeclName?).getD `DXWalk) ++ `dxblk
  let g ← getMainGoal
  (try walk pfx walkNodes g catch ex => throwError "walk threw: {ex.toMessageData}")
  replaceMainGoal []

/-! ## §4. Hybrid walk (`#dxhyb`)

`#dxhyb N n [p]? (M [q])* fun xs => evalCompDXG H CH cs sh C` proves the program by a *hybrid*
walk: a sub-program whose constructor tree has at most `n` nodes is a *one-shot leaf* — its
result is computed by one kernel `whnf` of `encRes` (decoded back to a literal) and the leaf is
closed by `resB_sound … rfl`; larger `bind`/`ite`/`caseOpt`/`caseSum` nodes are split with the
`w_*` lemmas. After every composite node the assembled result is *normalised to a literal* (again
via `encRes`), so later leaves never see symbolic `join`/`add` trees. Every node is its own
private kernel-checked theorem `N.blk.n<k>` (`addDecl`, nothing bypasses the kernel; kept `private`
so only `N.cert` and cut abbrevs are exported into `.olean`). Each kernel / Meta
step (one leaf, or one node's assembly) runs with a fresh default heartbeat budget via
`HCtx.step` (see the guardrails there); nothing raises a limit.

* Without `[p]`: proves the whole program; adds `N.r` and `N.cert : ∀ xs, evalCompDXG … = some
  (N.r xs)`.
* With `[p]`: first navigates (unchecked) to the sub-program at path `p` (child numbering as for
  `#dxcut`: the `i`-th `evalCompDXG` hypothesis of `w_*`), freezes `N.cs`, `N.sh`, `N.C`, and proves
  `N.cert : ∀ xs, evalCompDXG … (N.cs xs) (N.sh xs) (N.C xs) = some (N.r xs)` — the same export
  shape as `#dxcut`, so later cuts / glue `#dxhyb` can consume it.
* `(M [q])`: the sub-program at absolute path `q` is closed by the earlier cut `M` (its `M.r`
  supplies the result; `M.cert` the proof, re-checked against the actual caps/shape/program by
  the kernel). Earlier siblings of the target should be supplied this way to keep navigation
  cheap.

Set the environment variable `DXWALK_LOG=<file>` to get per-node timings appended to `<file>`. -/

meta def dxNS : Name := `Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval
meta def dxW (s : Name) : Name := `Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk ++ s

meta def dxlog (msg : String) : IO Unit := do
  if let some p ← IO.getEnv "DXWALK_LOG" then
    let h ← IO.FS.Handle.mk p .append
    h.putStrLn msg; h.flush

meta def whnfK (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok v => pure v
  | .error _ => throwError "whnfK failed"

meta def compCtorS? (C : Expr) : Option String := (compCtorName? C).map (·.getString!)

/-- Indices (from the end of the arg list) of the `Comp` children of a ctor. -/
meta def childRev : String → List Nat
  | "bind" | "ite" | "caseOpt" | "caseSum" => [2, 1]
  | "iter" | "findM" | "anyM" | "mapM" | "foldM" => [1]
  | "consumeFirstM" => [2]
  | _ => []

meta def childAt (C : Expr) (rev : Nat) : Expr :=
  let as := C.getAppArgs; as[as.size - rev]!

meta def isPrefixOf (p q : Array Nat) : Bool :=
  p.size ≤ q.size && (List.range p.size).all fun i => p[i]! == q[i]!

/-- Split a literal `(p, s, c)` into its three components. -/
meta def mkProj2 (r : Expr) : MetaM (Expr × Expr × Expr) := do
  unless r.isAppOfArity ``Prod.mk 4 do throwError "mkProj2: not Prod.mk"
  let rest := r.appArg!
  unless rest.isAppOfArity ``Prod.mk 4 do throwError "mkProj2: inner not Prod.mk"
  let ra := rest.getAppArgs
  return (r.appFn!.appArg!, ra[2]!, ra[3]!)

/-- Constant with the universe levels of the stored `evalCompDXG` head (`pre.back!`). -/
meta def mkConstLv (n : Name) (pre : Array Expr) : Expr :=
  match pre.back! with
  | .const _ ls => mkConst n ls
  | _ => mkConst n

meta def unpack (n : Nat) : List Nat := Id.run do
  let mut n := n
  let mut out : Array Nat := #[]
  let B := 2 ^ 256
  while n > 1 do
    out := out.push (n % B); n := n / B
  return out.toList

meta abbrev DecM := StateT (List Nat) MetaM

meta def pop : DecM Nat := do
  match (← get) with
  | x :: xs => set xs; return x
  | [] => throwError "dec: underflow"

meta def blinE (c kq : Nat) : Expr :=
  mkApp2 (mkConst (dxNS ++ `BLin.mk)) (mkNatLit c) (mkNatLit kq)

meta partial def decShp (t : Expr) : DecM Expr := do
  let t ← whnfK t
  let some n := (match t.getAppFn with | .const n _ => some n | _ => none)
    | throwError "decShp: not a Ty ctor"
  let as := t.getAppArgs
  let bshp (x : Expr) := mkApp (mkConst (dxNS ++ `BShp)) x
  match n with
  | ``ReductionDsl.Ty.base => return blinE (← pop) (← pop)
  | ``ReductionDsl.Ty.nat =>
    let tg ← pop; let c ← pop; let kq ← pop
    let bl := mkConst (dxNS ++ `BLin)
    if tg == 0 then return mkApp (mkConst ``Option.none [.zero]) bl
    else return mkApp2 (mkConst ``Option.some [.zero]) bl (blinE c kq)
  | ``ReductionDsl.Ty.prod | ``ReductionDsl.Ty.sum =>
    let a ← decShp as[1]!; let b ← decShp as[2]!
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (bshp as[1]!) (bshp as[2]!) a b
  | ``ReductionDsl.Ty.opt | ``ReductionDsl.Ty.list | ``ReductionDsl.Ty.tbl => decShp as[1]!
  | ``ReductionDsl.Ty.unit | ``ReductionDsl.Ty.bool => return mkConst ``Unit.unit
  | _ => throwError "decShp: ctor {n}"

meta def decTags : DecM Expr := do
  let tagT := mkConst (dxNS ++ `LoopCapTag)
  let mut ts : Array Expr := #[]
  while !(← get).isEmpty do
    let k ← pop; let v ← pop
    let e := match k with
      | 0 => mkApp (mkConst (dxNS ++ `LoopCapTag.const)) (mkNatLit v)
      | 1 => mkConst (dxNS ++ `LoopCapTag.kOn) | 2 => mkConst (dxNS ++ `LoopCapTag.kDh)
      | 3 => mkConst (dxNS ++ `LoopCapTag.kDh4) | 4 => mkConst (dxNS ++ `LoopCapTag.kRo)
      | _ => mkConst (dxNS ++ `LoopCapTag.hCap)
    ts := ts.push e
  return ts.foldr (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) tagT e acc)
    (mkApp (mkConst ``List.nil [.zero]) tagT)

/-- Evaluate `o : Option (DXRes t)` with one kernel `whnf` (of `encRes t o`) and decode it to a
literal `some (poly, shape, tags)`. Untrusted: the result is re-checked by `resB_sound`.

Runs inside exactly one walk step (`HCtx.step`); see the heartbeat guardrails there. -/
meta def evalLit (t o : Expr) : MetaM Expr := do
  let v ← whnfK (mkApp2 (mkConst (dxW `encRes)) t o)
  let some n := v.rawNatLit? | throwError "evalLit: encoding did not reduce to a literal"
  if n == 0 then throwError "evalLit: none"
  let (r, rest) ← (do
    let mut ps : Array Expr := #[]
    for _ in [0:11] do ps := ps.push (mkNatLit (← pop))
    let poly := mkAppN (mkConst (dxNS ++ `FuelPoly.mk)) ps
    let s ← decShp t
    let cs ← decTags
    let bshp := mkApp (mkConst (dxNS ++ `BShp)) t
    let tagL := mkApp (mkConst ``List [.zero]) (mkConst (dxNS ++ `LoopCapTag))
    let inner := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) bshp tagL s cs
    let innerT := mkApp2 (mkConst ``Prod [.zero, .zero]) bshp tagL
    let r := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst (dxNS ++ `FuelPoly)) innerT poly inner
    return mkApp2 (mkConst ``Option.some [.zero]) (mkApp (mkConst (dxNS ++ `DXRes)) t) r).run (unpack n)
  unless rest.isEmpty do throwError "evalLit: leftover digits"
  return r

meta def unSome (o : Expr) : MetaM Expr := do
  if o.isAppOfArity ``Option.some 2 then return o.appArg! else
    throwError "unSome: not `some _` (head {o.getAppFn.constName?})"

meta def consSh (t g s sh : Expr) : Expr :=
  mkAppN (mkConst (dxNS ++ `EnvBShp.cons)) #[t, g, s, sh]

/-- `t :: g` at element type `tyT` (`= Ty sig`, precomputed once per command; no `inferType`). -/
meta def listCons (tyT g t : Expr) : Expr :=
  mkAppN (mkConst ``List.cons [Level.zero]) #[tyT, t, g]

meta def dxResT (t : Expr) : Expr := mkApp (mkConst (dxNS ++ `DXRes)) t
meta def optT (t : Expr) : Expr := mkApp (mkConst ``Option [.zero]) (dxResT t)
meta def someE (t r : Expr) : Expr := mkApp2 (mkConst ``Option.some [.zero]) (dxResT t) r
meta def eqE (t o r : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) (optT t) o (someE t r)

meta def mkRes (t p s cs : Expr) : Expr :=
  let bshp := mkApp (mkConst (dxNS ++ `BShp)) t
  let tagL := mkApp (mkConst ``List [.zero]) (mkConst (dxNS ++ `LoopCapTag))
  let innerT := mkApp2 (mkConst ``Prod [.zero, .zero]) bshp tagL
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst (dxNS ++ `FuelPoly)) innerT p
    (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) bshp tagL s cs)

meta def padd (a b : Expr) : Expr := mkApp2 (mkConst (dxNS ++ `FuelPoly.add)) a b
meta def pmax (a b : Expr) : Expr := mkApp2 (mkConst (dxNS ++ `FuelPoly.max)) a b
meta def joinE (t a b : Expr) : Expr := mkApp3 (mkConst (dxNS ++ `BShp.join)) t a b
meta def rflR (t r : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (dxResT t) r
meta def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Size of the constructor tree of `C`, capped (stops counting just above `cap`). -/
meta partial def countN (C : Expr) (cap : Nat) : MetaM Nat := do
  let C ← whnfK C
  let some n := compCtorS? C | return 1
  let mut acc := 1
  for r in childRev n do
    if acc > cap then return acc
    acc := acc + (← countN (childAt C r) (cap + 1 - acc))
  return acc

meta structure HCtx where
  pre : Array Expr
  xs : Array Expr
  pfx : Name
  cnt : IO.Ref Nat
  cap : Nat
  t0 : Nat
  /-- navigation run: compute results only, add no theorems -/
  dry : Bool
  target? : Option (Array Nat)
  cuts : Array (Array Nat × Name)
  /-- on reaching `target?`: `#[Γ, t, cs, sh, C]` -/
  found : IO.Ref (Option (Array Expr))
  /-- `Ty sig` (element type of contexts) and `sig`, computed once at the start of the command -/
  tyT : Expr
  sig : Expr

/-- Audit guardrail: hard cap on the number of nodes one walk may visit. -/
meta def walkNodeCap : Nat := 8192

/-- Add one private node theorem (kernel-checked `addDecl` under the default `maxHeartbeats`).
Called only from inside a walk step (`HCtx.step`). Kept `private` so only `N.cert` (and cut
abbrevs `N.r`/`N.cs`/`N.sh`/`N.C`) are exported into `.olean`. -/
meta def HCtx.addThm (c : HCtx) (ty pf : Expr) : MetaM Expr := do
  let k ← c.cnt.modifyGet fun k => (k, k + 1)
  if k ≥ walkNodeCap then
    throwError "#dxhyb: walk exceeded the node cap ({walkNodeCap}); split with cuts"
  let nm := mkPrivateName (← getEnv) (c.pfx ++ Name.mkSimple s!"n{k}")
  let ty' ← mkForallFVars c.xs ty
  let pf' ← mkLambdaFVars c.xs pf
  let lvls := (collectLevelParams {} ty').params.toList
  withoutExporting <| withOptions (fun o => Elab.async.set o false) <|
    addDecl (.thmDecl { name := nm, levelParams := lvls, type := ty', value := pf' })
  return mkAppN (mkConst nm (lvls.map mkLevelParam)) c.xs

/-- One walk *step*. Heartbeat guardrails:
(1) this is the ONLY `withCurrHeartbeats` in the hybrid walker, and it wraps exactly one step:
    either one leaf (`HCtx.leaf`: one `encRes` evaluation + its node theorem) or one composite
    node's post-children assembly (literal normalisation + its node theorem). It is never used
    inside `knfC`, `fomatch`, or any loop;
(2) `maxHeartbeats` is never changed: each step must finish within the default budget;
(3) neither the `#dxhyb` elaborator as a whole nor the final `cert` kernel check is wrapped;
(4) the walk is bounded by `walkNodeCap` (checked in `hw` and `HCtx.addThm`).
Rationale: a walk of many cheap steps must not be charged cumulatively against one command's
budget, while each individual step (and every kernel check) stays at the default limit. -/
meta def HCtx.step {α} (x : MetaM α) : MetaM α := withCurrHeartbeats x

meta def HCtx.leaf (c : HCtx) (t o : Expr) : MetaM (Expr × Expr) := HCtx.step do
  let r ← unSome (← evalLit t o)
  if c.dry then return (r, mkConst ``True.intro)
  let p ← c.addThm (eqE t o r) (mkApp4 (mkConst (dxW `resB_sound)) t o r rflTrue)
  return (r, p)

meta def HCtx.compO (c : HCtx) (g t cs sh C : Expr) : Expr :=
  mkAppN (mkConstLv (dxNS ++ `evalCompDXG) c.pre) (c.pre.pop ++ #[g, t, cs, sh, C])

meta def HCtx.exprO (c : HCtx) (g t cs sh e : Expr) : Expr :=
  mkAppN (mkConst (dxNS ++ `evalExprDXG)) #[c.pre[3]!, g, t, cs, sh, e]

/-- Result and proof of the earlier cut `cn` (`cn.r` unfolded to its literal). -/
meta def HCtx.cutRes (c : HCtx) (cn : Name) : MetaM (Expr × Expr) := do
  let info ← getConstInfo (cn ++ `r)
  let some v := info.value? (allowOpaque := true) | throwError "cut {cn}: `{cn}.r` has no value"
  return (v.beta c.xs, mkAppN (mkConst (cn ++ `cert)) c.xs)

meta partial def hw (c : HCtx) (g t cs sh C0 : Expr) (path : Array Nat) :
    MetaM (Expr × Expr) := do
  if let some (_, cn) := c.cuts.find? (·.1 == path) then return ← c.cutRes cn
  if (← c.cnt.get) ≥ walkNodeCap then
    throwError "#dxhyb: walk exceeded the node cap ({walkNodeCap}); split with cuts"
  let C ← whnfK C0
  if c.target? == some path then
    c.found.set (some #[g, t, cs, sh, C])
    throwError "DXFOUND"
  let n? := compCtorS? C
  let onPath := match c.target? with | some p => isPrefixOf path p | none => false
  let cutBelow := c.cuts.any fun q => isPrefixOf path q.1
  let splittable := n? == some "bind" || n? == some "ite" || n? == some "caseOpt" ||
    n? == some "caseSum"
  let split ← if splittable && (onPath || cutBelow) then pure true
    else if splittable then pure ((← countN C c.cap) > c.cap)
    else pure false
  if !split then
    if onPath then throwError "#dxhyb: target path passes through a leaf ({n?}) at {path}"
    let t1 ← IO.monoMsNow
    let res ← c.leaf t (c.compO g t cs sh C0)
    dxlog s!"leaf {path} {n?} {(← IO.monoMsNow) - t1}ms T={(← IO.monoMsNow) - c.t0}"
    return res
  let as := C.getAppArgs
  let a (k : Nat) := as[as.size - k]!
  let pre5 := c.pre.pop
  let sig := c.sig
  let (rsym, mkPf) ← match n? with
  | some "bind" => do
    let u := a 4; let c1 := a 2; let k := a 1
    let (r1, p1) ← hw c g u cs sh c1 (path.push 0)
    let (q1, s1, t1) ← mkProj2 r1
    let (r2, p2) ← hw c (listCons c.tyT g u) t t1 (consSh u g s1 sh) k (path.push 1)
    let (q2, s2, t2) ← mkProj2 r2
    let L := mkConstLv (dxW `w_bind) c.pre
    pure (mkRes t (padd q1 q2) s2 t2,
      fun r hr => mkAppN L (pre5 ++ #[g, u, t, cs, sh, c1, k, r1, r2, r, p1, p2, hr]))
  | some "ite" => do
    let b := a 3; let c1 := a 2; let d := a 1
    let tb := mkApp (mkConst ``ReductionDsl.Ty.bool) sig
    let (rb, pb) ← c.leaf tb (c.exprO g tb cs sh b)
    let (qb, _, cb) ← mkProj2 rb
    let (rc, pc) ← hw c g t cb sh c1 (path.push 0)
    let (qc, sc, cc) ← mkProj2 rc
    let (rd, pd) ← hw c g t cc sh d (path.push 1)
    let (qd, sd, cd) ← mkProj2 rd
    let L := mkConstLv (dxW `w_ite) c.pre
    pure (mkRes t (padd qb (pmax qc qd)) (joinE t sc sd) cd,
      fun r hr => mkAppN L (pre5 ++ #[g, t, cs, sh, b, c1, d, rb, rc, rd, r, pb, pc, pd, hr]))
  | some "caseOpt" => do
    let el := a 5; let e := a 3; let nn := a 2; let s := a 1
    let tOpt := mkApp2 (mkConst ``ReductionDsl.Ty.opt) sig el
    let (re, pe) ← c.leaf tOpt (c.exprO g tOpt cs sh e)
    let (qe, se, ce) ← mkProj2 re
    let (rn, pn) ← hw c g t ce sh nn (path.push 0)
    let (qn, sn, cn) ← mkProj2 rn
    let (rs, ps) ← hw c (listCons c.tyT g el) t cn (consSh el g se sh) s (path.push 1)
    let (qs, ss, cs2) ← mkProj2 rs
    let L := mkConstLv (dxW `w_caseOpt) c.pre
    pure (mkRes t (padd qe (pmax qn qs)) (joinE t sn ss) cs2,
      fun r hr => mkAppN L (pre5 ++ #[g, el, t, cs, sh, e, nn, s, re, rn, rs, r, pe, pn, ps, hr]))
  | some "caseSum" => do
    let ta := a 6; let tb := a 5; let e := a 3; let l := a 2; let rr := a 1
    let ts := mkApp3 (mkConst ``ReductionDsl.Ty.sum) sig ta tb
    let (re, pe) ← c.leaf ts (c.exprO g ts cs sh e)
    let (qe, se, ce) ← mkProj2 re
    unless se.isAppOfArity ``Prod.mk 4 do throwError "caseSum: shape not Prod.mk"
    let sa := se.appFn!.appArg!; let sb := se.appArg!
    let (rl, pl) ← hw c (listCons c.tyT g ta) t ce (consSh ta g sa sh) l (path.push 0)
    let (ql, sl, cl) ← mkProj2 rl
    let (rr2, pr) ← hw c (listCons c.tyT g tb) t cl (consSh tb g sb sh) rr (path.push 1)
    let (qr, sr, cr) ← mkProj2 rr2
    let L := mkConstLv (dxW `w_caseSum) c.pre
    pure (mkRes t (padd qe (pmax ql qr)) (joinE t sl sr) cr,
      fun r hr => mkAppN L (pre5 ++ #[g, ta, tb, t, cs, sh, e, l, rr, re, rl, rr2, r, pe, pl, pr,
        hr]))
  | _ => throwError "hw: unreachable"
  -- normalise the assembled result to a literal, so later leaves never re-evaluate symbolic
  -- `join`/`add` trees
  HCtx.step do
    let r ← unSome (← evalLit t (someE t rsym))
    if c.dry then return (r, mkConst ``True.intro)
    -- `rsym = r` via the packed checker (`resB_sound`), not by kernel defeq of the symbolic
    -- `add`/`join` tree against the literal (that defeq can hit kernel deep recursion)
    let hr ← mkAppM ``Option.some.inj #[mkApp4 (mkConst (dxW `resB_sound)) t (someE t rsym) r rflTrue]
    let t1 ← IO.monoMsNow
    let p ← (try c.addThm (eqE t (c.compO g t cs sh C0) r) (mkPf r hr) catch ex =>
      throwError "hw: kernel rejected node {path} {n?}: {ex.toMessageData}")
    dxlog s!"node {path} {n?} kernel {(← IO.monoMsNow) - t1}ms T={(← IO.monoMsNow) - c.t0}"
    return (r, p)

/-! ## §5. Module cuts (`#dxcut`, per-node `dxwalk` engine)

`dxwalk` proves a program in one go; these commands split the same walk into several modules
along subtree boundaries. A *path* names a sub-program: the `i`-th `evalCompDXG` hypothesis of
the composition lemma `w_*` applied at a node is its child `i` (`bind`: `0 = c`, `1 = k`; `ite`:
`0, 1`; `caseOpt`: `0 = none`, `1 = some`; `caseSum`: `0 = inl`, `1 = inr`; …).

* `#dxcut N [p] (M [q])* fun xs => evalCompDXG …` walks from the root (no kernel checks; earlier
  cuts `M` supply their results) to the sub-program at path `p`, freezes its loop-caps, shape and
  program as `N.cs`, `N.sh`, `N.C`, and then proves it with the (kernel-checked, per-node) walk,
  adding the result `N.r` and `N.cert : ∀ xs, evalCompDXG … (N.cs xs) (N.sh xs) (N.C xs) = some
  (N.r xs)`. Siblings thread caps, so a later sibling's cut must import the earlier one.
* Composing cuts: use the glue form `#dxhyb N n (M [q])* fun xs => evalCompDXG …` (§4), which
  closes the sub-program at each path `q` by `M.cert` (the kernel checks that the frozen
  `M.cs/sh/C` agree with the actual ones when it checks the enclosing node). (The former
  `#dxcompose` is removed: without literal normalisation its final check can hit kernel deep
  recursion on large programs.)

Names are prefixed by the current namespace; private node theorems are `N.blk.*`. -/

meta def lctxFVars : MetaM (Array Expr) := do
  let lctx ← getLCtx
  return lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.toExpr

/-- The path-tracking walk. With `target? = some p` it is a navigation run: no kernel checks,
only the sub-programs needed to reach `p` are walked, and on reaching `p` it records the goal's
`evalCompDXG` term with its normalised caps / shape / program in `found` and throws. -/
meta partial def walk2 (pfx : Name) (nodes : IO.Ref Nat) (target? : Option (Array Nat))
    (cuts : Array (Array Nat × Name)) (found : IO.Ref (Option (Expr × Array Expr)))
    (path : Array Nat) (g : MVarId) : MetaM Unit := g.withContext do
  let gOrig := g
  nodes.modify (· + 1)
  if (← nodes.get) > 8192 then throwError "#dxcut: walk exceeded the node cap (8192)"
  let tgt ← ph "inst-tgt" (instantiateMVars (← g.getType))
  let some (ty, lhs, rhs) := tgt.eq? | throwError "walk: not an eq"
  unless lhs.isAppOfArity ``evalCompDXG 10 do
    leafSolve g; return
  if let some (_, cn) := cuts.find? (·.1 == path) then
    let xs ← lctxFVars
    let some (_, r) := rhs.app2? ``Option.some | throwError "cut {cn}: rhs not `some _`"
    unless r.isMVar do throwError "cut {cn}: rhs not `some ?r`"
    r.mvarId!.assign (mkAppN (mkConst (cn ++ `r)) xs)
    g.assign (mkAppN (mkConst (cn ++ `cert)) xs)
    return
  let args := lhs.getAppArgs
  let cs ← ph "knf-cs" (knfM args[7]!)
  let sh ← ph "knf-sh" (knfM args[8]!)
  let C ← match Kernel.whnf (← getEnv) (← getLCtx) args[9]! with
    | .ok v => pure v
    | .error _ => throwError "walk: kernel whnf C failed"
  if target? == some path then
    found.set (some (lhs, #[cs, sh, C]))
    throwError "DXFOUND"
  let lhs' := mkAppN lhs.getAppFn (args.set! 7 cs |>.set! 8 sh |>.set! 9 C)
  let lemName? : Option Name := match compCtorS? C with
    | some "bind" => some ``w_bind
    | some "ite" => some ``w_ite
    | some "caseOpt" => some ``w_caseOpt
    | some "caseSum" => some ``w_caseSum
    | some "iter" => some ``w_iter
    | some "foldM" => some ``w_foldM
    | _ => none
  match lemName? with
  | none =>
    if let some tp := target? then
      unless isPrefixOf path tp do
        -- a leaf that only feeds the target through its result: normalise it unchecked
        let g' ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [← getLevel ty]) ty lhs' rhs)
        leafSolve g'.mvarId!
        g.assign g'
        return
      throwError "walk: target path {tp} passes through a leaf at {path}"
    let g' ← ph "mkleaf" (mkFreshExprMVar (mkApp3 (mkConst ``Eq [← getLevel ty]) ty lhs' rhs))
    ph "leafSolve" (leafSolve g'.mvarId!)
    g.assign g'
  | some ln =>
    let ty0 ← instantiateMVars (← g.getType)
    let g0 ← mkFreshExprMVar ty0
    let lem ← mkConstWithFreshMVarLevels ln
    let (ms, bis, concl) ← forallMetaTelescope (← inferType lem)
    let some (_, cl, cr) := concl.eq? | throwError "walk: bad lemma"
    ph "fomatch-cl" (fomatch cl lhs')
    ph "fomatch-cr" (fomatch cr rhs)
    g0.mvarId!.assign (mkAppN lem ms)
    let mut ci := 0
    for m in ms, bi in bis do
      if bi.isExplicit then
        let mv := m.mvarId!
        let mty ← instantiateMVars (← mv.getType)
        let isComp := match mty.eq? with
          | some (_, a, _) => a.isAppOfArity ``evalCompDXG 10
          | none => false
        let childPath := if isComp then path.push ci else path
        if isComp then ci := ci + 1
        unless ← mv.isAssigned do
          walk2 pfx nodes target? cuts found childPath mv
    for m in ms do
      if !(← m.mvarId!.isAssigned) then
        throwError "walk: unassigned lemma arg {← inferType m} in {ln}"
    if target?.isSome then
      gOrig.assign g0
    else
      let tyF ← ph "inst-tyF" (instantiateMVars ty0)
      let pf ← ph "inst-pf" (instantiateMVars g0)
      let aux ← try ph "aux" (addThmRaw pfx tyF pf) catch ex =>
        throwError "walk: kernel rejected node {ln} at {path}: {ex.toMessageData}"
      gOrig.assign aux

/-- Add `n := fun xs => v` as an exposed abbreviation. -/
meta def addAbbrev (n : Name) (xs : Array Expr) (v : Expr) : MetaM Unit := do
  let vv ← mkLambdaFVars xs v
  let ty ← instantiateMVars (← inferType vv)
  withExporting <| addDecl (Declaration.defnDecl
    (mkDefinitionValEx n [] ty vv ReducibilityHints.abbrev DefinitionSafety.safe [n]))

/-- Prove `lhs = some ?r` (in context `xs`) with the kernel-checked walk; add `nm.r` (the
normalised result) and `nm.cert : ∀ xs, lhs = some (nm.r xs)`. -/
meta def proveAndAdd (nm : Name) (xs : Array Expr) (lhs : Expr)
    (cuts : Array (Array Nat × Name)) : MetaM Unit := do
  let α ← inferType lhs
  let rT := α.appArg!
  let rM ← mkFreshExprMVar rT
  let mkGoal (r : Expr) := mkApp3 (mkConst ``Eq [1]) α lhs (mkApp2 (mkConst ``Option.some [0]) rT r)
  let gM ← mkFreshExprMVar (mkGoal rM)
  let nodes ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  walk2 (nm ++ `blk) nodes none cuts (← IO.mkRef none) #[] gM.mvarId!
  addAbbrev (nm ++ `r) xs (← knfM (← instantiateMVars rM))
  let pf ← instantiateMVars gM
  let tyC ← mkForallFVars xs (mkGoal (mkAppN (mkConst (nm ++ `r)) xs))
  let pfC ← mkLambdaFVars xs pf
  addDecl (.thmDecl { name := nm ++ `cert, levelParams := [], type := tyC, value := pfC })
  logInfo m!"{nm}: {← nodes.get} nodes, {(← IO.monoMsNow) - t0} ms"

syntax dxcutspec := "(" ident " [" num,* "]" ")"
syntax dxpath := " [" num,* "]"

meta def elabCuts (cs : Array (TSyntax ``dxcutspec)) : TermElabM (Array (Array Nat × Name)) :=
  cs.mapM fun c => match c with
    | `(dxcutspec| ($n:ident [$ps,*])) => do
      let c ← realizeGlobalConstNoOverload (mkIdentFrom n (n.getId ++ `cert))
      return (ps.getElems.map (·.getNat), c.getPrefix)
    | _ => throwError "bad cut spec"

meta def elabBody (t : Term) : TermElabM Expr := do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

open Lean.Elab.Command (liftTermElabM)

meta def isFound (ex : Exception) : MetaM Bool := do
  return (← ex.toMessageData.toString) == "DXFOUND"

elab "#dxcut " nm:ident " [" ps:num,* "] " cs:dxcutspec* t:term : command =>
  liftTermElabM do
    let cuts ← elabCuts cs
    let e ← elabBody t
    lambdaTelescope e fun xs body => do
      let path : Array Nat := ps.getElems.map (·.getNat)
      let α ← inferType body
      let rM ← mkFreshExprMVar α.appArg!
      let gM ← mkFreshExprMVar
        (mkApp3 (mkConst ``Eq [1]) α body (mkApp2 (mkConst ``Option.some [0]) α.appArg! rM))
      let found ← IO.mkRef none
      let t0 ← IO.monoMsNow
      try walk2 (nm.getId ++ `nav) (← IO.mkRef 0) (some path) cuts found #[] gM.mvarId!
      catch ex => unless ← isFound ex do throw ex
      let navMs := (← IO.monoMsNow) - t0
      let some (lhs, st) ← found.get | throwError "#dxcut: path {path} not reached"
      logInfo m!"#dxcut {nm}: reached {path} ({compCtorName? st[2]!}) in {navMs} ms"
      let base := (← getCurrNamespace) ++ nm.getId
      addAbbrev (base ++ `cs) xs st[0]!
      addAbbrev (base ++ `sh) xs st[1]!
      addAbbrev (base ++ `C) xs st[2]!
      let a := lhs.getAppArgs
      let lhsC := mkAppN lhs.getAppFn (a.set! 7 (mkAppN (mkConst (base ++ `cs)) xs)
        |>.set! 8 (mkAppN (mkConst (base ++ `sh)) xs) |>.set! 9 (mkAppN (mkConst (base ++ `C)) xs))
      proveAndAdd base xs lhsC #[]

elab "#dxhyb " nm:ident capN:num tp?:(dxpath)? cs:dxcutspec* t:term : command =>
  liftTermElabM do
    let cuts ← elabCuts cs
    let path? : Option (Array Nat) ← match tp? with
      | some p => match p with
        | `(dxpath| [$ps,*]) => pure (some (ps.getElems.map (·.getNat)))
        | _ => throwError "#dxhyb: bad path"
      | none => pure none
    let e ← elabBody t
    lambdaTelescope e fun xs body => do
      unless body.isAppOfArity ``evalCompDXG 10 do
        throwError "#dxhyb: body is not `evalCompDXG H CH cs sh C`"
      let args := body.getAppArgs
      let pre := args[0:5].toArray.push body.getAppFn
      let base := (← getCurrNamespace) ++ nm.getId
      let t0 ← IO.monoMsNow
      let cntR ← IO.mkRef 0
      let foundR ← IO.mkRef none
      let tR := args[6]!
      let tyT ← inferType tR
      let c0 : HCtx := HCtx.mk pre xs (base ++ `blk) cntR capN.getNat t0 false none cuts foundR
        tyT tyT.appArg!
      let (lhsC, tC, r, p) ← match path? with
        | none =>
          let (r, p) ← hw c0 args[5]! tR args[7]! args[8]! args[9]! #[]
          pure (body, tR, r, p)
        | some path =>
          let cN := { c0 with dry := true, target? := some path }
          try discard <| hw cN args[5]! tR args[7]! args[8]! args[9]! #[]
          catch ex => unless ← isFound ex do throw ex
          let some #[g, t, cs, sh, C] ← c0.found.get | throwError "#dxhyb: path {path} not reached"
          logInfo m!"#dxhyb {nm}: reached {path} ({compCtorName? C}) in {(← IO.monoMsNow) - t0} ms"
          addAbbrev (base ++ `cs) xs cs
          addAbbrev (base ++ `sh) xs sh
          addAbbrev (base ++ `C) xs C
          let c2 := { c0 with cuts := cuts.filter fun q => isPrefixOf path q.1 && q.1 != path }
          let (r, p) ← hw c2 g t cs sh C path
          let lhsC := c0.compO g t (mkAppN (mkConst (base ++ `cs)) xs)
            (mkAppN (mkConst (base ++ `sh)) xs) (mkAppN (mkConst (base ++ `C)) xs)
          pure (lhsC, t, r, p)
      addAbbrev (base ++ `r) xs r
      let ty' ← mkForallFVars xs (eqE tC lhsC (mkAppN (mkConst (base ++ `r)) xs))
      let pf' ← mkLambdaFVars xs p
      withOptions (fun o => Elab.async.set o false) <|
        addDecl (.thmDecl { name := base ++ `cert, levelParams := [], type := ty', value := pf' })
      logInfo m!"{base}: {← c0.cnt.get} node theorems, {(← IO.monoMsNow) - t0} ms"

/-- `#dxspine d [p] fun xs => evalCompDXG …`: print the constructor spine (depth `d`) of the
sub-program at path `p` (diagnostic for choosing cut paths; `bind (ret _)` chains compressed). -/
meta partial def spine (C : Expr) (path : String) (depth : Nat) (lines : IO.Ref Nat) :
    MetaM Unit := do
  if (← lines.get) > 400 then return
  let C ← whnfK C
  let some n := compCtorS? C | logInfo m!"{path}: leaf"; return
  if n == "bind" then
    let c ← whnfK (childAt C 2)
    if compCtorS? c == some "ret" then
      let mut k := childAt C 1
      let mut p := s!"{path}.1"
      let mut cnt : Nat := 1
      repeat
        let k' ← whnfK k
        if compCtorS? k' == some "bind" then
          let c' ← whnfK (childAt k' 2)
          if compCtorS? c' == some "ret" then
            k := childAt k' 1; p := s!"{p}.1"; cnt := cnt + 1
            continue
        break
      lines.modify (· + 1)
      logInfo m!"{path} let*{cnt}"
      spine k p depth lines
      return
  lines.modify (· + 1)
  logInfo m!"{path} {n}"
  if depth == 0 then return
  let mut i : Nat := 0
  for r in childRev n do
    spine (childAt C r) s!"{path}.{i}" (depth - 1) lines
    i := i + 1

elab "#dxspine " d:num " [" ps:num,* "] " t:term : command => liftTermElabM do
  let e ← elabBody t
  lambdaTelescope e fun _ body => do
    let mut C := body.getAppArgs[9]!
    let mut path := "r"
    for p in ps.getElems do
      let C' ← whnfK C
      let some n := compCtorS? C' | throwError "#dxspine: not a Comp ctor"
      C := childAt C' ((childRev n)[p.getNat]!)
      path := s!"{path}.{p.getNat}"
    spine C path d.getNat (← IO.mkRef 0)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk
