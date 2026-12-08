/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase
public meta import Lean
public meta import ProofLib

/-!
# Verified AtomSep / ARM64 Protobuf & State-Machine Proof Engine (`AutoProtoEngine`)

Foundational, zero-`Spqr`-dependency separation-logic combinators and proof-producing MetaM tactics
(`std3` axioms only; zero `sorry`, `axiom`, `native_decide`, `bv_decide`, or `unsafe`):

1. **Register Normalization (`auto_regs` / `auto_regs [...]`)**: expands `regsOwn rb` via ProofLib's
   `O(1)` `norm_regs` and automatically rewrites every `rb.<field> = val` hypothesis from the local
   context (plus optional user-supplied `rb = ...` or field equations) inside `regsOwn _`,
   replacing manual `have hrb : rb = { rb with ... } := by cases rb; ...; conv in regsOwn _ => rw [hrb]`.
2. **Contiguous Uninit & NEON Copy Combinators**: `ptsToQ`, `ptsTo_eq_ptsToQ`,
   `ptsTo_eq_ptsToQ_u64`, `stp128_split`, `stp64_split`, `uninitChunks`, `ptsToUninit_eq_chunks`,
   `uninit_merge2`, `uninit_merge3_sp`, `uninit_merge3_off`, `reaches_sep_replace`,
   `reaches_fold_eq`, `reaches_bupd_replace`, `reaches_uninit_ptsTo`, `reaches_uninit_u64`,
   `with_cur_rb`, `open_alloc_post_in`, and `bupd_sep`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoProtoEngine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs Reaches emp ptsTo ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_trans bupd_frame_l bupd_frame_r
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add ptsToUninit_merge_step
  length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (add_ofNat_bound bupd_sepConj_mono)

/-! ## §1. Core Separation-Logic, `Reaches`, & Allocator Combinators -/

theorem wt_trunc8_eq (wt : WireType) :
    (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by
  cases wt <;> rfl

theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

theorem leBytes128_len (q : BitVec 128) : (leBytes128 q).length = 16 := rfl

theorem pair64_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl

theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  bupd_sepConj_mono h1 h2

theorem u64_to_uninit (p w : BitVec 64) :
    ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64
  simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 w)

theorem reaches_sep_replace {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre A B R : SepProp} {post : BitVec 64 → SepProp}
    (hAB : A ⊢ B) (hsplit : Pre ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre (Entails.trans hsplit (sepConj_mono_left R hAB)) hk

theorem reaches_fold_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hsplit : Pre ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.mono_pre (Entails.trans hsplit (by rw [heq]; exact Entails.rfl)) hk

theorem reaches_bupd_replace {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre A B R : SepProp} {post : BitVec 64 → SepProp}
    (hupd : A ⊢ |==> B) (hsplit : Pre ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left R hupd) (bupd_frame_r B R))) hk

theorem reaches_uninit_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (raw : List (BitVec 8)) (n : Nat) (hlen : raw.length = n)
    (hsplit : Pre ⊢ ptsTo p .full raw ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) :
    Reaches onExit pc Pre post := by
  have hu : ptsTo p .full raw ⊢ |==> ptsToUninit p n := by
    simpa [hlen] using ptsTo_uninit_of_full p raw
  exact reaches_bupd_replace hu hsplit hk

theorem reaches_uninit_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (p w : BitVec 64)
    (hsplit : Pre ⊢ ptsToU64 p .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_bupd_replace (u64_to_uninit p w) hsplit hk

theorem reaches_forget_sp16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) {bs16 : List (BitVec 8)}
    (hlen : bs16.length = 16) (hsplit : P ⊢ ptsTo p .full bs16 ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post :=
  reaches_uninit_ptsTo p bs16 16 hlen hsplit hk

theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

theorem pure_sepConj_eq_exists (φ : Prop) (Q : SepProp) :
    (⌜φ⌝ ∗ Q) = (∃ₛ _ : φ, Q) := by
  apply AtomSep.Entails.antisymm
  · exact pure_sepConj_elim_left fun h => sepExists_intro (fun _ : φ => Q) h
  · exact sepExists_elim fun h => pure_sepConj_intro_left h Entails.rfl

theorem open_alloc_post_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rbAl : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (req physAvail slotsAvail : Nat)
    (hperm : P ⊢
      (⌜rbAl.x0 ≠ 0#64 ∧ rbAl.x0.toNat % 16 = 0 ∧
          rbAl.x0.toNat + req ≤ USER_VA_LIMIT ∧
          rbAl.x0.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit rbAl.x0 req ∗ m.Block rbAl.x0 req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R)
    (hk : ∀ dst : BitVec 64, dst = rbAl.x0 → dst ≠ 0#64 → dst.toNat + req ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rbAl ∗
          (ptsToUninit dst req ∗ m.Block dst req ∗
            m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => ?_
  exact hk rbAl.x0 rfl hne hbnd

/-! ## §2. Contiguous Uninit & NEON `stp` / `ptsToQ` Combinators -/

theorem merge_uninit_off {base : BitVec 64} {o1 o2 n1 n2 : Nat}
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]

theorem uninit_merge2 (sp o0 o1 : BitVec 64) (m n tot : Nat)
    (hm : m + n = tot := by rfl) (hlt : m + n ≤ 2 ^ 64 := by decide)
    (hoff : o0 + BitVec.ofNat 64 m = o1 := by rfl) :
    (ptsToUninit (sp + o0) m ∗ ptsToUninit (sp + o1) n) = ptsToUninit (sp + o0) tot := by
  subst hm hoff
  have h := ptsToUninit_merge_step (base := sp + o0) (m := m) (n := n) hlt
  rwa [BitVec.add_assoc] at h

theorem uninit_merge3_sp (sp o1 o2 : BitVec 64) (a b c tot : Nat)
    (habc : (a + b) + c = tot := by rfl)
    (hlt1 : a + b ≤ 2 ^ 64 := by decide) (hlt2 : (a + b) + c ≤ 2 ^ 64 := by decide)
    (ho1 : BitVec.ofNat 64 a = o1 := by rfl) (ho2 : BitVec.ofNat 64 (a + b) = o2 := by rfl) :
    (ptsToUninit sp a ∗ ptsToUninit (sp + o1) b ∗ ptsToUninit (sp + o2) c) = ptsToUninit sp tot := by
  subst habc ho1 ho2
  rw [← sepConj_assoc, ptsToUninit_merge_step hlt1, ptsToUninit_merge_step hlt2]

theorem uninit_merge3_off (sp o0 o1 o2 : BitVec 64) (a b c tot : Nat)
    (habc : (a + b) + c = tot := by rfl)
    (hlt1 : a + b ≤ 2 ^ 64 := by decide) (hlt2 : (a + b) + c ≤ 2 ^ 64 := by decide)
    (ho1 : o0 + BitVec.ofNat 64 a = o1 := by rfl)
    (ho2 : o0 + BitVec.ofNat 64 (a + b) = o2 := by rfl) :
    (ptsToUninit (sp + o0) a ∗ ptsToUninit (sp + o1) b ∗ ptsToUninit (sp + o2) c) =
      ptsToUninit (sp + o0) tot := by
  subst habc ho1 ho2
  have h1 := ptsToUninit_merge_step (base := sp + o0) (m := a) (n := b) hlt1
  have h2 := ptsToUninit_merge_step (base := sp + o0) (m := a + b) (n := c) hlt2
  rw [BitVec.add_assoc] at h1 h2
  rw [← sepConj_assoc, h1, h2]

theorem add_ofNat_bound_explicit {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 :=
  add_ofNat_bound hbnd

theorem stp128_split (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 0x10#64) .full (leBytes128 b)) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b)
    (by rw [length_leBytes128, length_leBytes128]; decide)
  rw [length_leBytes128] at h; exact h

theorem stp64_split (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [length_leBytes64, length_leBytes64]; decide)
  rw [length_leBytes64] at h; exact h

/-! ## §3. Proof-Producing MetaM Tactics (`auto_regs`, `reaches_replace`, ...) -/

section AutoProtoEngineTactics

open Lean Meta Elab Tactic

/-- Extract the argument `arg` if `e` is a 1-argument `AtomSep.*` projection applied to `arg`. -/
private meta def asAtomSepProj1? (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const n _ => if n.getRoot == `AtomSep && e.getAppNumArgs == 1 then some (e.getArg! 0) else none
  | _ => none

/-- Collect local hypotheses whose type is `(MachineRegs.<field> rb) = val` or
    `val = (MachineRegs.<field> rb)` for the `MachineRegs` expression `rb` inside `regsOwn rb`,
    returning syntax lemmas suitable for `simp only [...]` inside `regsOwn _`. -/
private meta def collectRegFieldEqs (rb : Expr) : TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  let lctx ← getLCtx
  let mut lemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if let some arg := asAtomSepProj1? lhs then
        if ← isDefEq arg rb then
          let id := mkIdent ldecl.userName
          lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $id:term))
      else if let some arg := asAtomSepProj1? rhs then
        if ← isDefEq arg rb then
          let id := mkIdent ldecl.userName
          lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| ← $id:term))
  return lemmas

/-- Find the `MachineRegs` argument of the first `AtomSep.regsOwn` in the current goal. -/
private meta def findRegsOwnArg? (goal : MVarId) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← goal.getType)
  let found ← IO.mkRef (none : Option Expr)
  let _ ← Meta.forEachExpr ty fun e => do
    if (← found.get).isNone then
      if e.isAppOfArity ``AtomSep.regsOwn 1 then
        found.set (some (e.getArg! 0))
  found.get

/-- `auto_regs` expands `regsOwn rb` using ProofLib's `norm_regs` and automatically rewrites all
    `rb.<field> = val` (and `val = rb.<field>`) equalities in the local context inside `regsOwn _`.
    `auto_regs [e1, e2, ...]` additionally applies the supplied rewrite rules (e.g., `v1Regs_norm h`,
    extra field equalities, or `BitVec` simplifications) inside `regsOwn _`. -/
syntax (name := autoRegsBareTac) "auto_regs" : tactic
syntax (name := autoRegsWithTac) "auto_regs" ppSpace "[" term,* "]" : tactic

@[tactic autoRegsBareTac]
meta def evalAutoRegsBare : Tactic := fun stx => withRef stx <| withMainContext do
  let g ← getMainGoal
  let some rb ← findRegsOwnArg? g
    | throwError "auto_regs: no AtomSep.regsOwn found in goal"
  let eqLemmas ← collectRegFieldEqs rb
  evalTactic (← `(tactic| norm_regs))
  if !eqLemmas.isEmpty then
    evalTactic (← `(tactic| conv in AtomSep.regsOwn _ => simp only [$eqLemmas,*]))

@[tactic autoRegsWithTac]
meta def evalAutoRegsWith : Tactic := fun stx => withRef stx <| withMainContext do
  match stx with
  | `(tactic| auto_regs [$[$ts],*]) =>
    let g ← getMainGoal
    let some rb ← findRegsOwnArg? g
      | throwError "auto_regs: no AtomSep.regsOwn found in goal"
    let mut preRws : Array (TSyntax `term) := #[]
    let mut simpExtras : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
    for t in ts do
      let e ← elabTerm t none
      let ty ← instantiateMVars (← inferType e)
      if let some (_, lhs, _) := ty.eq? then
        if ← isDefEq lhs rb then
          preRws := preRws.push t
        else
          simpExtras := simpExtras.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
      else
        simpExtras := simpExtras.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
    for pr in preRws do
      evalTactic (← `(tactic| conv in AtomSep.regsOwn _ => rw [$pr:term]))
    let eqLemmas ← collectRegFieldEqs rb
    evalTactic (← `(tactic| norm_regs))
    let allLemmas := eqLemmas ++ simpExtras
    if !allLemmas.isEmpty then
      evalTactic (← `(tactic| conv in AtomSep.regsOwn _ => simp only [$allLemmas,*]))
  | _ => throwUnsupportedSyntax

/-- `reaches_replace h` replaces a sub-resource `A` in a `Reaches` goal using `h : A ⊢ B`
    (with automatic framing via `sep_frame`). -/
macro "reaches_replace " h:term : tactic =>
  `(tactic| apply LibsignalBinary.Proofs.Spqr.AutoProtoEngine.reaches_sep_replace $h (by sep_frame; try exact AtomSep.Entails.rfl))

/-- `reaches_replace_eq h` replaces a sub-resource `A` in a `Reaches` goal using `h : A = B`. -/
macro "reaches_replace_eq " h:term : tactic =>
  `(tactic| apply LibsignalBinary.Proofs.Spqr.AutoProtoEngine.reaches_fold_eq $h (by sep_frame; try exact AtomSep.Entails.rfl))

/-- `reaches_bupd_with h` applies a view-shift `h : A ⊢ |==> B` inside a `Reaches` goal. -/
macro "reaches_bupd_with " h:term : tactic =>
  `(tactic| apply LibsignalBinary.Proofs.Spqr.AutoProtoEngine.reaches_bupd_replace $h (by sep_frame; try exact AtomSep.Entails.rfl))

end AutoProtoEngineTactics

end LibsignalBinary.Proofs.Spqr.AutoProtoEngine
