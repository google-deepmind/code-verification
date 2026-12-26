/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64

/-!
# Unified ML-KEM Architectural Proof Engine (`AutoMlKemEngine`)

Core sub-atom clone-transfer lemmas, spatial/BitVec combinators, and `MetaM` register-preservation
tactics (`mlkem_regs_refl`, `mlkem_regs_trans`, `mlkem_regs_eta`, `mlkem_keep_close`) shared
across all compressed ML-KEM-768 and Kyber-1024 proof clusters (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp SimdRegs
  ptsTo ptsToU128 ptsToUninit ptsTo_append regsOwn
)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement RelocSite relocSiteAt)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)

/-! ## 1. Universal Byte-Clone Transfer & Sub-Atom Lifting -/

/-- Relocate a single arbitrary `subId` to `baseAddr` while keeping all other atoms unchanged. -/
@[expose] def shiftPlFor (pl : LinkPlacement) (subId : AtomId) (baseAddr : BitVec 64) :
    LinkPlacement :=
  { pl with atomAddr := fun id => if id == subId then baseAddr else pl.atomAddr id }

theorem shiftPlFor_self (pl : LinkPlacement) (subId : AtomId) (baseAddr : BitVec 64) :
    (shiftPlFor pl subId baseAddr).atomAddr subId = baseAddr := by
  simp [shiftPlFor]

theorem shiftPlFor_other (pl : LinkPlacement) {subId id : AtomId} (baseAddr : BitVec 64)
    (hne : (id == subId) = false) :
    (shiftPlFor pl subId baseAddr).atomAddr id = pl.atomAddr id := by
  simp [shiftPlFor, beq_eq_false_iff_ne.mp hne]

/-- Transfer any `CodeAtomLoaded` subslice from `sub1` to `sub2` when both have empty relocs,
    alignment `4`, and identical bytes. -/
theorem codeAtomLoaded_retag {sub1 sub2 : CodeAtom} {pl1 pl2 : LinkPlacement}
    (hbytes : sub2.bytes = sub1.bytes)
    (hrel1 : sub1.relocs = []) (hrel2 : sub2.relocs = [])
    (hal1 : sub1.align = 4) (hal2 : sub2.align = 4)
    (haddr : pl2.atomAddr sub2.id = pl1.atomAddr sub1.id) :
    CodeAtomLoaded sub1 pl1 ⊢ CodeAtomLoaded sub2 pl2 := by
  unfold CodeAtomLoaded
  apply AtomSep.sepExists_elim; intro slice
  apply AtomSep.pure_sepConj_elim_left; intro hreal
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepExists_intro (fun s => ⌜AtomSep.ObjLink.codeAtomRealizesSlice sub2 pl2 s = true⌝ ∗
      AtomSep.codeAt (pl2.atomAddr sub2.id) s) slice)
  rw [haddr]
  refine AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)
  rcases sub1 with ⟨id1, dn1, al1, bs1, rel1⟩
  rcases sub2 with ⟨id2, dn2, al2, bs2, rel2⟩
  dsimp only at hbytes hrel1 hrel2 hal1 hal2 haddr
  subst hbytes hrel1 hrel2 hal1 hal2
  unfold AtomSep.ObjLink.codeAtomRealizesSlice at hreal ⊢
  rw [haddr]
  have hwords : ∀ k off rA rS,
      AtomSep.ObjLink.codeAtomRealizesWords ⟨id2, dn2, 4, bs2, []⟩ pl2 (pl1.atomAddr id1) k off rA rS =
      AtomSep.ObjLink.codeAtomRealizesWords ⟨id1, dn1, 4, bs2, []⟩ pl1 (pl1.atomAddr id1) k off rA rS := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro off rA rS
      match k with
      | 0 => rfl
      | 1 =>
        unfold AtomSep.ObjLink.codeAtomRealizesWords
        simp [AtomSep.ObjLink.relocSiteAt]
      | k' + 2 =>
        unfold AtomSep.ObjLink.codeAtomRealizesWords
        simp only [AtomSep.ObjLink.relaxableAdrpAddAt, AtomSep.ObjLink.relaxableGotPairAt,
          AtomSep.ObjLink.relaxableTlsIePairAt, AtomSep.ObjLink.relocSiteAt, List.find?_nil]
        rw [ih (k' + 1) (by omega)]
  dsimp only at hreal ⊢
  rw [hwords]
  exact hreal

/-- Extract any relocation-free `sub : CodeAtom` (with `align = 4`, `relocs = []`) from any
    `parentAtom` whose slice `(parentAtom.bytes.drop start).take len` equals `sub.bytes`. -/
theorem codeAtomLoaded_subslice_any {parentAtom sub : CodeAtom} {pl : LinkPlacement}
    {start len : Nat}
    (hbytes : sub.bytes = (parentAtom.bytes.drop start).take len)
    (hrelSub : sub.relocs = []) (halSub : sub.align = 4)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max parentAtom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ parentAtom.bytes.length := by decide)
    (hrel : parentAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    CodeAtomLoaded parentAtom pl ⊢
      CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) :=
  Entails.trans
    (codeAtomLoaded_subslice_noRelocs (idx := 0) (bs := sub.bytes) hbytes hlen4 hstart4 halign hbnd hrel)
    (codeAtomLoaded_retag rfl rfl hrelSub rfl halSub rfl)

/-- Lift a `Reaches` proof on a relocation-free `sub : CodeAtom` (`align = 4`, `relocs = []`) to
    ANY parent atom containing the exact same byte slice at `start .. start + len` (byte-clone
    transfer across ML-KEM / Kyber functions). -/
theorem reaches_clone_transfer_noRelocs
    {onExit : ProcessOutcome → Prop} {parentAtom sub : CodeAtom} {pl : LinkPlacement}
    {start entryOff exitOff : Nat} {Pre R : SepProp} {PostBody : SepProp}
    {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl ⊢
      CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hEntryPc : (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 entryOff =
      pl.atomAddr parentAtom.id + BitVec.ofNat 64 (start + entryOff))
    (hExitPc : (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 exitOff =
      pl.atomAddr parentAtom.id + BitVec.ofNat 64 (start + exitOff))
    (hRun : ∀ (plSub : LinkPlacement) (R' : SepProp),
      Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 exitOff)
        (CodeAtomLoaded sub plSub ∗ PostBody ∗ R') post →
      Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 entryOff)
        (CodeAtomLoaded sub plSub ∗ Pre ∗ R') post)
    (hNext : Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 (start + exitOff))
      (CodeAtomLoaded parentAtom pl ∗ PostBody ∗ R) post) :
    Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 (start + entryOff))
      (CodeAtomLoaded parentAtom pl ∗ Pre ∗ R) post := by
  have hDup : (CodeAtomLoaded parentAtom pl ∗ Pre ∗ R) ⊢
      (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        Pre ∗ (CodeAtomLoaded parentAtom pl ∗ R)) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl)]
    refine Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  rw [← hEntryPc]
  refine Reaches.mono_pre hDup ?_
  refine hRun (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start))
    (CodeAtomLoaded parentAtom pl ∗ R) ?_
  dsimp only [shiftPl]
  rw [hExitPc]
  refine Reaches.mono_pre ?_ hNext
  sep_perm

/-! ## 2. Shared Spatial, BUpd, & BitVec Combinators -/

theorem simd_eta (v : SimdRegs) :
    ({ v0 := v.v0, v1 := v.v1, v2 := v.v2, v3 := v.v3, v4 := v.v4, v5 := v.v5, v6 := v.v6, v7 := v.v7,
       v8 := v.v8, v9 := v.v9, v10 := v.v10, v11 := v.v11, v12 := v.v12, v13 := v.v13, v14 := v.v14, v15 := v.v15,
       v16 := v.v16, v17 := v.v17, v18 := v.v18, v19 := v.v19, v20 := v.v20, v21 := v.v21, v22 := v.v22, v23 := v.v23,
       v24 := v.v24, v25 := v.v25, v26 := v.v26, v27 := v.v27, v28 := v.v28, v29 := v.v29, v30 := v.v30, v31 := v.v31 } : SimdRegs) = v := by
  cases v; rfl

theorem bind_regs_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn rb ∗ Rest) post :=
  h rb rfl

theorem bv_movw_truncate16 (n : Nat) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n))) =
      BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

theorem bv_ofNat64_truncate16 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

theorem bv64_add_ofNat_eq (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem u128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 := by
  dsimp only [ptsToU128]
  have h16 : (leBytes128 v).length = 16 := AtomSep.length_leBytes128 v
  rw [← h16]
  exact AtomSep.ptsTo_uninit_of_full addr (leBytes128 v)

theorem bupd_pair {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (AtomSep.sepConj_mono h1 h2) (AtomSep.bupd_sepConj Q1 Q2)

theorem reaches_bupd_mid {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp} {rb : MachineRegs} {M1 M2 R : SepProp}
    {post : BitVec 64 → SepProp}
    (hupd : M1 ⊢ |==> M2)
    (hcont : Reaches onExit pc (C ∗ regsOwn rb ∗ M2 ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rb ∗ M1 ∗ R) post :=
  Reaches.bupd_left
    (bupd_pair (AtomSep.bupd_intro C)
      (bupd_pair (AtomSep.bupd_intro (regsOwn rb))
        (bupd_pair hupd (AtomSep.bupd_intro R))))
    hcont

theorem ptsTo_split_at (base : BitVec 64) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base .full (xs ++ ys) =
      (ptsTo base .full xs ∗ ptsTo (base + BitVec.ofNat 64 off) .full ys) := by
  rw [ptsTo_append (by omega), hxs]

theorem ptsTo_pair128_eq (addr : BitVec 64) {a1 b1 a2 b2 : BitVec 128}
    (ha : a1 = a2) (hb : b1 = b2) :
    ptsTo addr .full (leBytes128 a1 ++ leBytes128 b1) ⊢
      ptsTo addr .full (leBytes128 a2 ++ leBytes128 b2) := by
  cases ha; cases hb; exact Entails.refl _

theorem apply_seg_hnext {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {C : SepProp} {rb1 : MachineRegs} {MR1 MR2 : SepProp}
    {post : BitVec 64 → SepProp}
    (heq : MR1 = MR2)
    (hcont : Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR2) post) :
    Reaches onExit pc (C ∗ regsOwn rb1 ∗ MR1) post := by
  rw [heq]; exact hcont

/-! ## 3. Register-Preservation & `MachineRegs` Eta Tactics -/

section MetaTactics
open Lean Meta Elab Tactic

/-- Split all right-nested `And` goals into an array of leaf goals. -/
meta partial def splitAndGoals (g : MVarId) : MetaM (List MVarId) := do
  let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    let [g1, g2] ← g.apply (mkConst ``And.intro)
      | return [g]
    return (← splitAndGoals g1) ++ (← splitAndGoals g2)
  else
    return [g]

/-- Close any conjunction of `rfl` equalities (e.g., `FooKeep_refl`). -/
elab "mlkem_regs_refl" : tactic => withMainContext do
  let g ← getMainGoal
  let g ← g.withContext do
    let ty ← whnf (← instantiateMVars (← g.getType))
    g.change ty
  let leaves ← splitAndGoals g
  for leaf in leaves do
    leaf.withContext do
      let ty ← instantiateMVars (← leaf.getType)
      let some (_, lhs, _) := ty.eq?
        | throwError "mlkem_regs_refl: expected equality, got {ty}"
      leaf.assign (← mkEqRefl lhs)
  replaceMainGoal []

/-- Decompose a right-nested `And` hypothesis expression into `(proof, type)` leaves. -/
meta partial def collectAndHyps (e : Expr) (ty : Expr) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let tyW ← whnf ty
  if tyW.isAppOfArity ``And 2 then
    let p := tyW.getArg! 0
    let q := tyW.getArg! 1
    let acc1 ← collectAndHyps (mkApp3 (mkConst ``And.left) p q e) p acc
    collectAndHyps (mkApp3 (mkConst ``And.right) p q e) q acc1
  else
    return acc.push (e, tyW)

/-- Close any transitivity theorem for a `RegsPreserved` conjunction predicate (even with mixed
    updated-to-target and preserved-from-base fields) given `h1` and `h2`. -/
elab "mlkem_regs_trans" ppSpace h1Id:ident ppSpace h2Id:ident : tactic => withMainContext do
  let g0 ← getMainGoal
  let g1 ← g0.withContext do
    let ty ← whnf (← instantiateMVars (← g0.getType))
    g0.change ty
  g1.withContext do
    let lctx ← getLCtx
    let some d1 := lctx.findFromUserName? h1Id.getId
      | throwError "mlkem_regs_trans: unknown hypothesis {h1Id}"
    let some d2 := lctx.findFromUserName? h2Id.getId
      | throwError "mlkem_regs_trans: unknown hypothesis {h2Id}"
    let hyps1 ← collectAndHyps d1.toExpr d1.type #[]
    let hyps2 ← collectAndHyps d2.toExpr d2.type #[]
    -- Build map lhs -> (prf, rhs) for hyps1 and hyps2
    let leaves ← splitAndGoals g1
    let mut rem : List MVarId := []
    for leaf in leaves do
      let closed ← leaf.withContext do
        let tgt ← instantiateMVars (← leaf.getType)
        let some (_, lhs, rhs) := tgt.eq? | return false
        -- Direct match in hyps2 (updated field: rb2.x = target)
        for (p2, t2) in hyps2 do
          if let some (_, l2, r2) := t2.eq? then
            if (← isDefEq l2 lhs) && (← isDefEq r2 rhs) then
              leaf.assign p2
              return true
        -- Transitive match: p2 : rb2.x = rb1.x and p1 : rb1.x = rb0.x
        for (p2, t2) in hyps2 do
          if let some (_, l2, mid) := t2.eq? then
            if ← isDefEq l2 lhs then
              for (p1, t1) in hyps1 do
                if let some (_, l1, r1) := t1.eq? then
                  if (← isDefEq l1 mid) && (← isDefEq r1 rhs) then
                    leaf.assign (← mkEqTrans p2 p1)
                    return true
        return false
      if !closed then rem := rem ++ [leaf]
    replaceMainGoal rem

/-- Prove `rb = { rb with ... }` by `cases rb` (+ `cases simd` if needed) + `simp_all`. -/
macro "mlkem_regs_eta" : tactic =>
  `(tactic| (
    first
    | (cases rb; dsimp only at *; simp_all)
    | (cases rb; rename_i _simd; cases _simd; dsimp only at *; simp_all)))

/-- Close a conjunction of `rb'.field = ...` equalities after `rw [hrb']`. -/
macro "mlkem_keep_close" : tactic =>
  `(tactic| (
    repeat' constructor
    all_goals first | rfl | (symm; assumption) | assumption | exact simd_eta _))

end MetaTactics

end LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
