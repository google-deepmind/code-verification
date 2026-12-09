/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import

/-!
# Syntactic `sepBig` Permutation & Sponge Frame Matchers (`FromSeedKpMatch`)

Provides `kp_prep_entry` and `kp_memset_fast2` using direct `O(N)` syntactic `AtomSep.sepBig`
entailment construction (`proveSepPermFast`) without bare `FVar` substitution
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch

theorem kp_sep_assoc (P Q R : AtomSep.SepProp) : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R) := by
  rw [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
theorem kp_sep_unassoc (P Q R : AtomSep.SepProp) : P ∗ (Q ∗ R) ⊢ (P ∗ Q) ∗ R := by
  rw [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
theorem kp_sep_swap_head (A B R : AtomSep.SepProp) : A ∗ (B ∗ R) ⊢ B ∗ (A ∗ R) := by
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm A B, AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
theorem kp_sep_swap_pair (A B : AtomSep.SepProp) : A ∗ B ⊢ B ∗ A := by
  rw [AtomSep.sepConj_comm]; exact AtomSep.Entails.refl _
theorem kp_sep_dup_head (P R : AtomSep.SepProp) [AtomSep.SepPersistent P] : P ∗ R ⊢ P ∗ (P ∗ R) := by
  rw [← AtomSep.sepConj_assoc, ← AtomSep.pers_dup P]; exact AtomSep.Entails.refl _
theorem kp_sep_dup_single (P : AtomSep.SepProp) [AtomSep.SepPersistent P] : P ⊢ P ∗ P := by
  rw [← AtomSep.pers_dup P]; exact AtomSep.Entails.refl _
theorem kp_cast_entails (P Q : AtomSep.SepProp) (h : P ⊢ Q) : P ⊢ Q := h

theorem reaches_exit_sub_id {onExit : Arm64.Process.ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : AtomSep.ObjLink.LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {P' : AtomSep.SepProp} {rb' : AtomSep.MachineRegs} {post : BitVec 64 → AtomSep.SepProp}
    (sub : AtomSep.ObjLink.CodeAtom)
    (hsub : sub = LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.subAtom idx bs)
    (hlink : LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase.SubLink atom pl start pl')
    (hend : start + stopOff = endOff)
    (hcont : AtomSep.Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (AtomSep.ObjLink.CodeAtomLoaded atom pl ∗ AtomSep.regsOwn rb' ∗ P') post) :
    AtomSep.Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (AtomSep.ObjLink.CodeAtomLoaded sub pl' ∗ AtomSep.regsOwn rb' ∗
       AtomSep.ObjLink.CodeAtomLoaded atom pl ∗ P') post := by
  exact LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase.reaches_exit_named_subAtom
    sub hsub hlink hend hcont rfl

open Lean Meta Elab Tactic
open AtomSep.SymExecImpl (parseAtomPc? evalClosedNat? evalClosedBitVecNat?)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (FromSeedLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot regsOwn_entails_of_eq ptsTo_leBytes128_eq drop_discarded_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (step_kp_memset step_kp_memcpy)

meta def getExprAt (xs : Array Expr) (i : Nat) : Expr := xs[i]?.getD (mkConst ``AtomSep.emp)


meta def gprNames32KpM : List Name := [
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4, ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7,
  ``Arm64.Reg.x8, ``Arm64.Reg.x9, ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14, ``Arm64.Reg.x15,
  ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19, ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23,
  ``Arm64.Reg.x24, ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29, ``Arm64.Reg.x30, ``Arm64.Reg.sp]

meta def readReg64FastKp (rbExpr regExpr : Expr) : MetaM Expr := do
  let r := regExpr.cleanupAnnotations
  if r.isConstOf ``Arm64.Reg.xzr then return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if r.isConstOf ``Arm64.Reg.sp then return (rbC.getArg! 31)
    if r.isAppOfArity ``Arm64.Reg.gpr 1 then
      if let some kv ← evalClosedBitVecNat? 5 ((r.getArg! 0)) then
        if kv.toNat < 31 then return (rbC.getArg! kv.toNat)
    if let some idx := r.constName?.bind gprNames32KpM.idxOf? then return (rbC.getArg! idx)
  let raw := mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr regExpr
  return (← withReducible (some <$> whnf raw)).getD raw

meta def evalBv64LitKp? (e : Expr) : MetaM (Option (BitVec 64)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← evalClosedNat? ((ec.getArg! 1)) then return some (BitVec.ofNat 64 n)
  evalClosedBitVecNat? 64 e

meta def asBv64AddPairKpM? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then some ((c.getArg! 4), (c.getArg! 5))
  else if c.isAppOfArity ``Add.add 4 then some ((c.getArg! 2), (c.getArg! 3))
  else none

meta partial def decompAddr64KpM (e : Expr) (fuel : Nat := 6) : MetaM (Expr × BitVec 64) := do
  if fuel == 0 then return (e.cleanupAnnotations, 0#64)
  if let some (lhs, rhs) := asBv64AddPairKpM? e then
    if let some k ← evalBv64LitKp? rhs then
      let (root, k0) ← decompAddr64KpM lhs (fuel - 1); return (root, k0 + k)
  return (e.cleanupAnnotations, 0#64)

meta def sameAddr64Fast (a1 a2 : Expr) : MetaM Bool := do
  if a1 == a2 then return true
  let (r1, o1) ← decompAddr64KpM a1; let (r2, o2) ← decompAddr64KpM a2
  if r1 == r2 then return o1 == o2
  if r1.isFVar && r2.isFVar then return false
  if (← withReducible (isDefEq r1 r2)) then return o1 == o2
  withReducible (isDefEq a1 a2)

meta def collectSepAtomsKp : Nat → Expr → Array Expr
  | 0, e => #[e]
  | fuel + 1, e =>
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``AtomSep.sepConj 2 then
      collectSepAtomsKp fuel ((ec.getArg! 0)) ++ collectSepAtomsKp fuel ((ec.getArg! 1))
    else if ec.isConstOf ``AtomSep.emp then #[] else #[e]

meta def mkSepChainKp (atoms : Array Expr) : Expr :=
  if atoms.size == 0 then mkConst ``AtomSep.emp
  else (List.range (atoms.size - 1)).foldr
    (fun i acc => mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt atoms i) acc) (getExprAt atoms (atoms.size - 1))

meta def appendSepRightKp : Nat → Expr → Expr → Expr
  | 0, t, rf => mkApp2 (mkConst ``AtomSep.sepConj) t rf
  | fuel + 1, t, rf =>
    let tc := t.cleanupAnnotations
    if tc.isAppOfArity ``AtomSep.sepConj 2 then
      mkApp2 (mkConst ``AtomSep.sepConj) ((tc.getArg! 0)) (appendSepRightKp fuel ((tc.getArg! 1)) rf)
    else mkApp2 (mkConst ``AtomSep.sepConj) t rf

meta def parsePtsTo128Kp? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.ptsTo 3 && ((ec.getArg! 1)).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full &&
     ((ec.getArg! 2)).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
    some (ec.getArg! 0, (ec.getArg! 2).cleanupAnnotations.getArg! 0)
  else none

meta def findRegsRbKp? : Nat → Expr → Option Expr
  | 0, _ => none
  | fuel + 1, e =>
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``AtomSep.sepConj 2 then
      (findRegsRbKp? fuel ((ec.getArg! 0))).orElse fun _ => findRegsRbKp? fuel ((ec.getArg! 1))
    else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some ((ec.getArg! 0)) else none

meta def rewriteTreeKpFast : Nat → Expr → Expr → Array Expr → Array (Expr × Expr) →
    MetaM (Expr × Expr × Array MVarId)
  | 0, e, _, _, _ => return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
  | fuel + 1, e, rbTarget, scratchAddrs, laneTargets => do
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``AtomSep.sepConj 2 then
      let (p, q) := ((ec.getArg! 0), (ec.getArg! 1))
      let (p', hp, gs1) ← rewriteTreeKpFast fuel p rbTarget scratchAddrs laneTargets
      let (q', hq, gs2) ← rewriteTreeKpFast fuel q rbTarget scratchAddrs laneTargets
      return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
        mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq], gs1 ++ gs2)
    else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
      let rbAct := (ec.getArg! 0)
      let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq rbAct rbTarget)
      return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
        mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq], #[mEq.mvarId!])
    else if let some (addr, actVal) := parsePtsTo128Kp? ec then
      for sAddr in scratchAddrs do
        if (← sameAddr64Fast addr sAddr) then
          let out := mkApp (mkConst ``scratchSlot) sAddr
          let raw := mkApp2 (mkConst ``ptsTo_to_scratchSlot) addr actVal
          return (out, if addr == sAddr then raw else mkApp3 (mkConst ``kp_cast_entails) e out raw, #[])
      for (lAddr, tgtVal) in laneTargets do
        if (← sameAddr64Fast addr lAddr) then
          let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
          let out := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
          let raw := mkAppN (mkConst ``ptsTo_leBytes128_eq) #[addr, actVal, tgtVal, mEq]
          return (out, if addr == lAddr then raw else mkApp3 (mkConst ``kp_cast_entails) e out raw, #[mEq.mvarId!])
      return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
    else if ec.isAppOfArity ``scratchSlot 1 then
      let addr := (ec.getArg! 0)
      for sAddr in scratchAddrs do
        if (← sameAddr64Fast addr sAddr) then
          let out := mkApp (mkConst ``scratchSlot) sAddr
          let raw := mkApp (mkConst ``AtomSep.Entails.refl) out
          return (out, if addr == sAddr then raw else mkApp3 (mkConst ``kp_cast_entails) e out raw, #[])
      return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
    else if ec.isAppOfArity ``AtomSep.ptsTo 3 && ((ec.getArg! 1)).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.discarded then
      return (mkConst ``AtomSep.emp, mkApp2 (mkConst ``drop_discarded_ptsTo) ((ec.getArg! 0)) ((ec.getArg! 2)), #[])
    else return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])

meta partial def appendRightFwdKp (xs : Array Expr) (px py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let out := mkApp2 (mkConst ``AtomSep.sepConj) px py
    (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let a := px.getArg! 0
    let pxTail := px.getArg! 1
    let (tailOut, hRec) := appendRightFwdKp (xs.extract 1 xs.size) pxTail py
    let out := mkApp2 (mkConst ``AtomSep.sepConj) a tailOut
    let h1 := mkApp3 (mkConst ``kp_sep_assoc) a pxTail py
    let h2 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, mkApp2 (mkConst ``AtomSep.sepConj) pxTail py, tailOut, hRec]
    (out, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[mkApp2 (mkConst ``AtomSep.sepConj) px py,
        mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) pxTail py), out, h1, h2])

meta partial def appendRightBwdKp (xs : Array Expr) (px py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let out := mkApp2 (mkConst ``AtomSep.sepConj) px py
    (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let a := px.getArg! 0
    let pxTail := px.getArg! 1
    let (tailIn, hRec) := appendRightBwdKp (xs.extract 1 xs.size) pxTail py
    let inE := mkApp2 (mkConst ``AtomSep.sepConj) a tailIn
    let out := mkApp2 (mkConst ``AtomSep.sepConj) px py
    let h1 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, tailIn, mkApp2 (mkConst ``AtomSep.sepConj) pxTail py, hRec]
    let h2 := mkApp3 (mkConst ``kp_sep_unassoc) a pxTail py
    (inE, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[inE, mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) pxTail py), out, h1, h2])

meta partial def reassocToRightKp (e : Expr) : Array Expr × Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let (p, q) := ((ec.getArg! 0), (ec.getArg! 1))
    let (xs, px, hp) := reassocToRightKp p
    let (ys, py, hq) := reassocToRightKp q
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, px, q, py, hp, hq]
    let (out, hApp) := appendRightFwdKp xs px py
    (xs ++ ys, out, mkAppN (mkConst ``AtomSep.Entails.trans) #[e, mkApp2 (mkConst ``AtomSep.sepConj) px py, out, hMono, hApp])
  else (#[e], e, mkApp (mkConst ``AtomSep.Entails.refl) e)

meta partial def reassocFromRightKp (e : Expr) : Array Expr × Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let (p, q) := ((ec.getArg! 0), (ec.getArg! 1))
    let (xs, px, hp) := reassocFromRightKp p
    let (ys, py, hq) := reassocFromRightKp q
    let (inE, hApp) := appendRightBwdKp xs px py
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[px, p, py, q, hp, hq]
    (xs ++ ys, inE, mkAppN (mkConst ``AtomSep.Entails.trans) #[inE, mkApp2 (mkConst ``AtomSep.sepConj) px py, e, hApp, hMono])
  else (#[e], e, mkApp (mkConst ``AtomSep.Entails.refl) e)

meta partial def pullIdxFrontKp (xs : Array Expr) (xsChain : Expr) (idx : Nat) :
    Array Expr × Expr × Expr :=
  if idx == 0 || xs.size <= 1 then
    (xs, xsChain, mkApp (mkConst ``AtomSep.Entails.refl) xsChain)
  else
    let head := xsChain.getArg! 0
    let tailOrig := xsChain.getArg! 1
    let tail := xs.extract 1 xs.size
    let (pulledTail, tailNew, hTail) := pullIdxFrontKp tail tailOrig (idx - 1)
    let pulled := getExprAt pulledTail 0
    let rest := pulledTail.extract 1 pulledTail.size
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[head, tailOrig, tailNew, hTail]
    if rest.isEmpty then
      let outChain := mkApp2 (mkConst ``AtomSep.sepConj) pulled head
      let hSwap := mkApp2 (mkConst ``kp_sep_swap_pair) head pulled
      (#[pulled, head], outChain, mkAppN (mkConst ``AtomSep.Entails.trans)
        #[xsChain, mkApp2 (mkConst ``AtomSep.sepConj) head tailNew, outChain, hMono, hSwap])
    else
      let restChain := tailNew.getArg! 1
      let outChain := mkApp2 (mkConst ``AtomSep.sepConj) pulled (mkApp2 (mkConst ``AtomSep.sepConj) head restChain)
      let hSwap := mkApp3 (mkConst ``kp_sep_swap_head) head pulled restChain
      (#[pulled, head] ++ rest, outChain, mkAppN (mkConst ``AtomSep.Entails.trans)
        #[xsChain, mkApp2 (mkConst ``AtomSep.sepConj) head tailNew, outChain, hMono, hSwap])

meta def mayBePersistentAtomKp (e : Expr) : Bool :=
  let ec := e.cleanupAnnotations
  ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 ||
  ec.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 ||
  ec.isAppOfArity ``FromSeedLoadedCtx 1 ||
  (ec.isAppOfArity ``AtomSep.ptsTo 3 && (ec.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.discarded)

meta def matchAtomFastKp (s t : Expr) : MetaM Bool := do
  let sc := s.cleanupAnnotations
  let tc := t.cleanupAnnotations
  if sc == tc then return true
  if sc.getAppFn != tc.getAppFn || sc.getAppNumArgs != tc.getAppNumArgs then return false
  if sc.isAppOfArity ``AtomSep.ptsTo 3 || sc.isAppOfArity ``AtomSep.ptsToUninit 2 || sc.isAppOfArity ``scratchSlot 1 then
    if !(sc.getArg! 0).hasExprMVar && !(tc.getArg! 0).hasExprMVar then
      unless (← sameAddr64Fast (sc.getArg! 0) (tc.getArg! 0)) do return false
  withReducible (isDefEq s t)

meta partial def permRightChainsKp (src : Array Expr) (srcChain : Expr)
    (tgt : Array Expr) (tgtChain : Expr) : MetaM Expr := do
  if tgt.isEmpty then return mkApp (mkConst ``AtomSep.Entails.refl) srcChain
  let t0 := getExprAt tgt 0
  let t0c := t0.cleanupAnnotations
  let mut foundIdx? : Option Nat := none
  for i in [0 : src.size] do
    if (getExprAt src i).cleanupAnnotations == t0c then foundIdx? := some i; break
  if foundIdx?.isNone then
    for i in [0 : src.size] do
      if (← matchAtomFastKp (getExprAt src i) t0) then foundIdx? := some i; break
  let some idx := foundIdx? | throwError "proveSepPermFast: unmatched RHS atom:\n  {t0}"
  let (pulledArr0, pulledChain0, hPull0) := pullIdxFrontKp src srcChain idx
  let p0 := getExprAt pulledArr0 0
  let srcRest0 := pulledArr0.extract 1 pulledArr0.size
  let tgtRest := tgt.extract 1 tgt.size
  let mayPers := mayBePersistentAtomKp p0
  let hasInSrc ← if !mayPers then Pure.pure false else srcRest0.anyM fun s => matchAtomFastKp s t0
  let needDup ← if !mayPers || hasInSrc then Pure.pure false else tgtRest.anyM fun t => matchAtomFastKp p0 t
  let (pulledChain, srcRest, srcRestChain, hPull) ← if needDup then
      let inst ← synthInstance (mkApp (mkConst ``AtomSep.SepPersistent) p0)
      if srcRest0.isEmpty then
        let outChain := mkApp2 (mkConst ``AtomSep.sepConj) p0 p0
        let hDup := mkApp2 (mkConst ``kp_sep_dup_single) p0 inst
        Pure.pure (outChain, #[p0], p0, mkAppN (mkConst ``AtomSep.Entails.trans)
          #[srcChain, p0, outChain, hPull0, hDup])
      else
        let rChain := pulledChain0.getArg! 1
        let outChain := mkApp2 (mkConst ``AtomSep.sepConj) p0 pulledChain0
        let hDup := mkApp3 (mkConst ``kp_sep_dup_head) p0 rChain inst
        Pure.pure (outChain, #[p0] ++ srcRest0, pulledChain0, mkAppN (mkConst ``AtomSep.Entails.trans)
          #[srcChain, pulledChain0, outChain, hPull0, hDup])
    else
      let rChain := if srcRest0.isEmpty then mkConst ``AtomSep.emp else pulledChain0.getArg! 1
      Pure.pure (pulledChain0, srcRest0, rChain, hPull0)
  if tgtRest.isEmpty then
    let hToP0 := if srcRest.isEmpty then hPull else
      let hDrop := mkApp2 (mkConst ``AtomSep.sepConj_elim_left) p0 srcRestChain
      mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, pulledChain, p0, hPull, hDrop]
    return if p0 == t0 then hToP0 else mkApp3 (mkConst ``kp_cast_entails) srcChain t0 hToP0
  if srcRest.isEmpty then
    throwError "proveSepPermFast: unmatched RHS atom:\n  {getExprAt tgtRest 0}"
  let tgtRestChain := tgtChain.getArg! 1
  let hRest ← permRightChainsKp srcRest srcRestChain tgtRest tgtRestChain
  if p0 == t0 then
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[p0, srcRestChain, tgtRestChain, hRest]
    return mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, pulledChain, tgtChain, hPull, hMono]
  else
    let hHead := mkApp3 (mkConst ``kp_cast_entails) p0 t0 (mkApp (mkConst ``AtomSep.Entails.refl) p0)
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[p0, t0, srcRestChain, tgtRestChain, hHead, hRest]
    return mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, pulledChain, tgtChain, hPull, hMono]

meta def proveSepPermFast (lhs rhs : Expr) : MetaM Expr :=
  AtomSep.SepTacImpl.withSepRecDepth do
    let (srcAtoms, srcChain, hTo) := reassocToRightKp lhs
    let (tgtAtoms, tgtChain, hFrom) := reassocFromRightKp rhs
    let hPerm ← permRightChainsKp srcAtoms srcChain tgtAtoms tgtChain
    return mkAppN (mkConst ``AtomSep.Entails.trans) #[lhs, srcChain, rhs, hTo,
      mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, tgtChain, rhs, hPerm, hFrom]]

meta def expandStackDefKp : Nat → Name → Expr → MetaM Expr
  | 0, _, s => return s
  | fuel + 1, stackDefName, s => do
    let sc := s.cleanupAnnotations
    if sc.isAppOfArity ``AtomSep.sepConj 2 then
      return mkApp2 (mkConst ``AtomSep.sepConj) (← expandStackDefKp fuel stackDefName ((sc.getArg! 0))) (← expandStackDefKp fuel stackDefName ((sc.getArg! 1)))
    else if sc.getAppFn.isConstOf stackDefName then return (← unfoldDefinition? sc).getD s
    else return s

syntax (name := kpPrepFastTac) "kp_prep_fast" ppSpace ident ppSpace term : tactic

@[tactic kpPrepFastTac]
meta def evalKpPrepFast : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_prep_fast $stackDefId:ident $prefixFnStx:term) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_prep_entry: expected `Reaches`"
    let (onExit, pc, preActual, post) := ((tgt.getArg! 0), (tgt.getArg! 1), (tgt.getArg! 2), (tgt.getArg! 3))
    let some rbActual := findRegsRbKp? 4096 preActual | throwError "kp_prep_entry: no `regsOwn`"
    let prefixFn ← elabTermEnsuringType prefixFnStx
      (some (← mkArrow (mkConst ``AtomSep.MachineRegs) (mkConst ``AtomSep.SepProp)))
    let prefixPre := (mkApp prefixFn rbActual).headBeta
    let prefixUnfolded ← expandStackDefKp 4096 (← resolveGlobalConstNoOverload stackDefId) prefixPre
    let some rbTarget := findRegsRbKp? 4096 prefixUnfolded | throwError "kp_prep_entry: no target `regsOwn`"
    let mut scratchAddrs : Array Expr := #[]
    let mut laneTargets : Array (Expr × Expr) := #[]
    let mut nonMemPfx : Array Expr := #[]
    for a in collectSepAtomsKp 4096 prefixUnfolded do
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``scratchSlot 1 then scratchAddrs := scratchAddrs.push ((ac.getArg! 0))
      else if let some (lAddr, tgtVal) := parsePtsTo128Kp? ac then laneTargets := laneTargets.push (lAddr, tgtVal)
      else if !ac.isAppOfArity ``AtomSep.regsOwn 1 then nonMemPfx := nonMemPfx.push a
    let (preNorm, hNorm, eqGoals) ← rewriteTreeKpFast 4096 preActual rbTarget scratchAddrs laneTargets
    let mut usedPfx : Array Bool := Array.replicate nonMemPfx.size false
    let mut frameAtoms : Array Expr := #[]
    for a in collectSepAtomsKp 4096 preNorm do
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``AtomSep.regsOwn 1 then pure ()
      else if ac.isAppOfArity ``scratchSlot 1 then
        if !(← scratchAddrs.anyM fun s => sameAddr64Fast s (ac.getArg! 0)) then
          frameAtoms := frameAtoms.push a
      else if let some (addr, _) := parsePtsTo128Kp? ac then
        if !(← laneTargets.anyM fun (la, _) => sameAddr64Fast la addr) then
          frameAtoms := frameAtoms.push a
      else
        let mut matched := false
        for j in [0 : nonMemPfx.size] do
          if !(usedPfx[j]?.getD true) then
            let pfxJ := getExprAt nonMemPfx j
            let eqPfx ← if ac == pfxJ.cleanupAnnotations then Pure.pure true
              else withReducible (isDefEq a pfxJ)
            if eqPfx then usedPfx := usedPfx.set! j true; matched := true; break
        if !matched then frameAtoms := frameAtoms.push a
    let rFrame := mkSepChainKp frameAtoms
    let stackDefName ← resolveGlobalConstNoOverload stackDefId
    let targetPre := appendSepRightKp 4096 prefixPre rFrame
    let targetUnfolded ← expandStackDefKp 4096 stackDefName targetPre
    let hPermRaw ← proveSepPermFast preNorm targetUnfolded
    let hPerm := mkApp3 (mkConst ``kp_cast_entails) preNorm targetPre hPermRaw
    let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, preNorm, targetPre, hNorm, hPerm]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc targetPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mCont])
    replaceMainGoal (eqGoals.toList ++ [mCont.mvarId!])

syntax (name := kpPullFastTac) "kp_pull_fast" ppSpace term : tactic

@[tactic kpPullFastTac]
meta def evalKpPullFast : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_pull_fast $targetStx:term) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_pull_fast: expected `Reaches`"
    let (onExit, pc, pre, post) := ((tgt.getArg! 0), (tgt.getArg! 1), (tgt.getArg! 2), (tgt.getArg! 3))
    let targetRaw ← elabTerm targetStx (some (mkConst ``AtomSep.SepProp))
    let allAtoms := collectSepAtomsKp 4096 pre
    let tgtAtomsRaw := collectSepAtomsKp 4096 targetRaw
    let mut consumed : Array Bool := Array.replicate allAtoms.size false
    for t in tgtAtomsRaw do
      let tc := t.cleanupAnnotations
      let mut hit? : Option Nat := none
      if !t.hasExprMVar then
        for i in [0 : allAtoms.size] do
          if !(consumed[i]?.getD true) && (getExprAt allAtoms i).cleanupAnnotations == tc then
            hit? := some i; break
      if hit?.isNone then
        for i in [0 : allAtoms.size] do
          if !(consumed[i]?.getD true) then
            let si := getExprAt allAtoms i
            let sic := si.cleanupAnnotations
            if sic.getAppFn == tc.getAppFn && sic.getAppNumArgs == tc.getAppNumArgs then
              let addrOk ←
                if (sic.isAppOfArity ``AtomSep.ptsTo 3 || sic.isAppOfArity ``AtomSep.ptsToUninit 2 || sic.isAppOfArity ``scratchSlot 1) &&
                   !(sic.getArg! 0).hasExprMVar && !(tc.getArg! 0).hasExprMVar then
                  sameAddr64Fast (sic.getArg! 0) (tc.getArg! 0)
                else Pure.pure true
              if addrOk then
                let ok ← if t.hasExprMVar then isDefEq si t else withReducible (isDefEq si t)
                if ok then hit? := some i; break
      let some idx := hit? | throwError "kp_pull_fast: unmatched target atom:\n  {t}"
      let si := getExprAt allAtoms idx
      let isPers ← if mayBePersistentAtomKp si then
          try let _ ← synthInstance (mkApp (mkConst ``AtomSep.SepPersistent) si); Pure.pure true
          catch _ => Pure.pure false
        else Pure.pure false
      if !isPers then consumed := consumed.set! idx true
    let mut frameAtoms : Array Expr := #[]
    for i in [0 : allAtoms.size] do
      if !(consumed[i]?.getD false) then frameAtoms := frameAtoms.push (getExprAt allAtoms i)
    let target ← instantiateMVars targetRaw
    let frame := mkSepChainKp frameAtoms
    let newPre := mkApp2 (mkConst ``AtomSep.sepConj) target frame
    let hPerm ← proveSepPermFast pre newPre
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc newPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, newPre, post, hPerm, mNext])
    replaceMainGoal [mNext.mvarId!]

syntax (name := kpMemsetMatchTac) "kp_memset_match"
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max) : tactic

@[tactic kpMemsetMatchTac]
meta def evalKpMemsetMatch : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_memset_match $hplStx:term $hvenStx:term $hspStx:term $hbndStx:term) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_memset_match: expected `Reaches`"
    let (onExit, pc, pre, post) := ((tgt.getArg! 0), (tgt.getArg! 1), (tgt.getArg! 2), (tgt.getArg! 3))
    let some (_, _, curOff, _) ← parseAtomPc? pc | throwError "kp_memset_match: bad PC"
    let allAtoms := collectSepAtomsKp 4096 pre
    let mut ctxIdx? : Option Nat := none
    let mut regsIdx? : Option (Nat × Expr) := none
    for i in [0 : allAtoms.size] do
      let ac := (getExprAt allAtoms i).cleanupAnnotations
      if ctxIdx?.isNone && ac.isAppOfArity ``FromSeedLoadedCtx 1 then ctxIdx? := some i
      else if regsIdx?.isNone && ac.isAppOfArity ``AtomSep.regsOwn 1 then regsIdx? := some (i, (ac.getArg! 0))
    let (some cIdx, some (rIdx, rbExpr)) := (ctxIdx?, regsIdx?)
      | throwError "kp_memset_match: missing FromSeedLoadedCtx or regsOwn"
    let x0Val ← readReg64FastKp rbExpr (mkConst ``Arm64.Reg.x0)
    let x2Val ← readReg64FastKp rbExpr (mkConst ``Arm64.Reg.x2)
    let some x2Bv ← evalBv64LitKp? x2Val | throwError "kp_memset_match: non-constant x2: {x2Val}"
    let lenNat := x2Bv.toNat
    let mut sbIdx? : Option Nat := none
    let mut dstIdx? : Option Nat := none
    let mut frameAtoms : Array Expr := #[]
    for i in [0 : allAtoms.size] do
      if i != cIdx && i != rIdx then
        let ai := getExprAt allAtoms i
        let ac := ai.cleanupAnnotations
        if sbIdx?.isNone && ac.isAppOfArity ``AtomSep.StackBelow 2 then sbIdx? := some i
        else if dstIdx?.isNone && ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
          if (← evalClosedNat? (ac.getArg! 1)) == some lenNat then
            if (← sameAddr64Fast (ac.getArg! 0) x0Val) then dstIdx? := some i
            else frameAtoms := frameAtoms.push ai
          else frameAtoms := frameAtoms.push ai
        else frameAtoms := frameAtoms.push ai
    let (some sbIdx, some dstIdx) := (sbIdx?, dstIdx?)
      | throwError "kp_memset_match: missing StackBelow or ptsToUninit dst {lenNat}"
    let pReord := mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms cIdx)
      (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms rIdx)
        (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms sbIdx)
          (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms dstIdx) (mkSepChainKp frameAtoms))))
    let hPerm ← proveSepPermFast pre pReord
    let mMid ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pReord post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pReord, post, hPerm, mMid])
    replaceMainGoal [mMid.mvarId!]
    evalTactic (← `(tactic| refine step_kp_memset $hplStx (off := $(Syntax.mkNumLit (toString curOff))) (len := $(Syntax.mkNumLit (toString lenNat))) rfl $hvenStx
      rfl rfl rfl (by decide +kernel) $hspStx rfl rfl rfl $hbndStx AtomSep.Entails.rfl (fun rbPost => ?_)))
    evalTactic (← `(tactic| rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩))
    evalTactic (← `(tactic| dsimp only [FromSeedSampleNttRules.csRegs]))

syntax (name := kpMemcpyMatchTac) "kp_memcpy_match"
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max)
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max) : tactic

@[tactic kpMemcpyMatchTac]
meta def evalKpMemcpyMatch : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_memcpy_match $hplStx:term $hvenStx:term $hspStx:term $hlenStx:term $hdstStx:term $hsrcStx:term) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_memcpy_match: expected `Reaches`"
    let (onExit, pc, pre, post) := ((tgt.getArg! 0), (tgt.getArg! 1), (tgt.getArg! 2), (tgt.getArg! 3))
    let some (_, _, curOff, _) ← parseAtomPc? pc | throwError "kp_memcpy_match: bad PC"
    let allAtoms := collectSepAtomsKp 4096 pre
    let mut ctxIdx? : Option Nat := none
    let mut regsIdx? : Option (Nat × Expr) := none
    for i in [0 : allAtoms.size] do
      let ac := (getExprAt allAtoms i).cleanupAnnotations
      if ctxIdx?.isNone && ac.isAppOfArity ``FromSeedLoadedCtx 1 then ctxIdx? := some i
      else if regsIdx?.isNone && ac.isAppOfArity ``AtomSep.regsOwn 1 then regsIdx? := some (i, (ac.getArg! 0))
    let (some cIdx, some (rIdx, rbExpr)) := (ctxIdx?, regsIdx?)
      | throwError "kp_memcpy_match: missing FromSeedLoadedCtx or regsOwn"
    let x0Val ← readReg64FastKp rbExpr (mkConst ``Arm64.Reg.x0)
    let x1Val ← readReg64FastKp rbExpr (mkConst ``Arm64.Reg.x1)
    let x2Val ← readReg64FastKp rbExpr (mkConst ``Arm64.Reg.x2)
    let some x2Bv ← evalBv64LitKp? x2Val | throwError "kp_memcpy_match: non-constant x2: {x2Val}"
    let lenNat := x2Bv.toNat
    let mut sbIdx? : Option Nat := none
    let mut dstIdx? : Option Nat := none
    let mut srcIdx? : Option Nat := none
    let mut frameAtoms : Array Expr := #[]
    for i in [0 : allAtoms.size] do
      if i != cIdx && i != rIdx then
        let ai := getExprAt allAtoms i
        let ac := ai.cleanupAnnotations
        if sbIdx?.isNone && ac.isAppOfArity ``AtomSep.StackBelow 2 then sbIdx? := some i
        else if dstIdx?.isNone && ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
          if (← evalClosedNat? (ac.getArg! 1)) == some lenNat then
            if (← sameAddr64Fast (ac.getArg! 0) x0Val) then dstIdx? := some i
            else frameAtoms := frameAtoms.push ai
          else frameAtoms := frameAtoms.push ai
        else if srcIdx?.isNone && ac.isAppOfArity ``AtomSep.ptsTo 3 then
          if (← sameAddr64Fast (ac.getArg! 0) x1Val) then srcIdx? := some i
          else frameAtoms := frameAtoms.push ai
        else frameAtoms := frameAtoms.push ai
    let (some sbIdx, some dstIdx, some srcIdx) := (sbIdx?, dstIdx?, srcIdx?)
      | throwError "kp_memcpy_match: missing StackBelow, ptsToUninit dst, or ptsTo src"
    let pReord := mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms cIdx)
      (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms rIdx)
        (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms sbIdx)
          (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms dstIdx) (getExprAt allAtoms srcIdx)) (mkSepChainKp frameAtoms))))
    let hPerm ← proveSepPermFast pre pReord
    let mMid ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pReord post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pReord, post, hPerm, mMid])
    replaceMainGoal [mMid.mvarId!]
    evalTactic (← `(tactic| refine step_kp_memcpy $hplStx (off := $(Syntax.mkNumLit (toString curOff))) (len := $(Syntax.mkNumLit (toString lenNat))) rfl $hvenStx
      rfl rfl rfl (by decide +kernel) $hspStx rfl rfl rfl $hlenStx $hdstStx $hsrcStx AtomSep.Entails.rfl (fun rbPost => ?_)))
    evalTactic (← `(tactic| rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩))
    evalTactic (← `(tactic| dsimp only [FromSeedSampleNttRules.csRegs]))

syntax (name := kpExitSubFastTac) "kp_exit_sub_fast"
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt num) : tactic

@[tactic kpExitSubFastTac]
meta def evalKpExitSubFast : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_exit_sub_fast $subStx:term $hlinkStx:term $endOffStx:num) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_exit_sub_fast: expected `Reaches`"
    let (onExit, pc, pre, post) := ((tgt.getArg! 0), (tgt.getArg! 1), (tgt.getArg! 2), (tgt.getArg! 3))
    let sub ← elabTerm subStx (some (mkConst ``AtomSep.ObjLink.CodeAtom))
    let hlink ← elabTerm hlinkStx none
    let hlinkTy := (← instantiateMVars (← inferType hlink)).cleanupAnnotations
    unless hlinkTy.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase.SubLink 4 do
      throwError "kp_exit_sub_fast: expected `SubLink`"
    let (atom, pl, pl') := ((hlinkTy.getArg! 0), (hlinkTy.getArg! 1), (hlinkTy.getArg! 3))
    let subExp := mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) sub pl'
    let atomExp := mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atom pl
    let allAtoms := collectSepAtomsKp 4096 pre
    let mut subIdx? : Option Nat := none
    let mut regsIdx? : Option Nat := none
    let mut atomIdx? : Option Nat := none
    for i in [0 : allAtoms.size] do
      let ai := getExprAt allAtoms i
      let ac := ai.cleanupAnnotations
      if regsIdx?.isNone && ac.isAppOfArity ``AtomSep.regsOwn 1 then
        regsIdx? := some i
      else if subIdx?.isNone && ac.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
        let eqSub ← if ac == subExp.cleanupAnnotations then Pure.pure true else withReducible (isDefEq ai subExp)
        if eqSub then subIdx? := some i
        else if atomIdx?.isNone then
          let eqAt ← if ac == atomExp.cleanupAnnotations then Pure.pure true else withReducible (isDefEq ai atomExp)
          if eqAt then atomIdx? := some i
      else if atomIdx?.isNone && ac.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
        let eqAt ← if ac == atomExp.cleanupAnnotations then Pure.pure true else withReducible (isDefEq ai atomExp)
        if eqAt then atomIdx? := some i
    let (some sIdx, some rIdx, some aIdx) := (subIdx?, regsIdx?, atomIdx?)
      | throwError "kp_exit_sub_fast: missing sub CodeAtomLoaded, regsOwn, or parent CodeAtomLoaded"
    let mut frameAtoms : Array Expr := #[]
    for i in [0 : allAtoms.size] do
      if i != sIdx && i != rIdx && i != aIdx then frameAtoms := frameAtoms.push (getExprAt allAtoms i)
    let newPre := mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms sIdx)
      (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms rIdx)
        (mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt allAtoms aIdx) (mkSepChainKp frameAtoms)))
    let hPerm ← proveSepPermFast pre newPre
    let mMid ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc newPre post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, newPre, post, hPerm, mMid])
    replaceMainGoal [mMid.mvarId!]
    evalTactic (← `(tactic|
      refine LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch.reaches_exit_sub_id
        $subStx rfl $hlinkStx (endOff := $endOffStx) (by decide) ?_))

syntax (name := kpPermFastTac) "kp_perm_fast" : tactic

@[tactic kpPermFastTac]
meta def evalKpPermFast : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← proveSepPermFast (tgt.getArg! 0) (tgt.getArg! 1))
    replaceMainGoal []

syntax (name := kpFocusOffsTac) "kp_focus_offs" ppSpace term:max ppSpace "[" num,* "]" : tactic

@[tactic kpFocusOffsTac]
meta def evalKpFocusOffs : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_focus_offs $spStx:term [ $offsStx:num,* ]) := stx | throwUnsupportedSyntax
  let offs : Array Nat := offsStx.getElems.map (·.getNat)
  let g ← getMainGoal
  g.withContext do
    let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_focus_offs: expected `Reaches`"
    let (onExit, pc, preActual, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let mut keepAtoms : Array Expr := #[]
    let mut frameAtoms : Array Expr := #[]
    for a in collectSepAtomsKp 4096 preActual do
      let ac := a.cleanupAnnotations
      let keep ←
        if ac.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 ||
           ac.isAppOfArity ``AtomSep.regsOwn 1 then Pure.pure true
        else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
          let (root, offBv) ← decompAddr64KpM (ac.getArg! 0)
          if root == sp then Pure.pure (offs.contains offBv.toNat) else Pure.pure false
        else Pure.pure false
      if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
    let rChain := mkSepChainKp frameAtoms
    let targetPre := mkSepChainKp (keepAtoms.push rChain)
    let hPerm ← proveSepPermFast preActual targetPre
    let subTy ← withLocalDeclD `R_bg (mkConst ``AtomSep.SepProp) fun rVar => do
      withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
        mkForallFVars #[rVar, hEqVar]
          (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc (mkSepChainKp (keepAtoms.push rVar)) post)
    let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
      #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
    replaceMainGoal [mSub.mvarId!]

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
