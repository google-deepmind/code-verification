/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Memoized `InvNTT` DAG Folder & Frame Tactic (`Encaps1InvNtt37Step`)

Provides `foldGoalInvNtt`, `invntt_frame`, and zero-reflection sub-atom context combinators for
`Encaps1InvNtt37` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs Reaches SepProp ptsTo regsOwn)
open AtomSep.SymExecImpl (evalClosedBitVecNat?)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h simdBarrett8h_eq_mla
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 st1 st2 st3 st4 st5 fold_stOut
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  simdAdd8h_comm simdTwistedMont_1441
)

/-! ## 1. Congruence Combinators & Sub-Atom Context Helpers -/

theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (P ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (P ∗ regsOwn rb ∗ R) post := h rb rfl

theorem with_sub_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx sub regs R : SepProp} {post : BitVec 64 → SepProp} [AtomSep.SepPersistent ctx]
    (hcal : ctx ⊢ sub)
    (hcont : Reaches onExit pc (sub ∗ regs ∗ ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ regs ∗ R) post := by
  refine Reaches.mono_pre ?_ hcont
  have hd : ctx ⊢ sub ∗ ctx := by
    conv => lhs; rw [AtomSep.pers_dup ctx]
    exact AtomSep.Entails.trans (AtomSep.sepConj_mono_right ctx hcal)
      (AtomSep.Entails.of_eq (AtomSep.sepConj_comm ctx sub))
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left (regs ∗ R) hd) ?_
  apply AtomSep.Entails.of_eq
  rw [AtomSep.sepConj_assoc sub ctx (regs ∗ R), ← AtomSep.sepConj_assoc ctx regs R,
      AtomSep.sepConj_comm ctx regs, AtomSep.sepConj_assoc regs ctx R]

theorem drop_sub_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sub regs ctx R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ regs ∗ R) post) :
    Reaches onExit pc (sub ∗ regs ∗ ctx ∗ R) post := by
  refine Reaches.mono_pre (AtomSep.Entails.trans (AtomSep.sepConj_elim_right sub _) ?_) hcont
  apply AtomSep.Entails.of_eq
  rw [← AtomSep.sepConj_assoc regs ctx R, AtomSep.sepConj_comm regs ctx, AtomSep.sepConj_assoc ctx regs R]

theorem pull_uninit4 {a b c u r : SepProp} :
    (a ∗ b ∗ c ∗ u ∗ r) = (u ∗ (a ∗ b ∗ c ∗ r)) := by
  rw [← AtomSep.sepConj_assoc c u r, AtomSep.sepConj_comm c u, AtomSep.sepConj_assoc u c r,
      ← AtomSep.sepConj_assoc b u (c ∗ r), AtomSep.sepConj_comm b u, AtomSep.sepConj_assoc u b (c ∗ r),
      ← AtomSep.sepConj_assoc a u (b ∗ c ∗ r), AtomSep.sepConj_comm a u, AtomSep.sepConj_assoc u a (b ∗ c ∗ r)]

theorem sep_congr_l {a a' : SepProp} (b : SepProp) (h : a = a') : (a ∗ b) = (a' ∗ b) :=
  congrArg (· ∗ b) h
theorem sep_congr_r (a : SepProp) {b b' : SepProp} (h : b = b') : (a ∗ b) = (a ∗ b') :=
  congrArg (a ∗ ·) h
theorem sep_congr_lr {a a' b b' : SepProp} (h1 : a = a') (h2 : b = b') : (a ∗ b) = (a' ∗ b') :=
  h1 ▸ h2 ▸ rfl
theorem ptsTo128_congr (addr : BitVec 64) (dq : Dfrac) {v v' : BitVec 128} (h : v = v') :
    ptsTo addr dq (leBytes128 v) = ptsTo addr dq (leBytes128 v') :=
  congrArg (fun x => ptsTo addr dq (leBytes128 x)) h
theorem bv128_trans {a b c : BitVec 128} (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2
theorem bv128_op1 (op : BitVec 128 → BitVec 128) {a a' : BitVec 128} (h : a = a') :
    op a = op a' := congrArg op h
theorem bv128_op2_l (op : BitVec 128 → BitVec 128 → BitVec 128)
    {a a' : BitVec 128} (b : BitVec 128) (h : a = a') : op a b = op a' b := congrArg (op · b) h
theorem bv128_op2_r (op : BitVec 128 → BitVec 128 → BitVec 128)
    (a : BitVec 128) {b b' : BitVec 128} (h : b = b') : op a b = op a b' := congrArg (op a) h
theorem bv128_op2_lr (op : BitVec 128 → BitVec 128 → BitVec 128)
    {a a' b b' : BitVec 128} (h1 : a = a') (h2 : b = b') : op a b = op a' b' := h1 ▸ h2 ▸ rfl
theorem sshr_congr {a a' : BitVec 128} (k : Nat) (h : a = a') :
    simdSshr8h a k = simdSshr8h a' k := congrArg (simdSshr8h · k) h
theorem bv16_trans {a b c : BitVec 16} (h1 : a = b) (h2 : b = c) : a = c := h1.trans h2
theorem trunc16_zext {w v : Nat} (hw : 16 ≤ w) (c : BitVec v) :
    BitVec.truncate 16 (BitVec.zeroExtend w c) = BitVec.truncate 16 c := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)
theorem trunc16_zext64 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 c) = BitVec.truncate 16 c := trunc16_zext (by decide) c
theorem trunc16_zext32 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 c) = BitVec.truncate 16 c := trunc16_zext (by decide) c
theorem trunc16_setW64 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.setWidth 64 c) = BitVec.truncate 16 c := trunc16_zext64 c
theorem trunc16_setW32 {v : Nat} (c : BitVec v) :
    BitVec.truncate 16 (BitVec.setWidth 32 c) = BitVec.truncate 16 c := trunc16_zext32 c
theorem trunc16_bv_ofNat {v : Nat} (hv : 16 ≤ v) (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat v n) = BitVec.ofNat 16 m := by
  subst hm; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hv)]
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)) : (n % 65536) % 65536 = n % 65536).symm
theorem trunc16_bv16_ofNat (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat 16 n) = BitVec.ofNat 16 m := trunc16_bv_ofNat (by decide) n m hm
theorem trunc16_ofNat16 (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (OfNat.ofNat n : BitVec 16) = BitVec.ofNat 16 m := trunc16_bv16_ofNat n m hm
theorem trunc16_bv32_ofNat (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat 32 n) = BitVec.ofNat 16 m := trunc16_bv_ofNat (by decide) n m hm
theorem trunc16_ofNat32 (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (OfNat.ofNat n : BitVec 32) = BitVec.ofNat 16 m := trunc16_bv32_ofNat n m hm
theorem trunc16_bv64_ofNat (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 m := trunc16_bv_ofNat (by decide) n m hm
theorem trunc16_ofNat64 (n m : Nat) (hm : m = n % 65536) :
    BitVec.truncate 16 (OfNat.ofNat n : BitVec 64) = BitVec.ofNat 16 m := trunc16_bv64_ofNat n m hm
theorem bv16_ofNat_mod (n m : Nat) (hm : m = n % 65536) :
    BitVec.ofNat 16 n = BitVec.ofNat 16 m := by
  subst hm; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)) : (n % 65536) % 65536 = n % 65536).symm
theorem bv16_ofNat_canon (n m : Nat) (hm : m = n % 65536) :
    (OfNat.ofNat n : BitVec 16) = BitVec.ofNat 16 m := bv16_ofNat_mod n m hm
theorem dup128_1024 :
    BitVec.ofNat 128 0x04000400040004000400040004000400 = dup8x16 (BitVec.ofNat 16 1024) := rfl
theorem dup128_1024_ofNat :
    (0x04000400040004000400040004000400#128) = dup8x16 (BitVec.ofNat 16 1024) := rfl

/-! ## 2. `O(N)` Non-Duplicating Frame Tactic (`invntt_frame`) & Memoized `InvNTT` DAG Folder -/

elab "invntt_frame" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let lhs := tgt.getArg! 0; let rhs0 := tgt.getArg! 1
    let srcAtoms := Encaps1SampleMeta.collectAtomsI lhs
    let tgtAtoms0 := Encaps1SampleMeta.collectAtomsI rhs0
    if !tgtAtoms0.isEmpty && tgtAtoms0.back!.isMVar then
      let rMVar := tgtAtoms0.back!
      let fixed := tgtAtoms0.extract 0 (tgtAtoms0.size - 1)
      let mut usedSrc : Array Bool := Array.replicate srcAtoms.size false
      for fa in fixed do
        let mut matched := false
        for si in [:srcAtoms.size] do
          if !usedSrc[si]! && srcAtoms[si]! == fa then
            usedSrc := usedSrc.set! si true; matched := true; break
        if !matched then
          for si in [:srcAtoms.size] do
            if !usedSrc[si]! && srcAtoms[si]!.getAppFn == fa.getAppFn &&
               (← withReducible (isDefEq srcAtoms[si]! fa)) then
              usedSrc := usedSrc.set! si true; matched := true; break
      let mut rest : Array Expr := #[]
      for si in [:srcAtoms.size] do
        if !usedSrc[si]! then rest := rest.push srcAtoms[si]!
      unless (← isDefEq rMVar (Encaps1SampleMeta.mkSepChainI rest)) do
        throwError "invntt_frame: failed to unify frame MVar"
    let rhs ← instantiateMVars rhs0
    g.assign (← Encaps1SampleMeta.proveDirectPermI lhs rhs)
    replaceMainGoal []

private meta abbrev FoldMemo := Std.HashMap Expr (Expr × Option Expr)
private meta abbrev FoldM := StateRefT FoldMemo MetaM

private meta def pureConst (s : String) : Name :=
  Name.mkStr6 "LibsignalBinary" "Proofs" "Crypto" "MlKem" "Encaps2InvNttPure" s

meta def parseClosedNat37? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if let some n := ec.rawNatLit? then some n
  else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).cleanupAnnotations.rawNatLit?
  else none

private meta def mkBv16Lit (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit (n % 65536))

private meta def parseBv16Lit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if parseClosedNat37? (ec.getArg! 0) == some 16 then (parseClosedNat37? (ec.getArg! 1)).map (· % 65536)
    else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).cleanupAnnotations.rawNatLit?.map (· % 65536)
  else none

private meta def parseDup16Lit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``dup8x16 1 then parseBv16Lit? (ec.getArg! 0) else none

private meta def parseZetaDup? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``dup8x16 1 then
    let ac := (ec.getArg! 0).cleanupAnnotations
    if ac.isAppOfArity ``zetaTableAt 1 then parseClosedNat37? (ac.getArg! 0) else none
  else none

private meta def parseStVec? (e : Expr) : Option (Nat × Expr × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.getAppNumArgs != 2 then none
  else
    let fn := ec.getAppFn
    let g? :=
      if fn.isConstOf ``st0 then some 0 else if fn.isConstOf ``st1 then some 1
      else if fn.isConstOf ``st2 then some 2 else if fn.isConstOf ``st3 then some 3
      else if fn.isConstOf ``st4 then some 4 else if fn.isConstOf ``st5 then some 5 else none
    match g?, parseClosedNat37? (ec.getArg! 1) with
    | some g, some idx => if idx < 32 then some (g, ec.getArg! 0, idx) else none
    | _, _ => none

private meta def montZetaTable : Array (Nat × Nat × Nat) := #[
  (31, 63965, 49373), (30, 65331, 26675), (29, 411, 8859),  (28, 63994, 18426),
  (27, 608, 8800),    (26, 732, 55004),   (25, 1017, 24313),(24, 64855, 37463),
  (23, 65406, 39294), (22, 63934, 21438), (21, 1458, 64434),(20, 64707, 5571),
  (19, 383, 36479),   (18, 264, 39176),   (17, 64211, 17363),(16, 573, 59709),
  (15, 1468, 31164),  (14, 64062, 54334), (13, 64334, 1358),(12, 962, 10690),
  (11, 182, 49846),   (10, 1577, 61737),  (9, 622, 27758),  (8, 65365, 44629),
  (7, 202, 48842),    (6, 287, 28191),    (5, 1422, 53134), (4, 1493, 13525),
  (3, 64019, 787),    (2, 65177, 14745),  (1, 64778, 31498)]

private meta def mkNatMod65536Refl (n : Nat) : Expr × Expr :=
  let mE := mkNatLit (n % 65536)
  (mE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) mE)

private meta partial def normTrunc16Inner? (inner : Expr) : MetaM (Option (Expr × Expr)) := do
  let ic := inner.cleanupAnnotations
  if ic.isAppOfArity ``BitVec.zeroExtend 3 || ic.isAppOfArity ``BitVec.setWidth 3 then
    let (srcW, dstW?, sub) := (ic.getArg! 0, parseClosedNat37? (ic.getArg! 1), ic.getArg! 2)
    if dstW? == some 64 then
      if let some (lit16, hSub) ← normTrunc16Inner? sub then
        let step1 := mkApp2 (mkConst (if ic.isAppOfArity ``BitVec.zeroExtend 3 then ``trunc16_zext64 else ``trunc16_setW64)) srcW sub
        let t0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) inner
        let t1 := mkApp3 (mkConst ``BitVec.truncate) srcW (mkNatLit 16) sub
        return some (lit16, mkApp5 (mkConst ``bv16_trans) t0 t1 lit16 step1 hSub)
    else if dstW? == some 32 then
      if let some (lit16, hSub) ← normTrunc16Inner? sub then
        let step1 := mkApp2 (mkConst (if ic.isAppOfArity ``BitVec.zeroExtend 3 then ``trunc16_zext32 else ``trunc16_setW32)) srcW sub
        let t0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit 16) inner
        let t1 := mkApp3 (mkConst ``BitVec.truncate) srcW (mkNatLit 16) sub
        return some (lit16, mkApp5 (mkConst ``bv16_trans) t0 t1 lit16 step1 hSub)
  if ic.isAppOfArity ``BitVec.ofNat 2 then
    match parseClosedNat37? (ic.getArg! 0), parseClosedNat37? (ic.getArg! 1) with
    | some 16, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv16_ofNat) (ic.getArg! 1) mE hm)
    | some 32, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv32_ofNat) (ic.getArg! 1) mE hm)
    | some 64, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_bv64_ofNat) (ic.getArg! 1) mE hm)
    | _, _ => return none
  if ic.isAppOfArity ``OfNat.ofNat 3 then
    let (ty, nE) := ((ic.getArg! 0).cleanupAnnotations, ic.getArg! 1)
    if ty.isAppOfArity ``BitVec 1 then
      match parseClosedNat37? (ty.getArg! 0), parseClosedNat37? nE with
      | some 16, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat16) nE mE hm)
      | some 32, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat32) nE mE hm)
      | some 64, some n => let (mE, hm) := mkNatMod65536Refl n; return some (mkBv16Lit n, mkApp3 (mkConst ``trunc16_ofNat64) nE mE hm)
      | _, _ => return none
  return none

private meta def normBv16Arg? (arg : Expr) : MetaM (Option (Expr × Expr)) := do
  let ac := arg.cleanupAnnotations
  if ac.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat37? (ac.getArg! 0) == some 16 then
    if let some n := parseClosedNat37? (ac.getArg! 1) then
      if n < 65536 && (ac.getArg! 1).cleanupAnnotations.rawNatLit?.isSome then return none
      let (mE, hm) := mkNatMod65536Refl n
      return some (mkBv16Lit n, mkApp3 (mkConst ``bv16_ofNat_mod) (ac.getArg! 1) mE hm)
  if ac.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := parseClosedNat37? (ac.getArg! 1) then
      let (mE, hm) := mkNatMod65536Refl n
      return some (mkBv16Lit n, mkApp3 (mkConst ``bv16_ofNat_canon) (ac.getArg! 1) mE hm)
  if (ac.isAppOfArity ``BitVec.truncate 3 || ac.isAppOfArity ``BitVec.setWidth 3) &&
     parseClosedNat37? (ac.getArg! 1) == some 16 then
    return (← normTrunc16Inner? (ac.getArg! 2))
  return none

private meta partial def foldVecTop (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if !ec.hasFVar && !ec.hasMVar && (ec.isAppOfArity ``BitVec.ofNat 2 || ec.isAppOfArity ``OfNat.ofNat 3) then
    if ec.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat37? (ec.getArg! 0) == some 128 &&
       parseClosedNat37? (ec.getArg! 1) == some 0x04000400040004000400040004000400 then
      return some (mkApp (mkConst ``dup8x16) (mkBv16Lit 1024), mkConst ``dup128_1024)
    if ec.isAppOfArity ``OfNat.ofNat 3 &&
       parseClosedNat37? (ec.getArg! 1) == some 0x04000400040004000400040004000400 then
      return some (mkApp (mkConst ``dup8x16) (mkBv16Lit 1024), mkConst ``dup128_1024_ofNat)
    if let some bv128 ← evalClosedBitVecNat? 128 ec then
      let lane0 := bv128.toNat % 65536
      if bv128.toNat == lane0 * 0x00010001000100010001000100010001 then
        let dupE := mkApp (mkConst ``dup8x16) (mkBv16Lit lane0)
        return some (dupE, ← mkExpectedTypeHint (← mkEqRefl dupE) (← mkEq e dupE))
  if ec.isAppOfArity ``dup8x16 1 then
    let arg := ec.getArg! 0
    if (parseZetaDup? ec).isNone then
      if let some (lit16, hArg) ← normBv16Arg? arg then
        return some (mkApp (mkConst ``dup8x16) lit16, ← mkCongrArg (mkConst ``dup8x16) hArg)
  if ec.isAppOfArity ``simdSub8h 2 then
    let (lhs, rhs) := ((ec.getArg! 0).cleanupAnnotations, (ec.getArg! 1).cleanupAnnotations)
    if lhs.isAppOfArity ``simdSshr8h 2 && rhs.isAppOfArity ``simdSshr8h 2 &&
       parseClosedNat37? (lhs.getArg! 1) == some 1 && parseClosedNat37? (rhs.getArg! 1) == some 1 then
      let (sq1, sq2) := ((lhs.getArg! 0).cleanupAnnotations, (rhs.getArg! 0).cleanupAnnotations)
      if sq1.isAppOfArity ``simdSqdmulh8h 2 && sq2.isAppOfArity ``simdSqdmulh8h 2 then
        let mulE := (sq2.getArg! 0).cleanupAnnotations
        if mulE.isAppOfArity ``simdMul8h 2 then
          let d1 := sq1.getArg! 0; let d2 := mulE.getArg! 0
          if d1 == d2 && parseDup16Lit? (sq2.getArg! 1) == some 3329 then
            if let (some zVal, some klVal) := (parseDup16Lit? (sq1.getArg! 1), parseDup16Lit? (mulE.getArg! 1)) then
              if zVal == 1441 && klVal == 55457 then
                let prf := mkApp (mkConst ``simdTwistedMont_1441) d1
                return some ((← inferType prf).appArg!, prf)
              for (k, tz, tkl) in montZetaTable do
                if zVal == tz && klVal == tkl then
                  let prf := mkApp (mkConst (pureConst s!"mont_k{k}")) d1
                  return some ((← inferType prf).appArg!, prf)
  if ec.isAppOfArity ``simdMla8h 3 then
    let (v, sh, c3) := (ec.getArg! 0, (ec.getArg! 1).cleanupAnnotations, ec.getArg! 2)
    if parseDup16Lit? c3 == some 0xf2ff && sh.isAppOfArity ``simdSshr8h 2 &&
       parseClosedNat37? (sh.getArg! 1) == some 11 then
      let addE := (sh.getArg! 0).cleanupAnnotations
      if addE.isAppOfArity ``simdAdd8h 2 then
        let (a0, a1) := ((addE.getArg! 0).cleanupAnnotations, (addE.getArg! 1).cleanupAnnotations)
        if parseDup16Lit? a1 == some 1024 && a0.isAppOfArity ``simdSqdmulh8h 2 &&
           a0.getArg! 0 == v && parseDup16Lit? (a0.getArg! 1) == some 20159 then
          let bE := mkApp (mkConst ``simdBarrett8h) v
          let hB := mkApp (mkConst ``simdBarrett8h_eq_mla) v
          if let some (finE, hFin) ← foldVecTop bE then return some (finE, ← mkEqTrans hB hFin)
          return some (bE, hB)
        if parseDup16Lit? a0 == some 1024 && a1.isAppOfArity ``simdSqdmulh8h 2 &&
           a1.getArg! 0 == v && parseDup16Lit? (a1.getArg! 1) == some 20159 then
          let hComm := mkApp2 (mkConst ``simdAdd8h_comm) (addE.getArg! 0) (addE.getArg! 1)
          let hSh ← mkCongrFun (← mkCongrArg (mkConst ``simdSshr8h) hComm) (sh.getArg! 1)
          let hMla ← mkCongrFun (← mkCongrArg (mkApp (mkConst ``simdMla8h) v) hSh) c3
          let bE := mkApp (mkConst ``simdBarrett8h) v
          let hB ← mkEqTrans hMla (mkApp (mkConst ``simdBarrett8h_eq_mla) v)
          if let some (finE, hFin) ← foldVecTop bE then return some (finE, ← mkEqTrans hB hFin)
          return some (bE, hB)
  if ec.isAppOfArity ``simdAdd8h 2 then
    if let (some (0, p1, ia), some (0, p2, ib)) := (parseStVec? (ec.getArg! 0), parseStVec? (ec.getArg! 1)) then
      if p1 == p2 then
        if ia % 2 == 0 && ib == ia + 1 then
          let prf := mkApp (mkConst (pureConst s!"st1_{ia}")) p1
          return some ((← inferType prf).appArg!, prf)
        if ib % 2 == 0 && ia == ib + 1 then
          let hComm := mkApp2 (mkConst ``simdAdd8h_comm) (ec.getArg! 0) (ec.getArg! 1)
          let prf := mkApp (mkConst (pureConst s!"st1_{ib}")) p1
          return some ((← inferType prf).appArg!, ← mkEqTrans hComm prf)
  if ec.isAppOfArity ``simdBarrett8h 1 then
    let inner := (ec.getArg! 0).cleanupAnnotations
    if let some (5, p, idx) := parseStVec? inner then
      let prf := mkApp2 (mkConst ``fold_stOut) p (mkNatLit idx)
      return some ((← inferType prf).appArg!, prf)
    if inner.isAppOfArity ``simdAdd8h 2 then
      if let (some (g1, p1, ia), some (g2, p2, ib)) :=
          (parseStVec? (inner.getArg! 0), parseStVec? (inner.getArg! 1)) then
        if g1 == g2 && 1 ≤ g1 && g1 ≤ 4 && p1 == p2 then
          let step := 1 <<< g1
          if ib % (2 * step) < step && ia == ib + step then
            let prf := mkApp (mkConst (pureConst s!"st{g1 + 1}_{ib}_c")) p1
            return some ((← inferType prf).appArg!, prf)
          if ia % (2 * step) < step && ib == ia + step then
            let hComm ← mkCongrArg (mkConst ``simdBarrett8h)
              (mkApp2 (mkConst ``simdAdd8h_comm) (inner.getArg! 0) (inner.getArg! 1))
            let prf := mkApp (mkConst (pureConst s!"st{g1 + 1}_{ia}_c")) p1
            return some ((← inferType prf).appArg!, ← mkEqTrans hComm prf)
  if ec.isAppOfArity ``simdMontMul8h 2 then
    let subE := (ec.getArg! 0).cleanupAnnotations
    if subE.isAppOfArity ``simdSub8h 2 then
      if let (some (g1, p1, j), some (g2, p2, i), some k) :=
          (parseStVec? (subE.getArg! 0), parseStVec? (subE.getArg! 1), parseZetaDup? (ec.getArg! 1)) then
        if g1 == g2 && g1 ≤ 4 && p1 == p2 then
          let step := 1 <<< g1; let kInit := (32 / step) - 1
          if i % (2 * step) < step && j == i + step && k == kInit - (i / (2 * step)) then
            let prf := mkApp (mkConst (pureConst s!"st{g1 + 1}_{j}")) p1
            return some ((← inferType prf).appArg!, prf)
  return none

private meta partial def foldVecExpr (e : Expr) : FoldM (Expr × Option Expr) := do
  if let some res := (← get).get? e then return res
  let ec := e.cleanupAnnotations
  let (eMid, hMid?) ←
    if ec.isAppOfArity ``simdAdd8h 2 || ec.isAppOfArity ``simdSub8h 2 ||
       ec.isAppOfArity ``simdMul8h 2 || ec.isAppOfArity ``simdSqdmulh8h 2 ||
       ec.isAppOfArity ``simdMontMul8h 2 then
      let fn := ec.getAppFn; let a := ec.getArg! 0; let b := ec.getArg! 1
      let (a', ha?) ← foldVecExpr a; let (b', hb?) ← foldVecExpr b
      match ha?, hb? with
      | none, none => Pure.pure (e, none)
      | some ha, none => Pure.pure (mkApp2 fn a' b, some (mkAppN (mkConst ``bv128_op2_l) #[fn, a, a', b, ha]))
      | none, some hb => Pure.pure (mkApp2 fn a b', some (mkAppN (mkConst ``bv128_op2_r) #[fn, a, b, b', hb]))
      | some ha, some hb => Pure.pure (mkApp2 fn a' b', some (mkAppN (mkConst ``bv128_op2_lr) #[fn, a, a', b, b', ha, hb]))
    else if ec.isAppOfArity ``simdMla8h 3 then
      let (fn, a0, a1, a2) := (ec.getAppFn, ec.getArg! 0, ec.getArg! 1, ec.getArg! 2)
      let foldStep (f f' : Expr) (hf? : Option Expr) (x : Expr) : FoldM (Expr × Option Expr) := do
        let (x', hx?) ← foldVecExpr x
        match hf?, hx? with
        | none, none => return (mkApp f x, none)
        | some hf, none => return (mkApp f' x, some (← liftM (mkCongrFun hf x)))
        | none, some hx => return (mkApp f x', some (← liftM (mkCongrArg f hx)))
        | some hf, some hx => return (mkApp f' x', some (← liftM (mkCongr hf hx)))
      let (f1, hf1?) ← foldStep fn fn none a0
      let (f2, hf2?) ← foldStep (mkApp fn a0) f1 hf1? a1
      foldStep (mkApp2 fn a0 a1) f2 hf2? a2
    else if ec.isAppOfArity ``simdSshr8h 2 then
      let (a, k) := (ec.getArg! 0, ec.getArg! 1)
      let (v', hv?) ← foldVecExpr a
      match hv? with
      | none => Pure.pure (e, none)
      | some hv => Pure.pure (mkApp2 (mkConst ``simdSshr8h) v' k, some (mkAppN (mkConst ``sshr_congr) #[a, v', k, hv]))
    else if ec.isAppOfArity ``simdBarrett8h 1 then
      let a := ec.getArg! 0; let (v', hv?) ← foldVecExpr a
      match hv? with
      | none => Pure.pure (e, none)
      | some hv => Pure.pure (mkApp (mkConst ``simdBarrett8h) v', some (mkAppN (mkConst ``bv128_op1) #[mkConst ``simdBarrett8h, a, v', hv]))
    else Pure.pure (e, none)
  let topRes? ← liftM (foldVecTop eMid)
  let final ← match hMid?, topRes? with
    | none, none => Pure.pure (e, none)
    | some h1, none => Pure.pure (eMid, some h1)
    | none, some (eTop, h2) =>
      if let some (eTop2, h3) ← liftM (foldVecTop eTop) then
        Pure.pure (eTop2, some (mkAppN (mkConst ``bv128_trans) #[e, eTop, eTop2, h2, h3]))
      else Pure.pure (eTop, some h2)
    | some h1, some (eTop, h2) =>
      let h12 := mkAppN (mkConst ``bv128_trans) #[e, eMid, eTop, h1, h2]
      if let some (eTop2, h3) ← liftM (foldVecTop eTop) then
        Pure.pure (eTop2, some (mkAppN (mkConst ``bv128_trans) #[e, eTop, eTop2, h12, h3]))
      else Pure.pure (eTop, some h12)
  modify (·.insert e final)
  return final

private meta partial def foldSepPre (e : Expr) : FoldM (Expr × Option Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl?) ← foldSepPre l; let (r', hr?) ← foldSepPre r
    let fn := mkConst ``AtomSep.sepConj
    match hl?, hr? with
    | none, none => return (e, none)
    | some hl, none => return (mkApp2 fn l' r, some (mkAppN (mkConst ``sep_congr_l) #[l, l', r, hl]))
    | none, some hr => return (mkApp2 fn l r', some (mkAppN (mkConst ``sep_congr_r) #[l, r, r', hr]))
    | some hl, some hr => return (mkApp2 fn l' r', some (mkAppN (mkConst ``sep_congr_lr) #[l, l', r, r', hl, hr]))
  if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let (addr, dq, bs) := (ec.getArg! 0, ec.getArg! 1, (ec.getArg! 2).cleanupAnnotations)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.getArg! 0; let (v', hv?) ← foldVecExpr v
      if let some hv := hv? then
        return (mkApp3 (mkConst ``AtomSep.ptsTo) addr dq (mkApp (mkConst ``Arm64.leBytes128) v'),
          some (mkAppN (mkConst ``ptsTo128_congr) #[addr, dq, v, v', hv]))
    return (e, none)
  if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rb := (ec.getArg! 0).cleanupAnnotations
    if rb.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let rbArgs := rb.getAppArgs; let simd := rbArgs[34]!.cleanupAnnotations
      if simd.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        let sArgs := simd.getAppArgs
        let mut curOrig := mkConst ``AtomSep.SimdRegs.mk
        let mut curNew := mkConst ``AtomSep.SimdRegs.mk
        let mut hSimd? : Option Expr := none
        for k in [:32] do
          let vk := sArgs[k]!; let (vk', hvk?) ← foldVecExpr vk
          hSimd? ← match hSimd?, hvk? with
            | none, none => Pure.pure none
            | some hf, none => Pure.pure (some (← liftM (mkCongrFun hf vk)))
            | none, some hx => Pure.pure (some (← liftM (mkCongrArg curOrig hx)))
            | some hf, some hx => Pure.pure (some (← liftM (mkCongr hf hx)))
          curOrig := mkApp curOrig vk; curNew := mkApp curNew vk'
        if let some hSimd := hSimd? then
          let mkHead := mkAppN (mkConst ``AtomSep.MachineRegs.mk) (rbArgs.extract 0 34)
          let hRb ← liftM (mkCongrArg mkHead hSimd)
          let hRo ← liftM (mkCongrArg (mkConst ``AtomSep.regsOwn) hRb)
          return (mkApp (mkConst ``AtomSep.regsOwn) (mkApp mkHead curNew), some hRo)
    return (e, none)
  return (e, none)

meta def foldGoalInvNtt (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``AtomSep.Reaches 4 do return mvarId
    let (onExit, pc, pre, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let ((pre', hEq?), _) ← (foldSepPre pre).run {}
    let some hEq := hEq? | return mvarId
    let hImp := mkApp3 (mkConst ``AtomSep.Entails.of_eq) pre pre' hEq
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    mvarId.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hImp, mNext])
    return mNext.mvarId!

elab "invntt_fold" : tactic => withMainContext do
  replaceMainGoal [← foldGoalInvNtt (← getMainGoal)]

/-! ## 4. Shared `WordTree` Pre-Decoded Instruction Cache & Pure/Address Helpers -/

theorem pc_step4 (base off next : BitVec 64) (h : off + 4#64 = next) :
    (base + off) + 4#64 = base + next := by rw [BitVec.add_assoc, h]

theorem add_off16 (b d1 d2 : BitVec 64) (h : d1 + 16#64 = d2) :
    (b + d1) + 16#64 = b + d2 := by rw [BitVec.add_assoc, h]

theorem evalPure_simdSshr8h_1 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 1)) :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts.evalPure_simdSshr8h pc 3#4 7#3 rn rd rb 1 rfl rfl

theorem evalPure_simdSshr8h_11 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 11)) :=
  LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts.evalPure_simdSshr8h pc 2#4 5#3 rn rd rb 11 rfl rfl

theorem evalPure_movz32_0 (pc : BitVec 64) (rd : Arm64.Reg) (imm16 : BitVec 16) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.moveWide .W32 .MOVZ rd imm16 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (imm16.zeroExtend 64)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.writeReg]
  congr 3; apply BitVec.eq_of_getLsbD_eq; intro i _; simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

theorem evalPure_mov64_xzr (pc : BitVec 64) (rd rm : Arm64.Reg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, MachineRegs.writeReg,
    MachineRegs.readReg, MachineRegs.readReg64]; simp

meta structure FastNttAtomFacts where
  base : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts
  treeE : Expr
  hChk : Expr
  wordLits : Array Expr
  decoded : Array (Option (Arm64.Instr × Expr × Expr))

private meta def regToExprFast : Arm64.Reg → Expr
  | .gpr r => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit r.toNat))
  | .sp => mkConst ``Arm64.Reg.sp
  | .xzr => mkConst ``Arm64.Reg.xzr

private meta def mkClosedDecideFast (dCache : IO.Ref (ExprMap Expr)) (prop : Expr) : MetaM Expr := do
  if let some h := (← dCache.get)[prop]? then return h
  let some h ← AtomSep.SymExecImpl.mkCheckedDecideProof? prop | throwError "mkClosedDecideFast failed: {prop}"
  dCache.modify (·.insert prop h); return h

private meta def instrToExprFast? (inst : Arm64.Instr) : Option Expr :=
  let bE := fun (b : Bool) => if b then mkConst ``Bool.true else mkConst ``Bool.false
  let bv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => mkApp2 (mkConst ``Arm64.AddrMode.Offset) (regToExprFast base) (bv 64 imm.toNat)
  let qSz := mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (mkAppN (mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (mkApp3 (mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (mkApp3 (mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (mkApp4 (mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (mkApp4 (mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (mkAppN (mkConst ``Arm64.Instr.moveWide) #[mkConst ``Arm64.RegWidth.W32, mkConst ``Arm64.MoveWideOp.MOVZ, regToExprFast rd, bv 16 imm16.toNat, mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (mkAppN (mkConst ``Arm64.Instr.logicalShift) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.LogicalOp.ORR, regToExprFast rd, regToExprFast rn, regToExprFast rm, mkConst ``Arm64.ShiftType.LSL, mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubImm) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.ADD, regToExprFast rd, regToExprFast rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubImm) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.SUBS, mkConst ``Arm64.Reg.xzr, regToExprFast rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (mkAppN (mkConst ``Arm64.Instr.addSubShift) #[mkConst ``Arm64.RegWidth.W64, mkConst ``Arm64.AddSubOp.ADD, regToExprFast rd, regToExprFast rn, regToExprFast rm, mkConst ``Arm64.ShiftType.LSL, mkNatLit amt])
  | _ => none

meta def buildFastNttAtomFacts? (dCache : IO.Ref (ExprMap Expr)) (mvarId : MVarId) :
    MetaM (Option FastNttAtomFacts) := do
  let some cb ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.buildCachedAtomFacts? mvarId | return none
  let some (treeE, hChk, wordLits) := cb.wordTree? | return none
  mvarId.withContext do
    let mut decoded : Array (Option (Arm64.Instr × Expr × Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprFast? i).map (i, ·) with
      | some (inst, instExpr) =>
        let decProp := mkApp3 (mkConst ``Eq [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr))
          (mkApp (mkConst ``Arm64.decode) wLit) (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)
        let hDec ← match (← dCache.get)[decProp]? with
          | some h => Pure.pure h
          | none =>
            let h ← match ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
              | some hFast => Pure.pure hFast
              | none => mkClosedDecideFast dCache decProp
            dCache.modify (·.insert decProp h)
            Pure.pure h
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, treeE, hChk, wordLits, decoded⟩

meta def mkHa2Proof? (a1 a2 : Expr) : MetaM (Option Expr) := do
  let a1c := a1.cleanupAnnotations; let a2c := a2.cleanupAnnotations
  if a1c.isAppOfArity ``HAdd.hAdd 6 && a2c.isAppOfArity ``HAdd.hAdd 6 then
    let b1 := a1c.getArg! 4; let d1 := a1c.getArg! 5; let b2 := a2c.getArg! 4; let d2 := a2c.getArg! 5
    if b1 == b2 then
      if let (some v1, some v2) := (← evalClosedBitVecNat? 64 d1, ← evalClosedBitVecNat? 64 d2) then
        if (v1.toNat + 16) % (2 ^ 64) == v2.toNat then
          let hAdd16 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) d2)
            (← mkEq (← mkAppM ``HAdd.hAdd #[d1, AtomSep.SymExecImpl.mkBv64OfNat 16]) d2)
          return some (mkAppN (mkConst ``add_off16) #[b1, d1, d2, hAdd16])
  return none

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
