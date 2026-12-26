/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Shared `SampleNTT` Stack Materialization & `O(N)` `MetaM` Sponge Framing (`Encaps1SampleBase`)

Shared definitions, 16-byte stack materialization/uninit lemmas, and `O(N)` `MetaM` framing
tactics (`sponge_split_stps`, `sponge_step_loop`, `sponge_match_exit`) used across
`Encaps1SampleSponge`, `Encaps1SampleInit`, and `Encaps1SampleRefill` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Entails Reaches emp regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_keccak
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (seedDupVec seedDupSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (lane64_dup2x64 simdFneg2d lane64_simdFneg2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  simd_ext_eq shake128InitState shake128InitState_getD
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot regsOwn_entails_of_eq ptsTo_leBytes128_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakAbsorb keccakPermuteN
)

/-! ## 1. `SHAKE-128` State Helpers, Constant Vectors, & 16-Byte Slot Chains -/

/-- Absorbed post-`keccakF1600` initial `SHAKE-128(seed || [r, c])` state for row `r`, col `c`. -/
@[expose] def sAbs (seed : List (BitVec 8)) (r c : Nat) : KeccakState :=
  keccakAbsorb 21 0x1f#8 (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c])

/-- Pre-permutation `SHAKE-128` padded state for row `r`, col `c`. -/
@[expose] def colState0 (seed : List (BitVec 8)) (r c : Nat) : KeccakState :=
  shake128InitState seed (BitVec.ofNat 8 r) (BitVec.ofNat 8 c)

theorem keccakF1600_permuteN (n : Nat) (s : KeccakState) :
    keccakF1600 (keccakPermuteN n s) = keccakPermuteN (n + 1) s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => exact ih (keccakF1600 s)

/-- Read-only constant slots remaining in `[sp + 0x28 .. sp + 0x60) ∪ [sp + 0x150 .. sp + 0x1a0)`. -/
@[expose] def sampleNttConstKeep (sp : BitVec 64) (seed : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x28#64) .full (leBytes64 (sp + 0xdc8#64)) ∗
  ptsTo (sp + 0x30#64) .full libcrux_ml_kem_cst16_off20Atom.bytes ∗
  ptsTo (sp + 0x40#64) .full libcrux_ml_kem_cst16_off10Atom.bytes ∗
  ptsToUninit (sp + 0x50#64) 8 ∗
  ptsTo (sp + 0x58#64) .full (leBytes64 ((sp + 0x8b0#64) + 11#64)) ∗
  ptsTo (sp + 0x150#64) .full libcrux_ml_kem_cst16_off0Atom.bytes ∗
  seedDupSlots sp seed

@[expose] def cst0Vec : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off0Atom.bytes 0
@[expose] def cst10Vec : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off10Atom.bytes 0
@[expose] def cst20Vec : BitVec 128 := word128OfBytesLE libcrux_ml_kem_cst16_off20Atom.bytes 0

theorem ctx_rc (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl :=
  (ctx_keccak pl).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
      ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _))))))

theorem seedDupVec_eq_dualLane (seed : List (BitVec 8)) (r c0 c1 idx : Nat) (hidx : idx < 4) :
    seedDupVec seed idx = dualLane (colState0 seed r c0) (colState0 seed r c1) idx := by
  unfold seedDupVec colState0
  apply ext_lane64 <;>
    simp [lane64_dup2x64, lane64_dualLane, shake128InitState, show idx < 25 by omega, hidx]

theorem zero_eq_dualLane_colState0 (seed : List (BitVec 8)) (r c0 c1 idx : Nat)
    (hge : 5 ≤ idx) (hne : idx ≠ 20) (hlt : idx < 25) :
    0#128 = dualLane (colState0 seed r c0) (colState0 seed r c1) idx := by
  unfold colState0; apply ext_lane64 <;>
    (simp [lane64_dualLane, shake128InitState_getD seed _ _ hlt,
      show ¬ (idx < 4) by omega, show idx ≠ 4 by omega, hne]; decide)

theorem fneg0_eq_dualLane_colState0 (seed : List (BitVec 8)) (r c0 c1 : Nat) :
    simdFneg2d 0#128 = dualLane (colState0 seed r c0) (colState0 seed r c1) 20 := by
  unfold colState0; apply ext_lane64 <;>
    (simp [lane64_simdFneg2d, lane64_dualLane, shake128InitState_getD seed _ _ (by decide : 20 < 25)]; decide)

theorem regs_eq_of_simd {r1 r2 : MachineRegs}
    (h : { r1 with simd := r2.simd } = r2) (hs : r1.simd = r2.simd) : r1 = r2 := by
  rw [← h]; cases r1; dsimp only at hs ⊢; subst hs; rfl

/-- Unbounded-index `16`-byte `leBytes128` slot chain starting at `base + 16 * off`. -/
@[expose] def rawSlots16 (base : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (16 * off)) .full (leBytes128 (f off)) ∗
      rawSlots16 base (off + 1) f n

private theorem materialize_uninit16 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ R) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ R) post :=
  Reaches.materialize_uninit addr 16 fun bs hbs => by
    rw [show bs = leBytes128 (word128OfBytesLE bs 0) by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (by omega)]]
    exact h (word128OfBytesLE bs 0)

theorem materialize_rawSlots16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (base : BitVec 64) (off n : Nat) {R : SepProp} {post : BitVec 64 → SepProp}
    (hbnd : 16 * (off + n) ≤ 2 ^ 64)
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (rawSlots16 base off f n ∗ R) post) :
    Reaches onExit pc (ptsToUninit (base + BitVec.ofNat 64 (16 * off)) (16 * n) ∗ R) post := by
  induction n generalizing off R with
  | zero =>
    rw [Nat.mul_zero, AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]
    simpa [rawSlots16, AtomSep.emp_sepConj] using h (fun _ => 0#128)
  | succ k ih =>
    have hsplit : ptsToUninit (base + BitVec.ofNat 64 (16 * off)) (16 * (k + 1)) =
        (ptsToUninit (base + BitVec.ofNat 64 (16 * off)) 16 ∗
         ptsToUninit (base + BitVec.ofNat 64 (16 * (off + 1))) (16 * k)) := by
      rw [show 16 * (k + 1) = 16 + 16 * k by omega, ptsToUninit_add (by omega),
          BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * off + 16 = 16 * (off + 1) by omega]
    rw [hsplit, AtomSep.sepConj_assoc]
    refine materialize_uninit16 fun v0 => ?_
    rw [AtomSep.sepConj_comm (ptsTo _ _ _) _, AtomSep.sepConj_assoc]
    refine ih (off + 1) (by omega) fun fk => ?_
    refine Reaches.mono_pre ?_ (h (fun idx => if idx = off then v0 else fk idx))
    have hfk : rawSlots16 base (off + 1) (fun idx => if idx = off then v0 else fk idx) k =
        rawSlots16 base (off + 1) fk k := by
      have aux : ∀ (m c : Nat), off < m →
          rawSlots16 base m (fun idx => if idx = off then v0 else fk idx) c =
          rawSlots16 base m fk c := by
        intro m c hm; induction c generalizing m with
        | zero => rfl
        | succ c' ihc =>
          simp only [rawSlots16, show m ≠ off by omega, ↓reduceIte, ihc (m + 1) (by omega)]
      exact aux (off + 1) k (by omega)
    dsimp only [rawSlots16]; simp only [↓reduceIte, hfk]; sep_perm

theorem scratchSlot_to_uninit (addr : BitVec 64) :
    scratchSlot addr ⊢ |==> ptsToUninit addr 16 :=
  AtomSep.sepExists_elim fun v =>
    AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.length_leBytes128 v)

theorem split_stp128 (sp off off16 : BitVec 64) (a b : BitVec 128)
    (hoff : (sp + off) + 16#64 = sp + off16) :
    ptsTo (sp + off) .full (leBytes128 a ++ leBytes128 b) ⊢
      ptsTo (sp + off) .full (leBytes128 a) ∗ ptsTo (sp + off16) .full (leBytes128 b) := by
  rw [ptsTo_append (by simp), AtomSep.length_leBytes128,
      show BitVec.ofNat 64 16 = 16#64 from rfl, hoff]
  exact Entails.refl _

theorem ptsTo_addr_val_eq {a1 a2 : BitVec 64} {v1 v2 : BitVec 128}
    (ha : a1 = a2) (hv : v1 = v2) :
    ptsTo a1 .full (leBytes128 v1) ⊢ ptsTo a2 .full (leBytes128 v2) := by
  subst ha hv; exact Entails.refl _

theorem ptsTo_addr_to_scratch {a1 a2 : BitVec 64} (v : BitVec 128) (ha : a1 = a2) :
    ptsTo a1 .full (leBytes128 v) ⊢ scratchSlot a2 := by
  subst ha; exact ptsTo_to_scratchSlot a1 v

theorem sep_assoc_entails (A B C : SepProp) : (A ∗ B) ∗ C ⊢ A ∗ (B ∗ C) := by
  rw [AtomSep.sepConj_assoc]; exact Entails.refl _

theorem sep_unassoc_entails (A B C : SepProp) : A ∗ (B ∗ C) ⊢ (A ∗ B) ∗ C := by
  rw [← AtomSep.sepConj_assoc]; exact Entails.refl _

theorem sep_swap_head (A B C : SepProp) : A ∗ (B ∗ C) ⊢ B ∗ (A ∗ C) := by
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm A B, AtomSep.sepConj_assoc]; exact Entails.refl _

theorem sep_swap_pair (A B : SepProp) : A ∗ B ⊢ B ∗ A := by
  rw [AtomSep.sepConj_comm]; exact Entails.refl _

/-! ## 2. `O(N)` `MetaM` Sponge Framing Tactics -/

section SpongeMeta
open Lean Meta Elab Tactic

private meta def parseSpAddOff? (sp : Expr) (addr : Expr) : MetaM (Option Nat) := do
  let ac := addr.cleanupAnnotations
  if ac.isAppOfArity ``HAdd.hAdd 6 then
    if (ac.getArg! 4).cleanupAnnotations == sp.cleanupAnnotations then
      let rhs := (ac.getArg! 5).cleanupAnnotations
      return (← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 rhs).map BitVec.toNat
    else return none
  else return none

private meta partial def splitStpsInTree (sp : Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp) ← splitStpsInTree sp p
    let (q', hq) ← splitStpsInTree sp q
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq])
  else if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let addr := ec.getArg! 0
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``HAppend.hAppend 6 then
      let l1 := (bs.getArg! 4).cleanupAnnotations
      let l2 := (bs.getArg! 5).cleanupAnnotations
      if l1.isAppOfArity ``Arm64.leBytes128 1 && l2.isAppOfArity ``Arm64.leBytes128 1 then
        if let some offNat ← parseSpAddOff? sp addr then
          let a := l1.getArg! 0; let b := l2.getArg! 0
          let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offNat)
          let off16E := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (offNat + 16))
          let addr16 ← mkAdd sp off16E
          let c16 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)
          let hoffPrf := mkAppN (mkConst ``BitVec.add_assoc) #[mkNatLit 64, sp, offE, c16]
          let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) addr dq l1
          let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) addr16 dq l2
          return (mkApp2 (mkConst ``AtomSep.sepConj) p1 p2,
            mkAppN (mkConst ``split_stp128) #[sp, offE, off16E, a, b, hoffPrf])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)
  else
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e)

elab "sponge_split_stps" ppSpace spStx:term:max : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let (pre', hEnt) ← splitStpsInTree sp pre
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mCont])
    replaceMainGoal [mCont.mvarId!]

private meta partial def collectAtomsSponge (e : Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    collectAtomsSponge (ec.getArg! 0) ++ collectAtomsSponge (ec.getArg! 1)
  else #[ec]

private meta def mkSepChainSponge (xs : Array Expr) : Expr :=
  if _ : xs.size = 0 then mkConst ``AtomSep.emp
  else Id.run do
    let mut acc := xs[xs.size - 1]!
    let mut k := xs.size - 1
    while k > 0 do
      k := k - 1
      acc := mkApp2 (mkConst ``AtomSep.sepConj) xs[k]! acc
    return acc

private meta partial def findRegsOwnSponge? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsOwnSponge? (ec.getArg! 0)).orElse fun _ => findRegsOwnSponge? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some (ec.getArg! 0) else none

private meta def parsePtsTo128Sponge? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.ptsTo 3 then
    let dq := (ec.getArg! 1).cleanupAnnotations
    let bs := (ec.getArg! 2).cleanupAnnotations
    if dq.isConstOf ``AtomSep.Dfrac.full && bs.isAppOfArity ``Arm64.leBytes128 1 then
      some (ec.getArg! 0, bs.getArg! 0)
    else none
  else none

private meta partial def rewriteTreeFast
    (sp : Expr) (e : Expr) (rbTarget : Expr)
    (scratchOffs : Array (Nat × Expr)) (laneOffs : Array (Nat × Expr × Expr)) :
    MetaM (Expr × Expr × Array MVarId) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp, gs1) ← rewriteTreeFast sp p rbTarget scratchOffs laneOffs
    let (q', hq, gs2) ← rewriteTreeFast sp q rbTarget scratchOffs laneOffs
    return (mkApp2 (mkConst ``AtomSep.sepConj) p' q',
      mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, p', q, q', hp, hq], gs1 ++ gs2)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then
    let rbAct := ec.getArg! 0
    let rbActC := rbAct.cleanupAnnotations
    let rbTgtUnf := ((← unfoldDefinition? rbTarget).getD rbTarget).headBeta.cleanupAnnotations
    if rbActC.isAppOfArity ``AtomSep.MachineRegs.mk 35 && rbTgtUnf.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let sAct := (rbActC.getArg! 34).cleanupAnnotations
      let sTgt := (rbTgtUnf.getArg! 34).cleanupAnnotations
      if sAct.isAppOfArity ``AtomSep.SimdRegs.mk 32 && sTgt.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        let asArgs := sAct.getAppArgs
        let bsArgs := sTgt.getAppArgs
        let mut hPrfs : Array Expr := #[]
        let mut sGoals : Array MVarId := #[]
        for k in [:32] do
          let ak := asArgs[k]!.cleanupAnnotations
          let bk := bsArgs[k]!.cleanupAnnotations
          if ak == bk || (← withReducible (isDefEq asArgs[k]! bsArgs[k]!)) then
            hPrfs := hPrfs.push (← mkEqRefl bsArgs[k]!)
          else
            let mSimd ← mkFreshExprSyntheticOpaqueMVar (← mkEq asArgs[k]! bsArgs[k]!)
            hPrfs := hPrfs.push mSimd
            sGoals := sGoals.push mSimd.mvarId!
        let mut abArgs : Array Expr := #[]
        for k in [:32] do
          abArgs := (abArgs.push asArgs[k]!).push bsArgs[k]!
        let hSimd := mkAppN (mkConst ``simd_ext_eq) (abArgs ++ hPrfs)
        let hScal ← mkEqRefl rbTarget
        let hFullEq := mkAppN (mkConst ``regs_eq_of_simd) #[rbAct, rbTarget, hScal, hSimd]
        return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
          mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, hFullEq], sGoals)
    let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq rbAct rbTarget)
    return (mkApp (mkConst ``AtomSep.regsOwn) rbTarget,
      mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq], #[mEq.mvarId!])
  else if let some (addr, actVal) := parsePtsTo128Sponge? ec then
    if let some offNat ← parseSpAddOff? sp addr then
      for (sOff, sAddr) in scratchOffs do
        if offNat == sOff then
          let ha ← mkEqRefl sAddr
          return (mkApp (mkConst ``SampleNttLoopKeccakBase.scratchSlot) sAddr,
            mkAppN (mkConst ``ptsTo_addr_to_scratch) #[addr, sAddr, actVal, ha], #[])
      for (lOff, lAddr, tgtVal) in laneOffs do
        if offNat == lOff then
          let ha ← mkEqRefl lAddr
          let outE := mkApp3 (mkConst ``AtomSep.ptsTo) lAddr
            (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
          if actVal == tgtVal then
            let hv ← mkEqRefl tgtVal
            return (outE, mkAppN (mkConst ``ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, hv], #[])
          else
            let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
            return (outE, mkAppN (mkConst ``ptsTo_addr_val_eq) #[addr, lAddr, actVal, tgtVal, ha, mEq], #[mEq.mvarId!])
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])
  else
    return (e, mkApp (mkConst ``AtomSep.Entails.refl) e, #[])

private meta partial def appendRightFwd (xs : Array Expr) (py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let a := xs[0]!
    let out := mkApp2 (mkConst ``AtomSep.sepConj) a py
    (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let a := xs[0]!
    let xsTail := xs.extract 1 xs.size
    let pxTail := mkSepChainSponge xsTail
    let (tailOut, hRec) := appendRightFwd xsTail py
    let out := mkApp2 (mkConst ``AtomSep.sepConj) a tailOut
    let h1 := mkApp3 (mkConst ``sep_assoc_entails) a pxTail py
    let h2 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, mkApp2 (mkConst ``AtomSep.sepConj) pxTail py, tailOut, hRec]
    (out, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[mkApp2 (mkConst ``AtomSep.sepConj) (mkApp2 (mkConst ``AtomSep.sepConj) a pxTail) py,
        mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) pxTail py), out, h1, h2])

private meta partial def appendRightBwd (xs : Array Expr) (py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let a := xs[0]!
    let out := mkApp2 (mkConst ``AtomSep.sepConj) a py
    (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let a := xs[0]!
    let xsTail := xs.extract 1 xs.size
    let pxTail := mkSepChainSponge xsTail
    let (tailIn, hRec) := appendRightBwd xsTail py
    let inE := mkApp2 (mkConst ``AtomSep.sepConj) a tailIn
    let out := mkApp2 (mkConst ``AtomSep.sepConj) (mkApp2 (mkConst ``AtomSep.sepConj) a pxTail) py
    let h1 := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, tailIn, mkApp2 (mkConst ``AtomSep.sepConj) pxTail py, hRec]
    let h2 := mkApp3 (mkConst ``sep_unassoc_entails) a pxTail py
    (inE, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[inE, mkApp2 (mkConst ``AtomSep.sepConj) a (mkApp2 (mkConst ``AtomSep.sepConj) pxTail py), out, h1, h2])

private meta partial def reassocToRight (e : Expr) : Array Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (xs, hp) := reassocToRight p
    let (ys, hq) := reassocToRight q
    let px := mkSepChainSponge xs; let py := mkSepChainSponge ys
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, px, q, py, hp, hq]
    let (out, hApp) := appendRightFwd xs py
    (xs ++ ys, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[e, mkApp2 (mkConst ``AtomSep.sepConj) px py, out, hMono, hApp])
  else (#[ec], mkApp (mkConst ``AtomSep.Entails.refl) e)

private meta partial def reassocFromRight (e : Expr) : Array Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (xs, hp) := reassocFromRight p
    let (ys, hq) := reassocFromRight q
    let px := mkSepChainSponge xs; let py := mkSepChainSponge ys
    let (inE, hApp) := appendRightBwd xs py
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono) #[px, p, py, q, hp, hq]
    (xs ++ ys, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[inE, mkApp2 (mkConst ``AtomSep.sepConj) px py, e, hApp, hMono])
  else (#[ec], mkApp (mkConst ``AtomSep.Entails.refl) e)

private meta partial def pullIdxFront (xs : Array Expr) (idx : Nat) : Array Expr × Expr :=
  if idx == 0 || xs.size <= 1 then
    (xs, mkApp (mkConst ``AtomSep.Entails.refl) (mkSepChainSponge xs))
  else
    let head := xs[0]!
    let tail := xs.extract 1 xs.size
    let (pulledTail, hTail) := pullIdxFront tail (idx - 1)
    let pulled := pulledTail[0]!
    let rest := pulledTail.extract 1 pulledTail.size
    let tailOrig := mkSepChainSponge tail
    let tailNew := mkSepChainSponge pulledTail
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[head, tailOrig, tailNew, hTail]
    if rest.isEmpty then
      let hSwap := mkApp2 (mkConst ``sep_swap_pair) head pulled
      (#[pulled, head], mkAppN (mkConst ``AtomSep.Entails.trans)
        #[mkApp2 (mkConst ``AtomSep.sepConj) head tailOrig,
          mkApp2 (mkConst ``AtomSep.sepConj) head pulled,
          mkApp2 (mkConst ``AtomSep.sepConj) pulled head, hMono, hSwap])
    else
      let restChain := mkSepChainSponge rest
      let hSwap := mkApp3 (mkConst ``sep_swap_head) head pulled restChain
      let outArr := #[pulled, head] ++ rest
      (outArr, mkAppN (mkConst ``AtomSep.Entails.trans)
        #[mkApp2 (mkConst ``AtomSep.sepConj) head tailOrig,
          mkApp2 (mkConst ``AtomSep.sepConj) head tailNew,
          mkSepChainSponge outArr, hMono, hSwap])

private meta partial def permRightChains (src tgt : Array Expr) : MetaM Expr := do
  if tgt.size <= 1 then
    return mkApp (mkConst ``AtomSep.Entails.refl) (mkSepChainSponge src)
  let t0 := tgt[0]!
  let mut foundIdx? : Option Nat := none
  for i in [:src.size] do
    if src[i]! == t0 then foundIdx? := some i; break
  if foundIdx?.isNone then
    for i in [:src.size] do
      if src[i]!.getAppFn == t0.getAppFn && (← withReducible (isDefEq src[i]! t0)) then
        foundIdx? := some i; break
  let some idx := foundIdx? | throwError m!"permRightChains: missing atom {t0}"
  let (pulledArr, hPull) := pullIdxFront src idx
  let srcRest := pulledArr.extract 1 pulledArr.size
  let tgtRest := tgt.extract 1 tgt.size
  let hRest ← permRightChains srcRest tgtRest
  let p0 := pulledArr[0]!
  let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right)
    #[p0, mkSepChainSponge srcRest, mkSepChainSponge tgtRest, hRest]
  return mkAppN (mkConst ``AtomSep.Entails.trans)
    #[mkSepChainSponge src, mkSepChainSponge pulledArr, mkSepChainSponge tgt, hPull, hMono]

private meta def proveDirectPerm (preNorm targetUnfolded : Expr) : MetaM Expr := do
  let (srcAtoms, hTo) := reassocToRight preNorm
  let (tgtAtoms, hFrom) := reassocFromRight targetUnfolded
  let hPerm ← permRightChains srcAtoms tgtAtoms
  let srcChain := mkSepChainSponge srcAtoms
  let tgtChain := mkSepChainSponge tgtAtoms
  return mkAppN (mkConst ``AtomSep.Entails.trans) #[preNorm, srcChain, targetUnfolded, hTo,
    mkAppN (mkConst ``AtomSep.Entails.trans) #[srcChain, tgtChain, targetUnfolded, hPerm, hFrom]]

private meta partial def expandStackSponge (stackName : Name) (s : Expr) : MetaM Expr := do
  let sc := s.cleanupAnnotations
  if sc.isAppOfArity ``AtomSep.sepConj 2 then
    return mkApp2 (mkConst ``AtomSep.sepConj)
      (← expandStackSponge stackName (sc.getArg! 0))
      (← expandStackSponge stackName (sc.getArg! 1))
  else if sc.getAppFn.isConstOf stackName then
    return (← unfoldDefinition? sc).getD s
  else return s

elab "sponge_step_loop" ppSpace loopId:ident ppSpace regsId:ident ppSpace stackId:ident
    ppSpace plStx:term:max ppSpace spStx:term:max ppSpace s0Stx:term:max ppSpace s1Stx:term:max ppSpace hspStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnSponge? preActual | throwError "sponge_step_loop: no regsOwn"
      let pl ← elabTerm plStx (some (mkConst ``LinkPlacement))
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let s0 ← elabTerm s0Stx (some (mkConst ``KeccakState))
      let s1 ← elabTerm s1Stx (some (mkConst ``KeccakState))
      let hsp ← elabTerm hspStx none
      let regsName ← resolveGlobalConstNoOverload regsId
      let stackName ← resolveGlobalConstNoOverload stackId
      let loopName ← resolveGlobalConstNoOverload loopId
      let rcAddr := mkApp2 (mkConst ``LinkPlacement.atomAddr) pl
        (mkApp (mkConst ``AtomSep.ObjLink.ObjDataAtom.id) (mkConst ``keccakRcAtom))
      let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let rbTarget := mkAppN (mkConst regsName) #[rbAct, rbAct, sp, rcAddr, z64, s0, s1]
      let stackExpr := mkApp3 (mkConst stackName) sp s0 s1
      let stackUnf := (← unfoldDefinition? stackExpr).getD stackExpr
      let stackAtoms := collectAtomsSponge stackUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]
      let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in stackAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let sa := a.getArg! 0
          let some offN ← parseSpAddOff? sp sa | throwError m!"bad scratch addr {sa}"
          scratchOffs := scratchOffs.push (offN, sa)
        else if let some (la, tv) := parsePtsTo128Sponge? a then
          let some offN ← parseSpAddOff? sp la | throwError m!"bad lane addr {la}"
          laneOffs := laneOffs.push (offN, la, tv)
      let (preNorm, hNorm, eqGoals) ← rewriteTreeFast sp preActual rbTarget scratchOffs laneOffs
      let calSer := mkApp2 (mkConst ``CodeAtomLoaded) (mkConst ``encapsulate1SerializedAtom) pl
      let roRc := mkApp2 (mkConst ``RODataAtomLoaded) (mkConst ``keccakRcAtom) pl
      let regsTargetAtom := mkApp (mkConst ``AtomSep.regsOwn) rbTarget
      let fixedAtoms := #[calSer, roRc, regsTargetAtom] ++ stackAtoms
      let normAtoms := collectAtomsSponge preNorm
      let mut restAtoms : Array Expr := #[]
      let mut usedFixed : Array Bool := Array.replicate fixedAtoms.size false
      for na in normAtoms do
        let mut matched := false
        for fi in [:fixedAtoms.size] do
          if !usedFixed[fi]! && (na == fixedAtoms[fi]! ||
              (na.getAppFn == fixedAtoms[fi]!.getAppFn && (← withReducible (isDefEq na fixedAtoms[fi]!)))) then
            usedFixed := usedFixed.set! fi true
            matched := true
            break
        if !matched then restAtoms := restAtoms.push na
      let rChain := mkSepChainSponge restAtoms
      let targetPre := mkSepChainSponge #[calSer, roRc, regsTargetAtom, stackExpr, rChain]
      let targetUnf := mkSepChainSponge #[calSer, roRc, regsTargetAtom, stackUnf, rChain]
      let hPerm ← proveDirectPerm preNorm targetUnf
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, preNorm, targetPre, hNorm, hPerm]
      let pPartial := mkAppN (mkConst loopName) #[onExit, pl, rbAct, rbAct, sp, s0, s1, rChain, post, hsp]
      let .forallE _ hNextTy _ _ ← inferType pPartial | throwError "sponge_step_loop: expected hNext arrow"
      let mNext ← mkFreshExprSyntheticOpaqueMVar hNextTy
      let loopPrf := mkApp pPartial mNext
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, loopPrf])
      replaceMainGoal (mNext.mvarId! :: eqGoals.toList)

elab "sponge_match_exit" ppSpace spStx:term:max ppSpace stackId:ident ppSpace targetFnStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let some rbAct := findRegsOwnSponge? preActual | throwError "sponge_match_exit: no regsOwn"
      let fnTy ← mkArrow (mkConst ``AtomSep.MachineRegs) (mkConst ``AtomSep.SepProp)
      let targetFn ← elabTermEnsuringType targetFnStx (some fnTy)
      let targetPre := (mkApp targetFn rbAct).headBeta
      let stackName ← resolveGlobalConstNoOverload stackId
      let targetUnf ← expandStackSponge stackName targetPre
      let some rbTarget := findRegsOwnSponge? targetUnf | throwError "sponge_match_exit: no target regsOwn"
      let tgtAtoms := collectAtomsSponge targetUnf
      let mut scratchOffs : Array (Nat × Expr) := #[]
      let mut laneOffs : Array (Nat × Expr × Expr) := #[]
      for a in tgtAtoms do
        if a.isAppOfArity ``SampleNttLoopKeccakBase.scratchSlot 1 then
          let sa := a.getArg! 0
          let some offN ← parseSpAddOff? sp sa | throwError m!"bad scratch addr {sa}"
          scratchOffs := scratchOffs.push (offN, sa)
        else if let some (la, tv) := parsePtsTo128Sponge? a then
          if let some offN ← parseSpAddOff? sp la then
            laneOffs := laneOffs.push (offN, la, tv)
      let (preNorm, hNorm, eqGoals) ← rewriteTreeFast sp preActual rbTarget scratchOffs laneOffs
      let hPerm ← proveDirectPerm preNorm targetUnf
      let hFull := mkAppN (mkConst ``AtomSep.Entails.trans) #[preActual, preNorm, targetPre, hNorm, hPerm]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc targetPre post)
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mCont])
      replaceMainGoal (mCont.mvarId! :: eqGoals.toList)

elab "sponge_focus_offs" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let atoms := collectAtomsSponge preActual
      let mut keepAtoms : Array Expr := #[]
      let mut frameAtoms : Array Expr := #[]
      for a in atoms do
        let ac := a.cleanupAnnotations
        let keep ←
          if (ac.isAppOfArity ``CodeAtomLoaded 2 &&
              (ac.getArg! 0).cleanupAnnotations.isAppOfArity ``Ntt768SimdBase.subAtom 2) ||
             ac.isAppOfArity ``AtomSep.regsOwn 1 then
            pure true
          else if ac.isAppOfArity ``AtomSep.ptsTo 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
            match ← parseSpAddOff? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a
        else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainSponge frameAtoms
      let targetPre := mkSepChainSponge (keepAtoms.push rChain)
      let hPerm ← proveDirectPerm preActual targetPre
      let sepTy := mkConst ``AtomSep.SepProp
      let subTy ← withLocalDeclD `R_bg sepTy fun rVar => do
        let eqTy ← mkEq rVar rChain
        withLocalDeclD `hR_bg eqTy fun hEqVar => do
          let preFoc := mkSepChainSponge (keepAtoms.push rVar)
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc preFoc post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      let hRefl ← mkEqRefl rChain
      let contPrf := mkApp2 mSub rChain hRefl
      g.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hPerm, contPrf])
      replaceMainGoal [mSub.mvarId!]

end SpongeMeta

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
